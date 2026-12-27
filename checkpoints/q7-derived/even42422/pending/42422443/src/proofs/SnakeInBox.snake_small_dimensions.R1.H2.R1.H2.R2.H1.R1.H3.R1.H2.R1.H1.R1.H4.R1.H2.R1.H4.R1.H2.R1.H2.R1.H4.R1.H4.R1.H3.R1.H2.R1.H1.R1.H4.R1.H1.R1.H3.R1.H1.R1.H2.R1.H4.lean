import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s37350 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195219) (lf 1098976173398310920) (lf 57349)) (node (lf 6509830169) (lf 702640711002193936) (lf 9002839868166017318962) (lf 6509830169)) (node (lf 1564859) (lf 6863008545114027376684) (lf 1564859) (lf 1564859)) (node (lf 7584194605) (lf 1004400583371014164) (lf 7584194605) (lf 7584194605))) (node (node (lf 13624254603) (lf 107214597963811) (lf 828739301277106188) (lf 13624254603)) (node (lf 101166412513444) (lf 963849490866536464) (lf 1098989367538040892) (lf 101166412513444)) (node (lf 1843345) (lf 123151745286190) (lf 1843345) (lf 1843345)) (node (lf 16712130743) (lf 122606687141926) (lf 16712130743) (lf 16712130743))) (node (node (lf 1677893651) (lf 963877533915988008) (lf 828743699860488212) (lf 1677893651)) (node (lf 11216124825265393434640) (lf 1116976278525181976) (lf 11216124825265393434640) (lf 11216124825265393434640)) (node (lf 121510733439131) (lf 138546787287104) (lf 121510733439131) (lf 121510733439131)) (node (lf 974959) (lf 14965833788) (lf 974959) (lf 974959))) (node (node (lf 10537361547) (lf 113262784528448) (lf 909817289648930852) (lf 10537361547)) (node (lf 8120639543) (lf 774711497971826728) (lf 8120639543) (lf 8120639543)) (node (lf 942183) (lf 12818366472) (lf 942183) (lf 942183)) (node (lf 3473693) (lf 115455969452114) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1597579) (lf 3375457) (lf 111055641018376) (lf 1597579)) (node (lf 1400995) (lf 8264898028930557345808) (lf 9003001997752602951730) (lf 1400995)) (node (lf 56630687948871) (lf 927836086473326636) (lf 56630687948871) (lf 56630687948871)) (node (lf 70926084186217) (lf 990873288258060308) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 86321394720901) (lf 927848735286345744) (lf 945832893065232396) (lf 86321394720901)) (node (lf 1053944578863022218) (lf 9298239956233342550032) (lf 1098989367538040900) (lf 1053944578863022218)) (node (lf 120410953375891) (lf 1008926169741606958) (lf 120410953375891) (lf 120410953375891)) (node (lf 13872528070710259417144) (lf 105014769532970) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 702645114753925252) (lf 963877534184423468) (lf 909808493555908628) (lf 702645114753925252)) (node (lf 4094107699) (lf 8043537106642709839900) (lf 4094107699) (lf 4094107699)) (node (lf 68725718605909) (lf 1008919572671791182) (lf 68725718605909) (lf 68725718605909)) (node (lf 1958111) (lf 6375915588) (lf 1958111) (lf 1958111))) (node (node (lf 85837127663781805736280076) (lf 136347495456832) (lf 1098968476817391652) (lf 85837127663781805736280076)) (node (lf 66524279021593) (lf 6863008542915004121128) (lf 66524279021593) (lf 66524279021593)) (node (lf 1597603) (lf 134153237331976) (lf 1597603) (lf 1597603)) (node (lf 3162411) (lf 134153237332072) (lf 3162411) (lf 3162411)))) (node (node (node (lf 11074117765) (lf 3342697) (lf 6051198665889813790732) (lf 11074117765)) (node (lf 88859811120682653817520134) (lf 837748699420803088) (lf 101162318069816) (lf 88859811120682653817520134)) (node (lf 981897982089117834) (lf 1116987273641623596) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16577880243) (lf 1004403882979688484) (lf 16577880243) (lf 16577880243))) (node (node (lf 9731956875) (lf 878304192119652376) (lf 990868891083964428) (lf 9731956875)) (node (lf 59927477723149) (lf 8855193843688383250456) (lf 990902975675990090) (lf 59927477723149)) (node (lf 64327672045589) (lf 1116992771199598646) (lf 64327672045589) (lf 64327672045589)) (node (lf 16980599027) (lf 105015306403890) (lf 16980599027) (lf 16980599027))) (node (node (lf 14429642899) (lf 113262784528430) (lf 9002956945263654748180) (lf 14429642899)) (node (lf 4093943829) (lf 85767544487964) (lf 4093943829) (lf 4093943829)) (node (lf 139103322218715) (lf 9298167937122211463254) (lf 139103322218715) (lf 139103322218715)) (node (lf 17249050865) (lf 134148203995204) (lf 17249050865) (lf 17249050865))) (node (node (lf 270363) (lf 981902379597906006) (lf 909818389160558630) (lf 270363)) (node (lf 94905178124558541550665754) (lf 1080956277062369320) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 7986815079) (lf 828739303625916428) (lf 7986815079) (lf 7986815079)) (node (lf 3359035) (lf 828743699054886920) (lf 3359035) (lf 3359035)))) (node (node (node (lf 9739988966106397196292) (lf 3539321) (lf 9002749775282748817420) (lf 9739988966106397196292)) (node (lf 2751782921) (lf 7896044212248988041232) (lf 1098979471933636664) (lf 2751782921)) (node (lf 1695823) (lf 1008906378532012078) (lf 1695823) (lf 1695823)) (node (lf 139104933028069) (lf 90166933577764) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1204243) (lf 927848736091652124) (lf 747678906701889556) (lf 1204243)) (node (lf 4362461225) (lf 1008889885857529880) (lf 4362461225) (lf 4362461225)) (node (lf 16711868569) (lf 8265105217603160948794) (lf 16711868569) (lf 16711868569)) (node (lf 114852675792889672658288700) (lf 101161445654584) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 10268893333) (lf 107214598209590) (lf 801730900605157412) (lf 10268893333)) (node (lf 93696104730988573316399126) (lf 1080949679992602652) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1827035) (lf 122605478772744) (lf 1827035) (lf 1827035)) (node (lf 3293449) (lf 134148203995206) (lf 3293449) (lf 3293449))) (node (node (lf 1269903) (lf 6198790635077291409424) (lf 93463052255274) (lf 1269903)) (node (lf 68723570860061) (lf 9150593959243499175976) (lf 68723570860061) (lf 68723570860061)) (node (lf 13282196222757368004648) (lf 990868890211549196) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3260741) (lf 765703198936973320) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359063) (lf 945857082320945160) (lf 77978150488493595035746308)) (node (lf 10805813401) (lf 8855139796094808195088) (lf 97863514685490) (lf 10805813401)) (node (lf 8657575997) (lf 7896026213243641315372) (lf 8657575997) (lf 8657575997)) (node (lf 7584211051) (lf 122605479100436) (lf 7584211051) (lf 7584211051))) (node (node (lf 13624369291) (lf 878287698908119056) (lf 828739304229896204) (lf 13624369291)) (node (lf 12349415590) (lf 1134986279256752144) (lf 120953259130940) (lf 12349415590)) (node (lf 1728595) (lf 1008919572671741998) (lf 1728595) (lf 1728595)) (node (lf 16577781943) (lf 990896932522786854) (lf 16577781943) (lf 16577781943))) (node (node (lf 1946361877) (lf 94568939110444) (lf 8117396136133673811988) (lf 1946361877)) (node (lf 3959840787) (lf 981868287690965016) (lf 3959840787) (lf 3959840787)) (node (lf 120410684874907) (lf 1117010363385823296) (lf 120410684874907) (lf 120410684874907)) (node (lf 2105595) (lf 122609103093820) (lf 2105595) (lf 2105595))) (node (node (lf 14698111123) (lf 117660831105088) (lf 90167201792036) (lf 14698111123)) (node (lf 31339772715033) (lf 9150359772062875484200) (lf 31339772715033) (lf 31339772715033)) (node (lf 1892581) (lf 122609103093768) (lf 1892581) (lf 1892581)) (node (lf 3440927) (lf 1099000918718709842) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1089541) (lf 3490145) (lf 7248314376) (lf 1089541)) (node (lf 95119098552453) (lf 774698303832293392) (lf 101159633649720) (lf 95119098552453)) (node (lf 12027736546106338197510) (lf 1008900880973955116) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 17181843694) (lf 105013293449236) (lf 17181843694) (lf 17181843694))) (node (node (lf 6346382602072256233604) (lf 1008895936393117712) (lf 1098955282677530636) (lf 6346382602072256233604)) (node (lf 3020251149) (lf 702645107840745496) (lf 120953259130948) (lf 3020251149)) (node (lf 981902380672499858) (lf 1117015860944044078) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16712130745) (lf 105014769811498) (lf 16712130745) (lf 16712130745))) (node (node (lf 85772108734596) (lf 1080958476085649452) (lf 81371108769812) (lf 85772108734596)) (node (lf 4094058533) (lf 9297915703657241051164) (lf 4094058533) (lf 4094058533)) (node (lf 68725718605853) (lf 9298167932724164952142) (lf 68725718605853) (lf 68725718605853)) (node (lf 2105473) (lf 122609103093828) (lf 2105473) (lf 2105473))) (node (node (lf 121506572230805) (lf 963883583041880142) (lf 801732000116785190) (lf 121506572230805)) (node (lf 136901614182553) (lf 9150404808059149271080) (lf 136901614182553) (lf 136901614182553)) (node (lf 7852597349) (lf 666609717040283660) (lf 7852597349) (lf 7852597349)) (node (lf 3359023) (lf 134155384815724) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1006706695) (lf 3260781) (lf 7453151215494289850380) (lf 1006706695)) (node (lf 127005875298439) (lf 981863889644142608) (lf 101162318086200) (lf 127005875298439)) (node (lf 6241738821) (lf 9298122878036193493036) (lf 6241738821) (lf 6241738821)) (node (lf 9224480056519836713138) (lf 90166329376804) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 13892706439) (lf 963859940656201752) (lf 1098955282677858316) (lf 13892706439)) (node (lf 95119165653132) (lf 774702703086764056) (lf 1098989367538286666) (lf 95119165653132)) (node (lf 1761367) (lf 8855401025763917086774) (lf 1761367) (lf 1761367)) (node (lf 16846315739) (lf 990889780932476978) (lf 16846315739) (lf 16846315739))) (node (node (lf 7896026202252887867526) (lf 117660831105070) (lf 81371109064724) (lf 7896026202252887867526)) (node (lf 11363716799950966112292) (lf 1134992876326207516) (lf 11363716799950966112292) (lf 11363716799950966112292)) (node (lf 138553499295962) (lf 9150666047623862812768) (lf 138553499295962) (lf 138553499295962)) (node (lf 3162371) (lf 122609103093830) (lf 3162371) (lf 3162371))) (node (node (lf 221207) (lf 1135024766928781398) (lf 91266713436198) (lf 221207)) (node (lf 1126004372998078634) (lf 7896134297435675148328) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 7986798631) (lf 122604942229516) (lf 7986798631) (lf 7986798631)) (node (lf 3522875) (lf 990873288056143880) (lf 3522875) (lf 3522875)))) (node (node (node (lf 9740061028098951421956) (lf 3391869) (lf 747674510937079820) (lf 9740061028098951421956)) (node (lf 57727112241161) (lf 9297996761853464100880) (lf 115454224400444) (lf 57727112241161)) (node (lf 12322920488879339913230) (lf 102258876825646) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 136355885498596) (lf 1098983323445657636) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 5570453523) (lf 1080971123422527516) (lf 765693307761541140) (lf 5570453523)) (node (lf 7583834159) (lf 819738699360550936) (lf 7583834159) (lf 7583834159)) (node (lf 2039961) (lf 9298239979323086733370) (lf 2039961) (lf 2039961)) (node (lf 141304224719069) (lf 909832140437930040) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 12416393365) (lf 1080971125167358006) (lf 828752495953510436) (lf 12416393365)) (node (lf 101717107859607) (lf 1008892084881096732) (lf 101717107859607) (lf 101717107859607)) (node (lf 1585337444088922204) (lf 122606686879752) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 3293453) (lf 111063493050442) (lf 3293453) (lf 3293453))) (node (node (lf 1564823) (lf 684626312492679184) (lf 93465736609834) (lf 1564823)) (node (lf 35738221912093) (lf 9298275998224501112872) (lf 35738221912093) (lf 35738221912093)) (node (lf 7315742795) (lf 122604942589964) (lf 7315742795) (lf 7315742795)) (node (lf 3211591) (lf 909818389160312840) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1335429) (lf 3539287) (lf 1098979471933243400) (lf 1335429)) (node (lf 15100813465) (lf 756683905322778640) (lf 97863514751026) (lf 15100813465)) (node (lf 581699) (lf 837764092986343468) (lf 581699) (lf 581699)) (node (lf 7449731119) (lf 105013293137940) (lf 7449731119) (lf 7449731119))) (node (node (lf 1946263563) (lf 107212047761424) (lf 909804095509331980) (lf 1946263563)) (node (lf 90068884478223274941366282) (lf 9298122862643030704144) (lf 134148204068924) (lf 90068884478223274941366282)) (node (lf 63228026216531) (lf 119852807913518) (lf 63228026216531) (lf 63228026216531)) (node (lf 66528440393785) (lf 1098983323579875366) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 5704458261) (lf 878304193461829676) (lf 81368424349716) (lf 5704458261)) (node (lf 133603213631667) (lf 9150593950447406153752) (lf 133603213631667) (lf 133603213631667)) (node (lf 9224371956933029609626) (lf 1117012562409111616) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2105535) (lf 122610311200828) (lf 2105535) (lf 2105535))) (node (node (lf 8043618171440365453450) (lf 123151745310784) (lf 909817291930681380) (lf 8043618171440365453450)) (node (lf 4362543129) (lf 92363272077352) (lf 4362543129) (lf 4362543129)) (node (lf 1925351) (lf 120959097602056) (lf 1925351) (lf 1925351)) (node (lf 3195173) (lf 120953527591004) (lf 3195173) (lf 3195173)))) (node (node (node (lf 4630585349) (lf 3195235) (lf 990907372917112840) (lf 4630585349)) (node (lf 774711505958748292) (lf 7600833256674315042832) (lf 101162049568824) (lf 774711505958748292)) (node (lf 7181295691) (lf 8265069181109560524844) (lf 7181295691) (lf 7181295691)) (node (lf 7986896947) (lf 1099000914557960212) (lf 7986896947) (lf 7986896947))) (node (node (lf 774704907278172292) (lf 1116971880478695440) (lf 8117477196528920117260) (lf 774704907278172292)) (node (lf 59927477723179) (lf 8855139800492854706200) (lf 134148204068932) (lf 59927477723179)) (node (lf 51132995625029) (lf 1135043453861691438) (lf 51132995625029) (lf 51132995625029)) (node (lf 17249018041) (lf 1099000916034355242) (lf 17249018041) (lf 17249018041))) (node (node (lf 3691192343) (lf 1135014320024813612) (lf 1098959680724058132) (lf 3691192343)) (node (lf 7852154917) (lf 774704902110019612) (lf 7852154917) (lf 7852154917)) (node (lf 8389402717) (lf 1117012562409111636) (lf 8389402717) (lf 8389402717)) (node (lf 8658067521) (lf 122610311200836) (lf 8658067521) (lf 8658067521))) (node (node (lf 121506840682637) (lf 1117005970372755534) (lf 8117396146029278461990) (lf 121506840682637)) (node (lf 1116994424628641944) (lf 8855274917277769089064) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 7315693637) (lf 1004392886252634124) (lf 7315693637) (lf 7315693637)) (node (lf 3375413) (lf 76970377445384) (lf 3375413) (lf 3375413)))) (node (node (node (lf 4765048839) (lf 3482023) (lf 666609717912698892) (lf 4765048839)) (node (lf 8486322021408760414342) (lf 1134986279256440848) (lf 909828287046959160) (lf 8486322021408760414342)) (node (lf 6241738765) (lf 9150593961442522431532) (lf 6241738765) (lf 6241738765)) (node (lf 68727597867109) (lf 909832139095752740) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 1140973577) (lf 1080971123154092056) (lf 738671707312914452) (lf 1140973577)) (node (lf 3154468903) (lf 8264916047727113371672) (lf 9003002015344788996178) (lf 3154468903)) (node (lf 12618104422856248573974) (lf 102260219052090) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16846119099) (lf 97863783407666) (lf 16846119099) (lf 16846119099))) (node (node (lf 31337759285257) (lf 131954482479150) (lf 8117315080136474017828) (lf 31337759285257)) (node (lf 11363716799950965997588) (lf 8855274910680699322396) (lf 11363716799950965997588) (lf 11363716799950965997588)) (node (lf 138553297944732) (lf 14965792776) (lf 138553297944732) (lf 138553297944732)) (node (lf 3227907) (lf 120952655151174) (lf 3227907) (lf 3227907))) (node (node (lf 778263) (lf 1135026965952036954) (lf 91266713714726) (lf 778263)) (node (lf 4362575931) (lf 1080956277062533160) (lf 4362575931) (lf 4362575931)) (node (lf 135255904018598) (lf 105012756267020) (lf 135255904018598) (lf 135255904018598)) (node (lf 3408193) (lf 747687700647411720) (lf 3408193) (lf 3408193)))) (node (node (node (lf 2885804043) (lf 3539325) (lf 7453250294686092181516) (lf 2885804043)) (node (lf 31338833158153) (lf 981863889644290064) (lf 134148203774012) (lf 31338833158153)) (node (lf 1071978770998050958) (lf 1008908577555300398) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 8121147507) (lf 860285396503117862) (lf 8121147507) (lf 8121147507))) (node (node (lf 14161191059) (lf 107213658374184) (lf 801722102096216084) (lf 14161191059)) (node (lf 7583670313) (lf 9150404799263056248856) (lf 7583670313) (lf 7583670313)) (node (lf 67626072694859) (lf 1008919572671742016) (lf 67626072694859) (lf 67626072694859)) (node (lf 140754468946140) (lf 1004423675531460664) (lf 140754468946140) (lf 140754468946140))) (node (node (lf 1946378259) (lf 107214866481210) (lf 828752498637864996) (lf 1946378259)) (node (lf 9076653869361651925158) (lf 8265105201110486532124) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1585337444088922144) (lf 105015708942344) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 3408153) (lf 122609103372362) (lf 3408153) (lf 3408153))) (node (node (lf 8191210140627507527822) (lf 8855121781696298680336) (lf 909820590465564714) (lf 8191210140627507527822)) (node (lf 8389107757) (lf 927836086473179180) (lf 8389107757) (lf 8389107757)) (node (lf 16040943819) (lf 1098983321835044876) (lf 16040943819) (lf 16040943819)) (node (lf 3162443) (lf 91266713174024) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 1335431) (lf 3473755) (lf 120952453562376) (lf 1335431)) (node (lf 352291) (lf 7600815242275805528080) (lf 909824988243640370) (lf 352291)) (node (lf 1728707) (lf 8264979109117012951084) (lf 1728707) (lf 1728707)) (node (lf 16040943823) (lf 1004413777510744084) (lf 16040943823) (lf 16040943823))) (node (node (lf 80999653353768227677749252) (lf 79169132453904) (lf 76973062193164) (lf 80999653353768227677749252)) (node (lf 837764100167843978) (lf 8855446040869469945872) (lf 6979895364) (lf 837764100167843978)) (node (lf 102158438002440724053245970) (lf 138546787287086) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 13872528070710259515496) (lf 105014769451050) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 83418980732527781374738436) (lf 107213926957100) (lf 81370840268820) (lf 83418980732527781374738436)) (node (lf 1089973376620322978) (lf 6715371533333206204444) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 6510321755) (lf 1135030259721961536) (lf 6510321755) (lf 6510321755)) (node (lf 2056383) (lf 14966161468) (lf 2056383) (lf 2056383))) (node (node (lf 51131384569869) (lf 131948912074816) (lf 990882085223497764) (lf 51131384569869)) (node (lf 8120639513) (lf 1008898681950552104) (lf 8120639513) (lf 8120639513)) (node (lf 1990891) (lf 6980100104) (lf 1990891) (lf 1990891)) (node (lf 3162407) (lf 1099000919389798492) (lf 3162407) (lf 3162407)))) (node (node (node (lf 2483200005) (lf 3178857) (lf 1098999263142838280) (lf 2483200005)) (node (lf 1026915284114751620) (lf 8855211853688846254096) (lf 909828284765208632) (lf 1026915284114751620)) (node (lf 58829979639883) (lf 963864884029325356) (lf 58829979639883) (lf 58829979639883)) (node (lf 16846332147) (lf 860285396368900132) (lf 16846332147) (lf 16846332147))) (node (node (lf 5301739535) (lf 878294296514854936) (lf 8117513225325939146764) (lf 5301739535)) (node (lf 7315234853) (lf 6715371531134182948888) (lf 1098999263142838342) (lf 7315234853)) (node (lf 46734814781461) (lf 963870381587300406) (lf 46734814781461) (lf 46734814781461)) (node (lf 8389615707) (lf 122607492366386) (lf 8389615707) (lf 8389615707))) (node (node (lf 10268893319) (lf 4295344163) (lf 909808495837659156) (lf 10268893319)) (node (lf 7852236857) (lf 9150359765465805717532) (lf 7852236857) (lf 7852236857)) (node (lf 6241820701) (lf 1135030259721961556) (lf 6241820701) (lf 6241820701)) (node (lf 8657969249) (lf 12818677828) (lf 8657969249) (lf 8657969249))) (node (node (lf 990879889489084564) (lf 123158389325908) (lf 990883183661121574) (lf 990879889489084564)) (node (lf 33539064487963) (lf 92364614402088) (lf 33539064487963) (lf 33539064487963)) (node (lf 16443547813) (lf 860285394758287372) (lf 16443547813) (lf 16443547813)) (node (lf 3408183) (lf 1098955282677071880) (lf 3408183) (lf 3408183)))) (node (node (node (lf 13745036271623) (lf 3424633) (lf 738667309266403340) (lf 13745036271623)) (node (lf 31338833174565) (lf 8855256889685120040976) (lf 990893080071340088) (lf 31338833174565)) (node (lf 7315431437) (lf 9298276000423524368428) (lf 7315431437) (lf 7315431437)) (node (lf 8121131093) (lf 990896932388569124) (lf 8121131093) (lf 8121131093))) (node (node (lf 10035172900632860393480) (lf 107212853067804) (lf 738671709997269012) (lf 10035172900632860393480)) (node (lf 3154485289) (lf 837753097467314200) (lf 1098999263142936668) (lf 3154485289)) (node (lf 1843415) (lf 1080966172667019322) (lf 1843415) (lf 1843415)) (node (lf 68727329235005) (lf 105015708975160) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 10330428896601853558792) (lf 138551552344110) (lf 6789203550022498926628) (lf 10330428896601853558792)) (node (lf 93694038668630720082395158) (lf 85767544635420) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 778331) (lf 76972189384712) (lf 778331) (lf 778331)) (node (lf 3350935) (lf 12818677830) (lf 3350935) (lf 3350935))) (node (node (lf 1319055) (lf 1117024662070427760) (lf 828755794488393770) (lf 1319055)) (node (lf 4094124077) (lf 8265105207707556298792) (lf 4094124077) (lf 4094124077)) (node (lf 66528037642281) (lf 909804096918732812) (lf 66528037642281) (lf 66528037642281)) (node (lf 3547567) (lf 90164517175304) (lf 3547567) (lf 3547567)))) (node (node (node (lf 5033517067) (lf 3441023) (lf 801717703512834060) (lf 5033517067)) (node (lf 7046897705) (lf 1134986279256588304) (lf 945866977925742652) (lf 7046897705)) (node (lf 16175079631) (lf 113254932676654) (lf 16175079631) (lf 16175079631)) (node (lf 7986667575) (lf 105014501015590) (lf 7986667575) (lf 7986667575))) (node (node (lf 14161240211) (lf 107213658521640) (lf 801722104512135188) (lf 14161240211)) (node (lf 4362412049) (lf 83568521379864) (lf 4362412049) (lf 4362412049)) (node (lf 104575551798932480008470554) (lf 119852807913536) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 1056887) (lf 122607895412792) (lf 1056887) (lf 1056887))) (node (node (lf 6107127819) (lf 1008913531397734458) (lf 990882084149493796) (lf 6107127819)) (node (lf 1515577) (lf 9298167905236374257692) (lf 1515577) (lf 1515577)) (node (lf 1843361) (lf 14965768200) (lf 1843361) (lf 1843361)) (node (lf 3244315) (lf 1004423677276291154) (lf 3244315) (lf 3244315))) (node (node (lf 4362346525) (lf 6346382602065745772560) (lf 828760191998033970) (lf 4362346525)) (node (lf 532543) (lf 1008900880973807660) (lf 532543) (lf 532543)) (node (lf 15772246187) (lf 1004392886789505044) (lf 15772246187) (lf 15772246187)) (node (lf 3440975) (lf 97860561813512) (lf 3440975) (lf 3440975)))))) (node (node (node (node (node (lf 90117) (lf 3277139) (lf 101159096745992) (lf 90117)) (node (lf 4362346513) (lf 7600761199080276983824) (lf 97861098766386) (lf 4362346513)) (node (lf 1564855) (lf 819749694476828716) (lf 1564855) (lf 1564855)) (node (lf 8389500973) (lf 860288693830090772) (lf 8389500973) (lf 8389500973))) (node (node (lf 11476787339) (lf 13086916643) (lf 828739301813977100) (lf 11476787339)) (node (lf 101166412513444) (lf 1008885487811330064) (lf 115455700910140) (lf 101166412513444)) (node (lf 1974417) (lf 131948912050222) (lf 1974417) (lf 1974417)) (node (lf 16577880279) (lf 909832139229970470) (lf 16577880279) (lf 16577880279))) (node (node (lf 46730922074131) (lf 981891932425502760) (lf 828743699994705940) (lf 46730922074131)) (node (lf 11216124835160998084624) (lf 1134990677303099416) (lf 11216124835160998084624) (lf 11216124835160998084624)) (node (lf 138003542139083) (lf 981902372551442496) (lf 138003542139083) (lf 138003542139083)) (node (lf 974943) (lf 12818366524) (lf 974943) (lf 974943))) (node (node (lf 12550643867) (lf 13086916672) (lf 945846087204765732) (lf 12550643867)) (node (lf 35737953558569) (lf 774711499179786280) (lf 35737953558569) (lf 35737953558569)) (node (lf 843843) (lf 6375915528) (lf 843843) (lf 843843)) (node (lf 3490077) (lf 122609640243282) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1335443) (lf 3408225) (lf 115454224400392) (lf 1335443)) (node (lf 1466531) (lf 8855193839290336739344) (lf 97863783481394) (lf 1466531)) (node (lf 56630151012359) (lf 94563637657644) (lf 56630151012359) (lf 56630151012359)) (node (lf 7584194665) (lf 1004423673115541524) (lf 7584194665) (lf 7584194665))) (node (node (lf 95117487743109) (lf 107212048072720) (lf 990868890010025996) (lf 95117487743109)) (node (lf 1417261) (lf 9298275985030361579536) (lf 990907372917112900) (lf 1417261)) (node (lf 133605092909203) (lf 1080983764853276718) (lf 133605092909203) (lf 133605092909203)) (node (lf 13872528070710125199416) (lf 909832139498405930) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 85772108734610) (lf 1008900885470511148) (lf 945837291111743508) (lf 85772108734610)) (node (lf 3825623077) (lf 8264898035527627112476) (lf 3825623077) (lf 3825623077)) (node (lf 51133398294557) (lf 8043744299713359953998) (lf 51133398294557) (lf 51133398294557)) (node (lf 1958079) (lf 14965850180) (lf 1958079) (lf 1958079))) (node (node (lf 85837127663780156267462668) (lf 136352529055808) (lf 765703200144965670) (lf 85837127663780156267462668)) (node (lf 101717107875993) (lf 819747495453573160) (lf 101717107875993) (lf 101717107875993)) (node (lf 8929278100447367282850) (lf 134148203995144) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3195179) (lf 134148204068959) (lf 3195179) (lf 3195179)))) (node (node (node (lf 11074183301) (lf 3178861) (lf 6789068428839538032652) (lf 11074183301)) (node (lf 100616656707719) (lf 79169132544016) (lf 1098979471933341752) (lf 100616656707719)) (node (lf 1053955576127045770) (lf 1135001672419541036) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16846315731) (lf 105014366797860) (lf 16846315731) (lf 16846315731))) (node (node (lf 9731956871) (lf 107212584779800) (lf 9003001976861882023948) (lf 9731956871)) (node (lf 95119232770189) (lf 9150341748868272947224) (lf 990902975944425546) (lf 95119232770189)) (node (lf 64327135043605) (lf 1135007169977516086) (lf 64327135043605) (lf 64327135043605)) (node (lf 16980599019) (lf 122607492448306) (lf 16980599019) (lf 16980599019))) (node (node (lf 12282159239) (lf 5637521443) (lf 990873288862040084) (lf 12282159239)) (node (lf 7852236837) (lf 1008892084880785436) (lf 7852236837) (lf 7852236837)) (node (lf 123709890977949) (lf 8855446081551400173658) (lf 123709890977949) (lf 123709890977949)) (node (lf 17249050849) (lf 134155384815684) (lf 17249050849) (lf 17249050849))) (node (node (lf 270359) (lf 1008923977362178134) (lf 945847186716393510) (lf 270359)) (node (lf 94905178124557991190806554) (lf 1116985074618204200) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 7047274567) (lf 1004403881369075724) (lf 7047274567) (lf 7047274567)) (node (lf 3391803) (lf 81367887151112) (lf 3391803) (lf 3391803)))) (node (node (node (lf 9740061023700435124228) (lf 3187075) (lf 6789149493632830849036) (lf 9740061023700435124228)) (node (lf 7046766631) (lf 8264979093723850162192) (lf 1098979471933669432) (lf 7046766631)) (node (lf 61028197556295) (lf 1080963973643681838) (lf 61028197556295) (lf 61028197556295)) (node (lf 1135043461982863588) (lf 105014367191076) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 1812111379) (lf 107212853379100) (lf 7748380189865518874644) (lf 1812111379)) (node (lf 3154452497) (lf 1080947480969199640) (lf 3154452497) (lf 3154452497)) (node (lf 2040033) (lf 8265123232001670463546) (lf 2040033) (lf 2040033)) (node (lf 114852675792889672121417788) (lf 122607895085112) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 12416393367) (lf 963877534855512118) (lf 801730900873592868) (lf 12416393367)) (node (lf 101717107957927) (lf 1116978477548437532) (lf 101717107957927) (lf 101717107957927)) (node (lf 1827031) (lf 105014366601224) (lf 1827031) (lf 1827031)) (node (lf 3326217) (lf 134155384815686) (lf 3326217) (lf 3326217))) (node (node (lf 1564827) (lf 6346364587667236257808) (lf 93463186473002) (lf 1564827)) (node (lf 4362575917) (lf 9298167911833444024360) (lf 4362575917) (lf 4362575917)) (node (lf 13282196226605860044840) (lf 1004423672578670604) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3293509) (lf 828753594659684360) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1106053) (lf 3408215) (lf 990893079265738760) (lf 1106053)) (node (lf 10805813393) (lf 9150287701274697891856) (lf 97863783120946) (lf 10805813393)) (node (lf 96718788228421268288241696) (lf 8043600165833586163756) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7584211047) (lf 105013293121556) (lf 7584211047) (lf 7584211047))) (node (node (lf 13624500363) (lf 878294295977984016) (lf 828739304498331660) (lf 13624500363)) (node (lf 12349415588) (lf 8043744265628499492880) (lf 120953527566396) (lf 12349415588)) (node (lf 50033618231379) (lf 1080977167783411758) (lf 50033618231379) (lf 50033618231379)) (node (lf 16577650871) (lf 1004423674323501094) (lf 16577650871) (lf 16577650871))) (node (node (lf 46731190542357) (lf 107213926809644) (lf 828743702276407316) (lf 46731190542357)) (node (lf 7718002739) (lf 1008889885857841176) (lf 7718002739) (lf 7718002739)) (node (lf 9224371956933029675210) (lf 1135024762163740736) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2105591) (lf 122609640030268) (lf 2105591) (lf 2105591))) (node (node (lf 12550627467) (lf 119859854393408) (lf 1098968476817063972) (lf 12550627467)) (node (lf 66524279136297) (lf 9297933724652820332584) (lf 66524279136297) (lf 66524279136297)) (node (lf 1925349) (lf 115461539381256) (lf 1925349) (lf 1925349)) (node (lf 3490079) (lf 120959097700444) (lf 3490079) (lf 3490079)))) (node (node (node (lf 872488965) (lf 3514795) (lf 134148203773960) (lf 872488965)) (node (lf 125905692598437) (lf 6715389541134645952528) (lf 101159767867448) (lf 125905692598437)) (node (lf 12027736550504384708614) (lf 1080958476085624876) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1990771) (lf 81371108990996) (lf 1990771) (lf 1990771))) (node (node (lf 702640716170477700) (lf 1008913528579162128) (lf 909804095509413900) (lf 702640716170477700)) (node (lf 7315234859) (lf 6715317487938654404632) (lf 120953527566404) (lf 7315234859)) (node (lf 1089988771729391762) (lf 1135030259721961518) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 17249018101) (lf 105014769844266) (lf 17249018101) (lf 17249018101))) (node (node (lf 1237015) (lf 1116987276527599660) (lf 1098959680724041748) (lf 1237015)) (node (lf 4094058517) (lf 774704900902060060) (lf 4094058517) (lf 4094058517)) (node (lf 6510321749) (lf 1008923970718318676) (lf 6510321749) (lf 6510321749)) (node (lf 8658067577) (lf 115455096930372) (lf 8658067577) (lf 8658067577))) (node (node (lf 121506572230797) (lf 981897981551394894) (lf 9002812839971183280166) (lf 121506572230797)) (node (lf 101717040758936) (lf 9297978760649094119464) (lf 101717040758936) (lf 101717040758936)) (node (lf 7047258181) (lf 1004384090159480844) (lf 7047258181) (lf 7047258181)) (node (lf 3408175) (lf 747674506507681800) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1543577607) (lf 3285391) (lf 7748299120674179547148) (lf 1543577607)) (node (lf 819747502366670982) (lf 1008885487811018768) (lf 1098979471933358136) (lf 819747502366670982)) (node (lf 7315480645) (lf 8265123224305089069100) (lf 7315480645) (lf 7315480645)) (node (lf 2007157) (lf 122606552907812) (lf 2007157) (lf 2007157))) (node (node (lf 927820697673220230) (lf 963877532842246168) (lf 6567779561946705330196) (lf 927820697673220230)) (node (lf 11611226252) (lf 7600833261072361553944) (lf 1098989367538319434) (lf 11611226252)) (node (lf 65426781003847) (lf 9150593966940080570422) (lf 65426781003847) (lf 65426781003847)) (node (lf 16846315707) (lf 1004423675128807474) (lf 16846315707) (lf 16846315707))) (node (node (lf 1253401) (lf 119859854393390) (lf 1098959680724336660) (lf 1253401)) (node (lf 11363716799950966112276) (lf 819740898383806492) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 123160135155868) (lf 9298240000213807661152) (lf 123160135155868) (lf 123160135155868)) (node (lf 3187075) (lf 115455096930374) (lf 3187075) (lf 3187075))) (node (node (lf 221199) (lf 1008926176385433690) (lf 1098969576328708134) (lf 221199)) (node (lf 1126004372998078618) (lf 963862685006069800) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 6912794663) (lf 105012756250636) (lf 6912794663) (lf 6912794663)) (node (lf 3244349) (lf 81370839941128) (lf 3244349) (lf 3244349)))) (node (node (node (lf 1138699) (lf 3416479) (lf 747674511205515276) (lf 1138699)) (node (lf 3825541157) (lf 927820693310537744) (lf 120952453627964) (lf 3825541157)) (node (lf 16040714443) (lf 102260219002926) (lf 16040714443) (lf 16040714443)) (node (lf 138554908754148) (lf 1098968476817285156) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 10134659219) (lf 1116999920441557020) (lf 9002776801278559600660) (lf 10134659219)) (node (lf 7583686673) (lf 819738700702728216) (lf 7583686673) (lf 7583686673)) (node (lf 136354475983000) (lf 9298276008120105762874) (lf 136354475983000) (lf 136354475983000)) (node (lf 1153060609606975708) (lf 1004413779926663224) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 12416458905) (lf 1135014320695902262) (lf 7453313358275015016484) (lf 12416458905)) (node (lf 135802102669479) (lf 1080949679992766492) (lf 135802102669479) (lf 135802102669479)) (node (lf 1585320401457348640) (lf 105014769303560) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3457297) (lf 122609103339594) (lf 3457297) (lf 3457297))) (node (node (lf 1826967) (lf 684626313834856464) (lf 1098971775351881770) (lf 1826967)) (node (lf 68723839311917) (lf 819749693805674540) (lf 68723839311917) (lf 68723839311917)) (node (lf 7315742763) (lf 105012756578316) (lf 7315742763) (lf 7315742763)) (node (lf 3260743) (lf 945847186716147720) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1597573) (lf 3359067) (lf 4563894280) (lf 1597573)) (node (lf 1008894837687255184) (lf 6715371526736136437776) (lf 97863783186482) (lf 1008894837687255184)) (node (lf 614467) (lf 7600896322462261133356) (lf 614467) (lf 614467)) (node (lf 16175194347) (lf 81370236370964) (lf 16175194347) (lf 16175194347))) (node (node (lf 1946296333) (lf 819734300642795536) (lf 945832893065166860) (lf 1946296333)) (node (lf 90068884532266470469812234) (lf 8265123208911926280208) (lf 134148204101692) (lf 90068884532266470469812234)) (node (lf 63227757748243) (lf 123151745450030) (lf 63227757748243) (lf 63227757748243)) (node (lf 66528440295481) (lf 1099000915765919782) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 1946329093) (lf 94562295316515) (lf 81368558567444) (lf 1946329093)) (node (lf 133602945163411) (lf 9150666008041444212760) (lf 133602945163411) (lf 133602945163411)) (node (lf 9224371956382669815962) (lf 1135026961187029056) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2056439) (lf 12818645052) (lf 2056439) (lf 2056439))) (node (node (lf 1286173) (lf 123158389325888) (lf 8117513238520078680100) (lf 1286173)) (node (lf 8120705081) (lf 927833887449923624) (lf 8120705081) (lf 8120705081)) (node (lf 1990887) (lf 120952655151112) (lf 1990887) (lf 1990887)) (node (lf 3227941) (lf 122610311331932) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1409392645) (lf 3260771) (lf 1098993765584617480) (lf 1409392645)) (node (lf 1026915284316102818) (lf 774698306382430224) (lf 101162318004280) (lf 1026915284316102818)) (node (lf 5302214667) (lf 8855364991469339918380) (lf 5302214667) (lf 5302214667)) (node (lf 8255332435) (lf 860278799299035172) (lf 8255332435) (lf 8255332435))) (node (node (lf 774704907479523460) (lf 1116999919636250640) (lf 909804097522712588) (lf 774704907479523460)) (node (lf 59926403964941) (lf 9150287705672744402968) (lf 134148204101700) (lf 59926403964941)) (node (lf 64327672045651) (lf 837769590544482358) (lf 64327672045651) (lf 64327672045651)) (node (lf 1153058410315284664) (lf 860288695843356722) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 5838675991) (lf 107214597963822) (lf 7748542319452104507412) (lf 5838675991)) (node (lf 7852154901) (lf 774704903452196892) (lf 7852154901) (lf 7852154901)) (node (lf 6510321693) (lf 1135026961187029076) (lf 6510321693) (lf 6510321693)) (node (lf 8658034801) (lf 12818645060) (lf 8658034801) (lf 8658034801))) (node (node (lf 121506572181645) (lf 1135020368882270286) (lf 828753597881057318) (lf 121506572181645)) (node (lf 136351858360472) (lf 9150422822457658785832) (lf 136351858360472) (lf 136351858360472)) (node (lf 7315693605) (lf 860278797688422412) (lf 7315693605) (lf 7315693605)) (node (lf 3424565) (lf 909804095508938760) (lf 3424565) (lf 3424565)))) (node (node (node (lf 11208351879) (lf 3277173) (lf 9002677717688710758412) (lf 11208351879)) (node (lf 1035927981061849222) (lf 819734301314039824) (lf 9002920936257845018680) (lf 1035927981061849222)) (node (lf 7315480589) (lf 9298167914032467279916) (lf 7315480589) (lf 7315480589)) (node (lf 68727597867093) (lf 909817291058266148) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1140957193) (lf 1116999920173121560) (lf 7748371182666264117268) (lf 1140957193)) (node (lf 7449468971) (lf 8855211858086892765208) (lf 115455969525842) (lf 7449468971)) (node (lf 16577650899) (lf 963872580610555962) (lf 16577650899) (lf 16577650899)) (node (lf 2072701) (lf 122607492759602) (lf 2072701) (lf 2072701))) (node (node (lf 84626873552489231146975240) (lf 136350381572142) (lf 747687705076613156) (lf 84626873552489231146975240)) (node (lf 1499191) (lf 9150422815860589019164) (lf 1499191) (lf 1499191)) (node (lf 138553499295900) (lf 122604942254092) (lf 138553499295900) (lf 138553499295900)) (node (lf 3285391) (lf 122610311200838) (lf 3285391) (lf 3285391))) (node (node (lf 86441664369572614215221262) (lf 1080987068958376032) (lf 1098969576328986662) (lf 86441664369572614215221262)) (node (lf 35738222026797) (lf 1116985074618368040) (lf 35738222026797) (lf 35738222026797)) (node (lf 62129454243881) (lf 76972189859852) (lf 62129454243881) (lf 62129454243881)) (node (lf 3440961) (lf 801730896981164040) (lf 3440961) (lf 3440961)))) (node (node (node (lf 5033287691) (lf 3359103) (lf 765688909446594572) (lf 5033287691)) (node (lf 57728185999397) (lf 1008885487811166224) (lf 111055641034812) (lf 57728185999397)) (node (lf 1843407) (lf 1080966172666970158) (lf 1843407) (lf 1843407)) (node (lf 8121147495) (lf 1004400584578973734) (lf 8121147495) (lf 8121147495))) (node (node (lf 12013723795) (lf 878301994170105896) (lf 7453286327881157722132) (lf 12013723795)) (node (lf 4362444817) (lf 837753097870065688) (lf 4362444817) (lf 4362444817)) (node (lf 50033349713947) (lf 1117005965339246656) (lf 50033349713947) (lf 50033349713947)) (node (lf 139105000128732) (lf 105015709335608) (lf 139105000128732) (lf 139105000128732))) (node (node (lf 1946378251) (lf 927848738104918074) (lf 9002839860469435924516) (lf 1946378251)) (node (lf 9076653869361651925142) (lf 8265123215508996046876) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1843421) (lf 101161445556232) (lf 1843421) (lf 1843421)) (node (lf 3424537) (lf 1098989367538212938) (lf 3424537) (lf 3424537))) (node (node (lf 1318945) (lf 9150269686876188377104) (lf 9002920928561263624234) (lf 1318945)) (node (lf 8389107741) (lf 94563637510188) (lf 8389107741) (lf 8389107741)) (node (lf 16040943787) (lf 1098955282677751820) (lf 16040943787) (lf 16040943787)) (node (lf 3391821) (lf 1098969576328445960) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 1597575) (lf 3490139) (lf 6979813384) (lf 1597575)) (node (lf 417827) (lf 756683907872915472) (lf 909824988512075826) (lf 417827)) (node (lf 6778691653) (lf 8855274919476792344620) (lf 6778691653) (lf 6778691653)) (node (lf 16040911055) (lf 945860935041040404) (lf 16040911055) (lf 16040911055))) (node (node (lf 86321394720907) (lf 89619861864464) (lf 1098955282677465100) (lf 86321394720907)) (node (lf 1053944578930204834) (lf 9150593946049359642640) (lf 990902974870536260) (lf 1053944578930204834)) (node (lf 102158438020455122562727954) (lf 1008923970718318638) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 113643749955258445950943288) (lf 122606955495466) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 86321931657363) (lf 94568939421740) (lf 81371108704276) (lf 86321931657363)) (node (lf 1089971177395601554) (lf 6862945485923151052828) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 68725987057755) (lf 1117024657037197376) (lf 68725987057755) (lf 68725987057755)) (node (lf 2023663) (lf 134153237332028) (lf 2023663) (lf 2023663))) (node (node (lf 85835946946058649289785356) (lf 131954482479168) (lf 9003001990056021557284) (lf 85835946946058649289785356)) (node (lf 35737953443865) (lf 1080956277062221864) (lf 35737953443865) (lf 35737953443865)) (node (lf 1925315) (lf 12818677768) (lf 1925315) (lf 1925315)) (node (lf 3211559) (lf 12818677864) (lf 3211559) (lf 3211559)))) (node (node (node (lf 4630683653) (lf 3211625) (lf 7248609288) (lf 4630683653)) (node (lf 1368103) (lf 9150359758868735950864) (lf 945857082321043512) (lf 1368103)) (node (lf 99740291233317385788735498) (lf 981879282807242796) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16443662547) (lf 1004400584444756004) (lf 16443662547) (lf 16443662547))) (node (node (lf 5301723147) (lf 878296495538143256) (lf 945832894541742092) (lf 5301723147)) (node (lf 4094009357) (lf 6862945483724127797272) (lf 7248609350) (lf 4094009357)) (node (lf 64327135158293) (lf 981884780365217846) (lf 64327135158293) (lf 64327135158293)) (node (lf 8389615675) (lf 105015306387506) (lf 8389615675) (lf 8389615675))) (node (node (lf 12282175639) (lf 10939269166) (lf 9002920916466635718676) (lf 12282175639)) (node (lf 3825508373) (lf 9297933718055750565916) (lf 3825508373) (lf 3825508373)) (node (lf 68725718556701) (lf 1135039055815114836) (lf 68725718556701) (lf 68725718556701)) (node (lf 8657969217) (lf 7248535620) (lf 8657969217) (lf 8657969217))) (node (node (lf 990879889489084556) (lf 131954482479188) (lf 91266444918822) (lf 990879889489084556)) (node (lf 67623924949019) (lf 963862685005905960) (lf 67623924949019) (lf 67623924949019)) (node (lf 16376438948) (lf 801717705861644300) (lf 16376438948) (lf 16376438948)) (node (lf 3424567) (lf 738671705165299720) (lf 3424567) (lf 3424567)))) (node (node (node (lf 22541666164743) (lf 3449251) (lf 7453223273088327909388) (lf 22541666164743)) (node (lf 22542605918217) (lf 9150404794865009737744) (lf 990893080339775544) (lf 22542605918217)) (node (lf 7315628045) (lf 837769590141796398) (lf 7315628045) (lf 7315628045)) (node (lf 8389566549) (lf 990882084351082532) (lf 8389566549) (lf 8389566549))) (node (node (lf 9731956877) (lf 878301993364799516) (lf 9002749779680795328532) (lf 9731956877)) (node (lf 4362461229) (lf 83567179055128) (lf 1098999263142969436) (lf 4362461229)) (node (lf 15101255833) (lf 1116994970222854202) (lf 15101255833) (lf 15101255833)) (node (lf 68726792364093) (lf 101161445589048) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 10330428900450345598984) (lf 878304194132918326) (lf 801730897652367396) (lf 10330428900450345598984)) (node (lf 93696104730989123407855654) (lf 963856087936139292) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 778327) (lf 122604941836296) (lf 778327) (lf 778327)) (node (lf 3178761) (lf 7248535622) (lf 3178761) (lf 3178761))) (node (node (lf 1564833) (lf 1135039060579942512) (lf 7453313361573549899818) (lf 1564833)) (node (lf 4094124061) (lf 8855401018067335692328) (lf 4094124061) (lf 4094124061)) (node (lf 13282196226605860044900) (lf 1004413776973873164) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3178821) (lf 990882084149297160) (lf 3178821) (lf 3178821)))) (node (node (node (lf 9597722763) (lf 3506559) (lf 801717706465624076) (lf 9597722763)) (node (lf 7046766601) (lf 7896134284241535614992) (lf 990902974870536252) (lf 7046766601)) (node (lf 15101190289) (lf 5637668910) (lf 15101190289) (lf 15101190289)) (node (lf 16712130803) (lf 122606687060006) (lf 16712130803) (lf 16712130803))) (node (node (lf 14161436819) (lf 927848736896958504) (lf 801722104780570644) (lf 14161436819)) (node (lf 7583834153) (lf 981868287690801176) (lf 7583834153) (lf 7583834153)) (node (lf 104576584825608357357961242) (lf 123151745450048) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1056863) (lf 1099000916973879352) (lf 1056863) (lf 1056863))) (node (node (lf 6107389979) (lf 1080971125435793466) (lf 90166933291044) (lf 6107389979)) (node (lf 4362543159) (lf 9150666010240467468316) (lf 4362543159) (lf 4362543159)) (node (lf 843877) (lf 12818350088) (lf 843877) (lf 843877)) (node (lf 3375389) (lf 115461539561554) (lf 3375389) (lf 3375389))) (node (node (lf 6509830173) (lf 702640709794234384) (lf 8117396152626348228658) (lf 6509830173)) (node (lf 516155) (lf 1080958476085477420) (lf 516155) (lf 516155)) (node (lf 1126030764498567338) (lf 860278798225293332) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3457359) (lf 97861098684424) (lf 3457359) (lf 3457359)))))) (node (node (node (node (node (lf 155653) (lf 3391829) (lf 101159633616904) (lf 155653)) (node (lf 6509830161) (lf 702640712344371216) (lf 945853783786094642) (lf 6509830161)) (node (lf 4362575929) (lf 7600878308063751618604) (lf 4362575929) (lf 4362575929)) (node (lf 110016824881924623630630956) (lf 1004403881905946644) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 13624270987) (lf 123158389325859) (lf 7453313345080875483148) (lf 13624270987)) (node (lf 11342758052) (lf 1080943082922999824) (lf 115455969345596) (lf 11342758052)) (node (lf 16175079569) (lf 136347495432238) (lf 16175079569) (lf 16175079569)) (node (lf 16577880247) (lf 1004413778718703654) (lf 16577880247) (lf 16577880247))) (node (node (lf 1946329107) (lf 1008913530189774888) (lf 7453313349478921994260) (lf 1946329107)) (node (lf 1466419) (lf 927825091759816728) (lf 1466419) (lf 1466419)) (node (lf 121510733373595) (lf 1008923970718318656) (lf 121510733373595) (lf 121510733373595)) (node (lf 909407) (lf 14965850172) (lf 909407) (lf 909407))) (node (node (lf 14698127515) (lf 117653516058659) (lf 990882084149559332) (lf 14698127515)) (node (lf 35737953558553) (lf 8264916056523206393896) (lf 35737953558553) (lf 35737953558553)) (node (lf 843811) (lf 14965850120) (lf 843811) (lf 843811)) (node (lf 3522845) (lf 1098993770618060882) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1597587) (lf 3440993) (lf 120952453627912) (lf 1597587)) (node (lf 1351717) (lf 9150341744470226436112) (lf 1098976173398753330) (lf 1351717)) (node (lf 12027736550504854511682) (lf 963864884029161516) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 8657969257) (lf 105013293416468) (lf 8657969257) (lf 8657969257))) (node (node (lf 95118293082253) (lf 963877532305375248) (lf 76972793823244) (lf 95118293082253)) (node (lf 3020251173) (lf 6198808653873847435288) (lf 115455700910148) (lf 3020251173)) (node (lf 133605361344659) (lf 1135026961187029038) (lf 133605361344659) (lf 133605361344659)) (node (lf 16712130805) (lf 990896932791222314) (lf 16712130805) (lf 16712130805))) (node (node (lf 83572884127876) (lf 1008913530458210348) (lf 990873288056537108) (lf 83572884127876)) (node (lf 3825623061) (lf 8855193845887406506012) (lf 3825623061) (lf 3825623061)) (node (lf 8389369947) (lf 8265105228598277226574) (lf 8389369947) (lf 8389369947)) (node (lf 1827007) (lf 111063492804676) (lf 1827007) (lf 1827007))) (node (node (lf 85837127663781805736230924) (lf 138551552344128) (lf 765703203366191142) (lf 85837127663781805736230924)) (node (lf 136901614297257) (lf 819747496795750440) (lf 136901614297257) (lf 136901614297257)) (node (lf 1876069) (lf 134155384815624) (lf 1876069) (lf 1876069)) (node (lf 3309867) (lf 134153237332076) (lf 3309867) (lf 3309867)))) (node (node (node (lf 90169886736517) (lf 3195245) (lf 666609714691473420) (lf 90169886736517)) (node (lf 127005875314855) (lf 79170474721296) (lf 909828284765225016) (lf 127005875314855)) (node (lf 1053962173196812426) (lf 8265105209906579554348) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16846315699) (lf 122606552842276) (lf 16846315699) (lf 16846315699))) (node (node (lf 13892722831) (lf 927848735823216664) (lf 76973062553612) (lf 13892722831)) (node (lf 95119165653132) (lf 9297915701458217795608) (lf 9003002010946742485066) (lf 95119165653132)) (node (lf 12544308438262509879316) (lf 1116992771199762486) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 16980599003) (lf 1004418177570586674) (lf 16980599003) (lf 16980599003))) (node (node (lf 14429642887) (lf 5637693486) (lf 990873289130475540) (lf 14429642887)) (node (lf 7852236821) (lf 1080949679992455196) (lf 7852236821) (lf 7852236821)) (node (lf 139103053766813) (lf 9298167939321234718810) (lf 139103053766813) (lf 139103053766813)) (node (lf 17249018097) (lf 111063492804678) (lf 17249018097) (lf 17249018097))) (node (node (lf 270351) (lf 1080981571400237142) (lf 91266444984358) (lf 270351)) (node (lf 102816351084699) (lf 1134999473396121640) (lf 102816351084699) (lf 102816351084699)) (node (lf 7047274535) (lf 105012756185100) (lf 7047274535) (lf 7047274535)) (node (lf 3440955) (lf 81368424022024) (lf 3440955) (lf 3440955)))) (node (node (node (lf 9740061028098481635332) (lf 3219847) (lf 747674507984289804) (lf 9740061028098481635332)) (node (lf 31338833174537) (lf 8855274904083629555728) (lf 4698177596) (lf 31338833174537)) (node (lf 43435743043599) (lf 1116992771199516718) (lf 43435743043599) (lf 43435743043599)) (node (lf 1135043461982863588) (lf 90167202013220) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 3422724115) (lf 963877533110681628) (lf 9002758786880050085908) (lf 3422724115)) (node (lf 7583686697) (lf 1116976278525034520) (lf 7583686697) (lf 7583686697)) (node (lf 1843353) (lf 9298140900131284402234) (lf 1843353) (lf 1843353)) (node (lf 114852675792886373586534460) (lf 105015709057080) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 101715631349909) (lf 981891933365026870) (lf 9002812838871671652388) (lf 101715631349909)) (node (lf 101717107957911) (lf 1134992876326354972) (lf 101717107957911) (lf 101717107957911)) (node (lf 1827023) (lf 90166329114632) (lf 1827023) (lf 1827023)) (node (lf 3178765) (lf 990902975072010314) (lf 3178765) (lf 3178765))) (node (node (lf 1826971) (lf 684626311284719632) (lf 990885382684377130) (lf 1826971)) (node (lf 4362575901) (lf 9150666016837537234984) (lf 4362575901) (lf 4362575901)) (node (lf 13282196226605860028456) (lf 105012756545548) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3342661) (lf 91263491948552) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1138821) (lf 3424599) (lf 101162049536008) (lf 1138821)) (node (lf 15100813469) (lf 9297861653864642740240) (lf 1098976173398392882) (lf 15100813469)) (node (lf 1597507) (lf 8264961094718503436332) (lf 1597507) (lf 1597507)) (node (lf 7584211023) (lf 81370236354580) (lf 7584211023) (lf 7584211023))) (node (node (lf 7453250302387237781643) (lf 774708755769425936) (lf 9002839847275296391180) (lf 7453250302387237781643)) (node (lf 1400875) (lf 8265105194513416765456) (lf 1098999263142838332) (lf 1400875)) (node (lf 63227757764691) (lf 1117005965339246638) (lf 63227757764691) (lf 63227757764691)) (node (lf 9150697582724241866934) (lf 105014501408806) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1677893637) (lf 819749701120606252) (lf 828743702544842772) (lf 1677893637)) (node (lf 63225878437907) (lf 1080947480969510936) (lf 63225878437907) (lf 63225878437907)) (node (lf 8191345281055680184474) (lf 1008926169741606976) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2105583) (lf 120959097602108) (lf 2105583) (lf 2105583))) (node (node (lf 14698111115) (lf 123151745286179) (lf 8117477209723059650596) (lf 14698111115)) (node (lf 66524279136281) (lf 819747494782418984) (lf 66524279136281) (lf 66524279136281)) (node (lf 1990885) (lf 115455096930312) (lf 1990885) (lf 1990885)) (node (lf 3522847) (lf 120953259155548) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1409359877) (lf 3539297) (lf 111057922768904) (lf 1409359877)) (node (lf 125905424130181) (lf 6862963493724590800912) (lf 909828284765143096) (lf 125905424130181)) (node (lf 1663051) (lf 1116987273641459756) (lf 1663051) (lf 1663051)) (node (lf 7852679251) (lf 122605479493652) (lf 7852679251) (lf 7852679251))) (node (node (lf 774698310208405636) (lf 1080971122617221136) (lf 76973062275084) (lf 774698310208405636)) (node (lf 59926403964965) (lf 702645109048705048) (lf 1098999263142838340) (lf 59926403964965)) (node (lf 1089990970752647314) (lf 1117024657037197358) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 141303956283577) (lf 122606955888682) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 1677910035) (lf 1116999921515298860) (lf 945837291111759892) (lf 1677910035)) (node (lf 7852236851) (lf 6715389547731715719196) (lf 7852236851) (lf 7852236851)) (node (lf 68725987057749) (lf 1117010363385823316) (lf 68725987057749) (lf 68725987057749)) (node (lf 8658067569) (lf 122609640030276) (lf 8658067569) (lf 8658067569))) (node (node (lf 88521223348365) (lf 1008919579315667022) (lf 828753595465138214) (lf 88521223348365)) (node (lf 136351858475176) (lf 837761893963087912) (lf 136351858475176) (lf 136351858475176)) (node (lf 7047258149) (lf 860277698176778252) (lf 7047258149) (lf 7047258149)) (node (lf 3211569) (lf 828739301008310280) (lf 3211569) (lf 3211569)))) (node (node (node (lf 2617319431) (lf 3408241) (lf 8117234002149041668108) (lf 2617319431)) (node (lf 1035927981128999074) (lf 1080943082922688528) (lf 8117477220718175928376) (lf 1035927981128999074)) (node (lf 5033730061) (lf 9298140892434703007788) (lf 5033730061) (lf 5033730061)) (node (lf 68727597867123) (lf 105014366879780) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 1187857) (lf 981891931351760920) (lf 6789140490831622602772) (lf 1187857)) (node (lf 95119165653132) (lf 774702704428941336) (lf 990907373722501202) (lf 95119165653132)) (node (lf 47834326425623) (lf 9298276005921082507318) (lf 47834326425623) (lf 47834326425623)) (node (lf 16846250203) (lf 105015306682418) (lf 16846250203) (lf 16846250203))) (node (node (lf 13745439023113) (lf 123156241842222) (lf 1098959680724369428) (lf 13745439023113)) (node (lf 11363716797751540088852) (lf 837755296893321244) (lf 11363716797751540088852) (lf 11363716797751540088852)) (node (lf 1135030266232520860) (lf 9298276029010826690656) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 3195139) (lf 122609640030278) (lf 3195139) (lf 3195139))) (node (node (lf 516123) (lf 1080983770423492698) (lf 9002956955159259398182) (lf 516123)) (node (lf 1126004372998013082) (lf 981877083783987240) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 16040911015) (lf 76972189843468) (lf 16040911015) (lf 16040911015)) (node (lf 3350935) (lf 81371108376584) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2885787659) (lf 3441021) (lf 765688906493804556) (lf 2885787659)) (node (lf 2751766537) (lf 79170474868752) (lf 6979878972) (lf 2751766537)) (node (lf 13893197967) (lf 963872580610506798) (lf 13893197967) (lf 13893197967)) (node (lf 138555110105316) (lf 1099000915631702052) (lf 138555110105316) (lf 138555110105316))) (node (node (lf 10403094675) (lf 1135014318951071772) (lf 6789203541226405904404) (lf 10403094675)) (node (lf 4362444841) (lf 8264961083723387158552) (lf 4362444841) (lf 4362444841)) (node (lf 1794139) (lf 113255335444544) (lf 1794139) (lf 1794139)) (node (lf 140754468946164) (lf 945860937456959544) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 828750302635278484) (lf 102258876825635) (lf 8117396144929766834212) (lf 828750302635278484)) (node (lf 100617327796375) (lf 1116978477548601372) (lf 100617327796375) (lf 100617327796375)) (node (lf 12987084341976450695200) (lf 105015306240008) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3326229) (lf 111063493083210) (lf 3326229) (lf 3326229))) (node (node (lf 1564815) (lf 8043465042451602014224) (lf 93465468239914) (lf 1564815)) (node (lf 68723839311901) (lf 837764092583591980) (lf 68723839311901) (lf 68723839311901)) (node (lf 8255266891) (lf 76973062479884) (lf 8255266891) (lf 8255266891)) (node (lf 3293511) (lf 990883183660941320) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1138823) (lf 3391835) (lf 4698112008) (lf 1138823)) (node (lf 303139) (lf 6862945479326081286160) (lf 1098976173398458418) (lf 303139)) (node (lf 680003) (lf 837764094328520748) (lf 680003) (lf 680003)) (node (lf 16175194343) (lf 122605479182356) (lf 16175194343) (lf 16175194343))) (node (node (lf 3020038157) (lf 878301992559493136) (lf 990868890009960460) (lf 3020038157)) (node (lf 102815948431499) (lf 8855419019271705673744) (lf 111055641034820) (lf 102815948431499)) (node (lf 102158438020456222141603906) (lf 131948912214062) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 70926621122665) (lf 860285396771553322) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 5704491029) (lf 94568939257900) (lf 909808493555843092) (lf 5704491029)) (node (lf 133603213598867) (lf 6346436651858344083484) (lf 133603213598867) (lf 133603213598867)) (node (lf 1810525) (lf 1080987063388209216) (lf 1810525) (lf 1810525)) (node (lf 2056431) (lf 12818677820) (lf 2056431) (lf 2056431))) (node (node (lf 33537051025429) (lf 131948912050211) (lf 9002956954059747770404) (lf 33537051025429)) (node (lf 3825541145) (lf 92364614254632) (lf 3825541145) (lf 3825541145)) (node (lf 1892547) (lf 122610311200776) (lf 1892547) (lf 1892547)) (node (lf 3309861) (lf 1098999268176199772) (lf 3309861) (lf 3309861)))) (node (node (node (lf 2483134469) (lf 3309923) (lf 120953259130888) (lf 2483134469)) (node (lf 8412490009117514285188) (lf 8043555114444149587984) (lf 1098979471933276216) (lf 8412490009117514285188)) (node (lf 7181393995) (lf 9150512896649229615148) (lf 7181393995) (lf 7181393995)) (node (lf 7718199347) (lf 1004393987374891044) (lf 7718199347) (lf 7718199347))) (node (node (lf 1171471) (lf 1135014318145765392) (lf 909804097791148044) (lf 1171471)) (node (lf 4094009381) (lf 6346436649659320827928) (lf 990902974870536262) (lf 4094009381)) (node (lf 51132995624981) (lf 927841584031465526) (lf 51132995624981) (lf 51132995624981)) (node (lf 2056315) (lf 1004403883919212594) (lf 2056315) (lf 2056315))) (node (node (lf 5838921751) (lf 102265520603182) (lf 8117477200926966628372) (lf 5838921751)) (node (lf 4094107685) (lf 8264916049926136627228) (lf 4094107685) (lf 4094107685)) (node (lf 68725987057693) (lf 1080987063388209236) (lf 68725987057693) (lf 68725987057693)) (node (lf 8658034785) (lf 6980100164) (lf 8658034785) (lf 8658034785))) (node (node (lf 720662262378037388) (lf 117660831105108) (lf 828753598149492774) (lf 720662262378037388)) (node (lf 1531963) (lf 9297996775047603634216) (lf 1531963) (lf 1531963)) (node (lf 7852564549) (lf 860280996711710732) (lf 7852564549) (lf 7852564549)) (node (lf 3522869) (lf 76972793364488) (lf 3522869) (lf 3522869)))) (node (node (node (lf 11208417415) (lf 3252619) (lf 6272631652368769122316) (lf 11208417415)) (node (lf 1384489) (lf 7896026197850478526480) (lf 945857084065988664) (lf 1384489)) (node (lf 7315628101) (lf 9150666019036560490540) (lf 7315628101) (lf 7315628101)) (node (lf 8389599349) (lf 945860936114782244) (lf 8389599349) (lf 8389599349))) (node (node (lf 2214731789) (lf 1135014318682636312) (lf 8117306064141126238228) (lf 2214731789)) (node (lf 3154436111) (lf 9150359763266782461976) (lf 1098993765584797778) (lf 3154436111)) (node (lf 14430134423) (lf 981886979388473402) (lf 14430134423) (lf 14430134423)) (node (lf 68727329366109) (lf 1098983324385181746) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10330320810210796666888) (lf 136352529055790) (lf 765702100633337892) (lf 10330320810210796666888)) (node (lf 31339772796967) (lf 9297996768450533867548) (lf 31339772796967) (lf 31339772796967)) (node (lf 1826911) (lf 122606552866852) (lf 1826911) (lf 1826911)) (node (lf 3293443) (lf 12818645062) (lf 3293443) (lf 3293443))) (node (node (lf 1319067) (lf 1117015865977405536) (lf 9002812842170206535722) (lf 1319067)) (node (lf 35738222026781) (lf 1134999473396285480) (lf 35738222026781) (lf 35738222026781)) (node (lf 66527500754985) (lf 122604942311436) (lf 66527500754985) (lf 66527500754985)) (node (lf 3506497) (lf 828752495148040200) (lf 3506497) (lf 3506497)))) (node (node (node (lf 2885902347) (lf 3383707) (lf 765688909715030028) (lf 2885902347)) (node (lf 57727112224777) (lf 1080943082922835984) (lf 6979895356) (lf 57727112224777)) (node (lf 1974479) (lf 1116994970222805038) (lf 1974479) (lf 1974479)) (node (lf 8121147479) (lf 860288695038050342) (lf 8121147479) (lf 8121147479))) (node (node (lf 14161207443) (lf 878304193193394216) (lf 7748434233061047418900) (lf 14161207443)) (node (lf 7583834157) (lf 9297996766251510611992) (lf 7583834157) (lf 7583834157)) (node (lf 67626072694811) (lf 1135020364117164096) (lf 67626072694811) (lf 67626072694811)) (node (lf 140754468896988) (lf 101162049855544) (lf 140754468896988) (lf 140754468896988))) (node (node (lf 3959660571) (lf 107214866645050) (lf 90164517371940) (lf 3959660571)) (node (lf 9076653869361651826838) (lf 9298140883638609985564) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 17248821469) (lf 122607894986760) (lf 17248821469) (lf 17248821469)) (node (lf 3490073) (lf 1099000918181838922) (lf 3490073) (lf 3490073))) (node (node (lf 2214830105) (lf 9297843639466133225488) (lf 93465736970282) (lf 2214830105)) (node (lf 68723570745373) (lf 963864884029014060) (lf 68723570745373) (lf 68723570745373)) (node (lf 16846250187) (lf 1099000914021089292) (lf 16846250187) (lf 16846250187)) (node (lf 3359055) (lf 93462515236872) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 1204363) (lf 3178845) (lf 7248248840) (lf 1204363)) (node (lf 1351843) (lf 7895963147455695224848) (lf 9002920932959310135346) (lf 1351843)) (node (lf 5704818693) (lf 9150422824656682041388) (lf 5704818693) (lf 5704818693)) (node (lf 1080995317913796814) (lf 945837291984273428) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 95117487743115) (lf 79169334018064) (lf 76970512121868) (lf 95117487743115)) (node (lf 1053936882281627786) (lf 9298167898639304491024) (lf 111057654333508) (lf 1053936882281627786)) (node (lf 102158438020456222074355730) (lf 1080981565829988398) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 13872528070710259515448) (lf 105014769516586) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 86321931657349) (lf 107213927120940) (lf 1098959680723976212) (lf 86321931657349)) (node (lf 1089973376418857106) (lf 756690503600504860) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 53332555816989) (lf 1135039055815114816) (lf 53332555816989) (lf 53332555816989)) (node (lf 2023647) (lf 134155384815676) (lf 2023647) (lf 2023647))) (node (node (lf 85837127537679366701088780) (lf 136347495432227) (lf 90167202086948) (lf 85837127537679366701088780)) (node (lf 66524816023593) (lf 1116985074618056744) (lf 66524816023593) (lf 66524816023593)) (node (lf 1990851) (lf 7248535560) (lf 1990851) (lf 1990851)) (node (lf 3309863) (lf 7248609375) (lf 3309863) (lf 3309863)))) (node (node (node (lf 4630814725) (lf 3228009) (lf 134148204068872) (lf 4630814725)) (node (lf 30239724216359) (lf 9297933711458680799248) (lf 990893079265837112) (lf 30239724216359)) (node (lf 129207314800843) (lf 1008900880974118956) (lf 129207314800843) (lf 129207314800843)) (node (lf 16443662515) (lf 860288694903832612) (lf 16443662515) (lf 16443662515))) (node (node (lf 5301723143) (lf 107212584632344) (lf 9002956940865608237068) (lf 5301723143)) (node (lf 7315365933) (lf 756688304577249304) (lf 8117513259410799607882) (lf 7315365933)) (node (lf 64327672045637) (lf 1008906378532094006) (lf 64327672045637) (lf 64327672045637)) (node (lf 8255266907) (lf 97862910771250) (lf 8255266907) (lf 8255266907))) (node (node (lf 14429659287) (lf 4496818222) (lf 8117513229723985657876) (lf 14429659287)) (node (lf 7852204069) (lf 837755296490569756) (lf 7852204069) (lf 7852204069)) (node (lf 8389369885) (lf 1135043453861691476) (lf 8389369885) (lf 8389369885)) (node (lf 8657838145) (lf 14966161476) (lf 8657838145) (lf 8657838145))) (node (node (lf 990878240020267148) (lf 136352529055828) (lf 91266713354278) (lf 990878240020267148)) (node (lf 94902964506261946789871642) (lf 981877083783823400) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1892455) (lf 1004400582834143244) (lf 1892455) (lf 1892455)) (node (lf 3506487) (lf 747678904554258440) (lf 3506487) (lf 3506487)))) (node (node (node (lf 13745036271621) (lf 3473785) (lf 738667311682322444) (lf 13745036271621)) (node (lf 57727112241189) (lf 9297978747454954586128) (lf 9003002001051137835064) (lf 57727112241189)) (node (lf 1495254456089526284) (lf 100059853537326) (lf 1495254456089526284) (lf 1495254456089526284)) (node (lf 112434676557187077582389332) (lf 1004423674189283364) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 10805715085) (lf 878304192388087836) (lf 747678906030800916) (lf 10805715085)) (node (lf 3154485265) (lf 927825091356901400) (lf 134148204101736) (lf 3154485265)) (node (lf 2040023) (lf 1135009369000771642) (lf 2040023) (lf 2040023)) (node (lf 114852675792889672658419804) (lf 122607895019576) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 10330428900450345582600) (lf 107214598045750) (lf 801730898189238308) (lf 10330428900450345582600)) (node (lf 93696104730989123407855638) (lf 981870486714056732) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 778319) (lf 105013292728328) (lf 778319) (lf 778319)) (node (lf 3211529) (lf 14966161478) (lf 3211529) (lf 3211529))) (node (node (lf 1826977) (lf 1135043458626453624) (lf 8117396148228301717546) (lf 1826977)) (node (lf 8389107771) (lf 8265123222106065813544) (lf 8389107771) (lf 8389107771)) (node (lf 108807751488355205487820840) (lf 945832893937762316) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3195205) (lf 90166933094408) (lf 3195205) (lf 3195205)))) (node (node (node (lf 10403029131) (lf 3539327) (lf 801717706734059532) (lf 10403029131)) (node (lf 57728185999369) (lf 8265069165716397735952) (lf 111057654333500) (lf 57728185999369)) (node (lf 16174932113) (lf 117653516058670) (lf 16174932113) (lf 16174932113)) (node (lf 16712130791) (lf 105014501081126) (lf 16712130791) (lf 16712130791))) (node (node (lf 7748434236364146507923) (lf 92364614205475) (lf 9002812830075578630164) (lf 7748434236364146507923)) (node (lf 7583637521) (lf 1008889885857677336) (lf 7583637521) (lf 7583637521)) (node (lf 104576584825608357357895706) (lf 131948912214080) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1007735) (lf 12818350140) (lf 1007735) (lf 1007735))) (node (node (lf 85232590957988797898440714) (lf 1116999922454822970) (lf 90167201726500) (lf 85232590957988797898440714)) (node (lf 3825655849) (lf 9298239962830412316700) (lf 3825655849) (lf 3825655849)) (node (lf 942181) (lf 6375899144) (lf 942181) (lf 942181)) (node (lf 3391773) (lf 115455701016658) (lf 3391773) (lf 3391773))) (node (node (lf 2214797329) (lf 6715317483540607893520) (lf 828760194950823986) (lf 2214797329)) (node (lf 516151) (lf 1116987273641312300) (lf 516151) (lf 516151)) (node (lf 8389501035) (lf 860280997248581652) (lf 8389501035) (lf 8389501035)) (node (lf 3490127) (lf 97863514603528) (lf 3490127) (lf 3490127)))))) (node (node (node (node (node (lf 90119) (lf 3424597) (lf 909828284765110280) (lf 90119)) (node (lf 6510092321) (lf 8264843985735028801552) (lf 990889780730888242) (lf 6510092321)) (node (lf 4362575905) (lf 819749695819005996) (lf 4362575905) (lf 4362575905)) (node (lf 1957999) (lf 105013293056020) (lf 1957999) (lf 1957999))) (node (node (lf 11476885643) (lf 878285499884830736) (lf 8117396131735627300876) (lf 11476885643)) (node (lf 101166412513444) (lf 1116971880478834704) (lf 1098993765584617532) (lf 101166412513444)) (node (lf 131956429406352) (lf 138546787123246) (lf 131956429406352) (lf 131956429406352)) (node (lf 16577781975) (lf 1004418176765280294) (lf 16577781975) (lf 16577781975))) (node (node (lf 5704425491) (lf 1080971124227833896) (lf 7748461254658811691028) (lf 5704425491)) (node (lf 3959873587) (lf 9150512885654113337368) (lf 3959873587) (lf 3959873587)) (node (lf 138003542139035) (lf 1080981565829988416) (lf 138003542139035) (lf 138003542139035)) (node (lf 115457138689183988937637950) (lf 111057050353724) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 12550627475) (lf 117653516083264) (lf 90166933356580) (lf 12550627475)) (node (lf 66524816023607) (lf 8855211866882985787432) (lf 66524816023607) (lf 66524816023607)) (node (lf 106994141370981130044981282) (lf 111063492804616) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3359007) (lf 1098993765584724050) (lf 3359007) (lf 3359007)))) (node (node (node (lf 7158066364012550996100) (lf 3473761) (lf 6979878920) (lf 7158066364012550996100)) (node (lf 88255274378863047984037892) (lf 9297915697060171284496) (lf 1098976173398786098) (lf 88255274378863047984037892)) (node (lf 12027664488512300269574) (lf 981879282807078956) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 13577380161132323242088) (lf 81370840555540) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 95118293049477) (lf 981891930814890000) (lf 76973062258700) (lf 95118293049477)) (node (lf 4094009387) (lf 6346382606463792283672) (lf 1098993765584617540) (lf 4094009387)) (node (lf 1089990970954113218) (lf 1080987063388209198) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 136905775554745) (lf 1004423674591936554) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 85771907383428) (lf 1080958476085461027) (lf 81370840334356) (lf 85771907383428)) (node (lf 7852204083) (lf 9150341751067296202780) (lf 7852204083) (lf 7852204083)) (node (lf 6241869853) (lf 8265123242996786741326) (lf 6241869853) (lf 6241869853)) (node (lf 9445859000902036996286) (lf 111057050353732) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 86322065875085) (lf 113262784577614) (lf 801731997163995174) (lf 86322065875085)) (node (lf 136901614297241) (lf 8264961092519480180776) (lf 136901614297241) (lf 136901614297241)) (node (lf 7315726437) (lf 860268902083624972) (lf 7315726437) (lf 7315726437)) (node (lf 3326251) (lf 134148204101727) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1105927) (lf 3244397) (lf 666609715228344332) (lf 1105927)) (node (lf 127004935774343) (lf 963849490866225168) (lf 990893079265853496) (lf 127004935774343)) (node (lf 8634058124478159274122) (lf 8855401020266358947884) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16309182643) (lf 105014366863396) (lf 16309182643) (lf 16309182643))) (node (node (lf 13892706443) (lf 107212584943640) (lf 1098955282677825548) (lf 13892706443)) (node (lf 11611226276) (lf 774702701878804504) (lf 111057923014730) (lf 11611226276)) (node (lf 12544308438262509764628) (lf 8265105215404137693238) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 16980598971) (lf 990896933328093234) (lf 16980598971) (lf 16980598971))) (node (node (lf 14429905047) (lf 13086916654) (lf 9003001981259928535060) (lf 14429905047)) (node (lf 7852040213) (lf 1116978477548290076) (lf 7852040213) (lf 7852040213)) (node (lf 139103322218653) (lf 9298239996915272777818) (lf 139103322218653) (lf 139103322218653)) (node (lf 1157563659344281824) (lf 111057050353734) (lf 1157563659344281824) (lf 1157563659344281824))) (node (node (lf 778273) (lf 1117010368419266646) (lf 1098969576328691750) (lf 778273)) (node (lf 855786745484361882) (lf 927833887852838952) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 7449927751) (lf 76972189777932) (lf 7449927751) (lf 7449927751)) (node (lf 3506491) (lf 945837291111350280) (lf 3506491) (lf 3506491)))) (node (node (node (lf 9740061028098951421958) (lf 3375485) (lf 747674508521160716) (lf 9740061028098951421958)) (node (lf 57728185999399) (lf 9150422809263519252496) (lf 111055641018428) (lf 57728185999399)) (node (lf 12322920488879339945998) (lf 1135007169977434158) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 138555110105330) (lf 122606553235492) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 5570207763) (lf 1008913529384468508) (lf 765693304540315668) (lf 5570207763)) (node (lf 4362461201) (lf 1134990677302951960) (lf 4362461201) (lf 4362461201)) (node (lf 16711950489) (lf 9298167921729048674362) (lf 16711950489) (lf 16711950489)) (node (lf 139105067245789) (lf 122607895101496) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 10805780629) (lf 1008913531129298998) (lf 828752495416639524) (lf 10805780629)) (node (lf 135802102669491) (lf 981870486714220572) (lf 135802102669491) (lf 135802102669491)) (node (lf 1843297) (lf 122606552645640) (lf 1843297) (lf 1843297)) (node (lf 3244301) (lf 1004423676739420234) (lf 3244301) (lf 3244301))) (node (node (lf 1237135) (lf 6715299469142098378768) (lf 93465468174378) (lf 1237135)) (node (lf 8389140541) (lf 9298239969427482083368) (lf 8389140541) (lf 8389140541)) (node (lf 1925227) (lf 76972794044428) (lf 1925227) (lf 1925227)) (node (lf 3162439) (lf 91264028819464) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1204357) (lf 3490135) (lf 101162317971464) (lf 1204357)) (node (lf 10805780625) (lf 6346436645261274316816) (lf 97861233049650) (lf 10805780625)) (node (lf 565315) (lf 9150404810258172526636) (lf 565315) (lf 565315)) (node (lf 7584210991) (lf 122605479165972) (lf 7584210991) (lf 7584210991))) (node (node (lf 1155085) (lf 878296495001272336) (lf 76970377838604) (lf 1155085)) (node (lf 32438747504683) (lf 8855401004873196158992) (lf 7248609340) (lf 32438747504683)) (node (lf 47834460741651) (lf 117653516222510) (lf 47834460741651) (lf 47834460741651)) (node (lf 2039929) (lf 122606687453222) (lf 2039929) (lf 2039929))) (node (node (lf 46730922074117) (lf 878301994438541356) (lf 9002839851673342902292) (lf 46730922074117)) (node (lf 102816619585683) (lf 1116976278525345816) (lf 102816619585683) (lf 102816619585683)) (node (lf 9224371956933029675162) (lf 1080983764853276736) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2105567) (lf 120952655151164) (lf 2105567) (lf 2105567))) (node (node (lf 14698373275) (lf 123156241842240) (lf 909817291662245924) (lf 14698373275)) (node (lf 4362543145) (lf 837761893560336424) (lf 4362543145) (lf 4362543145)) (node (lf 1876163) (lf 122609640030216) (lf 1876163) (lf 1876163)) (node (lf 3178789) (lf 120959097733212) (lf 3178789) (lf 3178789)))) (node (node (node (lf 2483101701) (lf 3162467) (lf 1098989367538040840) (lf 2483101701)) (node (lf 125905692565637) (lf 774698305040252944) (lf 990893079265771576) (lf 125905692565637)) (node (lf 6107553867) (lf 1135001672419377196) (lf 6107553867) (lf 6107553867)) (node (lf 7852679219) (lf 1098983322371915796) (lf 7852679219) (lf 7852679219))) (node (node (lf 774704907479523466) (lf 1116971880478433296) (lf 1098955282677547020) (lf 774704907479523466)) (node (lf 33538124898317) (lf 8264843990133075312664) (lf 7248609348) (lf 33538124898317)) (node (lf 8929206034056095482002) (lf 1135039055815114798) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16712114361) (lf 1098983323848310826) (lf 16712114361) (lf 16712114361))) (node (node (lf 1677910023) (lf 1135001675037114412) (lf 990873288056553492) (lf 1677910023)) (node (lf 3422855189) (lf 6862963500321660567580) (lf 3422855189) (lf 3422855189)) (node (lf 53332555767837) (lf 1008926169741606996) (lf 53332555767837) (lf 53332555767837)) (node (lf 8658067553) (lf 120952655151172) (lf 8658067553) (lf 8658067553))) (node (node (lf 121506840682645) (lf 1080977173353726030) (lf 7453313359374526644262) (lf 121506840682645)) (node (lf 136351858475160) (lf 837761895305265192) (lf 136351858475160) (lf 136351858475160)) (node (lf 7852630117) (lf 738667311078342668) (lf 7852630117) (lf 7852630117)) (node (lf 3309873) (lf 76969840574472) (lf 3309873) (lf 3309873)))) (node (node (node (lf 4764803079) (lf 3457393) (lf 666609717644263436) (lf 4764803079)) (node (lf 1035920284480454790) (lf 1116971880478523408) (lf 909828286778523704) (lf 1035920284480454790)) (node (lf 7315628107) (lf 8855446056262632734764) (lf 7315628107) (lf 7315628107)) (node (lf 8121131123) (lf 122606552924196) (lf 8121131123) (lf 8121131123))) (node (node (lf 1140973581) (lf 1008913529116033048) (lf 738671706776043540) (lf 1140973581)) (node (lf 11611177100) (lf 8043555118842196099096) (lf 990907373990936658) (lf 11611177100)) (node (lf 12618104422856248672278) (lf 927843783054721082) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16846250171) (lf 105015306715186) (lf 16846250171) (lf 16846250171))) (node (node (lf 18143619751945) (lf 123158389325870) (lf 6789149506826970382372) (lf 18143619751945)) (node (lf 11363716799950563344404) (lf 8264979100320919928860) (lf 11363716799950563344404) (lf 11363716799950563344404)) (node (lf 1135030266232520860) (lf 9298276037806919712880) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 3219847) (lf 120959097602118) (lf 3219847) (lf 3219847))) (node (node (lf 188431) (lf 1117012567442522202) (lf 990883184466690086) (lf 188431)) (node (lf 9224227823600260169882) (lf 1008898681950863400) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16577781927) (lf 122604942295052) (lf 16577781927) (lf 16577781927)) (node (lf 3375425) (lf 1098959680723648520) (lf 3375425) (lf 3375425)))) (node (node (node (lf 5033271307) (lf 3506557) (lf 765688907030675468) (lf 5033271307)) (node (lf 7046766629) (lf 963849490866372624) (lf 7248314428) (lf 7046766629)) (node (lf 16040714383) (lf 981886979388424238) (lf 16040714383) (lf 16040714383)) (node (lf 2023543) (lf 1004396186532397094) (lf 2023543) (lf 2023543))) (node (node (lf 12013707411) (lf 774711505823563816) (lf 801722101559345172) (lf 12013707411)) (node (lf 3020234769) (lf 8855256894083166552088) (lf 3020234769) (lf 3020234769)) (node (lf 51133398278219) (lf 963883575726948416) (lf 51133398278219) (lf 51133398278219)) (node (lf 1153060609606975708) (lf 1004418177973239864) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 1269787) (lf 102259078201402) (lf 828752498369429540) (lf 1269787)) (node (lf 135801968418983) (lf 1134992876326518812) (lf 135801968418983) (lf 135801968418983)) (node (lf 12987084341976450695200) (lf 122607492284424) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3375385) (lf 111057922941002) (lf 3375385) (lf 3375385))) (node (node (lf 1826959) (lf 8264825971336519286800) (lf 93465736675370) (lf 1826959)) (node (lf 4094009373) (lf 94562295332908) (lf 4094009373) (lf 4094009373)) (node (lf 7181262891) (lf 122604942622732) (lf 7181262891) (lf 7181262891)) (node (lf 3342663) (lf 91266444738568) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1204359) (lf 3440987) (lf 111055640952840) (lf 1204359)) (node (lf 319523) (lf 756683906530738192) (lf 1098976173398474802) (lf 319523)) (node (lf 1663171) (lf 8043618180232095678508) (lf 1663171) (lf 1663171)) (node (lf 16175194319) (lf 909808494965243924) (lf 16175194319) (lf 16175194319))) (node (node (lf 3020136461) (lf 878304191582781456) (lf 76972793757708) (lf 3020136461)) (node (lf 129205167038635) (lf 9150566924451595370512) (lf 120952453644356) (lf 129205167038635)) (node (lf 102157552558725185994768402) (lf 136347495596078) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 66528306077753) (lf 860288695306485802) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 5704425477) (lf 94562496806956) (lf 990873288056471572) (lf 5704425477)) (node (lf 837769598262853778) (lf 756690502392545308) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 53332555817045) (lf 1117015860944044096) (lf 53332555817045) (lf 53332555817045)) (node (lf 2056415) (lf 7248535612) (lf 2056415) (lf 2056415))) (node (node (lf 33537050976269) (lf 131952334995520) (lf 990882084955062308) (lf 33537050976269)) (node (lf 8120639529) (lf 963862685005758504) (lf 8120639529) (lf 8120639529)) (node (lf 1892515) (lf 12818645000) (lf 1892515) (lf 1892515)) (node (lf 3326245) (lf 1098999263142862940) (lf 3326245) (lf 3326245)))) (node (node (node (lf 4630618117) (lf 3342691) (lf 120953527566344) (lf 4630618117)) (node (lf 1026913085091496068) (lf 8264916043329066860560) (lf 101159767932984) (lf 1026913085091496068)) (node (lf 6107521035) (lf 9298086849239174463532) (lf 6107521035) (lf 6107521035)) (node (lf 16577896691) (lf 860280998322323492) (lf 16577896691) (lf 16577896691))) (node (node (lf 3154255887) (lf 878287699444989976) (lf 9002920912068589207564) (lf 3154255887)) (node (lf 3020201997) (lf 756688303369289752) (lf 120953527566406) (lf 3020201997)) (node (lf 64327135158341) (lf 100061195796534) (lf 64327135158341) (lf 64327135158341)) (node (lf 8389615731) (lf 105015306321970) (lf 8389615731) (lf 8389615731))) (node (node (lf 10268893331) (lf 107214866432046) (lf 909808495569223700) (lf 10268893331)) (node (lf 4094107669) (lf 8855211860285916020764) (lf 4094107669) (lf 4094107669)) (node (lf 8389369941) (lf 1117015860944044116) (lf 8389369941) (lf 8389369941)) (node (lf 8658034753) (lf 14966128708) (lf 8658034753) (lf 8658034753))) (node (node (lf 8117288054694580748428) (lf 119859854393428) (lf 91264163217446) (lf 8117288054694580748428)) (node (lf 33539064487979) (lf 927833887450071080) (lf 33539064487979) (lf 33539064487979)) (node (lf 6778560549) (lf 765688908842614796) (lf 6778560549) (lf 6778560549)) (node (lf 3359031) (lf 76973061799944) (lf 3359031) (lf 3359031)))) (node (node (node (lf 91269532598407) (lf 3375481) (lf 738667308729532428) (lf 91269532598407)) (node (lf 2751782949) (lf 8264961079325340647440) (lf 9002956965054864048184) (lf 2751782949)) (node (lf 6241689613) (lf 9298239971626505338924) (lf 6241689613) (lf 6241689613)) (node (lf 8121131109) (lf 1004418176631062564) (lf 8121131109) (lf 8121131109))) (node (node (lf 2214731785) (lf 878296495806578716) (lf 738671709728833556) (lf 2214731785)) (node (lf 91277957943849737030778894) (lf 9297933715856727310360) (lf 120953527664732) (lf 91277957943849737030778894)) (node (lf 1108007568553951382) (lf 1008908577555349562) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 68727329366077) (lf 1099000916571226162) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 10330428900450345598996) (lf 138549404860462) (lf 765702103854563364) (lf 10330428900450345598996)) (node (lf 65424633258023) (lf 927827290380304412) (lf 65424633258023) (lf 65424633258023)) (node (lf 794719) (lf 14965850175) (lf 794719) (lf 794719)) (node (lf 3326211) (lf 6980100166) (lf 3326211) (lf 3326211))) (node (node (lf 1319063) (lf 1135030264486920288) (lf 828755793951522858) (lf 1319063)) (node (lf 68723839311931) (lf 8043744278822639026216) (lf 68723839311931) (lf 68723839311931)) (node (lf 66528037642341) (lf 909832137485139980) (lf 66528037642341) (lf 66528037642341)) (node (lf 3522881) (lf 90163980304392) (lf 3522881) (lf 3522881)))) (node (node (node (lf 5033385995) (lf 3408255) (lf 9002776796880513089548) (lf 5033385995)) (node (lf 3825541129) (lf 1116971880478670864) (lf 7248330812) (lf 3825541129)) (node (lf 1695889) (lf 1135009369000722478) (lf 1695889) (lf 1695889)) (node (lf 8121147447) (lf 1004403883113906214) (lf 8121147447) (lf 8121147447))) (node (node (lf 12013756563) (lf 92369916002344) (lf 8117369114535909539860) (lf 12013756563)) (node (lf 7583670289) (lf 927825091357048856) (lf 7583670289) (lf 7583670289)) (node (lf 67626072629275) (lf 117653516222528) (lf 67626072629275) (lf 67626072629275)) (node (lf 1056891) (lf 105015709368376) (lf 1056891) (lf 1056891))) (node (node (lf 6107144219) (lf 963877535123947578) (lf 909817289648865316) (lf 6107144219)) (node (lf 9076653868811560468630) (lf 8855446047466539712540) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 2105569) (lf 12818284552) (lf 2105569) (lf 2105569)) (node (lf 3195163) (lf 990907373118521426) (lf 3195163) (lf 3195163))) (node (node (lf 2214830097) (lf 6198808649475800924176) (lf 1098971775352274986) (lf 2214830097)) (node (lf 95509714830349899919622172) (lf 981879282806931500) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 16846250155) (lf 860277698713649172) (lf 16846250155) (lf 16846250155)) (node (lf 3408207) (lf 93465736462344) (lf 3408207) (lf 3408207))))) (node (node (node (node (lf 1335435) (lf 3318163) (lf 134148203708424) (lf 1335435)) (node (lf 1368227) (lf 8043537100045640073232) (lf 9002956961756329164850) (lf 1368227)) (node (lf 11953940565910645915652) (lf 9297996777246626889772) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1974385) (lf 1004418175557320724) (lf 1974385) (lf 1974385))) (node (node (lf 95118293049483) (lf 107212047908880) (lf 909804095509397516) (lf 95118293049483)) (node (lf 8633913990596238000266) (lf 9150666003643397701648) (lf 111057922768964) (lf 8633913990596238000266)) (node (lf 133605361377491) (lf 1135024762163740718) (lf 133605361377491) (lf 133605361377491)) (node (lf 13872496543863466164280) (lf 122606955561002) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 702645114753925252) (lf 963864889196724268) (lf 81368558632980) (lf 702645114753925252)) (node (lf 8929061901273685835922) (lf 756690504942682140) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 6241869909) (lf 1135043453861691456) (lf 6241869909) (lf 6241869909)) (node (lf 2023615) (lf 12818366532) (lf 2023615) (lf 2023615))) (node (node (lf 85837127663781805736280084) (lf 136350381572160) (lf 1098968476817358884) (lf 85837127663781805736280084)) (node (lf 66524816023577) (lf 1134999473395974184) (lf 66524816023577) (lf 66524816023577)) (node (lf 1990819) (lf 14966161416) (lf 1990819) (lf 1990819)) (node (lf 3326247) (lf 14966161512) (lf 3326247) (lf 3326247)))) (node (node (node (lf 10000375941) (lf 3309929) (lf 134148204101640) (lf 10000375941)) (node (lf 88859811084653856798556166) (lf 819734300642885648) (lf 101162049634360) (lf 88859811084653856798556166)) (node (lf 1053962173398212802) (lf 1080958476085788716) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16577880275) (lf 828752497765449764) (lf 16577880275) (lf 16577880275))) (node (node (lf 5301985295) (lf 878301993096364056) (lf 990868890815528972) (lf 5301985295)) (node (lf 7315234829) (lf 8264898033328603856920) (lf 9002956974950468698186) (lf 7315234829)) (node (lf 51132995510293) (lf 1080963973643763766) (lf 51132995510293) (lf 51132995510293)) (node (lf 8255135803) (lf 122607492431922) (lf 8255135803) (lf 8255135803))) (node (node (lf 12282159251) (lf 13086752814) (lf 945837292588253204) (lf 12282159251)) (node (lf 7852204053) (lf 85766202310684) (lf 7852204053) (lf 7852204053)) (node (lf 105181121531399715726983196) (lf 8265123247394833252438) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 17249050873) (lf 134153237332036) (lf 17249050873) (lf 17249050873))) (node (node (lf 990879889489035404) (lf 138551552344148) (lf 1098969576328626214) (lf 990879889489035404)) (node (lf 94905178124558541550665770) (lf 1008898681950699560) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 7449944167) (lf 860288693293219852) (lf 7449944167) (lf 7449944167)) (node (lf 3522871) (lf 801722100888010760) (lf 3522871) (lf 3522871)))) (node (node (node (lf 22541666230281) (lf 3506553) (lf 738667311950757900) (lf 22541666230281)) (node (lf 3825541159) (lf 837748699823554576) (lf 101162318364728) (lf 3825541159)) (node (lf 1495254456089477132) (lf 100061195714606) (lf 1495254456089477132) (lf 1495254456089477132)) (node (lf 139104933028083) (lf 105014367158308) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 87970662170764) (lf 107212853215260) (lf 747678906567671828) (lf 87970662170764)) (node (lf 7583686701) (lf 83568521232408) (lf 7583686701) (lf 7583686701)) (node (lf 1761433) (lf 1135009369000935482) (lf 1761433) (lf 1761433)) (node (lf 114852675792889672658419772) (lf 105015709040696) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 101715094462613) (lf 927848737836482614) (lf 8117369123332002562084) (lf 101715094462613)) (node (lf 93696104730989123407757334) (lf 1008892084880932892) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1843423) (lf 81370235961352) (lf 1843423) (lf 1843423)) (node (lf 3227913) (lf 134153237332038) (lf 3227913) (lf 3227913))) (node (node (lf 1269911) (lf 5756068777307456864272) (lf 828755797172748330) (lf 1269911)) (node (lf 33539064438813) (lf 8855446054063609479208) (lf 33539064438813) (lf 33539064438813)) (node (lf 13282160193960349040680) (lf 1004418175020449804) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3227973) (lf 1098968476816801800) (lf 3227973) (lf 3227973)))) (node (node (node (lf 11476770955) (lf 107212584542232) (lf 9002812825677532119052) (lf 11476770955)) (node (lf 101716168335525) (lf 9150512881256066826256) (lf 111057922768956) (lf 101716168335525)) (node (lf 1974497) (lf 119852807749678) (lf 1974497) (lf 1974497)) (node (lf 16712130775) (lf 122606687125542) (lf 16712130775) (lf 16712130775))) (node (node (lf 1220629) (lf 107213658685480) (lf 828743699323617300) (lf 1220629)) (node (lf 7583834129) (lf 1080947480969347096) (lf 7583834129) (lf 7583834129)) (node (lf 121510733439179) (lf 136347495596096) (lf 121510733439179) (lf 121510733439179)) (node (lf 1007711) (lf 6375899196) (lf 1007711) (lf 1007711))) (node (node (lf 10537361555) (lf 1135014320964337722) (lf 1098968476816998436) (lf 10537361555)) (node (lf 3825655833) (lf 9298275991627431346204) (lf 3825655833) (lf 3825655833)) (node (lf 876647) (lf 14965833736) (lf 876647) (lf 876647)) (node (lf 3440925) (lf 115461539594322) (lf 3440925) (lf 3440925))) (node (node (lf 4362346521) (lf 6862891436130552741904) (lf 828760195219259442) (lf 4362346521)) (node (lf 516143) (lf 1135001672419229740) (lf 516143) (lf 516143)) (node (lf 8389533805) (lf 860285395295158292) (lf 8389533805) (lf 8389533805)) (node (lf 3162451) (lf 97863783038984) (lf 3162451) (lf 3162451)))))))
set_option maxRecDepth 524288 in
private def p37350 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x16849e053fd8b724df29a8c22326a14cf6201933ca7f7055c9fcc8250ee7216c3b953f78076107a9fac5930cc9203e415880e8f77216c3dd53f380a607c29f8c18303694396125824d0016162411b50dfa1be43922e7c5cf0d65107e207841ea7df165400d824ea7db100c340813b06e54fae2ab873d0ad94bfe0c592fea7d30bbc1788a74a3871cf4297810b27a24dac9f250e38d8a1514377438988320e2286fd0df21c6130c8e150df897612dc86f53e78b1202ca9f2c1f907aa05d40cf53e389764a8a952c4c309764a929f0c18d018207c29efc7350ab64f6c2458813102a21d44358821101615b40e184cea7bb1cd429793d103f620b40cf87858fb21e129edc17b0d7e122c27d53d9841e05b29ebc6c70791464e8c9918321a212d48c245718aae15c29eac6150c26168a9e9c82510b3216c42c53d18aae07ec297856c87430e849e88abd070e2ae29e8c39f071a2e8a1d0c3a107160e7457453cf99fa341c2458d0ea5a3112c22c90b68957451c95684b925a10e2632384aa87070e241c153cda78a23aa9d8d3b116c62d4c1e98b38a39b060404f81b4a38f1d0437650e5a1ca473425c91c6a79738c47c484b91e854f2688e9287097249c2255c0fb09554f1e3a09355276e168a849d093208a12e484753c593460f544be53c3882e17e42d153b1a76230b41ea8c1ca783165400d8250879710041e553bf83aa077c0b64ba989be129a3d3c7cd0f4d0e261c4839b070a2ea21c4cbc307123302578c1dd03d605b21c1caf115860e0c58053bd81e212b29ddc5630abe13aa9dcc5610ac6129a9dbc5cf0b9a1c9a9dac20902d94ece1758c84a7630f7c1f48cdaa75f106407884aaa75b1b1c1e55193a326434c25890d4a32712fc25c9192a6ab1d049aa53ab883212aa9d4c5c3009e17843b0c0650c6320fc2e4c81f0ec10d5e2e4863106ae161c1208759106d0f3620083cca74f100436383cca74b060c0dd53a38bf2022c14f50758e5619543704239843a16e411c506da0ea41b41559098a0eb0af41539074a6330aec98c539d8b5617829cdc21900da0a4a860d39b273a428c22590c0a73b4e6c9ce8449214d4e862d5841ea73f087413f837304a54e76227939ba16a42c422a909ea733010c08f539784f6098483453959fe2098c81d539388a211349555391880218e431e83c8a71f086403c82928fc7207c3f1538d8b7219929c5c04104614e2602082388edb1f343b65031a06240e425b9024a70f04540cf484d90d221ac42653858e62102a9c1c0a5013e1bd40298026a7031b0439f8726a6ff01e414846018c0217fc629537d843a010c11b537b85ca0bec521537981f612ba1aec3fd06b94dde3ae87dca6eb009c992831306e54dce0408440a6e306140c08440a6df158c993802702fe07c23d4c8750f514db62ab856f033a4dae411936990d61df2360c6c30d82168a11ac5f10c3902ce10e8234815f02bc00680b2849f087c12753678102110a9b2c5f5088610fc00f86c90b454d8e36285450de14d860bb84fca6bf0204222535d8a8a1bca9adc7d5105320ac4145359807e200c01353578d7e05ec1e053558c261c9a9a9c56108021b4439353518c8e03ec18d41bf8c6e168c33e8668837b06f40ea81bea69f172c028842aa69b096c9a5c2272693018c9a3c7910ebb21943ae53458d8e1c9a9a1c275044d4d063a587daa67f1f7c423c855108d4cf6345814706e54cee32286d106394ce60fd81d30ada1e1c43a8820a66f1dd4415885e82531b1428741238252003c091533580fe02a2989c4170bf2022c22152e78afe177a401c0ed01d607c23f8c21d04fe08c23ccc8030f311bd60d381ad013e07c407587f08de71bcc38486f48fe3087c0558027034e06b4973479f84464c4a3acc7590f3d1fb640f87ec8fcf218c3f8474b8e961f9a999c7e71007218c41c47a190c61e823a9c753100520ee2e184288e9f1d3c41d47e98e9e1fa23cdc79b10ca1e8a998c7330d394cbe4318798a65b087411c532b81e2049a994c8270ed721443b55327828205140135325828604fc0135323827204dc01353218d8a0614287466d81de0c6a333c66d0b1a199a98fd31f07260dec1c78ba8a63f4c7c660837d17854c7e1c0839717454c7698e931f07320e04574531fa63a33041bf8b00a63b0e4c1bd839115e14c6e15c82b7054a41d298cc2bf055247a298bd31707c60f4460b8c190a2e305298bd315262e0f64613851718514c5e66b851719a94c5661183d919a14c4e077863d06354c460eb81df03754c3e987925108b248e2987c453089a4902985c417261649fc986c45924cd4c2e229844d24dd4c260c1818125e94c1e388870f035206bc0f85305843e006c2ca8252a60707640f081baa6034c0484c845725154c0622c845521294bee1b183ae844f085411352ef843e164c1888252a2b3456497792fb22fe0c8c90652ff8e221c2414a83cca2b3456419c8321066a459297ec7110e12060c1e552fb864e0cf48ad52f9a5f2266c44f82eb127d4be6975895105ce22b297bc41724e24a04224928ca5df456497752f581de009c2ce831ca2b34bd4196834322b14bd68b9832924014bce17492f185fe2902977d16723f20cc491a52ed87220e4c46952eb85d20bfc44852e980a64b9e02a81f0a5cb0ba417f8a4ea5c709fc16752e1807e049a96fc2070815) (ReplayFast.packedGroup 6 0x66c06780d30ef21dcc0a954b98efe1dec3b9877701a2054aa57d4af03120c5aa5bc04d048152be9a894af063152d608481f5033d52ce35c86e290e321c40d254b18d723442a57c6450a1d52b6389933b06e552ae23394a98ff6209aa53c30726ad529629682012941528e0778316a9434fb4a4fd37b0dc1527605c80b719194dfe397937ea937106420b850ca93319e41ae5497802e047aa4ac65b022a451a3b8c7710335524e43e85a2a92306240f8548f8f0a06823e3c7830f8d52360b481228adf14d42b7548b87f61f043bb83c102560c141b954898f821fd41e0846702de10b428854878e9e1e32a42c7550f4905c60828170a90708ec14454818e321bc2a3fc6cf052e0f32a24c401289151f69bd93eca8b307ec085945927a151ee0c28543037551e60c783caa8ef162c2cc8668a8cf0a54a335475901a2092a39c10b033951c640a8822a8df1e0c3ea546d8b7219a2a11d423083d51ae0a593a8a8d320244108570a8cf0c3c013546582fe06040135463863a5032a30c36d0635517e40a87f6a8bb060c9d3545b8ae251669fc815ca8af1c2c38986f0a8ab1d0431454538e86514636386f0a89f1a0c393544d885e512e3088466a8931b2c1e586418c821c9aa23c043265951163a78790a88717dc15054418d9e0f32a1fc6c50a821bc2a1ec17507aa0682a1dc04302d950e629a94378e5e4fb2a1ac51328674d441e55431840e1cf42b8542f90961f42a16c11d0236009aa15c86f105215a2a14c57127f2056a422c74f1089509e0ba942583424da4411856aa8471e5c3f25421841e503ca0fc1e702d9507635f941b885e13f2a0cd32506e9505e05f8468a82b1b44289417182e2067aa09c0a3013a009aa08c5530a21503e10780dea81b04ec1b9540b807e02aa9f0c5ff0e5a14f40bb86b9085e1b8c9f084fc90e31dfc3b981568f0b1e14438540982f613f2a03c2a10591501614682c8a80704ec1ba537fa6fe4fb2a00c1850a214ffe3068466a7d305dc29486b909f94f863e6886ea7bf063c3688510a7b71f544148570a78f4d6c9f653a183424dac9f6539f8e921f6a3b8d3690ee14e4e3ba87d4a70b1d4c3f053838d7213ea9bfc6e326f7212c41153758fc61e1a9b6c7a70f114d964178820a6c31d543c3535583a620ca415c6b910554d363e083c0a67303ec323831ca613087c9e352f5807e4e0a5d4c41917514b7e9cf824e90fb100c9ba487b8aae4ce243cc67527bd0d5e10b835690ef07ec9b64875805e4d322b6c7350ad921ce111930890d7088c97a486985da4fa2432c56127c1218e2ac93da90b7114c9c9485580624e821d0c6c326a90e0e1d0838290a70bf49bd485187f24e1241dc5ef26fd20ae2ac9360903f104441d481b882e4d92149c21905250a4610c82908877104c21d442588221092215c41108550d7e1fe835e8483085c120423f842e08fa1b0c3fd06c10d6e1fe835a86b30ff41ac43bf87f60efa16bc3ff05ad1f661fc92de88170fe42054499882a1262213c411084d10a62088428892b105424a449d882a127224bc415092d13e62ac84f889fb156427e44678aba119a3bec7d90ef91f5e3ec87d68f931f643e447bf8fb21efa3dac7d90f69074e41581d28f0720ac3c147fd90561ff23e6c82b10351dd6415877480131f3400447978f9a1e5a3b1c7cd0ec51d5640f87548ed3207c3b4484f90a2213a3fdc8510ff5201e42d88068f67216c3d9480d90b62032425c86b10d120564358814900b21ac40247f390d61fca3e1c86b0f8520be43a882e8eef21d43bb481390ea204a404c87510111fd643a87f48f8321d43e047b790ea1eda41bc84b10a51d5e42a87568f9721543e5476790aa1d9a3d6c8650f591e2e431878a8e93218c3a447ff90c61ffa383c87d0e0d20d643b8706906721ec383483190f21c1a417c8730e0d161e41985868f1b20c42c3478b905e161a3c4c8370b0d1e1e41a858683a71e2c0e9477d8f1a074a3bcc78903a51dde3c381d282fb1ddc0be47578ef205f2004c75700111d563aa80088ea31d44004474d8e9a00223a4c749001115be0fd85570ade208c435877d02ea067c43486bb0dc2208443a87c106660f021e1c3fb07850ef61fd83bc87830fec1e044fb8ab213ea267c55b099d13462ad84d088d31574234449b882a126a9f6c5570ad915a62ab85688ad7155c2b553eb840e4faa9ebc40127ad04a62b08128a78708849e153ad88024eb29dec41927794e2610e9388a71708749c5538f8bde4e3a9b8c41726e14dce20b9372a6f3191c9bc535f882e4d7a99dc22326754d5e1fd9356a6cf105c9b3534f88224d3a990c54526411fc602187f0846f087411b4231843a08c2119c21d046511c62b284708533088414c429d84420a7214dc2210535142e2b0850a888f105c2234441882e110221fc417087d19b6111866c86e3100c1b8437588060dd21bbc40306ed129e20c84a6879f10041e743c988020f221e3c401078d094610f8250849b087c1264253843e094a14fc221053d0c5e11183168637088c18d44af883212ba254c4190951092e10f824a89af158c26b437388060dca18fc223063d0c661118318863b088c18e42a184420a82221c4170885111620b8444895b106425645138ac2144a287c5610a1d14362b0850c8a23158428853c1874e4fb29dcc41927714e8e11093a28b43)) (q (ReplayFast.packedGroup 6 0xb9c5c155598ae6121aaa9c401080603bc18f554d8266537c99bd33702ad550617f82eb18f554ee27f84a6aa33013c0324e519b421a5c6b84e4d81a6018a71bc5930cd535ae2cc86649ac7002c00b8124855b0ab4aa88e371ac6397c1988ecc9ac7554432584031ca239347318e390c5e0c9c1998e3d1bee358c6b582552a313946aa88403066200f47608ecf2ab2092c12a955b1e8938de72383311d7535ae2e1821b081e112c72895571c6e17acaa987868f1f1004201824b049a005caa042ad8f1e0ab46b55539809e05440324dad8076107caa687dc855b10042018dad1caa554471c8ecf007a54ec2c8955904960954aad822705460ab4a9c555b84aa553aaacd53b0b2200f42008015054235b474a82752a9e0ab4113553b807a1004201824d04a6095400a954f044e0a8c156953aaaa310042018f7f86320c5c2c98f4f802e094a72ac40108063cfc7198eba9b5b10042018ec11c663d7a6c5c2a1058d35ae20084031f4238cc766478f9ad63ccc3c78d969b0f01fc150478f9eaa013c72f803d1f36100c13682b9044e1e3c3ca874b0b92018c06680d3089637947b480812aae3604129800b058e02b26c0c5910b7a4d9c23084289ad736b472a8d7b1b36112c6c395571b0217ac6b54d818896361c6c0863508063d3c12a824b049a00542c88d8b088a13fc22a8d909e9f00f472c82b92aa13606225803d081e396410d878d0f121fa43cb8d8104aa3d1615c82269b03100c125824d008e00542c88d811b0e110c230881e9cb3170c6c04e559ac636b610d84010806395412a8275049609347238e4d1cc6011c00a85910b2616f420782a11c6e17ac2258e510886118440f87e91b5a1e3272ace551e3e39347ac8e5908963d1272cc03d2aae3a8415682270f2a1e4c3c885c9108e1d3c22a8f4f0c46555c75085eb03d2100c38f85df0bca18142de868f0da6094c0238065029615cc275854909fe135a72acf7f1c8e398c2258e510b86104410d95571c6e17acaa987870c5636b631a8e550806115422c8e591b5a13fc04084ad088a005c2c88252aaa7555c71b85eb0062170c027841104361fb42e4881f0856019423084c902961154a9b8e5909fe15cc72a84eb0c6a1a3c3c588392a493dfe7bf83291df93dfe017804f1efe554caa7822706520ab474c554f8b86553aaa9c3291e293dfe2e184110436100420195532aae3db42268deb1cea01fc15182a1044e179c2c885990f1e094c3a5878b002e10ac31a84c927563dfaaabc4012aab17e404582a0aaa71164225955300fe022c6eb555388020a641519551844e553e3c8954d8e9e552e31185deaa93170c208874b0f16207c2f785eb08c2551e2218f6caa8b17ac3c5554384fe4df2aa0c593063d4d1e9a38226aa7f397c13f8ef2aa7b157405f81d293cf279c1c389e8aa770a6474a553985363a52a9bc403087e1104a9ac591002a094aa98c015015554a616380b0aa2b170c2124e9189fe4d7a746c40318ba0e3456d4e898802100c741c0fb0c8e0c7a73ec8470c0939e653b82dd190939d620095289ce3100c6fdcc2d070a303a6d9cdb31bf639e42008403068a0cac7488e711c6718f418c4db388061004a518e711b663a441968e789b673a3473a8e33008616e4a8a8e7d08b211542258db31d123a0c0d98081024602aca9886690b3254ce23b9366aa630ea414455218ae6154a73ad5211ce20cbc6fd83231cea0cc4748952f880605a4a96c6af075d54ae0d992e0aa5301fc14c55278b86013c21555258b864e72a91c0f10249548620084030632528c31e8dfb068e3a42a8fc40108060c6418b951d8b1a003c11b5519aa320eb2a8dc63b2779546638884030e3e54743595515aa2a39c4201951b1c660c8c1988e752a323a42a8dd5151ce2100ca8d8e9106660c9c6fd8e752a3b05a41d5551baa2a39c420193fd1bf60c9473a95198d5e0eb2a8bc5b9046d5456200840306320c5ca51858d0c7a003c6fd82371d220d1c719551387ce2142a88c3fb0d7620baa87c7b70f9d128e25184d687871afc0bd83c2aa1b10644c089891316260ca85c48b085e147c95e55098e8a18a2320c6450c811b8e35d86e2a89702fca2555078e161c6c314549f8a361ae439781fb28720fcca4f5505840a02e4a558570aa07063c368850eaa031cbca5054ff8182030c0134091812205cc0d054fd82ea1aec1e054fb8e5e146c9f654f98cf204d41af54f78a6a0682a7ac1330cea133a3e2c7bb0f8953ce3e18834a9e316dc20f54efa6f61b92a76d4ed04f609b48b754eda01a09bc7ea54eb904a209c42c884f0d421c0431354e98ae2539ca72c7bf10594d6603f822126b11806a728601189d536e1c694daa9cf0e34098867706bd539630086031a95538e33a94df10be20a440785710386133a14fd3a30442144c0438189053e166c01354e1828e135aa6fc6750d39537609881331811536e09894d2a9b305fc0da54d7a182216c94d8459258503d607c80f503e1535629885330a562dbaa69c73528530804a1454d18016005405854cf83fe0f9c398839108155336200818303e1532e0c183cca8c34bbca305499826a5262a64d4a322b1531e3e187d0a98b060c9d654c386f6296aa60d3ad297f18f433454bd8a8e08349d254bb82ee148c9c354b9826a19e40e987bd06b9054e3a9849a819f05d41fd81f72972) (q (ReplayFast.packedGroup 6 0x166400e82a10c5637446d38e29068a3bf2714c4c3081e00a410b83451d3217ac6bb8f131c2321542e293749ba338cc7d28e4d1e7238a46f584c31ba137c61618e749ba3103c014840108060c64a8f859904aa38446cd8f9b1d56013442a85c505a21f6c997823e9b4f369c2da85af1e71369e72a85b11c663e92116c22d0b6e16cc79c422d9c9a37441168df11ba2393411683471b4d08b61168347068238cc78d4e97802a02b270dc00f003a02aa116c40108060c647448e1b1c6638bc25b85991c2237f401e802904ae0a941164e7187c232ca6f8cdf11c6710042018e329cab0c1472a4e51851a0b1a726c4010806528a708c4011b0d382e0318db3047d374618284010806528c72a83471c1536e61688e9c9b670bac2ef4d9780c635ee31885de91330b741798c829127170c2ef483d85d60bfc56d478f8c764eaa2f7ce390642390a2dec59905410c369bb841e855b00f4116d423044d02ce018841f26ee018a014cdb308060ab4aae85bd00520a8c059822d04aa09fc76f8d711dca554420785c3009e3acc10d878f0e9610ac264830d0bce16442cc878b04a618d400b883c861b3b946b8804f0e9610ac264821b1dbe00c4207840311263b943a5842908c21e8410d8401054217bc2218e970f163ba403c938f061a1d22449c06b002a007412985930e9203a441ed3ab1dd91e3e41c878e8bdf10041508ee51d2e10a42f7846108863ba23c6c7ed0f0d091e2f7936d271d02ce10f840321ca55440598d6d064235da059d5510166091c76044a78802100c532830714b1091e1908f02816700a4aa8822b04aa16f43c680b32aba07b40ed84030b86091c25380df1b7235ec069889306f62262253c2a308021c8c38882c30c523b3c75b8e950c4610142f585df19b220f41ee8e7c848f1e34018955d0b7a0954014804f0b8608ac20780b3043635ec16184a7048e0334031875b0ec6374442086690d1e4e72253c3790e22100c38f86b3263a052c9d4869706423c6a123c21b0062095402785c32aa2103c6cb868f2a4a4ea441c814b02a21d2c214842b08c213246e8866b048e129c035801d0e9204949d580e91c35129e38887190de2100c982821f03d2078c01380ab03664d8c25380fc848f100c982821f0e321c8c3928015002e091c05593ab0b464c84a9b85fa9ba3170c3a5842908c2100c2c9862b0b32094c3c59367002a10c4aa48ea29b2f0de40f487190e22076c201931d0cd2199c0b685930de2094c0d995309af700c40f681db01be35ec6e8804f0b8600c420784031c221a3c98e8669029618ac032875b0ec61d2c3c58841085210c42ef84610c46365a708c04f0b8600c420784032a4a4ea441c814b02a21d2c6d38429024a1184070801d002e1d2412984330b22110c6eb4dd186f21c44201871f0d6637c498e869728d535ee02785c30062100c6bd939d0bbe1a3c34b861f263a052c032875b0e9610a4230845908ae11346cb95591f29365e20186690b26166412980152a8d35ee0278031107e1724726478daaa23aec1908efc845b087c20190e48167100c0058229049500a62de955d2a6a08b412a827f01663b7c78f8d7b009e1e3441f85c91b2e00a4021806502a2382a6cbce9d1dbe1c8c388871f04723cfc35986971e7218a431182ab18a91e3678f85c304aa55742ef86231e7102ce116827f04aa02cc3c680311c2237447728d97009e018c06680ad01023ba42258ef69ba302cc116827f0f1a384401882552a6a100c7288ea11ce20194034804701a6094c6e88e8d8b124e22738c7110e3e08e43598f5f0d2e39c41538f029ca31c4438f804f2a32018c72882390d6539460a584031ca239c472cc38d073e300a728c2f305ba3a346424e11806208b413f8255008601046cb8e1101a6369ca9c8dd09c23018c034804f02a238426cbcee51b7e013c726422d8806092c005822c8f1b35c43c6823900863574aa883251ad91e366b881e90e22076c201871f0d6636847288d971de639641168255273a20fc3f1841f098635743c6932c9de700ec6ae94470f1b1634aa983271ad908b620193e7049902ce3b18841016600a4018803b1cb235743f88d710472394413c939c81671d8c42087e5083e08b4059825504fe1e3c059827f04aa1d8c420878d2a4a1a3c0f481db08063bca3c6c0b304fe07a40ed84030f1a1a3c779d32d1b2f50ec98e478d816609542f286231eb108b60f4871103b6100c38f85890b720934129825504fe08b400b86b30f1e4c740b681270f1a3bcc22c8fa51b2e3d62779cdd11be2365e34b95248f1f3bdc77285c32a951e360f481db08064c740b681b30f1a3e9425e8f8e8f1b11543118f950d2e1792059c4030496002c05945bd9f36557479995571d5208647aa8d97009e103c20185eb2a7e3bcc12a824b049a1e3c00a85910b7a3b342258f690886111423084290fd21e3431a84551ef613fc7c5553f9e663d546cb804f044a100c3ad874b08b2112c6f28f691b023c4c126953f2aa20c847664ef39eaa365c027803100ca018c06695611bca010422a844b1f163da4aaf80811de602ac0a881b31c4955860698d96aaaf555c7b4844b1f3554d62008403053654d414c555daaba3ccc2d88f9aaabf087c201827f21c955762d385ab1e710ab61568e5f9cbe16b42d58e469cbf3ccc2db8e5e855b0ab46d9555b9702) (ReplayFast.packedGroup 6 0x17940bb851d00961ce443d4e198b8602f4ac783351e0937a619e833f1bd1383e26184b91ec655447a64de9817a563a6edc1b30a9536ae14582509aa71acc2754d47a65e1d6a674c25d04ea35a2651c3431cf5322e77883351e2131be03f829c8fe355243b28eef066a3c2a3b2c6af2b191c963928323066a3ae2392cedd06523ad2300c7630fdd10267168035081236aa05ec239017a38b4204ce0f0ac215949b9844b1c31101ea4385de847308e405e81b30abe15842a540bd847200d46d595731baa37bcaa48ddf1aa6118c39081ef0e1e158c0ee85550ac21594ab18dc90c52037c1658623279e564c9aa840708120b9c6ed8c8b193a328c27984f1017913be10c85a72a8908e638b870f0de21d9401a84630e421c5c387855f03ca1584277872519d208e41618629079a18043f885b92afe550c6a38f931d1e3c647568ed305a20edc637851b18e1351e0f28717079a351c7658f111d4e3a2c31183b705a231ca6a3c55f0ac21b6c73d8e9b05a2188c651851b194d33a66f18def0db6372211cc043047233a2392c725051218049fe87f08e4b33a433385b90cd6164c31e84e900861c940f5871d024a005c96f4ce98c021fc67d48f990db63c72300c6010daa1b6478c46019f261b5c78844ef8eca00d423187210e2e1c3c0f286290c021fc42778de31f260b0c3118f11079a34741e88ce88fe315846a395711a2513be3f886231bde55ecaa484ee8fe3157c3f84d4f872231360ab8769a726102a300c7210e1e18a402184630e3a08e430086b30ed2188c7d48ef90d2e316417a8d1e8ed31da42af85611a8e1fc628c8d4a8ed33e4c7cc8ef10c461a5c6a74601808608e43f89447046216942c5858d04aa55743008f931f323a2c7988d951ef2188c02684b718ae32bc16e80b28c03157c2b08565087e1da427785190c0113be7b884ef1f051da66268d4705be32923b2ce231c5a00d46d585610aca4dcc2278e18806b00d43b284591c1d1d9623180352b221da4aa485a726aa157c2b0856508b23a7cac48f2d043201b415985eb082a3c0c3b288430a92152c6bf86d3032600ac3029583013100d623180350b563cf201ac4632b2238b401a8e671bd23e0c9aa8ead2b42023c2b08565087e179c2c58f3d006e4e6c3ed841f096e55bc7d4539b84324e6c1519446ab43170c7ae559f803a047a9cdc4150f421e2c9cd86350c5a0ed4769957f1f5121d602688749e0717ac3d0878b1e0618d431683b51d7e55fc7a14035ab2200d43b48f9308ae3cf23b4c45908b63cc201ac7210e1e18a423195990f2a1da415b80350abe15842b284410a9601ac0c980992b3b0334243559b81de047aaccc0350b5a0adc1378226ab27158c2b09592ab2f33641758c68ab23565cac88f70ab2f114c22c8f28ab2b17140268269047d564e5428a9509162a3aac8c44d1e794d0e2d69342ab1f170c7274e158b863852ac6c16927753d262e18f48ab1716ac13a85e0ab13170c791555d8ac61584aae5587aa923de2ac2c55f0aca02cc2ef9583819a187c24355818b863d4aabfc63d2afb03bc18e557b8ac215949b9557990b220c2abbc63d1bed10a602885cb085155d69e986a09f3f03bc02181248ef320343bc4f6b826608043978f37a7f64fb2231c4631ed63e7c2258f36aae71c5c387855f0ac21bb42a4415381ce054a6f4c5630ac21594220843f003a166425744638ac2159423193731bd155c61748ca49a77340469d82e9193155be1659562a6ab15842b284cd811617e422344658c7a0c72231cf9f08b23cda05ec4cd099611942319354817702ec05e8748aadb16e49c4556b8ac61584aa3556986ee0ebaab3c0ef0249559631e866aaac7010c11c4767a7a615a23afc7670ebd53ce35f94f3294d5586103873d0d72146c1f395132abf50bc370555d81e212baaa4c5630ac25522aacc0ef2731555e0a593baaaa7130c25c8df51bbe554631d93b8aa9303c4254554788324de2a9fc7dd0e9e1f943b185c3009e177c17b8062aa6f1cbc37254e196de146c5b354a38da2063c1e654858a621a749e993eca8d7087c10e8282a877155c29686530ada508e9e9869ca68b1d049a253e787460dd29c7c0f527554dde13d954aa6eb0d8c977831aa6db014411f50e586c6094a7e9c7c307813e867d0833106663eea7d0cfbf068e3f4a7c7c6c50a153e162fc84449ef705ac0b181f09ebf15240c285529eb315247aac5531e7f06142894f1f8b86013c2144f038bd60acc9cd4ef386c60942776c6c70dd93b7e2e185e09d830d8c18d4ea38d1653823e5c7cb0f253a8614a818b078d3a2600e80b09cd313fc9de4e558e6e102c726cda70d39390e00e80ac9bd7112c6f54e298bde08b47148eb7065e381a71ec06b054138a62f7822d1c5138e61948eba9c5f52149c74e2986520d046ff4df78d5e19a26e8c6af0ccd369e3eb88608bdf08b471c85ef1bee0cac72145ef845a17bc7218e3d1c720cb4a978e689ad7162c6b5422d845a369c6e84e118fc2107a6e8c4010806528c18c863d1cd237dc1a28e429b4f369c7448029042e10042018e4d1c66374418b8319003a18ac2cc82a11c5239547178f851d5e103c25c85eb1b4238447d04e298802100c18b83190b3200741508dd11c66393401487190e461c447148dfd0dda381c71286290dae0b443118cae9c53100420183170632)))) (q (q (ReplayFast.packedGroup 6 0x9ec6bf4119a9c22da202dc49100b60464139830d1c8a36c419b8034861b09f424c80bc8233016c18680bd0232126619b8d78861b016c248830d006a36c419a8dc8861b0cec0a7c3371c890466018804b0b560384186953880b716fc24c87650812039c07086af029e0954248832300b600ec2d5841f0fca1db412a83b302960464265827b1af1132e0cb832b1b79126624c814f892216ac0a7803d0996370c01a80e1083e1f943cb95988997053c01e84910b561d9420480e1083e1f943cb84cb2b32356a265c14f007a16ac02587650812038420f87e50f2e01243ee874f0bbe089c02782f70165053e248804b0b56053c6d880bd01c200ec6ad841f0fca1f743b1874f0b81053e01a80e1029e01242d580350066107c3ee874f0bc21a3c07f8af12775053e02580490b5600d401980e1083e1f743a785e10bbe1ccc3f287630fb61ffc3a585bf01ce192c2aa85d31aaa359c0278f1f2a3210ac059860d029a053c26594df0172215c430877d105e13d4319849a8ba7012c02485ab006a00cc070841f0fba1d3c2f085df0fca1d8c3ed85bf01ce192c191841104fe17046a885d30e66158c2aa8565178e2f2c30684cb2af2537a2e9c7ff0c66126c35e88fd0f15170602485e10d1e555ca8c45bf8922012c2d595510c9601246ef80350066038420f87db0fca1f743a587630e9e16fc2e085e10bbe1ccc6c7804f2a3210aca7a94df1012215a2e0d55104f6363a2dfc0350066012c2d580e1083e1f943b185bf04fa363a2dfc0332a72363a248c04b092216fc01d80e12aa2363c2d5841f0fba1d3c024804f04f656122dfc0bd081255243f88e56892312442df85c108121d947338ef9066a3c622e0c5bf092217041378e668b83012c2d5803b01c2107c3f287971cce089ca9f8d9e8b7f124402585ab064602f4070803b083e1f943b180410b0216e411b82551b3e54e477c45818b7216fa248c323092216042dc80410b7f09fc11b458189221d94204803b0b56038420f87dd0e9e1abc2bf85ab064601241b183ad04aa552a2bfc57f1c760d0475c457f865e0cac7224491892209e424cc27b1ae912462d58049092202f40708dac892316ac0248499092236b420444918afe1154248457f8b5600f420f87e50f2e3d1224cc0e1096210242488c8b007e06cc0388724892300fc7208e5d03663914093832101de38ea191c491017a102471a832319463a4a191c1eb0e3a1d9473b837506462c22248c04b01c239fc2d58499083e1f943b185bf1d26160431585c109221a3c33485b91c6a35a46749518892339fc2d580e1009617042c085bf1d26126420f87dd0e9e15fc74385630ac254942e98d2d092234c22e9c1eb0e3a1abc73b837506fa13a457545c18b7e3a4c070804b1cfe12642d5841f0fba1d3c0a593bb0d1e1abca9283951ced16060708e7f093216ac20f87db0b023a142258e8e8b7f0d1473d45818096104402493551cde13bc747457f8ac6158420c93791ce655441998e92893300ec01e80bd1c690386070849906823c04aa884b91e1512660708499068e3d0a24cc0e101fe158c2b084c3279610649bc849881c316042bf80e11c96130c73640e181fe158c2b080e10b82130c9e585bf1d2517062b185611cfe3cb42dfc27f095254749dc45858b1a08da070c0ff01c115fe2c0804b2aa23cb472b8e870b5600ec2c28eef01fe363c578857e8b0b55442dc827f046e01047c184592aa5160602584b90976392c73f8f430b72160413f8583046e164c005824e8b0316042d38f3c8b0716e46fb45819afe00b407f8af11dc615fe9dd827d02a21a3c9d444af9cda12661978ed684673c7c0bcc7ed0f290406016953881c31c3c2af85630e3a2bc46a9404b81c2393c05e804b1c1e3c8a025cf23081e361442a87dd0e9e01242af8563009613ac347827b2739012e2078d8510aa1f943b68e8101c2393c05e804b005a03fc0a58af1023209fc0808f63068a3c12080c0e11c9e02f42dc8237008237540cb8f0481c336140248f5d00e700bc2d69377057221043cb934280e303bc093404b81ce03940258f4d0c8e3b0a02dc3630759012e2b1856101c2039c2578f4c8093170c6c285c304663d8c02480bd2b1e0d0c78240498b8608cc7b195890062355c2e0857b0b02157c2aa856109860ccc20f87db0fca1f843ff876d0ec620dc761956b1e9a012407384990232126c0c981770096175432e86d30a52153cac040498b8608cc7b183331d8655ac7a69589006215ec261841f0fb61ffc2c081010936053c2e1958904663d8c1a284c3020201246ab814d0aaa17042c080310af6107c3ed87ff06663b0cab58f4d09321344408877d101a1f743a785bf0b0616140bc84f50e9220c402d86952b4218842f24049806215ec20f87db0b061614024874900e201cc7a493551d3508ce2e18b050eca385435795890062355c2e0857b0b0215fc2af85630aaa554433384eb1e9a1b4c0a584b901ce107c3ed87e50fbe1ffc3b68763108e126424d811902ee012c12a82750ba6563c2dc823305461814ad0404b80d201940fb804b00921de42684b058b863b9c5828e1896131e7c7394b058b863b9c07f8af102a2170c6f48f6304fa56240188d570af6160c2c2855f0ac21594aa893bb1e9a1a3c25c80e7083e2c2c5828b090fb61f943ee80bb0eda1d8c3a7811900ca) (ReplayFast.packedGroup 6 0xdd29cdc8992735565615c82a523d1564e38a870d0de1415e44c939b1cfb415c61547939cfa1e4a994d32901b14db62e5936cab234b1c862844d255d523e0bb948f2965499e7c192669f4308947d08fcf065e4002ac7c5732515563634d81a3834607040d2469b8caa1cb43bf878310b221bc83a86e50dfa1a6aac4c039044d057628a86f082b305740e18158a64304549ee4e858392067a5c3c5351ad24dac0d2469b8c461a6a434c86926422e1c7428a38ab0b347468a8b6119b2560e397856eab030e0452955798f6e53e24f3d5790732279aabcca5b06fe27ca44cc89905ea0bdc16f8a429eeb55e417a82df1ee955e6aab82db072632b2aabcaff0732346a7bacf7529c30e6456d5343a68640341318fe2a68709ec13091b2a0ab4154a705191810202b282fd18920be11348c84869a68621a417a82f7142d3e0e7c19556a333063c1e75181a30246448c484492331555eaab8bc105b62e6aab9cfd104c63f72ab8c6af076553868ab82a920bd1e662e295950f32177a82ac2bf055641527efcfa11fbd332639b81ff29c11d5e09981311991043632a810c8ea31964086d4230ae1038e33b8e3480b3195439580b90aba07f434e885f10ae1dd43fe81d32a2220bc0ab815b08ce038c03b86b90212043402c87570ea11ed63da8706aadf2ddc69a8de91a95557668a82db194d553e100954e9133226453a82db1499553e33b81310e6a553aaabc2ed05b2320a9a1d34310d2288aaa9c53725b5553e2b888252a971dcc3dd88592a953b8e0168ee2aa9734c40ab83330d3955163ad8062aa7f0c1c698553da24e2acc8a55539822219641a8551d8e56195434e550f8e6a08042b854fd89b2313a607d4a5181e0dec616534f87222e0a3f6c79d0fda4d3aa7dc5730dd553de27284e3075d53b656482e9158d5386a73950f08153f660168fd890c3215c43087b70fae0d7c0e1840aa07b431c069903ca97307fc9ed54a587020e4c601549589ca30a2a48d3fb0ae151ee56482ff13c551a62b8811127f5518633b869ca8b7055ca26c1c9033550f62e285dea877081c9ed543989c6313aa0ec803023d46168c293e783ce037a9add3eb26b61f629edc73d27b61f62318c63100c54ee680780d321154ea66218655188121c60fa8870a7374e6c17582e9145d4e6e5f782ff14514e4e17f8a3ca71f196c611537984f64e528c6c111166546162c585890e463c14464861c8d4319dc3505181a31a46142279180a31b112c22a918ca6ef30bc1748bfea68b063c289534385e60bbc5e05321a64228bc17d8a0ea6430bf417f8b82a5eb4f4c2b852cb83060f2a8e9d1d304c240f2933d267170e30ac1708bfaa4cf499c17d82e9170149ee413884f0c4d499e5c182e517dd416e68e86551a3541661f38c56a0af28e41738bfa9ff319541c992349f070bd416f82f117213dd617a82df19093d8e1f38bfe983f3d8c1f383d1183d3d8e60883dd185d3d7662a8f4d985a0ba45fe4f49a122112c8474f459e8a460422990589e8b1164225905a9de33bc49374e819d020a12796c07f01593a062c6858b0b123a041b18eef9e9e0c6a60dceef18353c8e59582e91661316632d865918b13c160ea81e101bd3c0e95992cb089a4322778d099089a49fa777c3d118553b9e0188ee3809a56546a380629da7082c0da4ec386663fe2756c46b26cd3a7e199920a9d1f19843764e8b9d160af415d905e9d17415c15f917c8463010c1184e878416037a742c2f91855382e02687db0fca1f7499787630e9e382a740c7151cff0f241e58087053939ee08a88769cef16342c483631de6005c18f4e73843e4bd2737d551271d091e20982469ccf156ca5c4e4f8402516a43ec59d10f938d6395943a9c5b169c9bb4e198b62553a70ac05528c1383e0fd94f69bef1cbca524de98a7652522b7c3dd0add211e0fd88469bab16ac9fb4dbd88024d126d6c3ff2a79367e05f944c9aab05eca0e456d8aae15b2159c2b31aa92db60a18b6c9b1f00bc9a1468382764f9a251c683094536161f094fc9aeb0834a3d4d6983f650e242ac40f10a920ee10c883a8fb31cf43ec423981fe08e247bc561264123be47b82db05c223ba47bc8f705b224526abd4ed04d609e47ee4d5580da17ac1484d5389fe11126a8c803024d34c633b835c9a5b4fb4a54846899d3007400780dd036202aa651c1850a1d322e38d87150c924f525e5c1df03ae06da223c5f1088d2db61218374961309dca764b05990231e4643872f2a092bc610580c303e12ace25e84c3228508fe2e2823e91fb23f4912834721f123f6198832f2295232e320831c9193159406281f0908f14749f648119192232c2d1480983f2080c0ff89de8fe31fc422a844b24f51fc6935844f24cd1f7e559811116d91e563ca811502122be23cacaad02222d623bcc30706951db62fc808b0a8a111235ec6190b451a560448505088918ce38687150dd518862b094908ba70824a1080a101364c8c0b645c183f6067a2dfc20529f515560fd81a089eb07e4a1e44cb8e6a537a24ccf7526aa3ac2248c735040251a4a7a4073868e0ccc71d405b80b601cc79e40e18c7a1992039c05b01c2392c02480731afd0c8e2748668861b2be417f89ea81c302f4070830d00b60c8c2488ee3066e3c02248c0bd0b0209fc0208dcf01fe07740f28f01036a065c58f430d80b6)) (q (ReplayFast.packedGroup 6 0x14c410293ed10421fd4a258d9f09be10b461383891eaa576a04ad5b901221cd430f85a5012a0b9c1038a3d080f14c41f393c710a1025639a8a2f185e14c410293ed104a208c416885910961f5c2034091ab72120c5078f630e2a1c3449e95d52b72283c51a8f63127a1cd42ab814b0c2e162c303837907460244740829b1c6a3f7c17983e3148228fc04a8a489fbf31746348c7f0cee0f647ef4e358b161c542a28bf70c664d9c2dc8e34927b24e4521839314a2290c1f887d9285e582a49cc735040a0bcc643853128fa582a048c09114864d344fd409185e624f463c893901222cfa7b1cb8117de0e4c1038f632c9a2fb4b27c3d127b5593674087150e1a575614585b90dd93a0638a870d1d021bb29a6c20707ca57527b1cbef0726081c7b193da8383219c0e0934cac9714c42b456498cb219545ea56478a62591639a86550ad22094411885910961a74b21c6fd20e928d6adc848314693a3e38a870d1d1d5906041829c971752a46cf4b8585c24d6c5c242eda756144a16ccb8b05da0b6c16c8bc485db321c1768b9e97172ffc5c582e1185d58fe100852b098657f2b1ecc311832312cb1dcd5528bf517c6cf56398a26077c26b5637995632c4aa78c66ac6b080409895fcac67195432d8c96ac630fac1cf8850ac5f51f437155e990b2212caf4562d86f2192c359562b873e52e21abc35705ad50aea15960aabd31954af4562987ce4d6ab13cc6f053a020c06f5625971230b41708bfc84af09bc12b8feeac470e4c1cc8ac8a847508c2b455f38e5614c410095bdaa021bf4a42531b84f609841369152a0ab1cac32995bc9c6b4c6c82a4a35ab7211fc51a4bf1840238d432986fd1bed28d65f895b9146a5884b0f95f30722575aaf9c2010c2e1c543868a6b1486588c53c96252c1229dc33095f2ac4b208441187f526d2512c6cf842d14e22fdc500809707de042429981a2ac470fc439786030a624fb4411884b2a6e196c536562194e60b6c525561f93ca0b6c4f44a358c2e1c543868a2f13c628c45148a37146a28ecb0e8e8f1479587639e81ff0a624f1ca674a35872207fcb0494b910420f9c1f287f5147a27e46cf9363146957eea43889297e357dc38a870d0e362fc4afd82f305ba2b6c6428c8103fa587c64386610d661bac1bc83a50a2a3174b0e8c7aac3f07f41f8872f0c0614c49f6882310961b9432d8c7aabf72fc4adc95f70c2e1c54386871b2c22584c102938f2c2a57ec1738c2d0cc21acc3758379074a14546018c232c3b04c408895fcabf71c543868e8f17f94e3e102872f2bf614c49f68825104220b440387f50fae533c5f78c211662367ca258c27085a0614289848918464e3cb0dc11109892fc6adc86170e2a181c5f882f305ba2b6c6408c7903fa4db4b0487352a0a2cfc411842d085e212c63f960b17ee321a5f8d5b92bee095430b861f0b4a1c5430396112c26081439a83992c1220944108823105a21643fa884b0fae101cb0a8bf105ce02dc61084671b3e10b46138bf71662024cb004bf78a8a50025f8c2050c2e1c343038bef17e2102c1f29505165610bc9b18bf6880f1cd432a95132c321a743518913122e17f43388673080d586639a86550a621a7437e86dcac2f30841738bf0ac2b2ffc1738c2eac272b1c1738ac8ac2330a41738bf8a66f4cdc34e56018a66578204ac6771fbd024610280b9012a0fbc2998d2d27da208c41393690ed60244b0080d8ac1f31841838c70ac1b04245c3560b8e6a0fc430186550a621b929b6c3990e6a4db2b04c7350ae10d663db8358ac0f209440384c4ac0b007400b80caac0714c4a3e90749d0316e47405601809e06940b88113077f1d243ad951886b31f041ac82d1077d57fe2dc828aabfb4fec2b554598a5e07f41cc87352bc2034ca2c55e182120e6439a95e1292157ee0fe95f98212024c5c355f7aab6283cafad5f505da0b6452155f5945e0b845144a0faab6283c50882db142d556eaad82ef05f20b8c5f7555baab60bcc16e8b90abe71bac28a856aabe3051c1bb55ef84da435a5c3c3f3170d57b6a3e9536abd72164a3054f3826a133aa77c5351ad20fcca774b6b821204445b5518d82124632771cee329214db61f7919f840215c441193690212524472781c901a6066a7efc3fd29e523f613d826d11fa4db48cf4601809e549c30080629f433e847ef553f94b22994098953eabd31b7c37e869ca6db0ccc1a391608fdb1fb49b655e7829604243ef55e58ed60362af1c20b119157860e48876abbf528c68755dd826234c23aec0630e9b1d743a655db8a22142c0c493aaabb3145437755d787c650eaaeac533278e1f623b8c1090ee153a610094e8aba71ce42b855d18a3e3432ae7c7390ad123f647e90d68ee307d43b881568ecf32f465b8cb90cb214ac3b394deab9b196434e55cb87ca2cb2ae4c3e52875571e5648ac705d22b4aae2d5c505be0bd456d55c595fe0b6c57155c3809e570631888928293200c0a455bf878a07c2adec5370dc956ee2988c42ab73415c2c585892b6f11dc30e476983fe04241f2876902b156d607b81f0a10b4c3c845908308964212ad9c6db0dae4972ad8c3e526b556be61495ad85d22fe2ad5cbef073e2b1a3cdc2d126da1e6c41d55a9831e061c25655a7805e363c0279348ab4b172403155a397f60b9c61555a18b16162430e5599828e) (q (ReplayFast.packedGroup 6 0x1cd47474f2380424f5230dc13118fd170639585c082e3186c0b884e529d938be9c49447284128d61298288922f4fb4a80882510461bf442c884b0d32188ca9b461b82e253b4274861b2b5d21ee38a870d1469186eb268f4d0e72196448b885f10f605c4a768f4d0c364e6c107861f24ce024409d8bf582da511c1454917905214acae7487bacd65294a30461b8c3e499c1bc83a30d3a19dcb3545c183f6596a0b8d1a109c605c20e5c3ff0fea02fca0b944b0eee013c03b875c8347166c30e41718c3e499c0b8939b0122068c1bc820b05164e24a238f050369068eb2681112b5e080439c8571104a1dcc8d08bf502ad05c679195af04021ce40a5939b0c0e1c6cb26810b0a5e4f44412882110461dcc3d487f526d259d41bc937702460e441bf96772cf22fbc48989172cd6186c2e081a302e2072c0e48173011e055401580df03ce03141ba8c210476505ca2582d7009e38ba30dc2010a5e1ce49e8882326d2042cb3a96772caa0dfcb358391123224545f788210fea209440391a101221c541908339098a1224b3d887b1842186c30c85a30cbe0c4487e487b87fe1ce405f944b10f610b40b781771fbd59ee5fa91a0acf3075c0ea967506f21ce49e8882326d214bc10080910e461c54390870d0e360e441bf8915123259ac1b98375276e59dcb2a83110b4617cc9d3567782ea0f6c9c35377ab5e3c8cb26810b02964ddc39c93d11046212c29783f30cb6048ca9b8623223159d639c91a118fe2fd609984dd17e93cde10081110a5a3cdab39d3f927d959c60ef83ceacdf17fcb0c55b78b2656dab36c14b2c4546869cd91a10b26187cadbc5992b6d46869cd91a11e9a37ecb35954f090256bab35cbeb05d2300ab34c1310cee5252b33c21f04460dc2b32c5f318dd596e1f9965aacc707d49f6882510461dcc9b48e859d0a055ab2dc5350caa56f28d0c71523423d34b26965b17e959862a386f0acbf544435d83e110ce1b82b2ec8151069596e399814b2c46044432c94df2a9a217c0ff820103ea203c6148f2329ea12242458c270a86328a5facbf505d23092b2cd4ff03e1595660882e917d9592e2b99108a343468426c95aea343051c9cd80cd2c9609547a6964d23424cf41829654acaf1ce4329852d2c221a7c37e86230db9595610087390ae2209442c87b30296588cb29c1110cb2393ca48869f069a4d260979348a343592cb268f4d012219a40888659234159461748b2aa3434e6c1bc825504021ce4066871b0ae2393ca488825025e1ecc42c869f0c464d241a6830506ee09fc8d05349805e4d246c7564d97e60ba4611564b8c3e499a35ec61b0d794e6e30f939aac5b081cb1655d9abb24fb2b16c73d070e15c4abc8824ac231cac329869cac170e7c61555f58026008405855db8e461c84a0e55d5a21a188c88555b987e62cc2626c1ff189955e642c86a30c96537aa4ac1110cb24cdaa43c37b2b91313608483e5189951f6abc8856a85f00fc09046498c9619229fdc7150e1a1bb27efc513184d396648a89190b4537ee72c8dfa9dc704c4a6d94e91dc61a827d0c2230832191c2d14e8fa90653a271ac92b125a168a48dc91b123a168a6abc1ab016123f647e8fa08d4719e409a87150e3620343dd86a298ff080408593fb27a1223e099849129be12eca4846f98d7e05ec27d46a3899e526424483050c911a7e35186f90d3d2236447888d0b4528d632586ec85b32c246ab4091ab72120c16c8c7f05e628d404884e52c4131feadc8483012228d42728a0e947728ec1738bfc941f584451b42d9ab72120c04882d905de139451a46e5885e31fa177d62105ba320216cca35292a0246adc947d05de51f40488a350e2a1c34507873d040e0b6c16c948707c61b946588e8f27da20b43eb8e350fb13a3e2958c968dcb0f8c103873d0c0614c49f68823109650ba16cd47d141e0b6c0488b9d0dca3a3c16c46e587c6081c39e870d0e36180c29893ed104620b442587d70dca58b4a894a0fab72120ca3e8091146a56e430b870d0c0e1c6c50795d505ba29dc53583a9017e1acc32585b90cc20a0c53c8a6d04761cbc1f8852d1fbd5756a438c84aab7081c39e8531278e0e3ca89547dab72120ca3e54878e1a1c6c1d495ff0d6551f6a3e8091146a521c17384e91475521e2748bfca8fb024451a84e91859508e397964a85df0bbca11542fac661b92a15c3d70d76194c3704091ab72024412a955b2847120cafa4091ab72120c0484e8187e2591a04acc6f053a020ca0740918122283c7408094a773032c0f84fdf8ad2208441187a910960b5c15595369d030b74adc861705b629ac05f8735146a1c543038e8114f229b432c852b0ad220843d487f52896367c7ef842d14e20de45fb828b051202bc2dc823b1e060aac16b4fdf9eaa19d426f8a6e9ec707ec5004f558e6a196429594229d031cd4298942a927b0f9ca1d4095941e1c543868095127a38d61bc95d4927b025450780910e2a1c3449e82e72baa3a045168a4187a250ea49ed5b9141e185c04a8a3501221cd430f85a50e2a181c6108a2f1226245ca82893d085a10bc6018c2707462fdc0578b312772024c2259082927b19dc10287352a0a15c42188825104221643fa86a10d3a505c44985c30c9e521a04ad5b9146a024439a868f0ace185c2c687150e3602541bc8393181e30845178c2f281a) (ReplayFast.packedGroup 6 0x24346048c0b180928ae5f582e714552e06241892282fb28e430a861300ee024438d813b07460dcc0be8b811c5e0a2a5c0c7150e1a223431e86ec82fb199c0be83111bf5245632c8915162924be1028570922b245430a86131232168c30b871b02760e8c1b98fa10c7a0c446fd88f7087e24bc9294b2d94722cae24195f6962b300c56bc6771ea92b3e6cf8c2691af01dc51c8acd0122235c56b4931a946152a46bc6150c261c5438d88d706f20e4ca52940d2cce2db448c8b310d06168c73f92ef264205d460848d78cb21cd446b8931165a2cc433b869d10be20a429593ea9263196439a852f170a4f4246bcacf0cb2185430987150e3604ec1d183732cce0c1458a8b2b11ae2cc42d189310c7a48d2595c6590e6a14bc08a93d1123e209448c87b30b4639fc1a54b158cce30bc59d83e524692b5e39a865915ae2c54595852f27a22e045c2c91f104a57ac6014b2b96560b845984b818cb21cd430980910e2a14bc08a93d1123e209448a89190f6621649ea869f1cfe09bc1a84b15962a2e0c5c0852f07ca2e1256bc39707262e0a567cac70b822cc2566c483124928e60b8809118aa313c61f8c2b14722cdc62a8c3f0e2a1c341c98ac71836315a563c52d2c5128e6615852f123f0e4cad8407780ee05c4569848313c501de03b817118aa120c27b4077acda01dc48f847f02e2024461595a314721c3461f8715145a315c2a386eb08f619a4553c5930b321872516c1ff0e6e544c29b83e7145a1f4437e884b20e928ce08483e50f09242e2ae8d550d7e59723c2c1f50f0a102a446c6150c260244446890b05ce24224fcd19f13f1242e30a8613012222349ea82e7121524be610842f184d247e03b847f123d24966118bf305ce28ca491d6151479247e0b88c2b166e582c61f8737123714e40ff83e5189a102c0e487d50f064e1a487c10b03fe0fb429d88510f0b1f4c3ea87730f063a120cfc19f0f0a41d2319c1310cee4cda03bc17100ee2b4c30b8acb15a22b241038ad5158e1c545668633121e2b5c295856d10421fd4a258d9f085a2fdc567490f9592081c296856d105a1f5cb1195128c672b345688735154e4f4441687d71592588c1f287d880ef01dc0b8863309063152319c07702e202444878633189e30a448d8b35187a248c49293d5185207fc1cf87370cb20444aa68c451816247c31d8ea32cd2303248fc6171862312c2178c3d0a3e184c21f8bf924a60ebc791963c9237248c49293d5073e1cdc48d4451833e066c228944a923707fc1f2840b0faa1e0c0848c3d189a52ec0e4813318964e1c0cd8c45093e14540478f05025118ce497890f2c4646348d086330c2e1cd4100809112365824412882110b21fd49fd864b0c761a7447b86771809246e30a86130e6a080448d9669121918ce487892f2c4646348d086170122247c319863b11ee58ac791820118265822319c90f125e588c8c691a10c2e1cd410080910e2a1c343198f2321c61bbc28a93ed182720843fa937707a2305c6cf8c128c67243c4979623231a4d6c28a8632923f1854309873504021c8c38a87210e36246c32c81112a9a506c9ea9309044657c448f541b88323a8c49051a182e2024438a870d183730fc295935b18361bb40c194c0a31b05c40488c2b122a246430b93d51842308c39a82010cb20444aa68c251816309c28b93ed104a20843b988591026055c34e81c90dfa506a605c49f11ed30165f58c051b3e302a497c90f2c4624bc8d0873504021c54386918d2c56572c098867702ae4cdc3b9864b104a57628d0d54f180524c659786130e2a24c43f683e511ad1fb639187150e421c6c9ea93090442088c3f6492f82e21cd4b118091234224bca304b2f87ca0f445975461ab922cda8d0c7151856245448c8b310c264f540848e7f1fbf14ccb314e7f87b624c4608490f80ee05c44878483189d3936a8887ce9bf7307c91a4a3b86e60dc40a1824e92630c4473f490f82e2243c497c48300ed243e6158c57187e0e7c1f38bf0921b243c48693d48fdb59c41bb417d925e24c42d1407782e20244afb8a0f09ee278c03b87ed147228bc0be8e8f145528b61cf94cf0caa39323f6c4f713c601dc50782012bee09540b880910c0e568c30b96170172582441087f508d228b46fd87ed1d1e0b9c6014a2dac463f7c4f14649891219224f1d61313c513de51d8c2c80ef283c0b8809100ee28e4517817d075d065639a82010aae5824a1d9491104206543bb417d89ee27e40be962a8c37195426544f787ca58aa0bec3d11e4628b203bca0f0e6a08041bc85572bee09540b880910c0e568c30b961701725414b04882510421dcc3dd88590fea11a48d087ed07fe0b9c48a891918064f54098867729b655e469886a10c36055c3bb882f2a4e039403b83bb09ee1fa40be47ed840258244128735121624245f593d529d255e43f6461b9846186c60151a186f23f7e5078fdf233e05c4ad180911e4605c4ad186170e6a080438a86072c12209440388592342307c9bb82e7184630840888659111e5414612842d1d462fdc244931709894dde5f683d117dd4686100960910421fd441288590f661cd4b158bef1846308405b81110cb2223ca9c84691c9e1a7c6c781792a4d3c8e30987150306532c1e58221053a0c44791519f96620b9c5954fdf8e6a467c1f2945918453d361ed80ce9d1f))))) (q (q (q (ReplayFast.packedGroup 6 0x68a79bcb7d05d23c8e1f283e716912df61f283e716f9396639187150e421c3472c42ef8e461c54390870d05dd3b8e68f8cff0bfe3a1632d8f029a933524a1d8d1a9d0317c42214c7fa9321ef43db882910ae574c26581fb18fd39fe68a96471a3939f61748ca89cb30a2c14283a305dd28d63d58a3496b7342c2e08b5a9c6b18f49c64ce18a6a247a663cd051a7e34946638ce10e6e19dc4854d0398fa33bc6cf8d029c5f1c8c3908dfb80fa01ec0f8410b821637ecafb4d5780fa355a6fdc10b1133120c933428f860e52620e0c08703e1042e03b828f1132042c27281c085df4edc12941c180ee0bbc17a810b041e0a3c048955d038201dc17a82db051e32b463183872bad0bbe085820f012207041774b8783f62e1a49ccd1d0b822d82177c2ef127232125f5c41b26c124e61778c8118ba0e0472c42ef8216083c04881c105dd1f0e35c95de85df01dc16f828f05de55723d5c5cd05110bbe147807705be32fc147807705be346c1c086771eaa33f2147c10b09ca042c03b80910e461c54390871b1272120c5f582ef0d060e8ca06828f1bf64c2431e93fa851f184c30a871b281a3e84182823b0c2e1c8c38a87210c0e0b7416d8a6b113e02fc984831114be0f6414782d70f561f0c9ab83bd14e205d447b8a0085df185403b80911c6a0bbc71783792bae1854717837918ba396633b8f5518f538d603b82dd05b658845298381159b19dc7aa8a6c9273184c30a810b00ee024438d848317d624e4a358e35281a39646fd85a306222b3498c906d27120a2a72cc6130c2a01dc04882dd05b629e444f85a307e2195431e8311159a297c14791ea9c6b24e430a80911c5f0a24145825300164cb249cc07706f238bc17795d71272290a717c2dd05b658847408a789bf724fc179889085df292c17982ee9813069c058410b80ee042c60495c4833f07e408a819e97e70454557488f8be24d9a085cc0902162fcc04887150e1a1bb4adb86688217302403b810b05b6223c68e83f120b6199c301929298ff19645ac4c338212067a618c419082e262c9a289708217223c5f98077181232b40858b45186230cc240955c98673254641839f041614ac9ad83d318e651742f99626986330244478cad00ee32bc3018c8303fe0facb1887d11096415464a4c1d8e56306e29893ec821730244478cad00ee32546418737073e042a60bc937126a4f52609c1f52c0130262418bf2980b324c5fdc39f121d2fce03b8bf317f3587c16e82f315b52fce5f9807711322fac5fd82dd05b62fe403b82dd05b6080453c86032c12208c42583f120aa29b25fdc07717d62fec5218a5107d63014525847f113130161cf8bf114892fee03b889905e62fec23f8c8097f701dc49c8bea97e701dc44c8beb17e62fec179847f05de1cd4303861705e631e4a82842d0e2a4db459f8bf70dc92fee5f9807717d6226423f962114860e7c1f194b897e701dc5f5889905ba0b6c5f98bf988fe29ca5f9c09100ee0b6c16e889b1132227c9ea861714d602fcafb82550c2e29ac3038bf3140229b41cc82010e6a19640888a3914de302c53885170ada20944108773100e21643fa8159098e1a7c018860108d12fce1cc873507de04247ef4beb97d6293c1798c8497d70b7416d8a768c67537c33b8a548a5304240fa872b0caa18ca0cfc6b90a5205dc0cf4b858f620d225c0c6550e6a56f2486c5332741223e9cd848100ee187c7ba807705be0bd46408c8505ee0bc463d890d00ee0b7c17a8c851902080439995d3104a201c42c888f18fa14ac32c811116731314596c4891d4524364868c5c959b17cc14d4785904607249b4819c82170fa408585390f0928e6099867514570e64a4a492d8ca618ca495c041266924a649482bd054e477a494d1d7055648ca493c2ab22a9248e98c906c922b14cc43b490d8402582441288590e723b8a46bcc7f0392235a324c2012c12209442c87150e36124432494de91af042c9ee488d826219dcaa548738a5e598a189c8c3071a2572081d6090cea55d203bc10309d201da081c10309060c4c03b84e3141d0c4e081848300ee040c30b87150e1a1c6c4f18925040221cc18986b30cbe248c397852d27da20b43eb94cf271e28ba189c31300ee0e9444681311456300a446c11106f2080429595fc90e7040c30a86130122223472c43139656040a0e5c4dd29b905c63978f36820701dc2748102821f533c6cf87fd0fa9040e0b88ad3187e0c4c23b817124ce01dc26e8c47026630ac2718c4f0e7a07fc12a8bfb0c0e30cc1c880cd1252249c2ab8571292250a44108103021e072a189c1711cf9070609d83a317e905f638a870d29f502560fc83e5081501de04a84e500ed025651c817d18a2310403b80910c26185471a84f72c4a0c4c59c8095185a24b449581c1181e2b1c5c0945d28760f4460e43138e3630b439e82070a5e4f441f2882326b64da41bc8c0f2cee50341888c1c82fb28e40be8483141d070610487230e421c6c09d83a306e64ed45b68313023a21ccb2c417d91ae01dc51c8acd0c2a185c30980910e3605f41bc8393294a599ca068bef123230841828fa10b460c4460881c111ee309c28b963a8383304432c8c2f183e14b435d9075038254020becb2d00ee28e4566865911ae1cd430b8091122a081c563817d170215c4412882110b21fd434e84cb0cee) (ReplayFast.packedGroup 6 0x216434c865918f55a2e2728a9882071cd4081568985fe0b9c5a283e5021243fab43c2ff05ce32545168caead0b136464e56839c3650bab40c4df151d59fe04f942d276959f604a967b85d227eab3cc4d9151d59d607d84acace359c453b839913d159c61c8839313e559a61738c6586f63192ac0d669197d530ea61958114ed530e1c994c2acdb2d84b35c2eb167d296668e82eb190d28fe5298a3f14b159a61758c5c9513195432c8a88acc70f9c1f28a0cacc30b9c10195a315520fb4573565d93460b9c4aa499f804202aa4a9c99f05ce254a461c8c305ce22f2b2cc7370e6629d2631c2e718c528fe1748a3ea8b707d4084945a8d370ba45008a6d0f2a29e40fa853b07e61a6c0d24997932e0bac49d565594a20ba45505647948629344fd873b2c5f0424683cc4d03924152656cc9d151f2a3c5234a99995a2a6264ecc9d05d60b9c6834cad995a0bfcb234c9d98fa0bfc64e4a99ac5e2a62547ca6f05d22a3ab13cafd27670b9c570534799520b9c68b4d1b96020b9c5724cad9a2a0b9c6534a9f953e4b9468d82e719594b9697293b2953f589c54f49f1a68e019241ec9f1107a27a417489e4ac9729d404a8a08ac8f0bac640563d840e3d8a4f8caff13e20b9c5715639ac620b9c791563187ca281ab17ca4b05d229cab13d2e514ed58969a894dcac43052c5b582ff0f29587e008801f0155552e38d92ed06e6552c9ea5617875e1c6ca309325062241b2a98c00b2a61585654d8aa30a6a282ab09c63b2719582e38a871b2c71523e1f6948eabd702fc16b55e786260e1c45f55df8e5634620ccc10920860664b2555db8a6a58baadac7230e4203ccada55d98e2a1c34b3055d7a4be422422c923eab974c941bb55bda466188c91855b78e76102aad8c12b06e956be0439460a80b501416b55a38e6e102aabac0f1024155be1748c92aa97009418e549390d60b1a9b6c6ed1eeb18f4aa5486b858653741b182848347120c08584771eea1eac30e85f30346029416541a388ee120c7ba87ab0c3a17cc144946b0516068c435810b26da4c74a4982caaabb1134894549381b60374a49536d88ee120c7ba87ab0c3a17cc144828b2b42068c553886b021608a4a3582cb01b60374aed936d2927027411487230e421c6c5b6932529264b7a9b6c71505de005c18d83c926da555e38a870d294b19a4376536d8cca4db299bc2e919553dd6241847703462a9c435810b0e360ebc7ba821d045209fca529337273641b416593dda8ce4f74a30554b8e2a1c342c186ec9eeb120c23b810b0e461c54390870d1ee954dea3082c6a9f718f418d54ed9e6e51ba438cb5119b20f6c5b0477190e207243b84b0f8e6a1cdc68a47df961e1f7aa74c0c300ad537638a83cb28c12c4e5899556a94b036c06e94a4a9b7170c7164b1387262c4a9a5c02f2695530602a82eea68b2d449a254b9840e07ec1008aaca45b48b4919844b2451529610e809d01461c8c390871b075e09fc99b932506ee524eada9412a8df34741f98b60a8c317cc150541b9c32363a5bbcb7716bd501e0068229280d4f9e10580a501bd4f7600e831ca737075c9f353378186050c02b4b1387224cdc589538f803200540058243264a015a9c3d56905114db68fc8f37268a57541a29361865648029a2cd1d16c20f8466c51f9a46a43fc19991f8a66f2c041748ae48ee307d43b8819b02664da468387d10e6e025299acaad07e62c0a587d5e7022a2c3a98cc737146530ce68c8b5f15fa30cc68652ed96da21f28ebd31d23ae499e5b69492a3d719d448551d7a5da268c1cc88c2a343268c32a89a496ab0f441f283e716a9467e57e81f516bd46360998c4c8c931cd4324506d875e09fc1bb4ee3845616ea6a4c221043a0b2263fd46f03492df616583cb05412dee0778c7e92731734142486b89ca120c085886b014a083c38d9185175235241bc8ee316f6042c43584831dc61c8c39080db08ee068c55384df0e1a139438a8f750e46083c390871b014a46145d481f11a9205a41bc870d0e2a09fc2c186ed00ae3d7c49c906d16fa061c1748f372876583a771c723041e1c8438d80a5230a2ea406d81f102de13940478ee31a36345c67f8b630e7214cc73d4ee38e1a139423b81a3154e1c8c38a872101b63b8c7bac285276e18742f982c69dc71c8c10787210e3602948c28ba903e235240b483790e1a1c5413f85830dda015c7af906d1eea03d47715185874604eca06816d21c703bc970506d9cb20874a094d4982da0a24177801725c12dee5bd83e51a912dee5a382e916f52dde5bb82e9168531fe63f94fe9ff30f9c7fc505583f20f9404a946f03353f7e38a871b238e19a431d84d69dc72b5c2e0865516b214c42554ad79a022b5c6614e7d9a7e35042928cc698ff167418d4ba98272058c51a486b841e042c38d940f03ce030c06080c50906396410e82290346009c5d483a3281a0c3c435816c9753503c061810b0906083c8c28e590452030410e80c50346009c55381e71e0a1c54177828906f205a40da84e509be19a474093fb0aa614445d480fd060a24e463f8f371a9350ec73e8d4898ff3b8c68d49398aa624e45be82e91e6e50ec6498cab1bd22d0a5bed56f16fa50ea49cc55312721ccc3b38c7f1eeb33ec68c8de916bd31fe63f8b5a927324e4ab74b3d87ca0f4459e4b5187ca0f445a841a38b2a)) (q (ReplayFast.packedGroup 6 0x438e38d940d02160a2c11590e28d33057443d82ff2cda070c03a87350346042c38d828b0456108c1c08699133a1a5c311940d29de2964871d4bf27f5108e08581c302ba0a2c115887b00ea1c6ca698423133a4feca5f940c90f7070c0d1815d25f2042c43d8845814e51ac04f93230e461c84422487b83460574b1e80750e6a15c4411936910f6070c08587150e36530c1c98a0105160b0c53691850a5e59dc0ea83cd14bd21ee0d1963d00ea1cd42b8882d0fae592c0d1815d2c7a01d439a8571105a1f5c0e1871b10f659f451f8a01281a29b408a90e32ba9070e0ae807506f20e8c0e1899d29a719dc10287350ae2209442c869d0cb25136aa0930999fa0b9c64a4423840a108c3f649978a66247a0e1c15d00ea068c4cb83a3147e19dc1bc81c31eaa2a120e1c3a3147e0de439a87152612217c42b88290f6e574c0e182071a620c1418392cb14bd4c261d18a3f0cee0de4a8e869d0c964fec73fd65514f1265e03a81a302ba58f41d18a3f06f21cd42b8882d10f61f5cb25487b8cee209441688590fae547434e967d10f629e2457d5311cb1226e39a857129a6209c0e795e482bb01d40d1810b0e3620f497c820102ba51ac44d8399115e029c04f96091d1e2094411899d10b2212c5b692ed264a009c1b993dd061e2e1c4cb856714b259bc73f8c4d87ba33625c3c2ff05ce4f6c1e88c72915f0e6439a808f170d226e0ae946b03464be441e807502161c6c44d80a7013e59c460e88af16da4bb4992837327ba265e163822b2aad254e9ed83d125e62992457c1a300ea3a3c51f489b834620f403a808f2ce222ba0aec10b12a601d40d1883d04020574b04882510b2208c42583af25f2226c62680a7013e265c992810b013e029c0d187230e2a1c8438686f1035606c47ba846f03e1313604f83790ace1c5452c966f1cfe0f746268cd89137027c1bc871505fe0b9c9ed83d1189a31ca0aec10b12a6027c0538379034620f4100807525f20ebc60e815d1486226c992960910421fd439187150e421c343789363035606c453881f11b3e11bc535415d8e2a0de460e870d26120f440ae935aa613027c38a9309189a2992984c09f0e2a4bcc626c18310d6532a60ec2010e6a313453a8a790caa30742ff8531290a208c37e8c6390961b72626d6550caa0f9caf9495386f201d40d1883d0e6a023c4a98b879342304cb3649a185fe0b9cb178b44933b560417f8c6292a7068c047807506f222bc41e48b185d2592c50487d5021231341f28783289922be10087352c1220b43eb964b2cfa580450047ed8e6a59b4b2d8a5888473cdc9ed40758346042c39187210fda22cc03a80a7013e108ca359323108b59fc9da8289002e39ca3d2c71b16da503406586b7ab6a009a211c7ed00ea082408581a30e1a2a7c30b86150e2a0de41d1842326c61bc428a81ab27e60a1416194cb0b4a08142b588210fea1a8c6428cf31b3e3442351c2e728760f4463a45a594ee290453344238fda0e8c1bc810b00ea068c54f86130c2e027c22182091166185438a83bf040a254c658872f0a624fb44128821105a1fd43eb9513190a33cc6608d9f1a2206149f98513050a199c11593d50d46127c68443bf94ee24f455141738a624f1a03ac10b0346159c54f88b300ea05cca35828b0227184c75687150e1a044a0b9c1a30e1a1fb454f8613021601d4756856711661c541bc810512a654c472c8113845208ac8e386f101564f5403e8844820b29dcae48a0a80eb042c0d187ed153e22cc047871502e60de4a358075168e32c45c3872f01fe15bc9df828b05860f3466d82e718e901d61bc856705461c6c5278a7714162a8cb0a94c3040e1cf41f28683281a08ec30b8a7f017e22c44578607170e35a4696856f020a044c19f88211046299ca7787a90fea4da4425831105ae512c70786e127aa17ac03a82930d6e16943d2824708461d520b9c1a30fda2a7c30b814b011e09543038d07040a52745a38cb1170e35a439783f30a6a04140898821104620b499487f526d21f5c707951302e6267464289a119e6505c02783be9a0f159c53b8aa32c2a58a2459d65d11651fb60d196930346042c39187150e421c3438d8d070fda029c04f8a9f12a6597430986150c2e4d9cb4b8cb10de206ac0d88f7505160a2411593092d334bb49f9c7230e4253049f982529eeb1c5438686ed0e461c8438d83af264a07c40658053270e3dd4142569784021cbcb0e8531190a33cc9f688251042201c3fa8d9f1a220614289848919fe4b96088865b0989211631d85130a951fb66838201011e068c54f965d0c262d1c08496992d2e3ab4422931d07223214299856b0c2e33cc38a882110461fd49b48d9f033a34440b781750a26336c8e3828b0c7616e43f6484583462a7c309810b011e341cb4b8ead0da65a645a3810925ca0a8c12a8e1b285e443488591050bd2169c2f288450c095a666838b470212023c1bc85330f0b08042b587852bf95a5e5a382012c1a32c25a3cb6305ce2d1a683c20103461c543868a4f1a0e2a7c53b86170e7a29fcb0e8aa326c61bc454b85151b3e5a56a5493ec9a0f068c5058109011e068cb388a770e7a341ab49cd1b13e55a466c382c6ad1f0ffc173882f198219e46845329a6524fb2658ccb105ce347ab46d3a719b11a661cc883d09be32b417582050e6a0e4c33a8571104a) (q (ReplayFast.packedGroup 6 0x20f44278075153246840fe8a9f11621cac681d3051a0633f2982c3992d0d46860d1883d153e213c0fe8075153224e639991a090bb15cc96d484f834601d454c883d2ce22a7c73f884f14ea28b4542484f953e39fc32a96590c0e213c311866725260f9c2b9955314d9213e32a869f10ba213c2ff86268eff0a1449c93f28d370ebc1454649834601d454f869b0c9220f404789a12cda04249828a9903fa023c38a870d0de21bb428a85410c9633f4687817728e61dfc40384c509b24f3a4d0c3990e6e2682982c1a300ea2a7c41e864915321ccc0fe91a1aa82340e51c96848c93068c03a8a9f153259c40479659107a591c3248827195f29b451c9678904f07fc0fa8a008ee3215ca8e469b834601d454f869b1532023c41e882711621caca768399134259b4084853d09b21dc2413c39905fe2964b3681090a7a209a458ca5905ce32ba211c42314d91a6e0d18a9f011e59c441e96592c8e192434d8a74904f0fccac64649901222c2211ca8502bb0ba452240d180fe0b1a03ac10b01a2192403a828b0e2a1c6c98240758c92042c0ae86170846034410286150c2601d40d1828b05125604114822b05861b944134cd58702330a413cead0e6a15c441087f50aae1c54303871b2a6202ac129807d281a0f347d088270a260ffc5828cbb0cea137c6814cbb905e544456ec6b919a91926085815d0c2a185c21180d128d6192403a80a7013e226c14582890456524c38d861323ae0b0c38a94cb105a1f5c412885910424d9c5018add1692552a56ec7f505de530456b805306ca468244dc2052c111926085815d08460344a3586150c2601d42b381a305160a24114822b0586267c37282050e6a15c441288590ace084c38a95310156094c010807d1c5e168c1e6814706da192444d8399155a15bc579489b87322c0a372c39311350346211815d00ea068c08580d10c26185c372936704120e8c1bc82050e6a1c543868571104a208442c87f515ba2fdc37891c70356192c65d869d058619dca2e869905ce4f6c1e88c5a95bb081439a8571105a1f5c41288590dca0e8c1bc8add15ae1954a8e94df0cee137c65c51a18d3219dca8e4cbb8746185465d4e51841218543098d87030632ee9f9828495bb082430a87151406060ca6593f305860a12413cb3f190e15bc63446e58ace394410283a306f2185c309889b15ba22bc1148ead040a1cd42b888210fea209442c80ab00fa1b94b2d951d0cee2d2a372c5670e2a504458240d182ba184c30b810b01a24d9c04f80a706f2108c30a80750e2a1c6c413821d04fe08ac16183af29961b949fd95570b3a18f4ae546e58ace081439a8571105a1f5c41087f5104a216438a86070e36280c5a493871f423cfc3728b050caa537c7518d02960b33d46cf8d128dcb31e43728b0496b7321c1ee8c689693051c99289892342132a501c20505ce4f6ca8983d118ed209e50180d08d33317465a8d9f19750d9639187150e42061428881b103e1070e173934d15510346211815d00ea068c08581c3075e08ac114821d011e185c1bc82050e6a15c4413876b0d32034441687d7104a21642b382130c2a184c055899f004238bc2d1812b028e0d945a4864996b61924265865516052d261fc82e72cc20654a678b48838701d40ae861708460de42b381a30426042c3918721050a08ec1d7824306d238bc06581f10c2e023c10287350ae2209c3b586990ace181c0e18f238c261c5438682c70de2361c0c7854a8387034410287350ae220843d4889b03862b7639a8b3f2cb6321a44dc20505ce3c8c9ed4699840a036444d80b9016e2b72211c4230d32042c38a871b2a6e0a2c982c2c329960a2442280250b3a518c982553788461a64a35815d0c2a184c03a85670346042c38d95370456267c39a87c3298650341c98a01113e29e42d1856f0622297aac0c28902ba042ca3585670346438c9828112aa6f1a6414544238346042c03a8699084659c4a35815d0c2a1cd438a828b051208ac16194cb2926416c4f48a5f14f2534e32a83dd2be5524e04f80a70e2a1c3438d86f12aae06ac0d8969888471a64a35815d0c2e01d42b3808f0346042c30396710f86267c21182828d331a641d1837902ba01d40d1810b0e2a524ca6982c329962b3426f8632959b2b3452946338e6a1c541038571104a2164a7791c70c9618cc34e54ef8e6a416e1038571105a1f5c82d54d38412027c3908e59050a04e402994cd2a6d524e34c837902ba01d42b381a302161f0c728c8af043a267e114899f02251f0eb1e87350f8629e4b2d8a008d33042c34c809f014e0de40d18715075e394410e827f0586532ca498887113e225c100964ea9271c6c99293872672524a82dd05b27b5524e2b3871b28df135c2755185948629ac6cf8a70a0b7544c1e88a689ca31a64501c3af021621ee04f887b030654da43dc09f29251a660d1815d02161a64b0f856729720de404782290156008408987c3140227a4b068a788f87598c9ed46998346042c0ae807506f2185c0478607050a108e11d94b90e6a108c500960113d1108e2b8882d0fae20843d4809513f6280c05f81c39ca20b5a0aec1a30216057497c81c3108a21ec10281c302ba01d439a85670c0e1c6c2b8869910421ea4211839307022d84641899d016e1a0c11d82d721c60a3452c958528de416c29a87c32a01) (ReplayFast.packedGroup 6 0x307441e476985d229220ccc07503462a7c41e81990f4a1da40918cfd2cda211408487b4908b516454c451d83fa14740bb8847104a208c3b9936902b2034c0ce47698f4a068c41e8a9f03320e6439b82e7168a1da406989a08f4b068c41e819900ea0bfcb3681090f4a048caa087b5812614e42b9904c8f4b042454f873307322a6472780d3182506660d1883d153e5964b38819914ea282448d8a848333068c0cc87a50f691ee632c87730f6621640ab81592a724d2434f47b58dea20f4b388827153e59643da8caf0dea2a7cb2c8a9911ae29b23daca9f2cb20ba448d8a448f4b1bd441e8827153e59641f28caf0dea0f940848827153e596454c8a6d0a5e4f4432c8a39104a2a3c4038b388deb59ec5004365a5e6297a16ac10902620e3418381751e9a577437f8fd30f710a3e2ff86e2833301d40d1828f153e20f410883af05aa20f41c681232c425a2487f81992cd90b560d1821102622a7c1c683fd0e2a596441383652c9629d45048a4d0fa61f3c1f287bb19923b6caee953f05aa1ddc324c30502de0f2a1b2c1a3153e0844413838d0cee04c4b2c9495111a1f4cb3e8a6c82bb0574536428fa63a068c54c81a3107a0d940d1828e86cb068c54f428faa9e08464ce8a3e80eb0d94272807482271ed41a440758346192430b836500ea1c3434d81130412042c05386f50f4a3c8c30993670e2a181c422837904220a3c11282c319e2320465e8cfb2996157433b865919ae0c1c4358bf70de2343428a963a90d7561468c951107ba2e12147c1a300ea1c341b28f230e6e0fe408581130d36192430b884506f2029c37a82090f4a184c9b387150c0e084416194cb10d62fdc37686f10c96145426f8cc729be215c3db828f18c20b9cb079498851f295c1478a6290d73c8c39b866710d6318417382030cee32246388cab2a261574726486b94c62a241e892812526112c93842119ca20b1a089c365034622bc09d811304224f3a089c10b03460d9432480750d3622bc38d83a316da4684a35940d0e2a21ac31e91c7022521ae9ee93d504560b1a089c1a300ea0d94791810b0c921a6c0898d190caa2d7c1f995850c2e33c42ae88af074651ac38d8b6d23421e940ea940d0e2a181c9a6945b00fe0b1c1e68e3519ae48d494886932cbd044e32481a30c2e0d9445783a328d61c6c5b691a100ea1a6c3d281d502163c8ca06811305ce21ac8718e351ff232aa089c1a300ea0d9479187370c92042c34d871b115e1a0c11d83a328d6503430b8607140e292c53e80bf072602543e787a905ae0a3416381131c6a3fe454e47a582760e8c71787a4915f042c0d183651866084432480750dea3c8c0ea81f30c263ab430b8607133e31841fe8677070222bcac28c9b16be33c468c855d07e619546508d8719ae0b1c1839511044a2e12650c1a306ca30cc0ea8715079a01fc9a64c9b8e2a181c17396390816322465587cf0aba20bc35d86b918e250d4650499f8216068c1b28c330422192403a86f51e4607cc539963114ae530cad187370cee267c3e74c3386ca068c9c34a9787b60f745b249ff87ca0f444ff499f8c0e29cc1fc861714fa157441786131d5a2a5c54e88af933e22ba54bc7150c0e544435c8a631526528c0c7851300fe58924f3cae705ce2c0a087ca7714fe293c551810f152d263e5828c8686cb518c1b248a987ce0f7466d436580ea068c1b2887b95fa4ecc4f746f58dea22a21b2c1a30c92185c0858c33014e027c03a870d0d360d9438a871b131e1bb4378887b036206ac10e822b0cd23dd4976498f834601d40858c330d360d9404f80a70e2a192430b861326ce3c8c3ba86f5264a181c38d887b04560b0c9ea94cb25da41b499c8f3f09ae56144a68cf1190234646868d0519ae0ffc29291ea929b0b9c6559305193521ee43d828a8eeb29cc54e9671145a2a0a37ac98f05ce253234dc8ab129e0b9c4c94365821630cc37a821f0c9218541b283af0d3608aca4946f5875e0a221b2c1a30c92185c0858c3300ea3c8c3099367014e1c8c38a87210c0e1c6c4f381fd18c20ff433b8131071a0ebc34d94ed28d60a2411582c30036005c029823b29821bd49ea94cb062e0d94a7387bd0f6e203c3ba88572b0a563473e84d70c76055c34e834523f15636a7a94df0912192c64555858e6e577aaa9c0b9016e3222630ccbd05ce31824f3ca73153a295c4f383af05120f9c11d8cc89e474d1c54d4c3382161924619847f0c2e068cb0f899f0d36084ca9895811e46554a63fd145226a112c8924c338c9201d463f8c3308fe2bf2619cc7f00ea1924619847f16bd30ce63f80750c9230cc23f945b8a7a3462619c0750c92185ca2d958518fe07f43099367011e1c5423f81a59a320fcc0848c33034a1e0c437941120ea063c35d8cd698ff01d4324945b0346023c10182e708fe58e45708b4318fe32aaac2c47f268d54de28f890aa8b7068c324967100ea023ca9b847f14e627bc50388092c62568c3e987d50ee61e0ca2d558185160da414255538e461c8471793b8aa6f068c324807508fe2a6a435c28b058e01fc43554ed875e28d263fd4cf021214f463f546388fe19229e7ce2f26994e1e9a68e2f175304ec5d4534daa62468405553058caa1cac10183932a26369ca6f51a180823962427d6432a3919260d1864900ea5a2a324c0750346192454c95d90346)))) (q (q (ReplayFast.packedGroup 6 0x68c23f805d012a346c3b488c303ee033c3ac817507b6041457e8735025b024c486410587260b9c39b81c315c1033e6a486150c261c5432b91c708a2168a04ad67113de277cae489e880bb057408581a5034611fc10980751a92185c30a86130c0e1c6c04a8105280e0c0c1cc805d0fbe033c5af8b570e6a553ca828b4b085a10bc5ae812d0b4613ac24f960a825b1c8c38a87210b1a08ac16495af28c2020c289801d03e2051c9d540d9821601d438a8657238e0b2caab95af0c76144a067c2e716862cf4b15405d873207f430381090a3a155466b9553190226344c88cf102ea0f6c16a855d0126033c630819b025a04cc097877b0f0234143fa876b08d2512c06c843300ba3a8c004932b0fde549c827455582120e640fe87150e1a1cd472780d30de21454af0451d82120e64173873707ca58ac638817501264152181c1fd1e462d1ca4e85570212024c299830306f24c741c88cdb02ea0f6c43b85550dee522c3bd43038a66024c0848784820b02540ae810b034a11fc03a8d490e2a1c341da8657238e1bc428a810508a24f543ef839902120c0c4c98c310e6a1472228c70d0e2a1bc431e94790a950c0e1cc9318820b042c03a815d05960a5416782290cae352430a861303461c6c45986a123ae1f2a04ac15d021611fc30b861f03460a8c12a9671104e04143dc8095140e28044ff962a812b042404a8a7306061cd4a488e4f0f5e14cc3c2812f0056569204ac1090e6e0f9404a962b0faa292c53e8a630f061ff40ba84508f73068c085807502ba11fcb3881051a921ee450388892a9e1b944fe47b9834a057423f81a32ce2041438687150de214543dc88ab123e227a3dcc10b02ba068c03a96710c2e0b2c9898d490d42048c3dc4105820a3c8a3efc8df05ce23623e5c123168e1f7c04990428f73042498790428f6b369ca8e4769955a0b9c554475995e60b9c56c46e582ba1854309807502161c6c16782cb0d4208a4115829524cd1a860ae86150c2601d408582cf059608a411582952c2e168a32bc22b059d17b61f98a78834b057423f81a48a5329fc64682e719e510de6588aa287ef1c6c26b4059873219d40998058869b1cd449788210fea11a441288592a0a155c33b86a1105e1a742e185ed0c9e195cafd42d7a6723a8a0d2c1a3069a0b5cb1381a302ba185c38a834d05ae4d1cac2834b07ee19540fe839916be0424aa68d0504261c8c390852918c2051ca2d8093034a3a04044808503e10fde1738c0516850d5e3038467085a582a16bc7150346057430b834d0c0e0fdc39a843713ce0d5c57b8aad017219542b78d69293e2bcc4108afb0fea063c233842d2821091e2f485c30b4e1e24123875905ae0144120435787260b9cb308357155110de0d1834d07ee1b9421b86550246199c3ca85530a62451a21bcb6528b234021fbd4b91a362d1cafc8cb0869b0d345398a9b13de2a745038bfb15050d36b3894b9069a27a44ef89f52a260d5e3ea88291ad10d361a68a0114f2170453b434dacc658ac683434b9a320b161738caa8333330c1738c6682bb01d40d1810b0e461c840cc8a9f107a05741ab834b15320834a5e8547037a4c0c0dd880305890d2e0fe82550e361cd4b0488251042201c42c881307320d2c5c3834d1332265467e865902223d54295869f2922393c37e8673098e13140e4812d025e01742d584890bbe23dc41c8d0f0e9210dc27e434d873207f4b048825100e1cd4aa08659022228e42959491193a1314095848909ad0d2e0fe9609104a1ecc369819305461c541da818307960c141a5930907321964088834d044a0b3a1a5c39903fa582441288590f661cd417f95410cb2044434f834b069a393c1fb87cb1b1d0d5e0ae81a3107a2a7c1ab876911621cac0fe8d028ed307f449c8a9e86af068c41e815d153e2a641ab88b116261da43da8bf126111ed61f38c4c8ed3068c0858199107a057454c8a9f00ea0d5c589954f04221c540c183cb061e1da40de81250f4b08a416747698346042c0cc883d02ba2a6454f807506ae22c4589871503060f2c18286550e6a07f428a93ed170220941f387b3059e08941a6811119f90d5e0fe82ff14b25824412882310b2212c1cc96572a810576085819900ea068c3d2815d15320834a5e8547037606f40bf82c5ab5e049411482c482bb06643d281a32ce220f4100815d14ea254c0858a4d0e1a2a7cb2c82a30e2a181c0c194cb07960a3418286f1040214549f68a85104a208432c81110ee61ecc42c87a90d3e05641a681570b5a073c43a82d682bb068c386810b033201d454f96710f4a21141b2883d2cb2553c10882010546095438a86070e3658244a98821148622743d4815d037a1bbc98880ff2afe0dcc1bb949120da08ec0e7940482bb0804b04882110261ea44128859100e14542a287b502ba1da432c8111098e3d540bd86bf0d3e52443dc85ab09fa073c09783b7086a0d5a422c83d2cb20a8c12a871503060f2c18287b58402582441288590f66594c0ae47a58346066454f883d00ea59c43d28a991cfe1954b2c8d750f6a29d454a94cf07ce1ae43e8884b0dc2148454247b580ea06640d18a9f2ce21e9454c8d751cfe1ed41b283dd1cfe1da42ff85252b1d1ed603a81990346042c54f96710f4a2a646ba8e7f0caa1c54a6582950be6199c22285ff1e051da63b48a708f4b) (q (ReplayFast.packedGroup 6 0x42c03a8d4900ba068c38d8105033e0e8ca0683110cae132c44f85a28997195c2d180e11ff222d20cfc1050dbe068ca6184cb033e1704539419f8996068c08286df0c922a741fb935107ce1c541e58183031e281c549819f150519260d186df020a530c26585c18e2a0fdc9a892cb0f85132e0d194c3020a170453c8a7314de1954265885f1052508a2e0c1a30b822a3452b8135025e185c0828a9d0caa292c53e94c300ea042c38a82cf0596089432481f303f2281c9d2818307964d44372d3131e7e1522324c3e72a261f4c3ea87b31b5a19241a445c183460414a6182070b822a4452a80e3150117061038a890d410416097810b00ea352402e81a30e3622cc0828379298650341888b6d077f0efc2e093d48dbf2ea402e46a18e6a4bd4265469f85ce0664b168c9e8d231574234c6bb08d11a0e7918b47086e14a4a4e94ab1ad1155618d859d264504be02e84e5025d0c0e2f8846b087d0b560d28f3707e659b2097c1a30e1a017454f807502161c5454c8735025e081416a83030aaa082437686f10596192c28a851d27da04f409d8825195a084442c8381099515560d18a9f025e0b5454c86832cda565c0ba83db26421552341c2e705fe2d446398b4502ea4c8464a45c184560b22181ca99040a0694181959707ba1aec0b98555aa8233f228ec7230e4217cc15095af010607c2234c3fb0cee0e0418387070f7e1f241e0cd3106cb07241e04303840a0b9c17f83e718e61aec0b98c9485ab01740d192f9021601d46a4830305aa0b3c114822b06ca555c38a870d0dda1c8c390863d079607540f08d51277d0d9608580751a92068c02e92f906060b541658295059e08a4991871525c60d941e581e1030e015c01343658e1a1c549b643038e2a1c8438d82090306532c0da83cb052a047408d942d26460d94a6642d58346017409792f9021601d438d830305aa50345b682cb077f0c446a487a527b90b560d18a9f1532069416a820504220e043f6430383462a7c54c812f034a0b5410283790fd90b5617382ff072617045a241a591620bfc52c412f83461c3402e8a9900ea042c39187150e420b541818e7f025e082437882cb0eda17cc15095af010647340f8813b02be530c842412f83462a7c09781a507b605d499084228607068c02e812f15322a7c1ee86bb06060efc43390750a5a29b21dfc12f0e6a155c30395110cea5a02181c12f0d760f74103817308450b560d1805d15324be408580751a921c8c38a87210e360b5473f83030412060ca6581b507960a5408e811b264650b40f8836580a603243418aa706350c0e54f865515321cd4b1e81a50a6a0fcc670891714e90b560d1870d00ba2a7c39a92f9021601d46a487150e361bb437882cf0596192c28a82290456091cb1e93ed104a216418182d5281a2db4a3342d5953e530c16a430386f20e8c16ac69d0cee0842123c7150e1a1bb4a62863d2aad069637a8a0883371aec2ab8731033504b6102812c83374fb44108823105a544442587d70dc21a443ec41738ca605762969500825f0d945324095a182535c42d845b08ae4a7a02ec15d08fe1c34085805d02ba01d438a871b012a195c8e386f1059e0b2caab876d045218f4a6295af28c2007409281b503ae41b41b9810fa63a4212067cd9f295215aa04ac1a3012a033c08789e71a361d641ee86bb0e5604bc57e82052c0504be395839305ce080cad1817315c1043e4fa967113d227bc4f9872b07ce14c410393c72b45033e085805d00ea043c067812f06961954ac281a30d36057404a8d490c2e181c0cd8cd7190226344c88cf107f60f7435d80591a0a06943fb884b0dc2070e29b8cfa834b185c0858cf10e2a512c6cf842d1a1a0614289849f0cce3b8c9ea419b8caa554c17394cf07ce31c464487d50fa21aec3fe884b20ea1b7c2278466825f043c06783990216017404a810f019e04bc0fe960910421fd4412880702ba185c15182550c0e066c0fe9609104a2164a8e86710caa1a7c39a888d1046212c41087a90a625864af98b5b07ba02dc667896d12de34b4123950483371cd438a8607131e33d40c29505085a144c28884890a2a340432c961a825f07f4b04882d0fae0e7c50140cf83fa01740ae861703461c543038f23086e14a4a4e80cf0e5e14c421694ab27d9043e04a81a32ce204140878a7914e6534c52f410face253bc3ba4105877e3c8a04ac10b00ba01d46a4815d0c2e185430981a30e2a1c6c0c194cb052a0f2c32b82cf26263e8407082291e7e025408289e71a36230c32a86a123ae4234929845324c504164fa967113d227b44f789f30caa558204ac7150216068c0ae861700ba01d4a659313012a033c30986150cae060c1e58fa11e7e03846a48399020a043c34d8cf11a1a3464350842f0caa494a087c39903fa1c5402e815d0c2e042ca6593130c26185403a865703060f2c7d08f3f059e08a414a8d490e365824aa78825104221643fa898f0d3219543728b490996135c4c441058732042c03a805d0cae060c38a83cb01c235240d182e7020a3fe41f386a12c561a6a082c10b00ea3524b1b89590dc9033e7919697086d02560d1815d0c2e042c02e80750e2a532c98986130c2a195c0c183cb1f423cfc0879671060a35243ba82012c12209441087bb0fea57748c2962b07ce22d43728a5c80bb042c03a81a502ba) (ReplayFast.packedGroup 6 0x4161e88cea81c7029c16740d981b20f5c1f68b5281b32dfc1ea8cea81ab195432c8d0105ce326203ac22905150176097847f025e184c08580751a92017438a871b01aa03641d1813b281a2db40719407020a552c00e8465238d04162c7810482271fd4a2541059a92163411593dd0591036602e810503363184071812f0c2e03540ae810b00ea044c6a481a30d364f540cf8cd7060e33c41c0955301b2341409e8cfb0cb2074c686835916be07dc1ed93570f8e52ea0e9cc0b093e2d7c1ab83db022a1fe43d9877881b304140cd8c6101c604bc30b80d502ba067c66b8307190233c41c094990f7a1ff4a25842d1b3e0364686419f870219dc17382030e6e31c41e8840b0fa62164ae68c928337038c082815d01aa067c1c0810b00ea0174097819b0c2e32d439a82050c0e15c4a828821085a1fd406c8698833f042c02e80751a9204bc071810502ba044c06a819b033e04f47ef419f8e6a081412a8571104a074c1ff80b70ece1cd41028571104a20842ab86170c3e181c1238135033e1dda123c987130a0d34677419f8f76181c33b8d31105e0eec4b8819f19a5074e49f8c7d18ba067eabc93d48337081408982e70726066c09e943b06b22cf20cdc73527b615c41e8882518da316cabc8c1682bb041407180d5025e185c38681a31e4614a4a4e820502ba336c6428cc107f60c1c0cd819f1a1219e409a8e671b5a0de43de948306c1067e02e81a3025e22cc08580751a9204f408993d50e2a1c6c26b863b238d066e0ba817b16c64d8c688415dacd21a8a082c0e30346530c082815d14e6292c52b8a630e6e19dc18383d11506196434e86770e6e215c43087b70f820b4469881c90779057608281a329862b3408281a300ba530c071812f00ea042c0ae943b06b227fa0aec13d0c65044e309822b05920a8400a8e58820b068ca6180e30b4a3c8a071c075025e042c06a8657048e1c548e384510cd103560978613021601d46a4805d0346181c38d86df020a0354a0382cf044a08ac07183a3281a552c18293391c6a137c089815d2b0a0d2c32a903d03320e4c3498cd71a0a0fec1ee86bb0ab620bc38387b10f920d3c6c280ff276a2d7a0aec6170e2a181c2ab82050e6a05740cf8655207a0664349857110421fd4a888c69199e0ffca258cbb085a066a0cfc735040a185c38a8607190e33d42b89505104210b43fa8b0503370634289415d85ce0e4c0ae865503334044069908c82bb0e4c0cd41139e4610dc454820502260b9c66d86bb19fe14b432d9500822708144548c750d76325cb19815c81c70354082812f0c2e068c30380e31e4656141a58c610cee0e040e98cd719e20f7434840e381aa041430382050226067c0cc865501c60e041df40e38caa038c1dfccb3196e0f7435d815c81c71cd42ab80e308d233420ccc735040a066466a86770ea234020cfc2e7072624f40cdca4118ed044e10281a3086e22a4397811319b633fc35d852d0cb6528206ac105025e017403a81a302161c6c1da80d5074650345b6819b1166137c34d87150c0e155c39a819f131230c44d2893f0cea1ae42df83ff26c9067e1738959260a25220cdc3111a920efa06ac1050dbe04bc0cd819f069631841fe8677070203540e983f726a2185c678855d2b0a1c54303951d10ae20bc35c94791a19074e10180d78f6a544a06ac19f080e3204097861719e204140cd8c6106961954aa9807503a6035406b86671f71074e1c08d05026a19dc1fe87150ab6547442f880f0ffa074c267944b1b3e05bc244842d0a263432203c105033e25340cd419f80ba137c0cd8105025e042c03a8d49033e101c10284cb197219dc1c0810d8e6a0432265c655040a1cd430b86130e2a181c350857106f20e044108cb50fea541421682890d320bbc0c78513002a4d445be4407820a066c1c9810b00ea3524097819f040a1cd4203419f833e335456b419f85ce1a7c4ac865727a9066e08286df03463c8c21b819b02260fdc9a886df0346042c0978105086e0fdc45986150c2601d46a487230e2a1c8432b82cf0796168c11481d503c2060c0c7863b168e35442a68de919fd066e082812f0c2e52740d184371e461c540898c851a1233041ff8135033650cc08281a31e4610dc097861702263424a4e8c8507fe330409a819b033e0174104812f0c2e042c03a871505961b949d2419f990a068c79184370e5e155c30b87150c0e2d1c3418d69085a208428994b12d1d066e102855702de060c3be8b47105a35a2089d66912790416097861700ba01d40d1810b0c0e1c6c082819f0746503418284df09960b3c112819b14fa561454e8a7314c62a342ae83f907260f9c32a86bb0cea044a0cdc12f00ba1c6c0cf810509960e8ca0684df060a068c2b787350aae185c303819b1486297c53783ff0d7619d441788212845066e38a8607040e19541c983e72ac21a843ec8a8b148e29ec53087cf017e1aec0cd8515291115be39a8a790726416a265c6df020a068c79184370e5e01740d18a67021601d42b78a0b06b3082428e82ca833f04140d18607033e0d6453c8a7314be294c395855708d30f742344359834604140cf812f0c2e181c39b835914fa2a7452b8a630aba0f9c2344359834604140cf94c329dd067ea618f23086e293c53b88a914ce296c3ec86bb060e1f3c3e0836506b1041609786150c26))) (q (ReplayFast.packedGroup 6 0x529c3e294988927013c20a874b0e92124ca9347a388b2484422c920f15b23fea180c7a30f5a0c0256cc02b15b1140e2fa850308892dfe042846d08812d7628187ce96b718ec27f84ac96af0cc41a1834721dd2d4e5a9832f068248325a9d11d065243f25a8d28d098649aa446c68111192d360ba83e103412d2616b933c968f162c2cc866a85fb0bec17e8a7896872d5454b8b4c967b13fca8d48199be238a23fdc563289d13f629c9676838b10bc35f817b1aaa13f440c81c50ff6119a59cc20b03712c3e02782610b96018c6a394b68efb0ff4098877c900b4fb4263880510452c1628c842f09fb4fb4a3884fc851f1cb41474ae18b1238da1e0c3dd0781070614c80830381117688684b92481101e203845c95af0c4c7514149829207c2566c225123e4854197912a955f16c42d585b525b92a8e3408372952b4f5431449ef8ae602523e5c7cb045a3aec55189ef1d3a3ce420087230e223ccc314862318e60edc77e47cb95461f2c54a4aa39e721004aaa8f2515462a5404782c3045a3bf471c8e469547114c6e54a9588023ce454a93a31cea372c2298f24952b3ce474e89ef05563bf42008bed17de1c6438883d7076e2ffc75d8e330dd927be6dc80288c5f07fc10189ee80a32a547988aa31cba02f401d8463009216ac207841f0fb6014402d8f990c5e2b347b393551d4e13bc7c940519e6215842b2805100d6110456b4a959546397405e8f31155e12e45708f9880a33cc45518e5d017a00ec54a840f042e1d240288f5295f70dfc1084ae1aaa23de256cc0d30f8d2a8e7988aa30ac215949b98ad79ece2b362258f9295472a8c6ca4aaf898612dcac38e229547378c551826d01a63d4cad3846295470ad47884a9581ce039454a462f8c5e18b454acecb2ad63de2428c731072621443e995e90fa12a4639795ec951f2a3c87e84b721e92a3e26184b9243d1dc6560810916490f061c083070cee1aec3b887b70f820f0229ac53503f65402545c185041a150c0dc4a858a42218a540d4c503064e940dc8a7f807e559a53ec815101529ee088820102ad299e10580a50375298e0fd93a0948306345204a6182122da252ed42b14b70e1c43688592c212966347866694af1b143784a558aa6540a527c18f0da20f2a524cf8109723cea523c1d7036929060c48026947f07842894a238d8a144a505c18f2829280e36486cd0b4527fe01889e78b6a279a4fec00d2b3d27ce1a18f1693db0d0c77f49e7896e107c9c289a18ab2156c3168494933f15742ad9514933b4e144ccc5590ab6039c24b4995809e109a4c7c7971b1d261e015806289a3574ca3a84d0930b1ce49f6496f8dae16bc302496d8cbe198435e495388061a04393494d81163e1249ec67f0d6524e60078e42925f4ba4129491f923e0d1c19890f0923f4344199915c9237246c4df865913b9246e32d86551379245e8a29129089244e2486c6430c7e1c9a46cd3331125235e31c86370e4d22c62dc866a915f1ae429086dc913b19f433d85a2911b0e9ca0146eb8e7e1baa034c08f1c51019e2528512800301a4000806690d721ac5cd8a2305ce2f02211d44d0845216eb24885a90f30e04108486b90d60bfc1748a1090d72e441758a1690c31b94952953c90b72f4c32d8be8908b0f741f38cd0904f04ec0b6480fa62a0f8c1e88c148dcb1b949584555844604dc09d85548fef0f9c398955f299d1f3e2fa843e86cb1f4c3e787bb0f820d941ae47ed8e2a1c2431447cb811e0b2a3e4c13b0765016e02d84628f8f013c31185a704f657023e1cb17164a0ba458e47bf87ae2c6a3decb1d178a0f845d643578e721cbc68e434f86ae0d3a3dcc0f31c291ed628b88788b4b17cc2d245298b6e14a23d7c7352b091e960fe88268f0b1ccc5874783871a57723c0c611282d1dee3628bf68ef31a2cacc47758be23ab2251c14109451dae39594848ed3105ca864767938a273424589ba8eb317c421f47518a4e14cc6974707811214240c846f78976428237acc6b18f60f545a046e5a5aa12e48a543bf8dca0efc86d46e5896e130c86946df85c20bec64a46b7870e2e92324c42f091644ca12ec25d0c9209d412d91ce8d471734126435786ae0b8417d8ca68d3f2e44a258bb6869f0d3c5df469995822af41748ab68d271ce493d93ec84cf3ed41338faa8d231a4481d82671fe11a4613e826523a11a0e10095fc8caf2efc5d3838717c109767f68fdb04ba40d2324d19704d24542319c221043a0b1a2e0c2d108a116fe99193d884af4c6c12b95728b4b173430e456f972a2ee41748bd088bb440488784b7220d09662b782591fba3f441338fd484b3117413982591fdd117622e900c8adf15bc13e826504e2454a2b7c56f229e09a48b7456f84ea096c8d945298b6216ac8ce44cb8b5a16cc2db92ae88d31734127445d84ba3f8a228c2691dcd101e20384c30972495a203d243097648ea1fbc3f71f8a3f1c25b8fce87ef0fdc26184b920650fde81584bb20450efe25c9194877b003c74443bba306434425d918a86c314cc1adc1fb28490d661728ada86af34541728c80869f2f7c1748b98869b088c35b434b82a25712189c6472ce9091e0a890e8834700e47e2413d827a068a0e9d4a92895068ea5c919e833f44f425b91248337579c1cf831282bb19dc1ad413da97207fc0fc8aae825f4fb422e87f31045) (q (ReplayFast.packedGroup 6 0x29409293f084bb1464b1d40cf819e11dc276899304ba269420b84190dc2262c50588f7131225c446f8515130607ec2b5882326d213f2370c4ed1302264c067893f0a32367c3fa88210906573c4cd44ed8902033e97c80cf16ad139e20b84191445033e44f847f13260814273851509da24fc5828769019e262a273c4e709db227c01080130156260c20b825d134a1dec4c5893f09da151c4c9820516ae147c06744ed8a3e09744d28741127e1bc4363897108ea58ec4c0425d882e106437188df09da1b8412e872d1e7e1c544c186530bfe268ca84899a8ed3105c20c8a0b11e11cb6276872d0ed2260423e89188ed3262c5c5893e8e5b262c370872d13261cbc415893e8dc31cb44c986e311be145428d886084bb1cb44c9872f0dc6237c49f8ca70e5a264c397825d0da6105c20c8769113e08149f6882310961b842a48a0b07ba25c248cc5ff13351da63b484ed0e5a1b4c010859b082e10642a48603141622d448c4b8b971632aa653cc8309ce262c3b4882b913e081417593ed194e266a3b4c4ed0dc6237c0528603123113b63b4899b0dc6237c49f84ed1906262c6538caa89db1cb4369882b09da1522655c72d2846264a653c8210fea367c5abc475130120ae39689930a62097420b84191316282c4b8882b169b0f749bf48f18042166c45ac2a1059520ae39689930ed2266c1028483113d1da636987690b3a163c20b89830cd63a123b4c769127e1b8c46f80a505be24623b4c61f25f11cb62b9847f133617fc37188df0f5a262c2928417258610bc239898084bb105c20c86bb04b91b8e396882b0dc61da423e899a8dc7264c0fd872f0a7a24fc20b841913024fb441088230fea4da44258d9f2896262c5058971169a114c371482b8e5a264c0fd872f0a7a064c36980210026105c20c889f015602549f6854f1046282c9b488f112e11da649f82eb08ee227a396c93f082e106439683e112e2282c3b4898108f2266c175847b113d1da64c5853d127e10bca2f882a8e5b1cb44cd81930042004c20b8485015627ba396c93f05d6227c396847b13011cb649f860f0e5a14f420b84190aba4f844c58a0b12e20a3c4339511116a1da22a0c54113112d4e5ab8b529943233450588c0993f259c75189c2993b105c4f74c9b912a3a8c4524c8d991a275439c89d8991b1ccc39a89d291cb236c75188e49313105c20c8f8e92bb430c069903891e3024c5a648b5883219dc33a895d1d46262244bc4b9259d2186641898a8f5b150c641476989c6268a371c3e10dc509764b886b91416262a120c025002604943478c830c3e00840098419037a097412a888911e240c425588610b52179441c8841265e1e5c63a83790d52135c2418475015a1da41518d8f232609fc16190df0de654242e2804d0f32090438a82e72996229c45a88a50f5a225a63ac74511f31acc38d950891e31d142ce858f2a121c54378866a9113077c0eb81b8870b0e1417c82e111210e1644582e711e109763a28c830b3a163c12e81b903e6076444483850cd6168637887150c510e1620c858f002608dc8c987450b3a009481884ab191a0c6c751868110c21acc13a83790ed224141a193da84bb16740128183063a32340c1858f002608dc01286af18ea168412e88f911e6241447a88b9070a0f449ad4c8d8832163c009823723262d5c2554c89a59a12e48a14889882e185c23847df8fbe2222641c185293531c629b851f13a12c1644f891905ba24fa16dc8e305b6139e20b809486cb0ba44a342db86ca06144db818312ea07840b78c711372260c27388a3014a247416d894689cf1cf410386bf09ce2c144d344e7882e11c430b84e698e3258424280a51376247417a8982936b10640988133123525864c188a305ce251a48dc9611d4626d2273c9bb05d6251a1b2c365137e139c1f3898289cf16742c783650cd600940098c71137208340dc812509ce246c97b4c7186ca26fca4d89b7082e146c3f8928a86cb16742c783650cd21bca1b2d49b136e1674012801318e2258418d94c512ea1afc1838365118e04941bf81b9041a260c4dc83d10fb2531c9ab4365860e13844c184e7136a0dec1e889b90cf20d943ec4c718e7e16740128c7128a20c72638c983004a004c9e081250372075c6388aa3074a23fa63ac1df030611945514c7184160be4451417d8e7e05f43144c6d8b12164c54a4c6784125332630cf4520bd05ce1eb817298b7316c1a18b5298b7316c86d832d2195316e195834522c9313648684ac98672e641738bbe981b30641e08c0c98633e6c22c8de4983b0f5c3714b678a3214cc2958b66982f11642268f6c959b14c42958bd4923f247c5664c1387220dfc5d14c0b9bf64ee2156c5b70559301631d866a87d30fa45064aa195420be468e4aef86da56fa558cb6b022a2ac2294ca0905ce2d1211fc23f06fe2bba265c4cb0a5246242d3918697f7197c33085a295e72c0c1ee8af295df0dec57f429187e6337211fcaef072232fa003c2ab05a217ac11f800705212fde83482d120e52bee57d883c8dbf1b7c63d82e519f9291652282e305c229b2522cc7b05f22912526d0d706564582429c853149a0b8c1708a74949b293417c8c82975303140608442974f285c1c38a1281a303441674b9b858631ba5c3c0770c512e1634595f0959b2b348c547c589fe0c4a3d6c3dd060e) (ReplayFast.packedGroup 6 0x10642a88425190612ac09084e509e910962b9855108323a8c05b8537051e194c395812d004a142c275813b019e05cca1589c310da2164a6f83792959106e2068417258a4ab495c842f086a106c3c684248aa302dc29b828f0ca616742c7812d0cc6105c2a892c5255a112c96d4551883202dc14786530b3a163c09686630aa2152464e81b311be4f222aac5370d76105c20c848b150a4a9c95f88130896219c36e44f5838a0a3c05b88e711c6033c0b9c6bb040e05ca05bc12d083202dc75189c9038a23b414789bf0a8215544e887b510c6122c4eb8817101a53d427a4555825a26fc0e288ed0a82106405b8ea31392156c3a6828f0aaa0fec3d688e113ae26cc39a88ea8a8314546418c70816f071409688ed137e02dc4eb87ad18e204b40e288ed016e275c3d689d1051e26fc4b58473136615546aa8817101a150205bc12d038a23b43a6828f0aaa26fc1fd85570ace1cd448d89d10a2e1ed44e488a1104220bc30388a7136623c423a80b6914f145c3da89c91142229c410491b851e1cd42ab812d038a23b43a6855507f6320c4708515136623ae2b48821105e18444ac48e1825a07144768c83051e1eb44eb87350aae14543a6855507f625642b48821105e11d430789da8a8320cc2a048a790263552450c56d0402137c46a474d882e106435a86bf1e7e2742030c74d00c11fc60478c9c8a8313644e444f589ca2352205c53d0a7226fa0e2c1c508160084009819301563272205c481038b064c0968553038a105c0bdc7f124fe49bc224928a825b15040bd89890a2a0a3c096808f019e1cdc0fc83d509ea4da43e88393081504b6096817b1e0a139a096c12d0a8310640bd88f70a82239c14788e311ca13ee7aa8393019d04b60bd8013083223dc01280cf024e0f540fc812d004205ec009841911ee02ac4c4851509ce05bc2a084fb11564c2ca1244fb8832024c849412d82f6139c0b78541051e26e44518735025a07161ea80ce82f7229c0e2817b09f6120423980210026064c05585270832269c45080930ae6246c24590b889f7229c0bd8527038a10bc2408193004a00840098417015615cc27290b10242024c47588a282f7229c0bd85150a3e0b6a0bdc1c509f605ec06744fb91c6151c16d417b914e05ec35f81c509f6238248dc47309b226a227dc547051e1394239847f09b2120427d848b0ece0bfc45244fb882e106427d92bd102e10bc40689a929ea2312470c8a7038a13940128013024215cc475842f08e62382475c41708324a6c95e84b92269183614784190c19229e475847f038b07143a0891b0906229c06782f918c6240a48dc1c51282033c28c93eb1042204c6aa84750d7e15643a083fb051e269c3da895f0cee246a4a0c1c51372147c23a89ad2c76253a48dc73527d6208441786070c5120ce24594f28c1b19d433b891a838b250405bc28f083207144dd89d3139a254445687b50aae05ec05b8205138a226c751882d12d21df4276c4df11a107160e284ed1296268c0bd86bf0ab232341fd828f082e14642b4882d1052183441986070c1e11c44a38891016a1ed4102893312921df426f88bc8c1b19d433b893305d6262a0e2cc8d12aa18340e2894b92960bac453495593a6273412e8950928311dc27689410c1a18444a84941991a0714475c9cd1296234e17480ce9167106433a8677130107164598519038922ce1fd828f134a54dc4dc44ed991a0fec14789a7135a26bc4d585570f6a145c35f895f0ad219dc41488330c1e2502147c417137a271c4ea852b1166234c47589d92b9e20844118813109613b44be89dd051e26c2276c8eb138e105c20c8a0b09da152464f44ed8832105c50589cf138e275447589d9137a14acae788210fea234c45989550aca031427649dd938e275447589d9137a14acae788211026234c459841711be26c64ee877b139e355423b89b091d7120c45948d39166120c4758cab139e05dc46989c713aa26f42958c8d1cf525564aa89b09957105c20c8a0b12fa234c4e389d511d607ec4de852b278a509a469ccab138e275447588b3137a14ac20b8419019e4fac4119369195e152c50584e712fa4f340ef91c327ca4d6c46980ff06f24f62657c9c713aa26f4295808f082e535a655c9c71166154c2418c9e8a17105c20c85131ebe142a653d3331dbd328689884b7223d271e23f89c6993f16742c78c9e938f26f42ce858f08e626c42b984d9138e32844e78989193f198c64f4ca1882e1064a854c9f93b226f420c89dd0a6e17fc96792ab096e4b6a64dc2012921318e02e86289717081c1c986a091e3105c47848478e6a211a5abd3f90ad92c1617488bc8aab106433a85548fb30f9c1c987d894473c1476949a5883219d433b8c9e9347253c17588aa9337231409989a89327105c20c8ca092bf10644af8ea31351262e20c8c9a92ab367c4aa45558cee1552499c41912663a8c4a448e5883219d433b88e493074fac06748c39186221a4c0c9c11d4625924b8cc63104524fe1f680ce8e7707e439d948e9233253c17489d291e3031423846938c1a1a4a46fc3d7019d227e4d98d9f13a1218690e907f089a4852415c1e50e4d0dc634083708ed3060c1e3449d8ab6156424e472d880a033a2dbc5b7044d1b8e35986e18e261bb22aac96b1d462722276c20b004a00842cd801328ba5314a66829d0aaa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd7414f896902ee068427189c511a2274c09a820102b61dbc3db94f9047a25421aec02109d20d720e2c02109d202dc0b9802102ee138c1ae81c5090623444b489c51376274c3ab8679040214ac2b588250f7609841af41c5816e0ee401084e302ee07121dcc8bf00be22520e2c173038a017c45288ab11462244100852b047a15aca7294f886bb00842718177016e05cc20b84191172241c479890111fe241424183fd0262156c33c8201111611d447d852b017215ac4128821101a1eec3bb883306ba033c48193db14160ee447a438582221cf464d4365874a4fba14fc0cf09060e1205bc0cf034210647518173053e23444e281ff026602dc4e9873d28d226ea14fc0cf034210647518483053e0fec4a4813303fe05cc01084e30d360d944a343fb88323a8c17388a5026607fc0b9802109c61a6c45183658e7a51a214fc8bd05ce221a147c679106505ce0b9828f019e06842418b0511a10a3e01084e902e6230a0e2c88705c622f20d0c4e90041066e44f895882ef137401041738722033a096c7f51b3d02de2718020816b1a041ba40978cee0e04b084021825a05cc04b8173004204b405b828f0b3a163c20b8419016a198c0bb85490aa6282c285897912fe1ad439a8653084a4afc95092d1097206cc89d40b5825a163c2ce866902e602d405b828f086a25e4067865907f62e2c33b81c482ef105c20c929b257a12dc9624021804205ce23f80b4804304b401080978a2a0d944c4840a804304b405b828f082e10640b98a0b12f21cd42b4882326d205dc47b84e711ba05bc0fd8021089a51cc0d08877118212e426184df12ee1cb4a7140218832105c50580b711ee23740fd84e702de1b1414787350ad2208c3f99369012e00842cd82a1016a008400982cb090602aa04bc419082e282c46e801b0026244414f95f5012e41bc22f82b1034105de0b980b50fda142a0b9c0b508ea02d405b859d0b1e05cc0bb89731356066c2a48669086b1b1c8e3419b851e1cd4096859d0b1e10d433189b30ca61ae40cd92ac886b02dc4b980b50e8251420bbc42f025a0a3c45984fa82e7272c21789ac816b04b405b828f082e10640b9897b141627342ac851f086a32344e984790ece3a8c4b483fd0cee15a4410882d02ee13c4279842f105e26bc30388f108e2137c45680b511a208143be4177851e04b40b98435191a274c20c8417016e25ec50584790ece273428f8569104a21642428ea302ee1674012929b0a920c6ca62447982e6106423c89c51d4625a421a89d3191a05dc0968417016e25ec50589cd0a3e0a3c2b488250f76216424292a30a925314182878309d9121620c8ea312d219dc26f88d102620e34b1f869c88f305cc21a89d3191a05dc0968419082e02dc4bd8a0b139a147c14786750cb215a424894e3104a23441bc880d100e133c262812b01fe4ed221ac173086a11cc4d7443582e6106420b80b712f6282c4e6842f090a04b40b98419082e02dc4bd8a0b139a147c2b992bc82ef04b40b98419082e02dc4bd8a0b139a147c14788e902ee11e44e98435135e10bc26c8767138a13e440b880d09ca53d4468443582e611e44e98419082e02dc4bd8a0b025a11ec0108013015615cc4e6851f086a121626c876688f305cc20c8417016e25ec50589cd11d205dc096851f051e008400985670e6a4f442a588210fea25446cf89af08ee02ac45684350126428c25c88768817102c29b854111d910d620b8419257a4a8c22690b882e70a3c0b986750cee234c49941c5883225dc751895a82e705cc0e2828f09f604b21fdc3931ea90d96295851f1395071648c80ce82e702dc20b841902e6033c17481c5141624da0e2c59d0b1e198c096828f18e2256432985ff10b905ce0b980cf016e0ba449b41738d8e1d0c2ce858f294904b609689bb06ca033a096c0b712ea04b44df86c70b3a163c33491c682a7160c167412d82e604b40b980b712ea0a3c39581530832105c50589b70a4a008400981930fe23274055848513761cec0674173816e25d4147872b0da6054c20c8417141626dc29289b90a920b6c4238823109624fca5941538832105c50589b70a4a1b4c0a989b90a92025416d808f02ee24fc53141538bfe26ec20b8021002627bc0968193090a02aa096c57305b502de14783fb038a02dc395817311c6183409687ad136e14940a985ff137611e44d3890b0c22251a0a9c0b702e6071409688e30f5a26dc29288df2b1d04b60b9860d038a0a3c05b872b0b3a163c0968663137214c421a86510c9a154427a85310aae238c44186bb07f6103420b84190bfa1b5c22584592846208416d927924e64244409882f036650242e3911502a6161a2a8c12d0b3a163c33181c5016e0a3c3958173086a26e429888e30aa2180c36b891d2616423c05289608aa326e427ac0cf183a4dec9f54435937210d446f9270886b1aec20b819b11be4a02212c6dd10de20a44c1419b8a62112c4b8942282e70a3c05b8537084a066c0678173134a1cac0b9942b14b6259a20dcf0325a24a8422990a883370a3c09681c5016e109421a87ad0b3a163c331841b0336033a20dc5370ca619d433886730cee22cc44085730835066e29b86530e5650ac43688592c220e1c0cd896509b615544b144358a6e1cac47288db14ba033a212c0b70a6e0a3c329859d0b1e04b433180250026) (ReplayFast.packedGroup 6 0x3c18c85b9265a1c5c0f283cd26aa0b0c7758ef908a6370a072c0e506560ca410d428f817a390210dc56500a2157c2b080bd081200d46ed8db081cb0c1410d87250e2e079419880e506663b742bf83cb1e3a55447858d790c6a00b4231805b1af2013413480492aa23c2c20a86af2776160c0a585991e3201943ad84ef051e3a6a3dac00b046d1eb641e811108450cc618283308f1b002ca4b477d8e4a1df409143318f1a0cc405e8e448f1b382439287651db91e0e55c837b15791c9639280bd067e0cdc3c1805b1e391e0e39280bd067e1e0c19b8f1c8f071c9405e8325066e08ec1bc8eb90b721c740f583750c7a0c6c0078289046d1c963c1805b0e4a0de40a7472586f21c740f5823b06ea1c943c1c7831cda0ce47224783867a0cd478e472586f21e7c3928e3b064239120a7c14f0f06381419a8e088f070cec1a08edc829f39040a78df8895f0dfc65e433186623c741948ed686630cc41a18eb880e715842b180732a8e12bc70f4781840e19d406b477d9bf205a4720476f8266326a257cf89068e395a039c0731c6237e41988e0080e701cc25745658aca1dbc224844f1e79012e026804f00951dbe3b78f708eef002c74b476f88aa113c79445658ac215949b9876f1e7a116c6e7476f88aa115c6f7476b8a32261233cc67929e51d9e17382f917311d5ea5f80ef0f3e22340924751aa4e09f4653474d831e1b44a5183cb0ce61d269a88a0a8e771f241bb472d970a0eba360c6c9094a328a35ec18f0da2540c1c483ca8d3714c44c24673811617e414e4671888a17d4378447d972e2eec23e82e917b511f65dd854717b2081c39e854517ae14543288a1d08fa2f249f688210fea367c5cb46518ca22eea331c209277e06d20e2c1c522fd032606480268ca30b9c5cb464d81423b4a180c09b014213e2159c0a7013e13d2154c2a906020aca24dc0e70935192636286ec8c671844af5462f80fa3022306c745051655b447c451b8d72146c4178821286d179638d870d0d65178e13f8e77046d15ee2f2857b0bc50a3e71e87488483090414740d78726035a303c38f2b91004e0098bfa8c07004c63645fd8026280a2e9c013152917360098a408b8f004ca3245bf802622722dbc0132831168e009896c869b004c1a6459f8026519a2cec013271d166e00986bc8b2b004c2e9458f8026322a2c3c01329fd1556009942c8aa3004c9ac45418026504a29dc01327a9148e0098e728a1b004c9c0450b80264dba0dfc013037d13f600986c089f7004c99244f980264c8a27ac013264d009e009802689e7004c2d144f188a611648e044ed83c620aa23cc1fb08f1106639b841889cf01fca6e44178b3e105a1dcc59f0771133e01e85b68313081c31740678312019a1abc73d06ad06561fc8194890b081499444798e5e576a212c2012bc11086100876a88330e7c8c644178d0a4bb2206c22316f5102e1cc8a2c87fb0e4451943fb8c7639ba1e9c73529c50ee6342887c870b14e43a8436587a22a5a1afc5cd27e50d762a28a6686171d0ca1f42db853e0b6a184c44f20490b6e10e8221058e23bc0d0429f843a087c142424194fa218a0d0c1a10c6624241109595043a0884493917c834318cc484893b07a60fac49a81a112ad08f63a08a56839f4a348bc8331240d0716199915a8343088c11093d68337004c2df417787960f1c2fb8c6e82e71a94355872682b706cc09ac0812815045e0ec81e10371041e291853b0a5e3512067c1fb03f207dc53940b783f614cc049932880c3214c43540258a261434362855280430f9c1f28b6e803716d420f4013819e004c17a801a8027008427180610036268c01089b9002613a40128125119e04440838177138622142ce840d082e106423b89ad016e272c505831d12f210c4219813521ea44fc7e3912d22460c2c18485c3009e045a09ac107086610c4442817300421034247848d026a1abc7e091032202013c2108116826b12342478419082e02dc4e58a0b12f21674012831d110a05cc010858f081a004c20383f71942013c210811721e2247c1838237074a259a08bc03117d5041e0b98021082e10648999121220a12dc357913a816f105c20c864880c3006c010859d004a163c2cd85950026105c20c813502ee13a4092815b016e11dc0cd88c51022231c29595cf1042208c3fa936900c2192446388cd1326041c45b81fb09f9041e463859d0b1e105c20c80a511ee19ac46a865b0835018643f80cd081a041c08b88bd0f02512c027843300c1066e0098025024a006c39c8173082e106410095d310421fd40cd8c9b022204244d388e3041602949f8894712ea367c4db88f719063cfc4df85150d6a17fc5a6419b80360804ae988210fea00842ce8025082e10640e7812b026204cc4cd896327fe1a0421789c114160c741bb83651545056e00d873902e6248448e815b117502de05b80ce82b704cc0d0413582e600840128013083213a40928135118e0fdc3579005201212e47e0413580361ce40b994291c9e04444da40b7a5d6006e05b802102b604d400d859504a6033c24182890d5e138c274847503361c54a84419b8d36081c39e857110421fd40b9943b0042471c285819b0a920fb429887df04820b6a09ac02109d2138c4dd89d311a202dc4b48177138a04d40b98385019d06860888c9a82b702dc0b98021038a)) (q (ReplayFast.packedGroup 6 0x153a419c23b005202f427d839c90571cfc376481f87ea0f7cb468d1c8f3b1c4c38486b287d706c40d580bc87d30fac1f4475b805a1f1a327ca0107ea29e217bc2a505ee1142300c5c5236d179e91a834721fd124ea22857a862b0c54279447189f215421e9c76d0ae60bd62388486857300f42d68893107e17243f195190222215210ac3a109e505ce10a8e8b05460bd415382bd22ae31bc2c8807f0532398c3ce87df050a0ae406e83d301b60af473182a722ae090c1b1817322c60cac86c43d384a60e740c194d085eb0854151917d055645543399177089645d215ccc6f0b2201fc14c966520ae18a4057882b1e590a9602685c504f600c42d582a4856f4eac50542b5801e08e2152c7990bbe0b7431842158fbe095415c82b5042a1e741bc82a3056e0a1440f80cd09020a943398c6f24fe407494785e7082600bc2d69277009e170c30080630eb61d8c3a5878b10823c7c2f088930c9e0bd416f8c8107a610cc24942a5903e120406687df04aa0a9415a837923ce3fd42d6802f23c6013c2e1860100c61d8c3f288410bc2224c33a82f505be32047aa885523c1207e1519057015e207cb328c6f00fe3cb43148591053220ae00590e525f9207e15c82a5056a47a240bc04d0b8a365a15bc2b705720ad484c479d85161e7414587c890270cfc8bf417798de01fc2c88177053120461c883991cf1200e0f282528fe3118c056417785b6009c1298187061e05da3efc79d0f930a8cafb47bb8b8e02f23d8c0ef004d1e762418f8284d709ac13b8fd68f131e24088811513bd1e264f5810914091e1e1c08cbc8efb1844a82476589ea135a393c2970bf51c962c882a08e43292c1708a72847308e418d471da6724f7caa347178316061c01341d383a635a2387c1d9283d1b36201813b0179063600e818d2676144a323d4a3062507165a981c5219d10f621e86cd147e11c2320c11107221cf41f288728bb7015402980bc81f703ec3238ec0826f446c80e827d06f249dc02785db0eb61d8c3a587e51082207ca9384c90c8249bc23085c301fe16ac6ea939d1126130c25c868f0c3e4a4c942958f0c7613ac24393ab026e4f62320d01d0bb61d8c3f2926f097e37522edc27d02010bc62d585c32a4a0bc42ed45b58b6a4fda2f1c27b0b8a382a2e5c01d024915fe19884b3834e02f20cfc19f0966450425e9122896712c4259912a833f067c8a34565810e02f229ac6bb07c214d20f8c443088217d4287417381ba07c2004c00902e5158e004941c8ac30024605455f801231322a8c00918cd148e0048aee829300240a4450d80123dea0e0c0090381126600488ca88c700246fd4409801224321d0c00911ad0e76004892e86a700244a9433180123542147c00915e1096e0048dbc84730024320421b801253320f8c0090aa103d600480f483df0024a2441eb80120e820f2c009276d07760048522832f0024286414f8012200a072c0090e4d02f600481f080e700240d3941c80b7172c3c540518f221d3c449404b873a0362024c2c3271500d631684ee8067164c3344009801203942b28051006635e46b38d6f06823584077952b006a356a019c04900b6118c0a7804b00661d94204403380920024019814f0abe158c1a08f0b0d5e13ac0a580bd00e63c02025c4630092016c134804b001200cc0a7855f0ac6395c10d802d0d5e13ac0a580651c9601ce3b184b90fca2152024c009009239b478e834101ca3b5c71880ef0aca0144a9580351be901260248072817b00bc026825b00c901ce0048e45068e38240a7856500a200d46e481b329190126004856500a20d0c1a28df9006a36c40d9877c80671224aa8954900e50026072800900665544ab58ed68067002407280331dae3b146b7846300b6012475f406f8c4621c2024c269009208e40728e01005a07ba019c71703ca01bc1e6800903ba02f401984630472065c7c48eb11b4a3d0c9e5841501ce0864036804b273e21520eec71703ca01bc1e6800908c601240a78239032e3e246fa8eb11b4a3d0c9e58415008221542f18fa90fb63a4c99784ef04d252dc31583530631065e0a7863d0b7207aa037c06f001208e40ee81e500f206d423180bd00920a3c02d833104aa065c6ad8ddf005a373c0f7c5ab0972382c42a419783de077403c80df26aa065c6c4844d1afd065e05e81970e421c3c06989fb14020ba43148a0886631c840f7870f03ba18a406f8060851f01e414684991bea11347a1406f84723c2c704841501ce0a3c03c8dc926aa3c2403782391c12002478e8d79005a0394392822506921ec43db872103de1c3c2b181dd08c6016c024804b04d2085c3aa879d296e526431480df19590a3e0048f1d0b7218f40a7871703ca0f340f5c4650632003c11b83a5297d002605e8345051e372403c8e9b0432002203cc04105864cb42c58b9a801315842b1823903d6551c05e8345051e372478580e70c5a105423185a900920cc43c48d79005a012c00480792af63c22147c5610ac608e40f59547017a0d1478580e70c5a105423185a9009200cc1478e9b043201b419887870eaa012c6bc43318bd63c62147c0bd068a3c0405e834526aa113478441eb81ca3ae41a28e00829f1c940a78efb1dba0d0c1a2828e829f1c940728eb503d61c7402d823b06ea1e7c0a7872501ca3ad431e871d03d6016c11d83750636) (q (ReplayFast.packedGroup 6 0x14dc5bc494ba9aa24145b4494986820d0c8874947819602f218ac187062925065228bb914360b9c5ca417582ea52d249fc343065a457a49dc391071e2afa0e1c1c31a3124de63e8103190924d63d7872f1a3d24ce1b9966709f51fee16d8555055516162c2957c86b74d6c1ad44b5896a1fec953492f969213aa494cd0107e62d62493c8871a3116deb3385b692474cfc30243cf852a0f3a257c4af07220dec57646b797a61adc5dc49218896493218ac2db062a0f3248fc0f70179247601482611ae1246e12f802884bb2ebc5e68bc7172a09745e749199dee1f2c22c8dbe9223061c436490d82f60cd48c042b5856a08da485cb6307162d2a484d23104f6400a3dfd00508b2403a1eac3d50f7d241e5d68ba1070e2eca3dec7bd07ca0f6c66b47bd96be0f445a743d58f7a0fb41ea8bb48f7f2ca43df8b1c920b14e429e8d3885530b4415449038de60d96324854a862b0a5c18a83ca869b1c8c1a6429186ca0a421adc35b163924064808fb308963eda480c459089a40b23efc087054112ae25587df27c6067a47fc4f500ad01a6034888491f71cbc4b893ec91f314c42958d0091eb0e4c5c448f3ac462b541c88c2c8c0751ac3a082a72a0e180c63a81eb002523c65688c51073e30a2477c63d14751a1e34380e491db1d143014851840e214246bc8d72b7230ba23cc3e108f121461f3885091d7083c47248e9872e0e3c61648e781121102472c5db049d238e04d80a1004d23864688c3c91bf14c461748dd85b6004a03bc09100ed236e1e88c1891af0f9c1f28b3a84d709ac918916704ea400a46ac4c3097649a2469c23b049a079601481e491a314acadd48178b52205a467ce3524112336809922902a24442046c1df011a13ea465c3cd030e08e41e448c7880613ec01380bd01ee0dda462d00b24b209d48b648bf918222fa461c53916452306299852b163d22fe5ee85271645163e1ca838f072e2c021a6c34d004e03d42c748bd880202f245dc2db00261bb245cc03f066122de5938b19070e2c7228bc51716e9205e1348816916716249fa48ad915a3d22455c8ab252522b6229930c91573a7c88d48a7957a0e4c56148a597562f141c38be891470f8c1f783f116c900066bd800091430d2ca06489f86960dda0edc1db03d205b244ec111022a2aa244ac161111518be436803f0c5d2236389888c9123173c359868104a522362fd834a8da31b448cc488b88c602c2443c6551a2d0d9e1b38238910b076c0f680de85370a6414d800d0b164cb2441cb6b15622c32440c3a1271921fe2ed824a86cf0dbc1b3828890fb07941ce487783e20252206c043081921ce021932b038121aea9a81d910d521b606e80db017921aeb2085910739217639f8352903f0794128481199f2146467d47fb897e067a3efc19f098612aa257c4af15f91a1e3fd868709e51e1e3c38d168f9308044f4468d80261792344c0411e59193e25c84c32179183607a93aa8beb411c82984b72095148eaae913887eb411c828844b20910fa61f484bf0982490a1f4d23d098649721efc4bd22110d2e344868509e50bde2e6851085e717d407242f18d4e1ab407242df8d1a039215fc50d075e0af635486b101c90aee04180ca855708240da42a78e221c8c31442a59d321704789417382c2059c05e41498ef213aa048c091054605cc9c4858b18de052209bd1a721ba0ccc8df409181220aec178813705be0afc94782a524dd052604882a702920bdc17982a523ce0aac94742a7854e0af48d291f51fee0a948f742f7a03a0aac7fa42f3a3c20aac93742f1a03a0afc7d742dfa12e0a9484742bb857a0aec7db90c520d6429c152c2f705be0a920a4d1a3055646f209bd065057e46f2048c137054657dc17983df026e05cc151827f1246052482b8673012a02443318bf906960bc41f44091847600a4a2381a9035e16242c580910bb6094c14d96410c52148c38483ca87d3446c0a8901c86970af415d905102a23eda179c1370f920a8c1ef89230ce605cc13f813705b6415c08582f30695042e3a086290122042c29d865f0bc90bce1f482f305ba321c1fa8b3e87d30fa4327414982920af415d908a87bf04dc15195f702e6010409b82a304fe4e242c4858b0b1a0244637892920ae183431480ad12721c2c384801500fa0f34129831d281a20445fc4149a1020afc9194137826e052415189230ce60d2e77882f1857e3d220bbc68b09d504de3ef82a305b611dc0b9804101b6037409b8081088602c42c89371106504de241817304fe037406d8041029208ec01482db054648b40bd8d57017a176c0bb82f10d9a13ec09f95c501364e6409b42f1854605cc020814902f6355c06e823b0052091e746839c826f091c1558137251d091e7fa815121cd0706012854a829305cc0a482bd0576431424180cd05463e0c9cd8fb704aa09fc84581c12ac6432434b90a7215a00c4027863105e1070615e82bb211641449ec834a82931f7c06e80db08ee120c15e82a7047600a40b982a304fe0f7c04d814903be069c0c193bf0382091cae2414982e6010415e82a7047600a416d82a3017a176c27a84f909f605dcae28149048f3fdc123892887bf05cc02082bd054e0a8ca6880b102ee01f4040892923e2101440f82df18f22cfc1ef842f07ea528c9d38ca4903f207c5b043df98d20f7c59f4847a74e) (ReplayFast.packedGroup 6 0x42a21eac5b90f69012e1448149009604b6132931e821701342e289b68097012c08589cb0595042e09682db02150996a839402825b052427283d504ca0a240a495072806154c09643d580960f52132c04b04ca4d0c4d384590d210f562a989ae870f28dc0498b3482e7192c35a89d0809705240b9890700960ae63a085a0809705249df8289120e120c15c892b0fda541c1e69403070e012c0964387a6860f544d5922e85730524144890704b20ae4a839403025b120c4c088a509ca137c23a86570d6e508c29a8653070e208435e8b91177a04b45db42b984d20a8c48382590c3e11d44dd82b913be273a483c149120e05ce241940b00f601f41538172935301ec0b949078292241c272855312171d043ba8628920f120c70d93bf09ca137c2a9854b0e821924362878f0a2523d670d92e0864f29cc1c98a9a84cf099c19f832721dd099e88e8325241907be0f789a904cd22de04181728ca7248c5124535916e26044528657120e248c32985348f0f23d45c1438b89fa1bb212fc78706f60e4c665404b809609dc12f8fe481b30d2ca01404b81b2012c1c5890b1ce2330a2f3c0a7013e159627c93b488bb020c2b2426783de099a0a4c47f13ae0a240a487450906541c31486b30d1a250422e837d06e218f445882cf05b226d4b418775135a179c2a994d5022231fa22ec28902921d1424195070d6618a44a0868d268626b408889d905124ff42dc82371162010431d845d2086116488049d993ae27641674a0388da02f2346c2db0c26185434646018b8618024f5d5b324c61b6492d49dd949e15222dbc2f326bd0e0e1029436829316dc14481490705275e1448b2a88f328844fb8a2708f228522dbc289090616dc4e582cb2bed16de14484752a0e4d0c24182db0c3e2764020868913ae02049b985b70156528c9b889dd03e23a0c4e789df23fe46d491991df076e0b445c749df88aa48fc4ef9004939f273c8d882d123b9277627f876509d5275e4eb925f248246d480791df1276276a4ebc9d713ba48fc4efd1ad23b2169c4ed49dd9276112c92791af23b6276e168879893b30a2423a93430906024415c82c72bed0ae626584830c3e01fc989892113a626ec15c89d7a00a2756225900685730ae491f9169246e263e4c7889293a706cca0542b98896493c9229105057245aa2f6ca17287628821f4d6630bda28021efc3e922020f7c88747bf8f7e3eb2154c0d30551274629888fa811b079c04649cfa47a496480591b10b561e624d9c9cf13662bf24e7c3990722345a4d7c9af139b273422b845924b527368458455210d272e8428475262527266108acf17dd271e5988093145d1f3ea6594a30f9d27169d394a311cd270e980908f24de116c93549c18b1a4cb24dec32d068a43b24d9c393162124864de89b308aa24824dfc7130ba126f6920925b089249424ddd24924be490480791710572443222ec45d24a926e60f08056870f0b9c1c38b8c936f1d842ef498f931e21024dac0a7013e16da4d9d23d089e48e24d8c463015526be920923d08b6420a4d6c92913c126ae9148455246526a614b84f2934f097c13b8fe692532af41738ab692472f0c1738b9c872b16c4491841e86fb0df41ca47938f26089a06cc0d9125126960f288e4934703cc18d499b855a48a2180c2db060126065d38a2484d3120c0574267a88213ca132c26904ce09f4132906892e31184ace493b8b5616c492f43c5806200ec7e04269a1123eb4134906283230f140c84783829e50ba2f3c93b177d0e561ca87828bb3179c8b3451781e60c721c7c38f12e10efe1ea9345077e17644944107820e14b428b49299302336c1f08d1e804300844944993865e480a2dec5bd0599262e66b83dd1a310efe1ea93450bb203621ddc3bf07750e161c28b68931317344734985997a3434682824119ad071662d81c4930725548bd498181b22d8a4bfc1df148d247e2e68512911b17f428746998e36223225acad709d512ae18e8aa709310bee34c82fb15c60b8457f40f381e6247a1acc14f0249067e255819f098212d217dc2fb06b1148e55f8aa51576560c5624395872a304a1fac3f50a46114c22c912092fb024413782ac92f70bcc21f4979a9f618f445ec0f701e622f418c497785e611121c7c395071e2b221bec395071e0df4574436586ca154a4adc73f0d652566a9e895b12b117c655383a085e717c417949758b162ea23e1ce810f8525ce27f84a892e34d3c55a48a784164fc20acc159040259ca2c7c58f114e0e441cc8bc2903f21741d5435386a6207a4b6c661032d25ae2fb85f305e125a65d682e9171d259e278906692b754f455984bf25b1206e98982ca8f87206c07242e592b60b9417d87c292cb3a0428180e4863f0f142de831e8dbf022c165456f8dbe15ba4b1c1830fbd25864a68a4f2aa9256e4ad8b6092bf0ba45cf43d7975e2ee41eb8bd485fb0bf4550495b8f860b845a242e58f860b9459f4959a56213049544957869616da4aac95506820ca487c4955a4120cbc88c438d8e560e3246bc3e3165d228e45188d6923b02445c345858086161248dc91b123924ae161892a8d130b0c344443d8c3210f24a9c73527a11b2601e94f080cf1b24033492d85b613ca0f2c23b03c90e361c6892c92a31ccca75494f83fe353a0cac39f03291e6613487988b3f088c2cf4905920a)))) (q (q (ReplayFast.packedGroup 6 0x8e64d18aa7047125564aa8a4d1305141628288e69793087450147b58f6a114c94e4bc785b6280a430c86118c12eee366841b06863182456c285043e280a366c8ad1de1116e22d90a5218a115485f445b88b64abc22b92d688b7116c22c92a8810f100c36680f3010d06461728533069d021e0438190976b15049cd4bb38e321bb218fc0bd01e60c7a1dfc4011e1a0efc7c547c981923a84451418983121f225d0c189174207f453949b98a2626e448f4baf949e528c187831126260ada5cac3f508360d141998b950f46482a5d5d27124060ccc8884ba7808208da5d0c1890f922bf25cac33320f126fe37689bf07152bb6576827b04c63fb2184d029061240825c6c455089644d25b1d0292042114c7d844f7812213da45ec8bd033d23e66068c50848330946018c27048230420e1c8f903852bbe2988b628f9308143e449bb92722daa11ccaef04712346468853718a514964dd8d390a4a34ba492c09112491ade057803f0d6d2e266038c4118860f0460a4b8780f6032a5c1cc23287630f25bdc40f08224a52404c80915592de6028822696eb155c2ad855d1a492dbe1718c84941b281c2988a0c96d700fc0924b69a45e45b419491fa96cf007418a82a096cb13a433345e38b56178a5b1c5191a2523b680d82612375041e4768106920b252ca6a890496ab2d5480c4b59823607725aac0d321292d460cf894095eb09bc13d8fba95d33f0c88c8275219d0996132903504e63f6a4e2c30f15e926ee28c85311a65241e295851f0a6e3512039c1e300e5178e01885e2800f098c00348ffa9921762476c53315d11f3e98987ce91774c4c4e2431f810e0c7a1aec18506b90f661ec8c1e914f0294453486b83c221aa2cbc59711d917ce2f996408f63088c3d843678e160d9a419c00b11fd146e2ac851a856b547c15a4811843e20ca2bfc03f0afd01ce0ea80728ce30204338460b8e7e22ea08cc9bb1021041e08c8107120d1826304860b0f152d3e617939318ad2d362ec959b22b10fc62e381ba87b30f8c1ec83f119b92d16077866d0c8a0c5a046c08d06e503de18d831901ee4e9a5a1c09111e5209e1d18826965707142ec83a3063504be295812e929355f4336813b0aa1204e1758a5e83bb08ec01481dc84a3176c128428384760a0a2ecc5d91656252440990ce92930ce419b90da8bb317644a49173068a433242dc70b10b52cee4d3894a966b2adc5ce839f17210d2e1a584f30b3609142e8499b9336459a597c2051ec52cae19d8335067a4472133c26723f12c9e18d831506312c6e54f839910792c66079831695d314f45744931a99624c24c2c98519f52c4626e93aa960b0e94177828495ff0bfcb354af5a5fe009a579c52d1009298e53183ac95e3003c76085931de529062608a4085af0ebc52b82d709d52bbe20083168b9b1734096486186860ca443049118802244217ec2fd173e2f9c1758a26834b069473f4abd957a06f2576d03504c2473a463c59d118d2ba62938d448e931d2418c4a33862228ca571c7cb055a17ba56ac6751ea92576296895c95a3098c13d8ff2959f07ec2b84ac9801a08da561c7350d3914d61fb80d30a690c361868b0c8bc7178c42a42d585aa0fa255fc1bb274a1f7a55ec12501da06ea55dc03100763eea55cc94d05e92ad604f80a7004d2ace1b18f7e956300fca17959b01da0f1a54ad42f2d0603ac076886c8deb1bd41748a94955317c4334492b86520d0487b438596ce24ac1c242338466363a552c3d118d5272e275872d13960eba550c3d116352a5e873911122323f0c2e090dc952b33441ed8b58950b4cdc6a54a7d86d60eba531c34b0e75251e069906086d3176c1b4894694bb05a47cf4a5b82d2559a52bc3a3074a1cb2523c0210192190c0cf4a41897a444251fd11d097e49c2396c72d09d528ce75089b6945b094c1d2824e913f35ac44f83ae83b307840ec81b494130a141d2839c940b46e480c926b23ca17049444a038b0e503a4efc5cb024a13ec077837693b3528c750844493af100406449cf8e1655a2148caf307a20f9c57a40c996862d5414840c7818e03221f0c3e113ed23ae475873b8e760eb234ac6951405019e0338316835f06bc0d480bc8b9700342e549cb8e0e3a8a322c645299526ee29595d0936f13ec1bb49ad802e3bca4d5c409275d269e29c8537165121164228d0107a2337a4c5c3d119c926064c583e707a2339a1c2cb670709190ea51831307920f1c32195a8927f2d4488b492b8a3e14e45b9490796f214845b948e999f655bc69a47078626528c99c41cf914a073a07cc0f90e0d0f8651383e1142910a621491ba917b4d440e248a5927e466c194922090b71c4c38d871f0d0d1fc645e831a8c8f191c74147b5889a11649634787a95a3cfa37bc8e90f0d1b96a708c848d6f06b43f84691836206ac2b0426584e209f48cb41498dca4a9489f84b7224d04b62fe8512809705242748149051204b402540838fda471a025c6b7135e052402589d705121a4437b937d0b1a162c0b086b7023608240d482650fda0a9c165831b16fa020c05e46f793ae0b3c35bc04b0d224d0c0d982890572199c42d92632486115492e469193ae012c0a482db0bcf179c33146578896445425c92788b4316841c9837b1989193e66a8d1e8beb4c1469545358a6a17d22d0ccb7070233fa29ac64f0dee) (q (ReplayFast.packedGroup 6 0x4e6c13f94e90902008439683af0b3e0b5a09cc6310bc1008609c81e9005208ec010829f02360b6c0c894e911c50a7e09c802103c60aac0528899004204e40f182ab014a023c0f493d9075238a438c84010e22100cab687cb0dda024460f88471711083e13f938a83b753144ee41398042083c09c81910602036c2bf419180423a1c78280c101861fea09cc1910042029409c88988337106c3668187868a0fd209cc187004251ac14585950086046c0cd81db0272238a0cdc021023604740cd862f03b72f24456419b804202945e34187890211dc0c3816302d20e8c010820f053e066c51180db10da0facab6855112f206149b882df262e05ea0cdc0210746083c0c880a101b621b42e3855129d22c6413f81c48323288c010418782d200840528a2281fb154c94640f78e861bb2034c2db149e1c94096402585b64eb4392838a80430084014823b09d2139407b82a309060334012806903b60a24442808f123603f49fe819081fb00a472f85ef15c621d41de8d9080d305a401280210f961c6438884e909ca1bc44eb86671e1a211c4a5402580421f2c014823b0802100c27484e509060334012828900d2023c116891b263e1f7c6b88ee51d6610743e48307161d01a64428020804b13942a9854b00421c4427480f702d2009416d8649077e01a2012c16903d200a411d94e90e3e1c8c2e881ed0e22078ca078285053e023c2a0822b045a03f425285830715008601280db041e008407b80a305b60274198819a80eb1e145f2873917c100960128074810f24045b14075859e03da012c025041e11dc0108f0501be03043878043265621da012c02100ea13941078f0501be1c3c9be897510e5008623b848301ee0094163931302c60b3c43680db01460b6c0b4807509be13a4272820f075a00845b283fb030e3e3c1c2808705bd008623b80f7058e4c4c167816302d2137c1b086f302f60084064819f1222063c254436182de120c07b82cf011e13942a58553031e1924394862106c1061e989854b0a0e26e42d2836b09d9009616d807509d20efc012818701b601d45d384770b164d9c07b82c302c621b4241816909ca17cc3de816f0586023c2a585530a0e24c432487290c4321c437a82e5022a2f5a2f9c17b02d2083c26f8075174e163430680f70586120c27285071262145c45586570add061e23b80f709060b2c989816900ea061a012c48301ee058c0b4807509be139410780cd004a023c06d886d174e0b0c2c6860d0be618843dec6f3148d188628a854b0aa6141c49886490f7a21c4394856910461fcc310475b829209ec1fb462188be188c0a486f48be749b4888926f24ca1d6c809402581ee083c78280df0596030423b9313012a13a403a83ad08ee4c4c26f84e50a96154c0128baf0c920e24150870b0b2223aa18cd08f24da49bc9328ad92025061e20d85f307e901d607b820f053e061c03a8319013a036c45c819a863303dc0c38075281e0304a10932b1e0a0a2c23b84e5063203dc23b881a830f03dc0b1829f112a061c2a094e904fe21b406d80a3013a0e8c0b4820f08ee13a4272952926260c7c31082a1031e152c1c282de8c43162c2cc86691655061e0b1889510da036c07b80a302d20a7c107847709ca005c0c3862101ea26242a58385090605ec43888c30dea32243118897122d230e9548623255522560b480f7053e225450182290089225607b84e508ee05a478282cf07460b2c98980950a96009425287490b062e52445d025252e428c9548ad92555211e78d84c31c0d1f7e5e78bb9163e521c5d247c992d22ec2283c5070a9517de0f1866715521bc42c586c70fbd0efea8b85830b7200cc00585990c7a093c53141918e221c64376855303220efa2f9c4c30add15de56b933c81ef13a407b8898877b14ac4614299807e2252123d651166d03de07b829905160a24020820f047600a4445813b03be091a14cc0f702c60e8c14c80412ada4e242c5858d09ca137c23b820f01b61fc41de888b01624d9c9d581e30e221c64012854b070a1bb43e48f0c89b72e0c61183e516650b7e8c0892b02f50a66142820f01ee0e8c0b480db29a2094c2c980330fe2071207bc4e91132083c06f888501ee59042f985910b1616642fb884707460a6426d857705bd211e107939b17e90a6610780df01ee59042c58599018219cc14c80c51e0a0e8c4358285265a003c26f82b72756152c43b40f789ca03da2f8c5f10b0505b6b268c3e81ef137c10780df018a03049cd8f0501ee05b41458043288e4cac2c58ba9063321cc43b40f7841e037c06280c102d20e8c07b827f06f23c1444284830632160c333863b0be21ba443b43199e0a23441c48847062e0c6400789c0908f211c43b48d19e0a03341e388d711a2152c27f8b9491a3024437988a31712234450248d79e0a0f1c04880cd17d21ef440788d7162a4ec25f4cb8317564f242618a9681ef0e8c10780df01863c1414282530b22164c0198ba9038a0c6407b884711c3228c0bd44ed8dd21b9c27640898112110a462c8d111c1099613288c48067162401948478e9a211a42dc85b09ad2f7631e80f6847303cc11c4bdba4461ed483d4bd986664a425ebc34f122a0b921b0c34f06c20b92557caaf17a64ac42d792ae97a7169c2d492b2949b0cb47fe49a3a07609848e849938e2252024c1c99322e9) (ReplayFast.packedGroup 6 0x1acc330865f011a1b1c36186e709fa0dc4122836d0b9655f49fe8933014e16721b8c681136a4c4405a436d837a361c5d382c6811b1cfc34086b30cbe19849b1840305b61bc4072853b0b361d641b885a528ba02345518465002e0b2c0528690811b0db404680a7013e24ca046c2db011a0b34021897e86e31a044da80b506e225fc3ab804318c20cd4366463180960182317c2db056625fa310c63d1292559a304c6f3035e4c1c5d945f7936e0eba2f9c70b0dc117c6201952f11a6012a2f6d16b089645c21b4c36910fd1736a2a87232b26185414582cf036206ac472804a8b3b06f41668abf054208242e5454788fe039a143c6a30c5108562d98792806700cc2dc821481cf11cc271874301ce15e42a38287047600a42ce81b90de617dc55485b9058d16ee48b8b8d224a113c890459d8902415a21cd0f3089643c2143c4e50e86151c2718481050e0ebc1d98403050a17c43794287851201820ddc3af0b3a0eca0a9c3010179039e3a180e702a64d8ca8d415382a61d0c2a388f70ce223dc0a985790e86151c0dd899328ae06044bb4153887216ec04f81a7007e138c0a982db0af21d0c2a395d913261bcc378945700660e8436384fd2afa16e449982870bb636aa143c287263e24822ddc4e308720b6c3a185470de61bc401984fd0b2b16e416741e380860b320a9c54702a61abc37941538af21d0c2a38153037657644c986f30de251dc1d086c70b065a420a9c7430a8e078c0d395d90de60e840a94439890210e224dc88500d110e621c8169137627ba233c0eb10d910e621c847f09020a2c4344439aac6039e2a386f28177039c01685c30e961ffc304878b1e3e126c21c80bb08cd0f8e1f283e308f1154629e853318a514462c68589135a3b0220ad3512a0652ba01ac4150069141e03b950920ad087e11d8029043e25b223cc47913f113b6098837f14f511e62418246839b19d435c848b29ea202c4068815106207349c1442f84022d5c0ab4073804206cc54a40238042036c039886c802300440118124881b17342a543e1982e37ac6eb425b8cfe1d920e9c48304b6074c512425b8906286c241825b0726285a12dc48308fe2884a838a170bda50c456383d107ca20845138a1513ee1fd43a0825b26c6185c5088a1f1b3e28620e9c48303a6137450e41d388fe120c0e98a2514420f8451387410c52285c30b8a112862286441087f5289610b42178a1f0ef6265c4fb43e18906074c5128a210f02285a0e9c4c90fda120c3a286290c2e284450c83e1144e074c23f8a210e5e2b342b48825104220343fa944b1b3e10b450f8f3f09120e2433c8a132782285cb0e89e083a7074c1f0c7450c52184c2cb87ed0c15074e24189f70e8a18a430b8a1914221fb4513847f144235a40e98823085a4da42a9842f143e14449ef816f08f20f842298e0e877f00bc4f84221823a046c11080270b8e22da120d37913450316476827b04c63f92058c481004213aa034c3bf074a02c407f8379004213b403480c509c6103441586f30a8a1b0c36385150b961114241809109ba1b34407824107a20b7c18c9635180110361df83a509da01a406284e3081a082c35886a90a921d3406f809103d2307c366440d89da03140edc20b1e0a06ea062c4ed041602c401080db029e2daa034c4ed077e0e940588021014a4f9c78280c1018a141c77182cb14ce0b3c9898043081a548c0ed806905421524361882a8a0f138c1df44ed8162136e0108122877f02c401085cb1ac612041df827f00861ec4010872c877f12041df80b10042048c10585cb09b63c149cd8285012206ec46485bb0042120c1d792fb06d609140ed84ed0a8a110443086cc89db1d1c60f87c30d99136e1df939b1e0a02c401082cf25c60b2c021822b0246172ca919567041606ec4b0806909b615244e7802489b7082c782857303751296072836b100511ee34c837687f7029409143bf85b602c401f802101b6037454a8073017a026c27d83ae86c3195469b4319812230a4ad68c4e847316242c68eee81630c6435883a506c2037406d80b1090611dc11c81c4863302c418c43bd97fe30bc1748c5686c31204058828525c6024418c83a51e0a3b4c1bc86b1033622f426d4319850a008497d81c4853f188c81a42478122091c598429b950a34620c8c59d0a8102c60c8804104fe0a7c3798361265a162c2c680b108f64d9c14d8b39151605fc256819f06310a6e37988e0816301040588b3903060a6a058c0cd0162228c03f890514090d86379827f019a02941618a47140a1204482429f832209fc14f83610ae601046ab886d265a163406e80db043a154c2a4809b09f61fc4527829b8536120c066809102da0b7c60f8111152d0d860529520853f15cc0c8804106c24cb42c680db01ba355c13f858b17364e9c28b886d0256145410e83790042120c066829f14ae20ac39f86c50336026c27a809102da0b7c1208111152e1a0c46d43618ae6064416180a504fe00842a5836529461cfc14f4319890605b2180c4d50c190b7e04880210906571a16bc411009e1d720c8cf051da6064214fc57305ad05b6048816c83d30bcc5d4419b8ae60d920c8c27f090211dc0c8819b0d620d9437988a3120a4a2418c893f2032178c8dc419b804209fc4e593130335064623b848105964c4c0c886b106ca02520c8c2cb0452))) (q (ReplayFast.packedGroup 6 0x20f41618769035a069c030822b05b601cc01f81e7039e0de413f81e3034a049400b8561084611b423d8211075e04c4149c4e302e22a620e7c1e700c200fc04f822b05b601cc03181a5039e03dc33388b116d624cc35586c115f625dc490428391ea018408d816903ba0a220e7c5cd15f62a8c58d40f78e161c4c38d812e81cf06cc253407385060a9c0e7807301ce1c6420080f7034a108c064865b1e35039e26d8073854e0a0c0d9808f06ca17bc11684510b82039c6f88029080201cc757809105a20edc14980a517d91706047822d05061702073c451054e073c073808f06ca17bc6f8822d00521b641968e950122069416880a517fd11460d987cb050600a478d8d771e1a12f42f18f1286cb0d9420194f7039d0d9614184010806089447f41cf839e06cc141871106c90a6e0108120839f0a0c14d8451011e08b40e7429b8e220a0c38c86ef054e17242f883190536029429e8b768be30a9c38882830e321bbc298852b1a75172654c853103491146047822d054e0a0c38c87110dde114454c81a50a6217067ca8ec7065a3c32228cdf1011e08b414180cd08a21f2c01485c91d9a3a542e08d6c8b931f2c38c87110dde17c42e486d90db63e922f8c0291d323c4c2e08d768b9317241968eae8b9300a420082d1076e31da228c7cb005237c475282d1019a3e2c2288d90894f386ca95428385064ff4014823b2a5e0a221fdc0290802100c10883fb05a23aac74a8ea90c460c1c66c82e7094d0fee201821100520a4c1838d6d1d9e3b342d386230f310a4e2008c7325e231a2001c839107e1e842e4829300060192141c28307f6018414187190e2217c21fdc28300420fec1664283aa5e0a0c01445eda7be510ca0045cd93d648d491786d524650b5e208804f0eaa20fc2e1827b1b660b5a1e3c9b706ee028c9cd40d9878e51fc18884f3048a03622dec0430b72559c27494be8b6b11849b3459d804201a41d9458180d20a2a13cc90904f209dc80d45778e7e240a2afc02102ce05844d8450b90f22a7a264c4c30b6910ae912842b00e645949128091242e0f5c80044b5809e261a14cc16705310f5e2d68275131d01462d680512b110efe2d68275009e0efa039d215241a489c1eb9201066e01cc87e442b8c46489a1ebd215244e0f5c039ced50f461154225907f24424874039815a87af48349129215085643f480092271daa0f5c241802100d24e2c052827b0c461dc21ebd2270b6210ac80083d704fe46ac31187990d120b448ea43d780822e9c024938b0b1609ec22a844b244248740408e9113b24d7c0558a8f11ee0f5a215d2270f4641fa1f9c4ff12990f4e0108483047d0db62f585e923e50b3644c95f684cb0fcc1f38b1c84672b448e941e38a8e06cc37986af0b0255fc396418192ee00742af408d84fe0eca031c2db011a060403189af210a151437386e90eda0c0c16685b9123204be072800928ee06fa031c063030202341518547014a027c1b69457132624840f18461046616e45d3812f247e401491b85c31e3e4ccc716412f84aa24ec22a92592016491c311812e846708cc22a9259201609948b6941b248d08ce91f9005246e08cc8b4436d8a8e02940468181013e029c16d82a30a8a1b9c37481ab03620f4c3e5923f200a0db42759477099213d491b857707d6170c027842b10fa1fbc0258797090e363c237803322d10f4e2a38181014a02342a286e703660f4c0d881ab0dd2027c053806305b60a8c2258ee9249e401c1b684eb28ee132427a92450aee0fac2e1804f085621f43f7804b0f2e121c6c7846f006617b21b6c6610cbe002429d836c87a7023c3ba935f0b22162ca3b86a5043e00247148289174d018e0c0808d00c63bdc92089cd210a151437386e90eda0c0c1668009074251b2031c08d014a403c92081810a8e018c2e6828b00c1018e92f827b011e24ec15185b90d122e9c0319249025f170c027889310721d2c78f842b08c21324243860309d5018e8ef827b0062187c312848708c22a649248189009e3c7c3f7874b0f4e1d8c3ed8063083e0bac41d812e871723dc22241e3890e07ac221418183c6029451181e3014a4d742a385f312b6082c0c084b5071651bc9a89523277a53142ce438b83ce4f9a0f1c5470be6256c275838b0e821c4437993fb05b616f4a3781d703ce0acc0a2862f03020f4c0f1850a8b7b023425a9351298a16f41338657937a4d8488745bda6ba1bcc2e581b32a464ef42cec0430b7912d62a385f312b613ac9ae857687171bb436386c3096a0e2a1a5c34b090d0e2e9fd86290b3a02342a3806127f618a42f9895b0de6145416d8ee307161eb454f883d15320914ad8842e8b3b1bb436186c7011a151c25a93fb0c521bcc28a87ad107a0844b1a8a98896b082c05288b50303172c8e6408d811a4c7439f81810dc50db62cd84868303023498e865f0cc206042c886c3164e1cfc378837d0c0608fc1b682cb0eda1b341908bdb0c46486c83e844d24250606046931d06fa180c0c0836d814a2bea0c0c08d263a0df430184b50302172c1b644b5811a4c74165837d0c060a84a6281830f3e0db67698afa81c71b941c9839115c902362a3808d09d64cf407185450969038e046858f0a8e13ac3bc82450d162db499e82db0de651dc31e84f30b720db4a2e80e30b3d0db60468547125d023616d873f0d02) (q (ReplayFast.packedGroup 6 0x104a8b834504650c76014825704aa4e5c13d8261008246ec8e882372a2e01242c5858d04660cb48d4846708aa4d9c9af8aed08da528c28b8ce9063914ee31e86650a2314eca84440384fe144411b42a58b3e090c1524401805200fc0f8802101b6049409181ad029d0fee88882b185623f0a1fcd43d1072001e3d0932f000d0cce16d84f305421b2c5b342b18666433c88d85b10562446422c8623208a1154344911721ce0fe44ed90dd054e09fc1aa43f985620fe4144863087f300a416d82b10666433c88d8459208a115488b844b222a010404080ab035606c4153835507f2091427d881108da1a421fcd11b22320ac422a911708b24114153844b222a188c12991130b2216d41b84355974e16241274333812244641128ae92236363c70c9112856303347e19111223200c488d87c722250abe15891f7055e4322184c3f907fe31ea152c297052a255a116c467233907d60148069051101ce2bd88410f2e133c6c7830880df08241d5404d83ea1e9440440298e461c44152808f0baa08b431483fb054a01cc39187110cba0d54314802904c61f2c2008403019a008405283af0d1e01346cd806f1aed01ce39187110cba0a9404780731c520d54314822d0052098c3e5840320ae55b40668021075e1a3c0268d6d1aba0ccc6d043558db60a940478073045a17543918711080618a410885a900523b641aa8eb68db70a940478073045a175432e8483004216a42018ed91e2a188c11f43e18cee2b0a152c401054a55541f087ca854b1f2c1528db508b23aaa152c02905a21b6c3e58dc51aee034c15246db8122100416593768cbb1f2c6188f13011e01cc1168e2506563b322d4c5a91bfa0cac74a45d5811e01cc40c45a980520b442d48e0306563aca2d4c0290806101419b8c5d06aa37fa285c50b00424c7209cd31d0042530a026c04d006216ac2e28138806b212441b88430b5218b401a85d50cb91b6637386e903c91b065d382ca8d6f009c01080a52ab10b06241802115810ac615882c120ed0fde81584591f720fdc6d0844b081e40ba356c8d527911aa66438bc505c629e234ccec3203d0a9615280288d071b648a2418189fe0c0c0c0441197fe0b9c51e405b8822016a33ccfcd1ffe0ccc81f466d90522b3a312c10907ca0d422f8c36329f517260778071024a55f43e780c712910486090844b08a6119c852457f8d5a1d1a233c12108961f2c2bf829b08ce449c1a0926c88cf06cc233952a8aff0484225844f25510a6e090844b089e4aa409084530896461c85287cb008215fc89381b303e2119c14d457f8242112c936857f0b9117be2dc95648b9b1514189457fa4da0d1419592b10afe48422e4c337247d048609087b5216517062ba86e90aa5048694e8455258249f409091370b9249f419b85c1249d17261a0918e8b830d1419592c9243215fe2dc957682433da401f81b30afe0484233c0ed08ce386a2bfc1b3007e3da42af4019802a006214cc0730afd07b6039829883d307b40f4456780e61ada0fcc52d03f10f3e2d58bd28317062c1e741899742159c0c444b380a60aea209c41316f502a601f80a9035a01cc25945ad840e159c09e8021165d0386070889e8b0b28241454561960a0a2a1b3c71b06cd146e16d8a32802300444ef41ef85b607ba26dc4011195006600c8832895b1cbc28d43f185b60fc2253c0731529004e00986ea83f30804a1b41f583ea07dc0fc89e8891b008403483aa88f72f144af8be684cb09945e283e5165111be14283b288a327f43d8440f9d2213fc2cc8b7f095a33a407a4219a256453422a91470ae63f3c898914b229a44ac10c83658062188c3e3897106e108667e7914d0432414c8a58ad92261086610c913b229a112c8954219a29a0d9486d84830d1243ac2f582190102452c2d38fcf04f6187c895840f006211548a3913111260dc42e18839107e11843c5874b0fc61104a93841f09fe12348a04365a29602441b28fce87af00f42d6809104de2de21b8c5ab04f6236478f43658c3e0f5c8984067a6a21d24505806686bf2b9c17389f4854f08ec014953100a601541f5428389ea216a0f8c027127207c40b48b6a83e307c40d681a7004e4e2c16d80730512176c14189a90aa90a0e01389ba83e3009c05741cf83661bca06cc321067210aa013c0d903e2009c039803f039e012a128c073007e0a240e7cb590abd009eb41809f035a069c0f8802700e600fca838933039e2e9c025858904a1073e013803f03e25a0c04f950712660a0c0d681a7036601cc98e828903ba03c40e7814e85075a0c04f81ad034e07c4013803f0e8a541c63a862912664ff41af828883e305a4b4181ad034e05a4a8387ed05b601cc01f8b6b06b2358c07580e70e8a0394237856081cf0ebc1d9827f13bd009e16182db00e600fc07781f10fda29fc0af816501ce118c2c28027299654c20f8c0ef00e600fc14181f10abd0a0e077939903e3077402540e7807e057c039816505860e8c14140d981ce07c406c4283968a26c20f8c03f14b5036607380ef00c208ac16182db00e600fc0f8816102ce118c2af81a7168a036420b831c83e303bc161939900c606cc5a281dd06e238d458d81f081b30f3406c86cb0cd907c637985cd0349065ea2b9593032d078e5b08aff1401073e490846d03e1039e0738073007e23d40d6828306b2) (ReplayFast.packedGroup 6 0x132221dc01f07e70bd46be43b7806e37b422a8de085eb364c22a8d9c803f05e41f98f3b076e007c77f86d705b6102470685730aba15642ad855701220bd4052809f014e10ec6948d451a8213d469c83eb0976031c2508f2a887715642ab85451526343404182ff1a850bd62ac855718961514629401f87e60edc2048e0d003e0104724834702f101ae1a38e48803f15cc2a585530d8a1b4c1f983b702f23cec2d7855d0ab2157c79385e90a0201ac00a801f00f610ec48f87e71086135405782a30c0a187c9fd82f489ab156c2ab80dd0baa027426a8091188914062b9854b07e60edc2048e0d02f2155c05580dd01b615d425d8f2b0a02054c24f847716e915d624188e88abf0fcc1db84091c1a15cc0bc855d0aae020420780ab1e5611dc25d8d2087e70edc1f98409807e06cc2af84a687e70edc0bc840913ce15d40bc840913ce15cc30483f3081e38721f9c4c309920fcc39287da8c1305e4204872309861822392c74b084e3632391ce2b0896385a304c1790e46119c7ce45758ae605e47098f4b1eb6130c1f9844b1e8d1026018803b1abd0ede01b8dcd076e36a401b803b02f2130c6e987231bcd0fce2ac855709fe34ba1dbc037076e37740bc84b713421d4c3f080371bce21546ac43b7806e0edc3048dd8876f00dc6e385590aae13fc1f987c51cd20c0c6db86431b7610241db857519c5182601b844b1bd900de01b8f3b1e423cd456c8d7c806f1cb43928179089a00dc22c8f6f1eb61c8c26184bd1c563e4407884ff0ae625cc5bf85490a961354304472d88b23e72392c179006e279c22c8f808e47006c377d341133d09ce1398d6504fa3982139c27304e23662365c4bd098638822d9c767177e0b8c64041799f4e05e473585b31be63d0422586cb1ee516ce22c8f40884f15742ad899482f33d046d185b302f23d82136c09104da089a0bcc091007a15742ad826d009e089c0bc842687af188c1eb46cb9b4611547cb80410b62020436580ab019a3d8401887c71f451b2e01881b30432103c7c384b913321d4c708469b80821bba316c6bb15b90c7e1be8aa30b1d0a6e14d959080ab0154121831e8baf005411044d198a64d6c61744919282095e24880bb0846095c05d84230bae326463d84d12c3a2b7a268c4e9092331ec24884d10baf11fc64944d18176250424884d128760f9c02e94551931134664b839318f5124605d8422828305042a040bb8176120c2b7435d94c22c2a14fc39106f62baa0d0c29f206d02ee05d81a1092231ec241816d00422b7c0ff8c95072256dc3ea88292b921a6c3b58b4106ba34ea248cc7b090605b40108aa507ca0f9c5a08d3b041602949f894c51f3e0b3a1aec35d192106862718c92817702ec2408c92817712440108adf18f6325c1cf81ff09063254a1d950f02da188c02e882510b202ec034864b158619bc37e89d11a762a9436395c901ca2d04374820b014a4e9205dcc7b00422b7c64b839f00ba120c0b680cd1286251464a82550176323ca1d81a11d1e0a2c1448aa518be08ac11482430e2e091499e89c503dd12460108adf18f6325c1cf8483192a1204649943b2a1e254423b85ff024234ec45d8aa482eb039436286ca81bf00841ac803f01bd040e1ed81748177080409986750e66574c2689429104a208402788590fea04cc33a820109a2124439994df02061dbca14862d0bae00b405d954483030d3c61981d2805300a40c0440f8052103a07bc02901ed1c7e01495e286b300a41ac4581805216022cec0290b39065e01481968abf00a42af4033805200ca097c029025d0da60148368804700a40114069805201a238cc0290f05129601484a4844300a4110430180520c02388c02916311bd601488e4863f00a418f46ef805226c2376c029135506be01481ae8d2b00a434a4585805216122dbc0290b6d1a46014869087d700a41f546eb80522692372c02912ed03ce01480f28dc300a44b5460d80521832255c02909550bce01482f28db700a44b246cb805225ea1a9c02906a51a1e01486868d6f00a4440436780520d9a332c02910d90afe01482be8cbb00a443e42f180520bc22edc0290bb5002601480088ac700a42b1450d8052143224cc0290931118e0148462881300a420443a180520e821cec02907390cc60148330851f00a414740f5805203d22eac02910c907ae01481ea8b6b00a496f414f8052053a072c02901c902f601480bc82a700a40a9429d80fe35ac14e45a9822a167e32c82188a2f0f6c1fd445d8052117415040cb8052358c0658358865b0cac1968218857b00a415e448d8052123218ec02904121eea131c6130c15098602e945484af1fb430186af10550906007830f126508ce0f28288846357bc7e540c5868a498201ac231006a031422c93948463031401a827b04c211648e84035818a095c12a803504620c7413182411f56130c020951704650c7611880c5006a095c12a8fb50082545c119840109863f2a118c31d018b031413d82612389031681382631fcd00d612b8255063a031401a82411f6a3f2c9fe823304621adc5264241818a095c12a82631f563ef41188027009209042418021014a188c5588870806b0c74048825704aa145c1318fab008201245d382412a2e3f842c586230896115411985eb12de3fa457686d7006a02046a98fea8a2f0c7412b82551f6a))))) (q (q (q (ReplayFast.packedGroup 6 0x39e06f873f05b6039c77193fb10561b0c0bf827f137d05fe7769691059d039e04d8506804b17cc0e780df05b6059477182cf05961bcc02181a902d229742e580e70e7e00920b2c09b0106415a0afc38f09d21bda06fc09b0106018205ec13b0639028603488988137059437982db02ca00841058a8102be036c04d80a101be13ec05e817f0b8e564ca2b8465136e24cc124821f0375037e0af80a52ada059410580db01be069c39f81c7030a19c42dd9181068205ea0e3c15f01b6082c0b280df0371069e0109477075e4c74a99892082cb057c06d809b014200842a383eb05b613d4275854702be028416d809b01b60fac27a84fb041602940d581650dce55b401081a707561dfc17841a7aada0a2c1664165804212342f9895b09d5057e0108a2303b6151474380c102be018c16782cb0086559ca6282a10b1608dc24d86e128ed057e5bf80c311324e6c010807702be010ca23956303ea559c2c485f30b69057e3668c6117760cd437486e7210a1294142414f81b607c209aca41147d040651b80e989060c62035c15f02ca0a6200fc36311a500160028f21000a3d5c074801f02023d44204806a8203001422a8f5a80d7384c0358f4b081e3d1c2258f5a81d300146c1406b8972267442a403781e200fc010957505b6069c0d688e30b0e051405e4019807e03c4a0581dd0159001600280191f023634213874b1072536c7be4019826a03a401b80190c76007c33486af1dea01ac6cc87ef00621d8c0a795190202052c713803f2a45053e00f8255174e09ca074c037003218ec2d585c3133e1d2c41c866901d21a3c35785e104e638fcac58d7281d3007c00c8669174e1a3c12a85e0806f00dc00f8f9d08ce11542078f8c806f00642dc858b0c76007c4cf874b0fb603a473286c9029e3dbc040935f26ce00dc284846d097e054c71580dd035a502a0a7c01f08923e442048f17068238aa074c0190b72007c2258455006e3d9472984091e0e0d0470b4037933e1d2c41c87db0fde1d8c2e180190b72007c38181c703a21bec2078e5b007a1b2417a958b04ea28aca8c4005800a00640748e0d1dfe00dc75e863d00320d0419b8e490b063b82074c0050912007c204814f01d220043f484271af9053e07f80190ab2156c2ab8ebd0f3e03bcabf8ea3029e540c2728d3e829f007c5b58e0c800b001425884b90912053c01bc03701d1053e0a783b70446109c3a585c3107238b47154223803e00642ae85590ab600fc2048ec904461e7c077957f07e63a8ca8180c71a450ede00f8e2708123e320a7c01f1abe10246c94005800a1f6c3a5806a800b15642ad8037092e1254002857d083d00de40087e900d5007e00f85730875007e2ac8557089e00dc5b9855d1a4e007c23b83b6806f007c0a784590876113424f84ff1c563d6c52480371f39113e22681bd089e11340a7801f003215642ad8557094234fc22c849f1c5611ac2a486e70dd234bc07284d31491128624f8545089e11d428a801f029e13fc22c844d029e006432587050dfe1bec2ab8e2b1eb6292401b8d351a72189c42686dc889f11340a7801f0aba15642ab8d27093e116421d84ff1a422924715444d829e007c227844c893f053c00f844d889a11647b7449d9ad6110a227c43b00322cf4227814f003e11647ad8f811da203a440087e9084e3672227c01f003215642ad855704461e7c31e957f08762cf42e4800d0a06113c235847308ee3a8c69f8a8d01262dc42a284578012199a227c50508864c4ca20443b829e007c22c84571f210fce3108070876f024c54942718a0600220bcc4730a8611020a7cf21026b3cd44cf874b1072170c6be8e2d1e7501ae4cf84271b31007e6e6801f1b5200646e98d590062109c3f7876300d6052c0b495191b82095413893fd1b5d01ae6f380191bda11546f08dd31ab2109c3f587530ae616c400f8da900d6377409a84eb1d461e7c6dd80e98c6a03a424e41358032156c34786af0ea2370200fcde7003e37846e98dcd097e00da00fcdcd003e12e46ee806b8ae6006431d8ded089637645ad84ff2a7600742a484d30dd21b9200fc01f1ab100de3778dd4803f374c6e684270e961f6c6ea8de6803702ac0af816508c5006601b8179003e006400d806b1b9a3cbc2608e0d03e227b4724406b8036006400f803702f212f436583f31bc1006e00c801f00d60edc00d81f1026a053c22a89f302f1053e00f806b076e006400d81f1026a053c0bc401b803e01ac21d81790942006a09ace5b08aa399200dc01b1c4101ae00c801f006e05e42ac85571b9a3cec79786d5089e3c9c040849f103a14fc0c9813501563834020806a893f1d2c21d84271e410fce0f88e5b029f0d0c787401b88aa38aa00cc01f07e6007c25d801b006e37340488e0d01b603740a78f3b02f23cbc36a80210ab60b6c38c81a727ce238c37985db0032312200dc021006e05e42ad849f003612f425b86cb1bc23ddc01f80dd01b60b6caba80f5034e4f9c47186f301223c3c2ed80190dae312200dc03102f211547a884272682006a24fce2b006e37b404881791f2212f401f80db01ba00842ac855b09aa3e04aba81a727ce054c61d849f187113564ff8178897712ec19f8178897710ec241801f02f212ec79d8f2f1dc213040348f350c4609ec5e844bb82f212862508f5b08aa3d42250c4272682) (ReplayFast.packedGroup 6 0x536c88142738b62107c13982192202116422584552086441488480810a061dd4004857322063f04885862306ca0dc4a2a8461093909ce3259101080e0f7c22c844b2086103c882425d8cb6086212bc9d10dfa1082128c4e31851093e2cb824d006908c657a823083ab30d4565839f1841057e23f84ea81530b6c1bc815f0152075423f95070fda093c5b6828b045608a42e3892f29960a941e5424f81524c7210dc39919e507560548b4282ff15cc7ac40a982be0de4a838011015207545b6821b0b960b3c114817e84370de40af81d5015231d416d8011001a0a2c115853b12fe2a8a0eac37902be0a241bc8c75001a0b6c3a286290c26057c3f6828b015208ac29d801105de005410d81d516f9086e3a286290c260bbc02994c10152004410d81e588ba0b2a054c7450c520de463a815f03ca0a2c2dc932d01520a220f2c37918ea0b6c008815f001a079429d8aa30516511c4bf41e586f2057caff8c7482bf0de4006858f2a0e165c63a801106fa28ec31e88b1059e02440af41df8dce1ba407241a78b661c8451041458db22b820a0c0431162003409341298a1e04a457085fc826f1e5414f82e9113902a600582ee80e74e6c0a28140804f2d64054401185ea01cc00884832a121c5430986150c2e223c01384e908fe182c2b081a70aa61a2434d81df079a0792013c073002254242b080112a12185c013848305b601cc04f80a7170e137444787150e8a1a240f8822b0ba6532c12783a90d5e09fc1a681b104a2067c38e8136849f54241dc8a3480e7004424195312a12185c013888f0e2a005c039868903e2532c12e8289074a0ea43578317026f093c1fd81370d322eac13982570bc60b448f3427397560fec26188ab08964a02127c291108a0cb4088824e84bb07c4447827f054e24840bd81dd866e16ea039c01109061ddca9895090c2e223c30982a3002e0954347861f050a0a2c1638243054e0774357896309ce4d440cf918100e60ab423392ae8337260457785190a62262a008c7450906165ca8386290c2e223c00886b30d1a012c351846914760a9c31e88b1121a2482008c6af0b2e120c0089531145a00d400d87450c52185c44787ed05b611fc274825d0d1201049fd80ab033601f417b83cd04e5097624187450c5211fc35782f50b2e0044a988a2d006a185c44782a30d1e187c9fd855316764604039846725ad00463a286290c2e223c3f6950705ea120c16d809f014e137400894011e7e06140d8838906d213a414c401185ea1abc26e800d0e8a18a430b888f2a0e165c24182db08fe13a42a483ab0022005c6b184a916a100460068549014e027c5168ab5006a26dc008830f04ba1c740cf42f58e8a247215fcfcb1f8a25f47dd406b80f601ac2e54299936e0eaa139c5530a4616ec088825c84a321140bd424f887243ea00dc03f00365a0a124c00d015d068e01781a284472834299853d1539084e45181eda9960f620f2c0c902f502a60b0816708c60b6c0f680a900a6155202ac05300a9076e68b82e71535074657f967a839b248c17c8b6e838f071c58e83db1759071e1f28aa083770084abb86610b7206ce97d846e834f15e4109418183ca093a002c005039905960029510829f001441a40df800a20ba006c02728aa003204dc28b050a0bc453e400d8136003482b402780ee00360068025804a0a2c04d80272b265154030402785b6009416780a7001a018c06884f907d606cc3874025801a018c01282db004e4ff42f34027801a018c012809b05b6009c39f85e728ee07c406f4027801a018c104802501360b6c9b180270bce07c42de82cb129a025437381a90cba037c9e09476804f0a24006c025029e160c0068027004a1ba432f805d074100360a780250b72009c37386e90136545c5d3800d059605940d38669297e0e84a62946082cb1ba416d8180829f009401386e901360b6c0b2814f0b1206062c985d300c1053e01382c7004a1b9c0d3802702ca026c0a78035004a0de4325854700c20604a8381d30e760eb449182050b9a1a84751847c834f1b843054165850a053e01382cf036206ac01286e70dd2026c36c82a7049e12942c2805c804f0094013814f059e0b1c0dd81a725f653140b241a7804e00940a782c7038e069a0ddc2cf058e564ca2a809b0a8e08245ac81170372061455c414f8b7209fcaa18ba70379009e0e3959328aa026c16d8061004e0a1411484f9029e015c18e414fa606053c08b4027ab26515404d8061050a071cac99455004a026c16d85b903760b2c01381d10e7e065c9b187ad0b2211142dd41d181360b6c0129457038e564ca2a8061045251b431e865f0bed06ee04d959328aa018411481bb038f027c36f809483770b0c04a81bd0bf2548c1c541a78e7e1b84a2882a082cb51dc6c340df804a0b3c16585bd298a0a842eb82ca804b037c0b2802500c60b6c0d382510bcd069e0b280830136108c01285f312b62a7c32c86f305961db420d417f8f6224ca073c209277e06da012c6f302fe00940e285cd010605fc073802501362a7c2118659077608641a093c882ff020c06f827f01ce00941bc809b05b6151c24381a71dc64d7411486f327f617cc0dd8689013e06c40d585d109fa071c063846d0bf613cc251817e838f09fc46382be83770b2c0ec8ab8834f026c82b417f953e2a642118ad51959)) (q (ReplayFast.packedGroup 6 0x2001c66707ca2314946400189d2139400680530512009c333811d00420b6c26f800300aa00046808a791a16196404b8cd5048602f42aa80850835025e10286a08003008400680530002199c04b80d51511025e1c9926280ab199c69c8a9d039619640cc4003801a014c26f86670caa000c7fc820709ca003402987af02c20004144823b0236047416d8c811a0a19d402a8243017a171c2aa8221018e02146788611012e219c4578d0d0f0e52b417683890b321634450409799020ffc06f81650d72335c68686d125de0ada02ac67504be32f4a3e96108007014c32a802109ca0034144823b0002137c3d78851035214b40018a6f0cea015452994c328fa025a02ac02114860ffc08d811d05b6090c05e85c70aaa0884063808514d6184402a86dd1096053a02ac6b50d721aec538805514bd000e272800d0512000402984df10a206a429686550f5e199c08d811d01fe0b6c1028383152223ec41286fd0d6a201c42c869d098a0c84244842b00060c3c1d594cb017a15543168085031906a6272800d00a61ebc144811b023a008416d8269061202ec67b8a6d0b4219d41028243017a171c2aa8221018e0214676889b0c22208406f84ad02ca1ad467c8cd100ab0bb497786d080a700840298475153d014e144802702c2082402a80530bb606bc0c288e70129015614480270042088416584f68007082402a82208003000c0008289001a199c01381a903da081e27280211a6e33ec54184df0be906a61448027000600040068667040e09a40d486d70daa4d6a134c02114da33fc102865509be1a8467b4207804e07b632d81a9a49640449308ad92119000e000800d09ca008400181a91a0229e468c84df0cb208143508d0a8353000c0008289001a199c2728021035234e454e8659004e06620d4c00d00020a240d48207004e0474104802100a60aec0d283f10a2a4d6c16587ed03d9081e0b08289004e00040d789ae8353003401084750349000e0068021086d0006144800d0cce047401082db0352090c0138555017a02140008003086e196420d41cb9a320e4c6a640039a7a0e4c680400180420b6c14481a90486155408e80bd010a0884013800d0cce03fc2728001000609a40e582af08b2081c57982dd19fd081e103820514ed0b7605d82e7150d0abe32d9633150e0b9c67f41cb8caa0b6c1218555023a02f404280270835000e272800300420c9c00682890352009c121822105b6155408e80bd010a000433380d308a640ba001c65b110e0e4c69b40018cce1394000841b0cb60d82000c66704aa1394010814b04d2000c0e5865b215e431c7dc85c30b4e188c00041cb950e0e4c53640038cce03fc10281cb0176000c173865519fd000e1b690af218e3ee42d3804f20ee0bac449909b055e21141da80028397196c29690b7089620120d4c289001a199c27280212986168412f844f0396009c16e8c0f041210840d485db04420b2a227c64f06f60e4c66644218cb625721f7c8390bb909a639e8934815b11fc2418041015a01ec16d82690eee171c03b8f2d001a02448c880110fda18a439484f707de10840f6850d077a02440c48571104a208c42c884b287630bc46f884e8843532c1ec922c87df303c05e88f28493120c12443a582461e241fd83e3145e0fbc50043398b1a0e9214fc2df084109b63678726842f0b7c14f40278042009a02dc21700b5090619c865683471b3c227402f805e09b201ec03d0345079e00e824083af079c0eb441184aa0b3205dc0bb09210016290800480670874019440985b627121dec091141d0c06342851a804700fc01141d783ae0c021d5c30f07562db21d2c5990c7a22820cec19d074907263978c1a833b120c3294157904a208c3b9936902ae07240ce43a597ca2f0c1748b9c87031e340b8845085630124a51412d8b220bcc096425186760cd415841cb83960e4c63241cb98ba0e046424171808605c2098c043026205c601f82ce82b302441de413180ee010c01f80ff08ba118c0b483df291a00340ac81312a121082098c077059a0e941bc813102e2542420441718e6202441f381cb129d04c60488c03184630bc098817104a105660068379012206cc1f29057053e249427b842b082228bc617872b08fe283c5f8852d02b20ca44a34411801a0244205841088c711741668043007e008478280690246082c0068ae10b0a199a22ec2cd00860a2a227c29707911136091800d168d10ee26f84dd076510e66158483145d109e0488f5c88430244a3d8ad2881302445a7429b810e09ec14d43f3814a0b3a1f2cc592751050698985f90d2903c6078863b02810f7e0b48123001a37421edc127024a00345b2432587b60f7c918833b064a233c8bd43df86560cdc1a091fd1c6a45ba1edc27307f60cd419090d71c6a43e205ac0b506f90f36091879504e50f162d680cf16bd0ede0918272875b199c12e43ab8e161c4c38d94cb09310ce619c833704310c361868b0d05d22be2186c0bb06190e662339148871f00f455d4039807600e47ec438bab562ff21b8c18100690da616d891f1e7e54c21a6c423153e1eb42cf431b82424b5a187c3170c8a0c6a17bcacd17c614dc5e742f586820d0c10c42ef903e0eca09fc13f17690a961fd86d70d050a7e04889e285332b142ff8ac084e7440488683c51f82442c13987dd0e9e) (q (ReplayFast.packedGroup 6 0x2fc0108069027f018c24181cb02460f340e782728267050c09f410384420d7205fc0bf090200842418091059a01dc06f829f001a0c6410082470e7214cc9f6882326d2040c0998c110d8e05540ac8c0310ba30b4212808f1e0a4e9c9d68673210a06ec03441598122120c06f8021053e120418c80bf001a091c39c853304024fb4412877309da05b20aac8f306fe2174601413387225722074c8a303060f6205fc173090200842418091059a056407480df053e0d5c29882010bfe58740e4847712262fbc41288211046308430780bf0ee6201c3d487f50fe634b434993ff139210b42198289047618cc146825711e613740b68c250cb6044426381f903c204cc0aa85ab091e0b5a12bd22d29460f620b9c4830122037c12b848100420b3403b815901d20a7c03482f10bfe08040b9425786f216743258091057612040108483084e0564074829f0402095a15dc48301be17fc0ac404582e2011215bc81b05650116051804483c31074814802b08bd02266b588b3087e022444641b784164f9c05281e1036d0ace09095908527169c973821485070b6c2a082ce84d30a0c275425b8c46169c1fc420d8bca24f437641ff82e21ec20fec0d326950566241815883e70e4c583408d888e0252002c14b20ae05c409181252ace003407581a5000a0234656813305260de45518afa811b00140a5905702e209a42e582db04b500160a58123001a06942e5905702e22a7c395808d03e606240ff81fd0196290c53a820d0c1e150c538800509b232b2046c14b024600340d28a9f0e56415c0b8956702220e3451c8211195a4cf45c28019011a0b3a0d6c111029606b40d2800d030a01341598a9f1636196415d815f28a60ada15dc00d030a044428b42b795321e142978953228a201422c8156856706b40d2811102961cfc15986610cbe1abc352827315f6018416d84e30b760bcc1a542b3835a0abe37981a4835b1b4c088865b043206b40a58537228a0abc54c818903f20d5c0cd88050912057c22c86a50d56540c2dd85b720990abe08882ae841b00340d28111055e00340d2820d0296415c0b8956706b20acc0f880190a6e2da4236890c8567052c82b8171041a2af2157c4e3035907e6296865b2c0e07e2134c1712a45057e0af8c691026057c66c40e78002039a133c11104b909065d5832d0481097e36082c6848310ac1a290f0847b08f4556837b155508f61c8837f169508860888bf2840f05c42b141ed95322a7c3508cac83cb1ba433341e38e02541201cc03921a107460068666839f0ba405a41cb8246220c13941b980024ed20d6c6d3075906a639f86e28337196c35d83dd1bed06660308bc117a20b040cc8bdf09c606740cd854708162f9a0cdc2c103322f7c271819d0e6e2c9405383fc83330b041c882c10c822b1c592800d17cd06360008662830b078c0e8852882bf4bcc63982e714c905760988a5a829f166418882a082570064a05411d8c46024406f41098042120c17d810905c9046e19c83228233100c0058af0820b4dac08140df82323154615905705be07fc06f8c470cea106406b810481bf037ca7e4119a872037e08c84e91856037c1c88ad28233315461580df20ae0e7c16f40df81be04642998478823300342988c56820b041423c40dfa6b6037c82c4105801a315a06fd35b001a0f8a063c24104cd02d644e80ba814f029c00680b4817b000410481b8816b02d417b80bd0a6e11fc17e40bd85ee11fc2b740b5890602d429b856e816b120c23d40a7814e269c58f853d17a9029e28a88c1014e22fc5df80b5144208f417f8bde816b120c1a740a7814e149c29c830b1799029e58f851f164223041858b2281431b9c2a6409786f202a4042c0010bcd01ae20d83f5067e421202ac4e5012e2efc2748d1700d6000410482db104e32f433b805500fe024461480a70586159400683791a32547442b87b70cce071418282850476057202ac055010a0784a2e84e5000208240dc94a30a9101562728097177e00041048827197a13a468b8cd707820152042c00109be08242728097177e209c03582db0142029c04f84710aca14340c28084814313940488c28812f09542728021034d021608c898480d7003400082ab030a06f428a820929b24fc42728cfb1a32196c4c08d0d19ae01ac27089851a0a12a49e0848b08ca4a1a035ccfb1a321afc68b83c120ea32f443787cd10c61be45968d0480ab003468c403f816a163a01bc8a9020a347a00cc001003200dc008815e806f00640d68001007e00dc275805500d6000423980ca80ab0064000848109d500de3578037014a028201bc0190d5e138c1bc8001039e03fc6568a99034a20f4211852b1ed500661ef8019006e3a8c246401989b2137400c83790122003400080ff0ace04ac4628217077a10bc27b4019800200fc26e8a5b0032015434583ae803302940f8809f000200645c282850761015616d82b309ad014ea6f93d30ad9009e0139209068a10aa013c32b17b100060298001058e009a029c0532aaa0154000802709ca021404f8d870bda00342cc8b472afa05ec0cd88a4810b009c00082ce80ab0004013811b2a560b3a000c053004e000408e8209004208dc0f8858b02c20792029c169004e008402982cb03e20b1a029c02703060004104802105b60a542aa85db0c61009e166800182d2) (ReplayFast.packedGroup 6 0x1d404d803f0042047c07680eb0cca0c54064908124661164914409b804201a498e836f0246031a03ac00f0d0212040108075095e120c11f808d03ea1c4c38580690466094c3c68047155e095404e803f019a53542a981a11186067c0594075801e1c2c3408045011a07d405f822b0e2601a4119825300421e3410e85bf007e120413980a10aa6040a022c00f0e361c4c010804501361602022c00f0e361c4c0518045001200fc0518021001e011431b80f305b2099424181990902192c09e866f0b1e067403a93311caa217c58e866d177d028e1f980be808b003c05f802101461a0424680451699028e01083b3017e01140108b4c813b00fc05f8481004202c406d80dd014a081c087812d013a0a2c16c858f04ca0284139409d821e02fc05880a5001e18fc38d87130e1600fc161938d013a042426d82b107921a2caa3409d801e1c6c05f80b1058618fc087803f271a087409680db01ba03d404e80a501461c4c385823306ce0a2477183c9102213cc07c85fa825b043c007871b0e261c2c01f80210b3a0ecc35b809a821f003c05880db01ba19fc31f860c821300fc0648021090616742c781328163003c26980b1011a003c31f870b0d0219fc24681090512224400b93aa821302340078681091a1c2c106867f0c7e00841be81092a764212084c273017e06dc084408d807e023400740f38e361c4c35383b3271a026a046c71b0e26115a007c03f017e02340078595180a0234079800f1e0a02fc6a4812d27ce03042ca803f090215245708b470bfa04bc289400f817e04b4046939b041603cc09f80bf011a4e6c78280f3025a082c14793e70182003c0878709007e12042418747028605442c0822900423d64a9181b482a300fc24086f5049613742c88aa3071204bc7ac4143801e02fc096820b01e602349cd802106ea0a241be9085027f0504165410f801e02fc09693e7011a4e6c01081e9027e043c0a1831f2109050e0078288821f02349cd800f027e0dcc05f812d27ce07a41058f0500420e742e7810e827f02fc09693e701820234782939b051e082c072c1ff0369003e007813f01ca02fc09693e7018203cc046803f090215249a99443059504fe09f86b10b3904fe00780bf011a00fc24084830b2a15fc1d0803f0cd5003e0468f05273604b438f803f09062a9cad0866b0e2a1c3405f812d27ce03040468f0527360a3c38f820b0906123403486eb06ee07fc45395a10e1a14741648237001e12aa09bc0c907f504b609680f3811a025404680bf059603cc045812e82672424039412f88ee110a079c08d017e02542fc82ca811b0234079812f017e029401f80c905b6027405180db090200842a981332ae254b427d8911032104ce05f80a501b6008406e820702664d7c0ee8920825f0234097953302f504be05f80a5025b120401f855281e7023405f80db0042029406e8207007e1204241812d025e04dc07992332452400c9158365246103ce1fd827901e60544466901d089654cc80b40f387f60b6c05f80dd01b600fc01084830bb2031c19f82c301e64a4ca51854105322db438841378a9e4d7c0bd412f825a02fc06d8021014a0374103803f090204cc2a7935f025e16ea099c0bf014a00fc064818f149e528c3328b9b0f720a0412c8264825f153c9af8921080a1e52096c2db017e036c01080a501ba081c04e80a3007e1204034848d09f6199409680c9031e153c9af81090b7504b605f837901b6008405280dd040e00fc24083fb01432414050408d817e036c01080a501ba081c01f84810906162c2cc8553120a19ac081893f011a01a42b741038b1616643358a47052e0322046c02109060fec80c893f245e0544186403f828600fc357808c8143040c9ad8794811b050ca3b8021007e0ecc1d781bb017e0174050808d27364b8c1bb40a1a8ee1c2c38980330135023605f809d0146050c01f81bb05b604cc1e3866504fe090c38b8d8a80e706640e395bc807f01cc010803f0b1e02fc0318109076d00fe0398021017e018c091815902861984046871b00e602fc010848306fa599c2d1813304be169401f408d82861a9401080bf00c6050c330873f00e61204072825f0d861b1436380a11b0e555404a4073817e00840318143090251ac0b680730e7e1984091828908ee0234097821f02ea1b140508245025a0f4c09b85ba811b12040a18073017e51ac0b9802102da11dc14582290512197c03184830f5608d42d28183027e023409994c0827f19845ee819716da1032046c143017e01cc3d58483090251ac0b980210e7e05b423b8235025a197c144828b03061874330806306e616d400a808d011e19940b783d3047a12bc39c8137122904b605f8021027d02362408f05025a0704046418383ae1e3c1c480170b6905ce26e807382da51ac010814309020a2c2dc80b100e619a431d946e80e701cc05f416d828605b431b946d051505b6352814382860de4010816d03524c720b6c00d090215dc2f982db0042050c1bc80bf0902163c099837328de4ce41c4831302da19220a1c477028505b65b6933d03ce0a0c11484088287050c05f8021090605b498986f327f60b1c5ae82ef00c605cc27f8123080e15ba0b9c43f0882162c564416d801a05b42ce84810aed05b60a180bf0042018c84284a702b304241394155a4c6490c22592528287)))) (q (q (ReplayFast.packedGroup 6 0x94c1f3825084a70b9c2cb87450fda18a41318b9e84a313a42718929072250ec0d341e58d5e05a40f28667024611342e593630889092e0fa935a840709d46c794450525045608a820322da0cdc8bc420386820cec9174115a24a4354128827281bb04541fd403d8406037201cc38f007a00e2124c32921e1091e0af81a502ea0f040d44245a6ea2aca028d1810b76014494b92b508964ada11fc47f0aa5027616d8510801f003c04e403f801e00fa034c00f00d1011616d8044811b003c046408985b60222002c00f0009057e007815e835b003c0d641ed801e07b204bc2db012d08f600783a482370b6c08d4235801e0f12119c00f2c0908be007834c8447003c1b4401b801e006a094c2db0251069e00781a683b7003c0ed408585b60212110c00f070d087e16d831c843b0b6c2b2404d801e013210dc00f0d51004e16d80128423003c153420f801e21ea07bc2db01ed06160078184841b003c1af420b85b626da103c00f15f5080600783bc8313003c0c441ff801e13da0fcc00f124907d6007822283e30b6c48f41ef801e12ca0f5c00f1635069600781a481c30b6c07041e9801e0b520f3c00f13a5078600789c683bb003c34841d9801e0fa20ebc00f1281074616d8686839f003c8c841cb801e1e220e3c00f0f59056e007815a819f003c06741c1801e415a0dfc00f10a506ee0078a44836f003c49c41b585b6168a030c00f00c106a600782108347003c21141a1801e59c20cbc00f2a6106460078cac8307003c41e4179801e2a620bbc00f151105d60078a9e82e70b6c2cd416f801e386a0b6c2db037d056616d84fa82a30b6c27c40ab801e02aa057c00f015d050e0078a1c827f003c508413d801e27da09dc00f142d04ce0078a3c825f003c517412d801e297a095c00f14d104660078a14821f003c4fd4109801e28a2081c00f14a103e60078a4281eb003c52540f3801e28c2073c00f13c903960078a2681bb003c50340db801e27a2068c00f14dd03360078a728197003c53b40c3801e121a060c00f153902fe0078a78816711b428640b1800e09ec00440a58722086a050c9070a4902760c2842302be045428b40718c060982003c0072025010e021804980e20004ab34007800e02947d740078012001c7eb901d20260f5c80a4007a03a001c80b844b2025001e02490030082001c004800f05b6464404080ab0c46021404b8b128093003c02486891fe901260248fe5013a407412d80088093003c13f820f0092404c0508ff4813b027401a40078012003c347801101624074059811d05863fd40038255006a02848094007a03a002431185a7033209fc7f285c5000e0fba059cfd7001240742d380110d1e003c048826f0c46047406880b313a60fec2499588816702c400880b30d5e407a059d019203a003c32586d5055d02c680180b1203e02cc19e8fd68167003c0f883fb200602c419f901e81634074809844b08aa405c80c8775010209c2052c4592039028e19783fa813b027412a800f203a404c20880a11fea0b0c22c8fae8143407414682cb08aa40641538354813b00241378fd68077020c124803b28aa1dd4a8381eb001a120ca988e1b0fda11fc3a082b905b6152c04e822b0452174c31d891e813b0344163828505160a842f88a4e80771d0400684832a6200ec04dc7ed06e100ee48582b90906023c28a874108ea11fc008800d2a622e1c01787ed2a0e060402583b308760de439d850d0712152c0b78a0b038e0d6a017c483034d009e09d81b880134a3c9368459212e003c94784552512048404089d307f600ec2d8808f004e4a44207809b250648c425c841f0fca1e5c19d802f22f6003400480110ccd009e013834722f5026e007928f08aa4a24090808113a60fec01d85030eea16c420782f1250612e420f87e50f2e0744017c0ab20360104017917a8013003c944808113a60fec04780272522103c94184b90b720104055800d23221a2401d85030eea05e420f84870fb6118412f80090e9649d413f8428801300241924027a12e003c34491e703e20fec261864b067e009c918809b23760b4405d403383ca51dc019409b84fe0462046c5cb019501d6048879a80e7039c0544069970e0762022c5cb04d100fe040812a8047003c1f580ae80431ab41fd400f801e1c4c05f8021008a01a404d803f011a008c084809d031605c408f937d01da03ac4888074804702fc0228073045e162c0078681007e026c3898021014227f408f80ed01d6008c5be40a180d200841be808d091a026c0ac4073811a003c340848d00d200841be867d0cf6026c022821d0e361c4c38580bf090608dc5d384f300163c141a9947f006a01ca01fc069008a003c38d870b007e028435b85b90d020ad2050c021017e026c1c08069001e0274340848d06fa056204ec09b00d200841d9858f02b1026e05f820b014a4f9c78280c10186039403480bf001e1c4c0528f0527ce0304022809b02e2193204dc23700eb162c5be4069801e1c4c38580bf09020084046806903ea08cc03a820b014a4f9c78280c3073a22440bb407580ea003c389870b011a01a411981f506de3d3c1b34075801e1c4c385808d00d208cc02280bf04561c6c01f8075019207bc0d183c917363c1203ac00f011a07d40348075013647e40078045017e08a4115808d03ea1c4c38580690466) (q (ReplayFast.packedGroup 6 0x4294989847f20e63ed4018806d20ba09fc00690691ba201dc16890c7057a2ffc32a8bfc80db00948628475262641cc2f582550c3e0ab410a86d30a9213fc85d84b70972431c0f2904e809f11d402793130565013e03684592532009412a861f204e47b4027808f04fe0aa48e2408f84aa132c0fe918680db47d4030806d0326095481d92bb01a600ac04c875f0969018615984752626024423c842d08fe009430f808f017201848628fb520e642942f58031072a0fb4004406188f201840498221021203cc39e85332d2a512a047c47526260244216847f03c2024423a9073123a1ca40978bef184230a41699504804b009404780972bad01d62d085350271009623a80bd024201d414580cb004a025c844801108024d9c13980091ad6031204bc075012e032e23a80bd02424c4c03a828b04520b2c040c081015502f603a828b24be01c406590c50022017400480970c5202f406440cb80e240ec92f847f01a6033c2748139004e032a067c0a9019707d42a992d680eb032c03a818d019602a4aeb40cb800602bc23a82b3012210b422d851508fe575c067847900c2032a067c0b70aa5032e0ea88f10ad62084089838a80eb02b4145406782424aec8fa92c700ea4742031d005201e03443df80cb0f7e09cc2258455200e402c03184b9081e4022031c0cf0896401c040804108aa402c28180790156532c03381cf00c6211400340cf819e09ca068c4552015033e7ea8341000d032e0ad89d4817f18642fd40bd84524bfc05540b9800602e40c9823c81730de417f82e701be24743a080b1121e2ffa05bc00d003e1cfc2718902816b06b40c1401f801a007a029c73500a502c600182168037006400d40a780020aaa04dc05d0029023600e8332810703540bb406f87221892033c0010439008e1f380c080070244166807700de0ea40e0847f28aa008c03380bd01d2000a033c07728aa0de4451809108f2020c057855116a9008e03781690046019a041c61f0202092c21c402380de058c104851500de0b340e0807728aa0ea423f83a306f202446e8802327e20f6426888f926b659146164023859a02b401181b7050a21ac18781c480df0b340e0806700024ed414580ad12fd019e0e0809100ee542423f945511462d9446283e501f901860fd81f7020100f606785ad007a08d2026c135127d012e0b88124806b18e43ce401f89c6007c2a986a50d5e138c0ef81b50d1a030a00fc4e309d21abc35586a5024600d4025801f0de21b141c2401f803e1a3c139912f224a3f248a19145009e170c2d5827d0bc220e42dd84590e960bcc8268d8111b9012e091866b003e18ec1d0813714aa0c0c2dd403589d2048c35784dd09c616e4330801f026e1af40838114803f072c3ca82e701690056009801f00c20de401a804b0766005417082e308fe137c0d380d10cea3d540eb4015806a01840e982e7003e004c1d9804b06f211fc0d380a70e6a08149f6882510b2137c00a861b0d42086c3258082809700d4009819d039a0b84065402f8c5e135a00fc035009a0b8c17581992a0e1fb417382cd0026067423a847f176e069c05382050e6a4fb441087f50d3e367c2168bbd003e019c017804b033a1954037404b840a4fb441087a9058e0a34319823b009501be03781550836163c02082b1281a4ce4111406f916638d451d4067aa0e00eca2a8083059e18542dc88ef0cd1007e01a804d05c60bac0cc801f0e820a1c025401f802600d402682e3033a0b9c1758199174619dc23a8bb7014e11fc0d382050e6a4fb441087f51b3e2ef434f842d0c2200bc0b2801f00ce293a026c013009a032c026813b00de0e5c32a81bf00de1b4c0268013016207641ee8475025a1f3c333815480df0134166813b037e02fc01d874101060b3c1ea809a809b00d417081d300c100d6030804d08fe03d401a80f90c0e556c081405f80260eca026c04d040a00d417c801300de09dc13d805f126e137c56d406f806a0be4030847518f202e40268013039a1cd416680b7167e003410d8531090a023c16782cb044a4c4c14d404d80c211fc0d34035806a00bc5c8813f009a2e641028013033a072441687d70fb100d6006803500c22e44009819d009a2e6439a813f08ea0ae43f68b930a2a471c05c864b016e024c03784df17162e5a037c13f040a067439a93ed17222adc59a8195029a055a026c47f00c100d658b8b1d05ce04f2017cbc5173e0b9c072401f975a2e3c1738118802b19440a1401380c213a401a801f002a074c1288013001a24a4037821a80271d14314801f002a074c12886130fda165c494804d163a02345e2801302fa00bc21a8515175a04142b5408d802a00d400f81d304a201be1338bb8806b541c3a2801f0d6618a430b87ed02d204c4a46815d024a02346b180eb00de06041bb401f859a00443a286290c26165c46e801f0bde0b3a00fc5972a0e1abc51d824d009500560088745059a039c3f68629006a093c04d86130016043c00f83a701b6005408f951703760444118411f859a00443f68745013618a4309824f006a043c00f83a7002a005c00588fd046e16341294015802e0054005811f0596258c5be425383762c443ad40db81b60b8c56d410f8e8a18a42cb824f2a0e31d43468a3b0bde0b62073c4e905f20b8423f80e7034e0e6cb0e95c90207040c006810e84a3) (ReplayFast.packedGroup 6 0x11b41194019865210aa008c659065a10aa001c0150fda541c001803b00220064011828b015a0b0c20094cb0cce021423f84eb005e2d2432380c68047000c008803b08fe02bc2a980230586010420080810cce291c0bd4023851600660018011004a02b4161804104fe0064055807d00f611fc28689ca8033000c01481ab08fe1fb401280ad0586532c04f8019002200ec33383cf04fe010400d82550c3e11d401183af0296143403480470056001c30083fb0bbe00b43b0402b800600ec008801b004a02b433387ed0586532c23f8029013e010401183af029606ac286847504660c5c0348047108a00dc01586790cb20fda015c0030c3e009400c80110076199c1e7827f00360954015810b00ca1d8c420889323960d14870402b80620902014c47f0fda000c01280ad0586532c04f801104fe010400d81171112008c02b821f075d0096001801b0076006412a861f08ea11fc0128905015e08fc15182c726260142012c0030076004400d8475004a1fb4014940126ce4c4c6b582c703f2084c02640298122000c23a9373007611fc050801b0032095430f8050804b00940b18003050a084423a81dc804b000c142821108ea077400180112b020eba011c27f2a0e0e8c105815909d64ce426b40038006542430b8745123a008c40d800318ea1d1448e828b0456027431d807108fe1fb47ac80948047000c3a2891d0d1e006412a861f0752008c35783cf1dc60274315804f0af6104c41c808708361d2c01280291e3e00ac83590b50862016a015c08704aa000c347861f003215ec41c874b1e3e170c41f87e30e8a247404e862b2a12184c2cb84ef0056427c83884c9011a012c1fa402b8862112c02d8966805342ac84e844b2159009600c82550c3e034c01588172b8613c48e440238006542430b874510362472001c475004a00cc0118003059e08a416580592aa9008e01f847f004a0de402e94552a0e06241d78029040201540368023041e0b3c06b95130caa089413f86fd0cea1f4c3fb87b30a2a0d241a8806f060a03fc5c2837717962dc2014c025006600fc216837900ba5154048943b28620f9c41087f5103600a201fc47f004a00cc216837900ba18a43949455012200fc030800303fe04bc617818908ea04340f18c2080c30b2c02e802500660b3c115822904fe541caaa8059075e0c042e893c280b30184045815100b101860c7894c80b30e8c3f683cb02d614340a0846d082a133201fc47f007e2bf464083ff1322263402e94551a32033402a8033085a0094a8383af08ea33c4308944b00b21fe46828807028e2bf468c81c319f651bc24492e4807f11fc02e94551a32320402a8033085a00941bc814b074600fc65e86770782547466b885f0f9a1ff49f4944b1a1a33c40c780b28067009402e945508fe01ac033806b004a0174a2a803300c2195432d8cfe806701743148729012a14542b4882510b201ac012803307460de4a2a8cc31a3e020c1f0406b806600941bc805d28aa11fc035943b00c205a40c3406b80aa01b432a80608067025428a802506f20174a2a847f031200cc02a806b0046568c3e987d110b2212c427806d858a0302011c3e7058a008a035c47f0066009402e945500cf249c030cdd1083500ce366806708fe062402e86290e5215c441087c100c200941d794552a0e1fb403582cf05964b8c114822b051a01b40198379019201cc5c283771a1625fc07f876e80e7337418293391e7e0f0c689406d80ce01ac167822b004a4b8c23f818900ba18a43948571104a21641d7837928aa0f7403680370c361954669814701c2106a036c22b0452541c019406b804a0174a2a80910fda07fc07483d9185e0f2c32a81b31c6a106a033c47f0312017431487290ae220b43eb8061004a0de4a2a80912876533c1e8806717fe0b9c0994067804a0ebc02e94552a0e0b3c97182290456019c17380330255019e63b803384da0c040194061812a1454012837900ba515423f80b1041e0184a1d83e70419018623f8189075e0de4a2a95070fda2c045818b81266a0a4416782cb25c60a54965826d0456053c019c5d112590096030847f051611d4989805d28aa18a4394803300ce009404882cb07c90096216847500d600942a985490002009c27f807480d7490c846845924c5009607181a113661df4012406780ba5154145847f00c200cc00c89af00e611d498980670d2e0b2c0ff4067920a222c861845925b500ce01996130b7211d4044406188fe0a2c02e80950066025402e9455210a01ac2a98001015101560ed8ca8807f2bf402a8b5e80532ffca258c36804b02940f98af68033095430f802508ea0064a83803f07521d14008804f08b60acc36d93130052172c0368061255e47d48e8914925a60b44033406da14a413c5fb90bb00cf12e405d406188b2471481382a923d9013e00892e2807f006413087ed08fe11d4012804f255e018401f92c708920c6c033807900fe46740f39149068e154c7ac8f5f25ba06c431d815303de0a12033c255058e09fc0334061803211d415b404f803211d40909313059600fe23a931304c200949b99367007e0024a518d6b108a256427f81488033013c0578025015a006401d8475002201849898399045a04841a3829d25b9018602787ed001200ec109404f8122018423a8025009e431422d812116ba))) (q (ReplayFast.packedGroup 5 0x1c8b84009800e044486c904108b24342003c015044a0a2c003800b044a255400483df0031001e12a804500360244005822516a6005c00380390086133c01187910c461d3c101857b0da62962022c225059e001402180510045010e19480a28047002c905834121f5001e005800706820ca47df401980160d0c00c40218c46014a005c01500460894021800b044a0a12005c0fb06c608e4abb802101de012400582448087001411280390122095426582270f220ab43a7804306820afc88f912929b6449a021c007001249bca6d926480470244002802300c609cc1a08009044a09ac4cd8111077e48aa00bc225002d008e19a8058802f005c1a08982802f09241fd4011838a4d440104005805e004400a800505150046002801b059d001600884e5000900460088017003b0a2400a401782d20012008c01102d209fc02f40118262005c09181670662049c07681612656100400e854b002221cc21e8694803b008c04a40178086005c200813100020494075801d035e270c06c89ae803b000409881252a46003400b8401003a16242c8804500461e740bf8094803b04c4000812501d6358ca91800d0086100400e80951eb21c4c2da401d88da004200bc5b901ee03c4200813107b6007407680170252025437284450d5651da00bc04302620f7c2dc80f707b603ac00b93fd051205142da40058056001401b405b837a3d7c053405986760fea010c3bb05ea0082001c02b000602d2002c0030009015e001815e80ab000c0f6405380060662028c0030239013e001822e809b000c0c2404b8006142a023c003040d010600181ea807f000c0e3403b8006064201bc003030500ce00181788063000c0ba402f80060702014c0030349004600180c2801f0b0c02084010022003c04f8015001a17bc3b488b10c7600a420b8003034a057c0d181a907ba0c1c1fd920309724812014c0030cce0ea40d2815f038e0f741fd40258a5e014a007c0110586010420080ab005200bc0128003001d00be2f78ea1019100a60208081002216e4161817b0ae6000c2a9854b0b821b9c061816f032e07c405f878f0c7605cc0e84025816e16e401240118802004401580290006100401780b7045d00be2748011080200b60018185034616a40ba40118082027c0088013005a05441d481b8805b000c00684010346071c12e81a48023000c200801109ca08ba008c003005a082400682c30802005400888270a92528c123402d800610041174029800607a406e8184802300ac01486f3058610040cf804d0e0e190c00880368057000c0d140298006100427481c700061bcc10c82a5034900969c886688047) (q (ReplayFast.packedGroup 3 0x90c27183b9006a00cc0c5819b00ad002e00086af000f000400184e3000e00342bb4007805600dc1338028800713a4000c005000201040008379002a0a2c115804b0236009c0164001800a000c000803f04e5000e00280010766002c11580030136013c00386668017001400083b3075e06cc14281c50006026c1b581df0ccd000626f84e50002003401e800b0c96013401880330056009401d400b80020034002802c800300142728001001e2d9402d802c800f077ca3b816c8003001c00b8015074600340008b65002200aa003c0630016001c584828b0041005e26f84e5007a00c402a86590055001e003916e8017) (ReplayFast.packedGroup 1 0x2f000a000400580130006003c14540038002001c00f80130006002c00e803f005600dc01482730012011c11488b10bde)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37350 : (runProg 6 (evenMask 217) (s37350,get4 s37350 0) p37350).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1.H4 := by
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
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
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
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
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
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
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
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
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
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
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
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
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
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3898 := (m.poolC true [11] [16, 32] 0 1 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3958 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3997 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4041 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4225 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4269 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4343 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [28, 31] [16] 0 0 (by decide))
  have Z4471 := (m.poolC true [28, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5878 := (m.poolC false [5] [30, 46] 0 1 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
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
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h26 h38 h87 h88 h90 h94 h96 h100 h102 h104 h106 h108 h118
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u36 := (R u100 Z1818 100)
  have u99 := (R u108 (R u104 (R u100 Z1849 100) 104) 108)
  have u98 := (R u108 (R u104 (R u100 Z1855 100) 104) 108)
  have u116 := (R u108 (R u104 (R u100 Z1861 100) 104) 108)
  have u68 := (R u108 (R u104 (R u100 Z1862 100) 104) 108)
  have u40 := (R u104 Z2030 104)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s37350 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3699,(R Z6817 u68 68),(R u1 Z3 1)⟩,⟨(R u15 Z765 15),(R Z4757 u96 96),Z7577,(R u15 Z765 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5340,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u38 Z2769 38),Z6120,(R u38 Z2769 38),(R u38 Z2769 38)⟩⟩,⟨⟨(R u65 Z227 65),Z3922,(R Z6971 u94 94),(R u65 Z227 65)⟩,⟨(R (R Z1017 u68 68) u88 88),(R Z4883 u106 106),(R Z7711 u94 94),(R (R Z1017 u68 68) u88 88)⟩,⟨(R u104 (R u100 Z2074 100) 104),(R (R Z5460 u87 87) u96 96),(R u104 (R u100 Z2074 100) 104),(R u104 (R u100 Z2074 100) 104)⟩,⟨(R u127 Z3051 127),(R Z6260 u99 99),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u26 Z462 26),Z4232,(R Z7108 u98 98),(R u26 Z462 26)⟩,⟨(R u24 Z1205 24),(R Z5010 u96 96),(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z2328,(R (R Z5737 u96 96) u106 106),Z2328,Z2328⟩,⟨(R u63 Z3241 63),(R (R Z6496 u94 94) u98 98),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4524 u96 96),(R Z7249 u98 98),(R u79 Z646 79)⟩,⟨(R u26 Z1398 26),(R Z5193 u87 87),(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨(R u49 Z2515 49),(R (R Z5994 u68 68) u99 99),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3455,(R Z6667 u118 118),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3758,(R (R Z6840 u68 68) u98 98),(R u65 Z30 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4780,Z7629,(R u113 (R u65 Z856 65) 113)⟩,⟨Z1782,(R Z5365 u96 96),Z1782,Z1782⟩,⟨Z2870,Z6155,Z2870,Z2870⟩⟩,⟨⟨Z284,Z4020,(R Z6995 u98 98),Z284⟩,⟨(R Z1075 u87 87),Z4902,(R Z7747 u98 98),(R Z1075 u87 87)⟩,⟨Z2122,(R Z5499 u87 87),Z2122,Z2122⟩,⟨(R Z3096 u44 44),(R Z6314 u99 99),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R Z507 u106 106),Z4292,(R Z7129 u98 98),(R Z507 u106 106)⟩,⟨(R u26 Z1289 26),Z5068,(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨Z2354,(R Z5819 u106 106),Z2354,Z2354⟩,⟨(R u127 Z3260 127),(R (R Z6535 u98 98) u99 99),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z695,(R Z4547 u96 96),(R Z7292 u118 118),Z695⟩,⟨Z1414,Z5235,Z1414,Z1414⟩,⟨(R u113 Z2539 113),(R Z6026 u68 68),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3517,(R Z6706 u116 116),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3800,Z6884,(R u65 Z67 65)⟩,⟨Z941,(R Z4801 u87 87),(R (R Z7650 u98 98) u118 118),Z941⟩,⟨(R Z1919 u102 102),(R Z5401 u106 106),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u113 Z2953 113),Z6188,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 Z328 79),Z4076,(R Z7032 u118 118),(R u79 Z328 79)⟩,⟨Z1096,Z4934,(R Z7812 u116 116),Z1096⟩,⟨Z2155,(R Z5606 u96 96),Z2155,Z2155⟩,⟨(R u127 Z3151 127),(R Z6414 u99 99),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4340 u87 87),Z7162,(R u79 Z551 79)⟩,⟨(R u26 Z1305 26),(R (R Z5095 u87 87) u106 106),(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨Z2377,Z5859,Z2377,Z2377⟩,⟨(R u127 Z3292 127),(R Z6567 u98 98),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u15 Z726 15),Z4676,(R Z7354 u98 98),(R u15 Z726 15)⟩,⟨Z1470,(R Z5265 u96 96),Z1470,Z1470⟩,⟨(R u49 Z2596 49),Z6055,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3589,(R Z6736 u68 68),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3864,Z6916,(R Z163 u36 36)⟩,⟨(R u24 Z976 24),Z4843,(R Z7686 u116 116),(R u24 Z976 24)⟩,⟨Z1977,(R Z5439 u87 87),Z1977,Z1977⟩,⟨Z3002,(R Z6223 u116 116),Z3002,Z3002⟩⟩,⟨⟨Z406,Z4160,(R Z7059 u99 99),Z406⟩,⟨(R u24 Z1187 24),(R Z4962 u87 87),(R u24 Z1187 24),(R u24 Z1187 24)⟩,⟨(R u108 Z2278 108),Z5694,(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨Z3200,(R Z6455 u98 98),Z3200,Z3200⟩⟩,⟨⟨(R u108 Z595 108),(R Z4444 u106 106),(R Z7224 u116 116),(R u108 Z595 108)⟩,⟨Z1367,(R Z5145 u96 96),Z1367,Z1367⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z5960 u68 68),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3357,(R Z6599 u99 99),Z3357,Z3357⟩⟩,⟨⟨(R u79 Z748 79),Z4734,(R (R Z7434 u94 94) u98 98),(R u79 Z748 79)⟩,⟨Z1510,Z5308,Z1510,Z1510⟩,⟨(R Z2671 u36 36),Z6087,(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3637,(R Z6764 u68 68),Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3716,(R Z6823 u68 68),(R u1 Z18 1)⟩,⟨(R u79 Z785 79),Z4765,(R (R Z7585 u94 94) u116 116),(R u79 Z785 79)⟩,⟨(R u24 Z1621 24),Z5346,(R u24 Z1621 24),(R u24 Z1621 24)⟩,⟨(R u63 Z2808 63),(R Z6128 u94 94),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u65 Z238 65),Z3980,(R Z6979 u116 116),(R u65 Z238 65)⟩,⟨(R (R (R Z1021 u68 68) u88 88) u116 116),(R Z4888 u106 106),(R (R Z7727 u94 94) u116 116),(R (R (R Z1021 u68 68) u88 88) u116 116)⟩,⟨Z2083,(R Z5484 u87 87),Z2083,Z2083⟩,⟨(R u127 Z3062 127),Z6278,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u26 Z471 26),(R Z4254 u87 87),Z7114,(R u26 Z471 26)⟩,⟨(R u26 Z1241 26),(R Z5037 u106 106),(R u26 Z1241 26),(R u26 Z1241 26)⟩,⟨Z2339,(R Z5741 u96 96),Z2339,Z2339⟩,⟨(R u127 Z3248 127),(R Z6504 u94 94),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4532 u96 96),(R (R Z7255 u98 98) u118 118),(R u79 Z657 79)⟩,⟨Z1402,Z5206,Z1402,Z1402⟩,⟨(R u113 Z2525 113),(R Z6000 u68 68),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3463,Z6672,Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z35,Z3762,(R (R (R Z6846 u68 68) u98 98) u118 118),Z35⟩,⟨Z902,(R Z4784 u87 87),(R (R Z7633 u94 94) u98 98),Z902⟩,⟨(R Z1788 u36 36),(R Z5369 u96 96),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R (R (R Z2907 u88 88) u116 116) u118 118),(R Z6162 u118 118),(R (R (R Z2907 u88 88) u116 116) u118 118),(R (R (R Z2907 u88 88) u116 116) u118 118)⟩⟩,⟨⟨Z294,Z4034,(R Z7000 u98 98),Z294⟩,⟨(R u24 Z1079 24),(R Z4906 u87 87),(R (R Z7763 u98 98) u116 116),(R u24 Z1079 24)⟩,⟨(R Z2131 u106 106),(R Z5504 u87 87),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u108 Z3107 108),(R Z6338 u116 116),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R (R Z511 u90 90) u106 106),Z4303,(R (R Z7135 u98 98) u118 118),(R (R Z511 u90 90) u106 106)⟩,⟨(R u26 Z1293 26),Z5072,(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨Z2358,Z5834,Z2358,Z2358⟩,⟨Z3264,(R Z6540 u98 98),Z3264,Z3264⟩⟩,⟨⟨Z704,Z4628,(R Z7329 u116 116),Z704⟩,⟨Z1440,Z5245,Z1440,Z1440⟩,⟨(R u49 Z2543 49),Z6031,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3536,(R Z6712 u118 118),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3814,Z6893,(R u1 Z89 1)⟩,⟨Z963,(R Z4808 u87 87),(R (R Z7658 u99 99) u118 118),Z963⟩,⟨(R u38 Z1929 38),Z5407,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨Z2961,(R Z6195 u98 98),Z2961,Z2961⟩⟩,⟨⟨(R u79 Z344 79),Z4098,(R Z7036 u118 118),(R u79 Z344 79)⟩,⟨(R (R Z1125 u88 88) u118 118),(R Z4941 u96 96),(R Z7816 u116 116),(R (R Z1125 u88 88) u118 118)⟩,⟨Z2189,Z5640,Z2189,Z2189⟩,⟨(R u127 Z3162 127),Z6435,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z562,(R Z4348 u87 87),(R (R Z7170 u116 116) u118 118),Z562⟩,⟨(R u26 Z1310 26),(R Z5101 u87 87),(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨(R (R Z2395 u102 102) u106 106),Z5869,(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,⟨Z3317,(R Z6572 u99 99),Z3317,Z3317⟩⟩,⟨⟨(R u15 Z731 15),Z4692,(R (R Z7368 u99 99) u118 118),(R u15 Z731 15)⟩,⟨(R Z1495 u94 94),Z5286,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u49 Z2609 49),(R Z6060 u94 94),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3596,(R Z6744 u68 68),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R Z167 u36 36),Z3874,(R Z6929 u116 116),(R Z167 u36 36)⟩,⟨Z980,Z4848,(R (R Z7691 u94 94) u98 98),Z980⟩,⟨(R Z2002 u40 40),(R (R Z5443 u87 87) u96 96),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R (R Z3015 u90 90) u106 106),Z6230,(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩⟩,⟨⟨(R u1 Z426 1),Z4180,(R Z7080 u118 118),(R u1 Z426 1)⟩,⟨(R u24 Z1191 24),(R Z4980 u96 96),(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨(R u108 (R u100 Z2288 100) 108),Z5706,(R u108 (R u100 Z2288 100) 108),(R u108 (R u100 Z2288 100) 108)⟩,⟨Z3215,Z6462,Z3215,Z3215⟩⟩,⟨⟨(R u108 Z607 108),Z4460,(R Z7228 u98 98),(R u108 Z607 108)⟩,⟨Z1375,(R Z5174 u106 106),Z1375,Z1375⟩,⟨(R (R Z2475 u40 40) u44 44),(R Z5968 u68 68),(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨Z3378,(R Z6618 u116 116),Z3378,Z3378⟩⟩,⟨⟨(R u79 Z752 79),(R Z4740 u96 96),(R (R Z7442 u94 94) u118 118),(R u79 Z752 79)⟩,⟨Z1514,Z5312,Z1514,Z1514⟩,⟨(R u49 Z2706 49),(R Z6092 u116 116),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3644,(R Z6771 u68 68),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3724,(R Z6828 u68 68),(R u65 Z22 65)⟩,⟨(R u79 Z791 79),(R Z4769 u87 87),(R (R Z7594 u98 98) u116 116),(R u79 Z791 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5352 u96 96),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u63 Z2826 63),(R Z6134 u99 99),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u38 Z256 38),(R Z3992 u87 87),(R Z6984 u94 94),(R u38 Z256 38)⟩,⟨Z1046,Z4893,(R (R Z7731 u94 94) u116 116),Z1046⟩,⟨Z2095,(R (R Z5489 u87 87) u106 106),Z2095,Z2095⟩,⟨Z3075,Z6290,Z3075,Z3075⟩⟩,⟨⟨(R u26 Z475 26),Z4268,(R (R Z7118 u94 94) u98 98),(R u26 Z475 26)⟩,⟨Z1274,Z5052,Z1274,Z1274⟩,⟨Z2345,(R Z5745 u96 96),Z2345,Z2345⟩,⟨(R u127 Z3252 127),(R Z6520 u94 94),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z669,(R Z4539 u96 96),(R Z7270 u118 118),Z669⟩,⟨(R u26 Z1406 26),(R (R Z5211 u87 87) u96 96),(R u26 Z1406 26),(R u26 Z1406 26)⟩,⟨(R u113 Z2530 113),(R Z6014 u68 68),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3489,(R Z6695 u118 118),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3767,(R Z6870 u68 68),(R u1 Z39 1)⟩,⟨(R Z911 u90 90),Z4791,(R (R Z7640 u94 94) u116 116),(R Z911 u90 90)⟩,⟨(R u38 Z1874 38),Z5393,(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R u49 Z2927 49),Z6168,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R Z298 u102 102),Z4043,Z7012,(R Z298 u102 102)⟩,⟨Z1085,Z4918,(R (R Z7767 u98 98) u116 116),Z1085⟩,⟨Z2141,(R Z5508 u87 87),Z2141,Z2141⟩,⟨(R u108 Z3116 108),Z6348,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u15 Z518 15),Z4312,(R Z7144 u99 99),(R u15 Z518 15)⟩,⟨(R u26 Z1297 26),(R Z5077 u96 96),(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨(R u38 Z2362 38),(R Z5845 u106 106),(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨(R u63 Z3268 63),(R Z6556 u98 98),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z712,Z4644,Z7339,Z712⟩,⟨(R Z1445 u96 96),Z5255,(R Z1445 u96 96),(R Z1445 u96 96)⟩,⟨(R u49 Z2547 49),Z6036,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3563,(R (R Z6721 u68 68) u98 98),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3830,(R Z6899 u118 118),(R u1 Z104 1)⟩,⟨Z967,(R Z4812 u87 87),(R Z7665 u118 118),Z967⟩,⟨(R u38 Z1933 38),Z5413,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨Z2976,Z6202,Z2976,Z2976⟩⟩,⟨⟨(R u24 Z359 24),Z4112,(R Z7043 u98 98),(R u24 Z359 24)⟩,⟨(R u24 Z1130 24),Z4948,Z7839,(R u24 Z1130 24)⟩,⟨(R Z2214 u44 44),(R (R Z5656 u96 96) u106 106),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3166 127),(R Z6443 u118 118),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z579,(R Z4360 u87 87),Z7184,Z579⟩,⟨(R u26 Z1314 26),Z5135,(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨(R (R Z2399 u102 102) u106 106),(R Z5874 u68 68),(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨Z3321,(R Z6587 u99 99),Z3321,Z3321⟩⟩,⟨⟨(R u15 Z737 15),Z4708,(R (R Z7395 u116 116) u118 118),(R u15 Z737 15)⟩,⟨(R u26 Z1501 26),(R Z5295 u106 106),(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨(R (R Z2645 u99 99) u116 116),(R Z6066 u99 99),(R (R Z2645 u99 99) u116 116),(R (R Z2645 u99 99) u116 116)⟩,⟨Z3615,(R Z6748 u68 68),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3879,Z6938,(R u1 Z206 1)⟩,⟨Z984,(R Z4854 u96 96),(R (R Z7696 u94 94) u98 98),Z984⟩,⟨(R Z2029 u99 99),(R Z5450 u87 87),(R Z2029 u99 99),(R Z2029 u99 99)⟩,⟨(R u63 Z3019 63),Z6242,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4196 u87 87),(R Z7097 u98 98),(R u65 Z441 65)⟩,⟨(R u24 Z1195 24),Z4989,(R u24 Z1195 24),(R u24 Z1195 24)⟩,⟨Z2312,(R Z5728 u96 96),Z2312,Z2312⟩,⟨(R (R Z3227 u94 94) u118 118),Z6480,(R (R Z3227 u94 94) u118 118),(R (R Z3227 u94 94) u118 118)⟩⟩,⟨⟨(R u15 Z619 15),(R Z4472 u96 96),(R Z7236 u118 118),(R u15 Z619 15)⟩,⟨Z1389,Z5179,Z1389,Z1389⟩,⟨(R (R Z2479 u40 40) u44 44),(R Z5982 u68 68),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨Z3433,(R Z6624 u118 118),Z3433,Z3433⟩⟩,⟨⟨(R u79 Z757 79),Z4748,(R Z7466 u118 118),(R u79 Z757 79)⟩,⟨(R u26 Z1518 26),(R Z5319 u87 87),(R u26 Z1518 26),(R u26 Z1518 26)⟩,⟨(R u113 Z2738 113),Z6098,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3661,(R (R Z6777 u68 68) u118 118),Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3738,(R (R Z6835 u68 68) u94 94),(R u65 Z26 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4776,(R Z7609 u116 116),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5359,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u127 Z2846 127),Z6140,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z268,(R Z4005 u96 96),(R (R Z6990 u94 94) u118 118),Z268⟩,⟨(R Z1070 u87 87),Z4898,(R (R (R Z7738 u98 98) u99 99) u116 116),(R Z1070 u87 87)⟩,⟨Z2107,(R (R Z5493 u87 87) u106 106),Z2107,Z2107⟩,⟨(R Z3092 u44 44),(R Z6306 u94 94),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨Z481,(R Z4272 u96 96),(R (R Z7125 u94 94) u116 116),Z481⟩,⟨(R Z1283 u90 90),Z5060,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u38 Z2350 38),(R Z5749 u96 96),(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R u127 Z3256 127),(R (R Z6528 u94 94) u118 118),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z691,(R Z4543 u96 96),(R Z7288 u118 118),Z691⟩,⟨(R u26 Z1410 26),(R Z5218 u87 87),(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨(R u113 Z2534 113),(R (R Z6019 u68 68) u116 116),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3498,Z6700,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3793,(R Z6880 u68 68),(R u1 Z43 1)⟩,⟨(R Z915 u90 90),Z4796,(R Z7644 u98 98),(R Z915 u90 90)⟩,⟨Z1885,(R Z5397 u106 106),Z1885,Z1885⟩,⟨(R u113 Z2943 113),Z6182,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u15 Z309 15),Z4056,Z7023,(R u15 Z309 15)⟩,⟨(R u24 Z1089 24),Z4924,(R Z7793 u99 99),(R u24 Z1089 24)⟩,⟨Z2145,(R Z5602 u96 96),Z2145,Z2145⟩,⟨(R u63 Z3127 63),(R Z6408 u94 94),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z543 79),(R (R Z4325 u87 87) u96 96),(R Z7150 u118 118),(R u79 Z543 79)⟩,⟨(R u26 Z1301 26),Z5086,(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨(R u38 Z2366 38),(R Z5849 u106 106),(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨(R u63 Z3272 63),(R (R Z6562 u98 98) u118 118),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R Z720 u94 94),(R Z4660 u106 106),(R Z7349 u94 94),(R Z720 u94 94)⟩,⟨Z1453,(R (R Z5261 u96 96) u106 106),Z1453,Z1453⟩,⟨(R u113 Z2576 113),Z6050,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3574,(R Z6730 u68 68),Z3574,Z3574⟩⟩⟩,⟨⟨⟨Z146,Z3860,(R Z6907 u98 98),Z146⟩,⟨Z972,Z4835,(R Z7682 u116 116),Z972⟩,⟨(R u38 Z1943 38),Z5417,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u26 Z2981 26),Z6218,(R u26 Z2981 26),(R u26 Z2981 26)⟩⟩,⟨⟨(R Z375 u40 40),(R Z4132 u87 87),(R Z7051 u118 118),(R Z375 u40 40)⟩,⟨(R u24 Z1183 24),(R Z4954 u87 87),(R Z7850 u116 116),(R u24 Z1183 24)⟩,⟨(R u108 (R u100 Z2273 100) 108),(R Z5660 u96 96),(R u108 (R u100 Z2273 100) 108),(R u108 (R u100 Z2273 100) 108)⟩,⟨Z3196,(R Z6450 u94 94),Z3196,Z3196⟩⟩,⟨⟨(R Z589 u44 44),(R Z4368 u87 87),Z7215,(R Z589 u44 44)⟩,⟨Z1362,(R (R Z5141 u96 96) u106 106),Z1362,Z1362⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z5955 u68 68),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3328,(R (R Z6594 u99 99) u118 118),Z3328,Z3328⟩⟩,⟨⟨(R u79 Z744 79),Z4724,(R Z7424 u98 98),(R u79 Z744 79)⟩,⟨(R u26 Z1505 26),Z5299,(R u26 Z1505 26),(R u26 Z1505 26)⟩,⟨Z2665,Z6071,Z2665,Z2665⟩,⟨Z3620,(R (R Z6754 u68 68) u98 98),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3883,(R Z6960 u94 94),(R u1 Z213 1)⟩,⟨(R u24 Z988 24),(R Z4858 u96 96),(R Z7706 u94 94),(R u24 Z988 24)⟩,⟨(R u104 Z2064 104),(R (R Z5456 u87 87) u96 96),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u63 Z3037 63),(R Z6250 u94 94),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4212 u96 96),(R Z7104 u116 116),(R u65 Z450 65)⟩,⟨(R u24 Z1199 24),(R (R Z5005 u96 96) u106 106),(R u24 Z1199 24),(R u24 Z1199 24)⟩,⟨Z2317,(R (R Z5733 u96 96) u106 106),Z2317,Z2317⟩,⟨(R u63 Z3233 63),(R Z6488 u118 118),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z633 15),Z4500,(R Z7244 u94 94),(R u15 Z633 15)⟩,⟨Z1394,Z5189,Z1394,Z1394⟩,⟨(R u108 (R u104 Z2498 104) 108),(R (R Z5988 u68 68) u94 94),(R u108 (R u104 Z2498 104) 108),(R u108 (R u104 Z2498 104) 108)⟩,⟨Z3445,Z6660,Z3445,Z3445⟩⟩,⟨⟨(R u15 Z761 15),Z4752,(R Z7567 u94 94),(R u15 Z761 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5323 u87 87),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2745 113),Z6104,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3683,(R (R Z6807 u68 68) u94 94),Z3683,Z3683⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3703,(R (R Z6818 u68 68) u94 94),(R u1 Z4 1)⟩,⟨(R u15 Z766 15),Z4760,(R (R Z7578 u94 94) u98 98),(R u15 Z766 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5341 u96 96),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u38 Z2773 38),Z6122,(R u38 Z2773 38),(R u38 Z2773 38)⟩⟩,⟨⟨(R u65 Z232 65),(R Z3946 u106 106),(R Z6972 u98 98),(R u65 Z232 65)⟩,⟨(R (R Z1018 u88 88) u116 116),(R Z4885 u106 106),(R (R Z7720 u94 94) u116 116),(R (R Z1018 u88 88) u116 116)⟩,⟨(R u104 (R u100 Z2075 100) 104),(R (R Z5461 u87 87) u96 96),(R u104 (R u100 Z2075 100) 104),(R u104 (R u100 Z2075 100) 104)⟩,⟨(R u127 Z3056 127),Z6262,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z463,Z4236,(R Z7109 u99 99),Z463⟩,⟨(R u24 Z1208 24),(R Z5011 u96 96),(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨Z2329,(R Z5738 u96 96),Z2329,Z2329⟩,⟨(R u63 Z3242 63),(R (R Z6498 u94 94) u99 99),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4528 u96 96) u106 106),(R Z7251 u98 98),(R u79 Z647 79)⟩,⟨Z1399,(R Z5197 u96 96),Z1399,Z1399⟩,⟨(R u49 Z2516 49),(R (R Z5995 u68 68) u99 99),(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨Z3456,(R Z6668 u118 118),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3759,(R (R Z6842 u68 68) u98 98),(R u65 Z31 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4781,(R (R Z7630 u116 116) u118 118),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1784,(R (R Z5366 u96 96) u106 106),Z1784,Z1784⟩,⟨(R u24 Z2872 24),Z6156,(R u24 Z2872 24),(R u24 Z2872 24)⟩⟩,⟨⟨Z285,(R Z4024 u106 106),(R Z6997 u98 98),Z285⟩,⟨Z1076,Z4903,(R Z7755 u98 98),Z1076⟩,⟨Z2125,(R Z5500 u87 87),Z2125,Z2125⟩,⟨(R Z3097 u44 44),Z6318,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R (R Z508 u90 90) u106 106),Z4298,(R Z7131 u98 98),(R (R Z508 u90 90) u106 106)⟩,⟨(R u26 Z1290 26),Z5069,(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨Z2355,Z5823,Z2355,Z2355⟩,⟨(R u127 Z3261 127),(R (R Z6536 u98 98) u99 99),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z696,(R Z4548 u96 96),(R Z7296 u94 94),Z696⟩,⟨Z1428,(R Z5236 u96 96),Z1428,Z1428⟩,⟨(R u113 Z2540 113),(R Z6027 u68 68),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3519,(R Z6707 u116 116),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3810,Z6889,(R u65 Z69 65)⟩,⟨Z951,(R (R Z4802 u87 87) u96 96),(R Z7651 u98 98),Z951⟩,⟨(R Z1920 u102 102),(R Z5402 u106 106),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u113 Z2955 113),(R Z6190 u94 94),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4080 u96 96),Z7033,(R u79 Z331 79)⟩,⟨Z1108,Z4935,(R Z7813 u118 118),Z1108⟩,⟨Z2156,(R Z5607 u96 96),Z2156,Z2156⟩,⟨(R u127 Z3152 127),(R Z6416 u99 99),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4341 u87 87) u106 106),(R Z7167 u116 116),(R u79 Z555 79)⟩,⟨(R u26 Z1306 26),(R Z5098 u87 87),(R u26 Z1306 26),(R u26 Z1306 26)⟩,⟨Z2378,Z5863,Z2378,Z2378⟩,⟨(R u127 Z3293 127),(R Z6568 u98 98),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u15 Z727 15),Z4680,(R Z7356 u98 98),(R u15 Z727 15)⟩,⟨Z1473,(R Z5266 u96 96),Z1473,Z1473⟩,⟨(R u49 Z2597 49),Z6056,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3591,(R (R Z6737 u68 68) u94 94),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3866,Z6920,(R Z164 u36 36)⟩,⟨(R u24 Z977 24),Z4845,(R Z7687 u118 118),(R u24 Z977 24)⟩,⟨Z1989,(R Z5440 u87 87),Z1989,Z1989⟩,⟨(R Z3012 u106 106),(R Z6226 u118 118),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u1 Z411 1),(R Z4164 u106 106),Z7062,(R u1 Z411 1)⟩,⟨(R u24 Z1188 24),(R Z4963 u87 87),(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨(R u108 (R u100 Z2285 100) 108),Z5698,(R u108 (R u100 Z2285 100) 108),(R u108 (R u100 Z2285 100) 108)⟩,⟨Z3201,(R Z6456 u98 98),Z3201,Z3201⟩⟩,⟨⟨(R u108 Z601 108),Z4448,(R Z7225 u118 118),(R u108 Z601 108)⟩,⟨Z1369,(R Z5146 u96 96),Z1369,Z1369⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z5962 u68 68),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3359,(R Z6600 u99 99),Z3359,Z3359⟩⟩,⟨⟨(R u79 Z749 79),Z4735,(R (R Z7435 u94 94) u99 99),(R u79 Z749 79)⟩,⟨(R u26 Z1511 26),Z5309,(R u26 Z1511 26),(R u26 Z1511 26)⟩,⟨(R Z2672 u36 36),Z6088,(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3639,(R Z6767 u68 68),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3718,(R Z6825 u68 68),(R u65 Z19 65)⟩,⟨(R u79 Z786 79),Z4766,(R (R Z7586 u94 94) u118 118),(R u79 Z786 79)⟩,⟨Z1629,Z5347,Z1629,Z1629⟩,⟨(R u63 Z2811 63),(R Z6130 u98 98),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u65 Z239 65),Z3984,(R Z6980 u118 118),(R u65 Z239 65)⟩,⟨(R (R (R Z1022 u68 68) u88 88) u116 116),Z4889,(R (R Z7728 u94 94) u118 118),(R (R (R Z1022 u68 68) u88 88) u116 116)⟩,⟨Z2084,(R Z5485 u87 87),Z2084,Z2084⟩,⟨(R u127 Z3063 127),Z6280,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z472,(R Z4256 u87 87),(R Z7115 u116 116),Z472⟩,⟨(R u26 Z1242 26),(R Z5038 u106 106),(R u26 Z1242 26),(R u26 Z1242 26)⟩,⟨Z2342,(R Z5742 u96 96),Z2342,Z2342⟩,⟨(R u127 Z3249 127),(R Z6512 u94 94),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4536 u96 96),(R Z7256 u98 98),(R u79 Z658 79)⟩,⟨Z1403,Z5207,Z1403,Z1403⟩,⟨(R u113 Z2526 113),(R Z6006 u68 68),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3465,(R Z6690 u116 116),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3763,(R (R Z6847 u68 68) u98 98),(R u1 Z36 1)⟩,⟨Z903,Z4786,(R (R Z7634 u94 94) u99 99),Z903⟩,⟨(R Z1789 u36 36),(R Z5370 u96 96),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2912,(R Z6163 u118 118),Z2912,Z2912⟩⟩,⟨⟨(R Z295 u102 102),Z4036,(R Z7001 u99 99),(R Z295 u102 102)⟩,⟨(R u24 Z1080 24),Z4908,(R (R Z7764 u98 98) u118 118),(R u24 Z1080 24)⟩,⟨(R Z2133 u106 106),(R Z5505 u87 87),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u108 Z3109 108),(R Z6342 u118 118),(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨Z512,Z4306,(R Z7136 u98 98),Z512⟩,⟨(R u26 Z1294 26),(R Z5073 u87 87),(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨(R u38 Z2359 38),(R Z5839 u106 106),(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨(R u63 Z3265 63),(R Z6547 u98 98),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z706,Z4632,Z7331,Z706⟩,⟨(R (R Z1441 u90 90) u96 96),Z5246,(R (R Z1441 u90 90) u96 96),(R (R Z1441 u90 90) u96 96)⟩,⟨(R u49 Z2544 49),Z6032,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3538,(R Z6715 u68 68),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3823,Z6895,(R u1 Z90 1)⟩,⟨(R Z964 u87 87),(R Z4809 u87 87),(R Z7659 u99 99),(R Z964 u87 87)⟩,⟨(R u38 Z1930 38),Z5408,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨Z2965,(R Z6196 u98 98),Z2965,Z2965⟩⟩,⟨⟨(R Z349 u87 87),Z4100,Z7040,(R Z349 u87 87)⟩,⟨(R (R (R Z1126 u88 88) u94 94) u118 118),Z4944,(R Z7817 u118 118),(R (R (R Z1126 u88 88) u94 94) u118 118)⟩,⟨Z2203,Z5648,Z2203,Z2203⟩,⟨(R u127 Z3163 127),Z6436,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z565,(R Z4352 u87 87),(R Z7171 u116 116),Z565⟩,⟨(R u26 Z1311 26),(R Z5116 u96 96),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨(R (R Z2396 u102 102) u106 106),Z5870,(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,⟨Z3318,(R Z6579 u99 99),Z3318,Z3318⟩⟩,⟨⟨(R u15 Z732 15),Z4696,(R Z7369 u99 99),(R u15 Z732 15)⟩,⟨(R Z1496 u94 94),(R Z5292 u106 106),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u49 Z2610 49),(R Z6062 u98 98),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3601,(R (R Z6745 u68 68) u116 116),Z3601,Z3601⟩⟩⟩,⟨⟨⟨Z194,Z3875,(R Z6930 u118 118),Z194⟩,⟨(R u24 Z981 24),(R Z4851 u96 96),(R (R Z7693 u94 94) u98 98),(R u24 Z981 24)⟩,⟨(R u104 Z2006 104),(R (R Z5447 u87 87) u106 106),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R (R Z3016 u90 90) u106 106),Z6231,(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨(R u65 Z434 65),Z4184,Z7081,(R u65 Z434 65)⟩,⟨(R u24 Z1192 24),(R Z4984 u106 106),(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨(R u108 (R Z2291 u106 106) 108),Z5707,(R u108 (R Z2291 u106 106) 108),(R u108 (R Z2291 u106 106) 108)⟩,⟨(R Z3224 u118 118),Z6464,(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u108 Z610 108),Z4468,Z7230,(R u108 Z610 108)⟩,⟨Z1376,(R Z5175 u106 106),Z1376,Z1376⟩,⟨(R (R Z2476 u40 40) u44 44),(R Z5970 u68 68),(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,⟨Z3395,(R Z6620 u116 116),Z3395,Z3395⟩⟩,⟨⟨(R u79 Z753 79),(R Z4744 u106 106),(R Z7443 u94 94),(R u79 Z753 79)⟩,⟨Z1515,(R Z5314 u87 87),Z1515,Z1515⟩,⟨(R u49 Z2707 49),(R Z6094 u118 118),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3647,(R Z6773 u68 68),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3733,(R (R (R Z6829 u68 68) u94 94) u98 98),(R u65 Z23 65)⟩,⟨(R Z810 u96 96),Z4771,(R (R Z7595 u98 98) u118 118),(R Z810 u96 96)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5355,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u127 Z2834 127),(R Z6135 u99 99),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u38 Z262 38),Z3997,(R Z6986 u94 94),(R u38 Z262 38)⟩,⟨Z1048,Z4894,(R (R Z7732 u94 94) u118 118),Z1048⟩,⟨Z2099,(R (R Z5490 u87 87) u106 106),Z2099,Z2099⟩,⟨Z3080,Z6292,Z3080,Z3080⟩⟩,⟨⟨(R u26 Z476 26),(R Z4269 u96 96),(R (R Z7119 u94 94) u99 99),(R u26 Z476 26)⟩,⟨Z1277,Z5054,Z1277,Z1277⟩,⟨Z2347,(R Z5746 u96 96),Z2347,Z2347⟩,⟨(R u127 Z3253 127),(R (R Z6522 u94 94) u116 116),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z671,(R Z4540 u96 96),Z7279,Z671⟩,⟨(R u26 Z1407 26),(R Z5214 u87 87),(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨(R u113 Z2531 113),(R Z6015 u68 68),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3491,(R Z6696 u118 118),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3771,(R Z6873 u68 68),(R u1 Z40 1)⟩,⟨(R Z912 u90 90),(R Z4792 u106 106),(R (R Z7641 u94 94) u118 118),(R Z912 u90 90)⟩,⟨(R u38 Z1875 38),Z5394,(R u38 Z1875 38),(R u38 Z1875 38)⟩,⟨(R u49 Z2929 49),Z6170,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R Z299 u102 102),Z4044,(R Z7013 u116 116),(R Z299 u102 102)⟩,⟨Z1086,Z4919,(R (R Z7768 u98 98) u118 118),Z1086⟩,⟨Z2142,(R Z5587 u96 96),Z2142,Z2142⟩,⟨(R Z3119 u116 116),Z6402,(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4320 u87 87),Z7146,(R u15 Z519 15)⟩,⟨(R u26 Z1298 26),(R Z5081 u106 106),(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨(R u38 Z2363 38),(R Z5846 u106 106),(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨(R u63 Z3269 63),(R (R Z6558 u98 98) u116 116),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z715,Z4648,(R Z7340 u116 116),Z715⟩,⟨(R (R Z1446 u90 90) u96 96),Z5256,(R (R Z1446 u90 90) u96 96),(R (R Z1446 u90 90) u96 96)⟩,⟨(R u49 Z2548 49),Z6038,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3566,(R Z6723 u68 68),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3847,Z6900,(R u65 Z126 65)⟩,⟨(R Z969 u87 87),(R Z4827 u96 96),Z7666,(R Z969 u87 87)⟩,⟨(R u38 Z1934 38),Z5414,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨Z2977,Z6203,Z2977,Z2977⟩⟩,⟨⟨(R u24 Z365 24),Z4116,Z7047,(R u24 Z365 24)⟩,⟨(R u24 Z1133 24),Z4949,(R (R Z7840 u116 116) u118 118),(R u24 Z1133 24)⟩,⟨(R u108 Z2218 108),(R Z5657 u96 96),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨Z3177,(R Z6444 u118 118),Z3177,Z3177⟩⟩,⟨⟨Z586,(R Z4362 u87 87),(R Z7185 u116 116),Z586⟩,⟨Z1341,Z5136,Z1341,Z1341⟩,⟨(R (R Z2400 u102 102) u106 106),Z5878,(R (R Z2400 u102 102) u106 106),(R (R Z2400 u102 102) u106 106)⟩,⟨Z3324,(R Z6588 u99 99),Z3324,Z3324⟩⟩,⟨⟨(R u15 Z741 15),Z4712,(R Z7396 u116 116),(R u15 Z741 15)⟩,⟨Z1502,(R Z5296 u106 106),Z1502,Z1502⟩,⟨Z2654,(R Z6067 u99 99),Z2654,Z2654⟩,⟨Z3616,(R Z6751 u68 68),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3880,(R Z6943 u116 116),(R u1 Z207 1)⟩,⟨Z985,(R Z4855 u96 96),(R (R Z7697 u94 94) u99 99),Z985⟩,⟨(R u104 (R u100 Z2061 100) 104),(R Z5451 u87 87),(R u104 (R u100 Z2061 100) 104),(R u104 (R u100 Z2061 100) 104)⟩,⟨(R u63 Z3023 63),Z6244,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u65 Z446 65),Z4204,Z7099,(R u65 Z446 65)⟩,⟨(R u24 Z1196 24),(R Z4991 u96 96),(R u24 Z1196 24),(R u24 Z1196 24)⟩,⟨Z2313,(R Z5730 u96 96),Z2313,Z2313⟩,⟨(R (R Z3228 u94 94) u118 118),(R Z6482 u116 116),(R (R Z3228 u94 94) u118 118),(R (R Z3228 u94 94) u118 118)⟩⟩,⟨⟨(R u15 Z620 15),Z4484,Z7237,(R u15 Z620 15)⟩,⟨Z1390,Z5183,Z1390,Z1390⟩,⟨(R u108 (R u104 Z2491 104) 108),(R Z5983 u68 68),(R u108 (R u104 Z2491 104) 108),(R u108 (R u104 Z2491 104) 108)⟩,⟨Z3434,Z6627,Z3434,Z3434⟩⟩,⟨⟨Z758,Z4749,Z7467,Z758⟩,⟨(R u26 Z1519 26),(R (R Z5320 u87 87) u106 106),(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u113 Z2739 113),Z6099,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3672,(R Z6778 u68 68),Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3739,(R (R (R Z6836 u68 68) u94 94) u116 116),(R u65 Z27 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4777 u106 106),(R Z7610 u118 118),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u38 Z1729 38),Z5360,(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨(R u127 Z2849 127),Z6146,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z275,(R Z4006 u96 96),(R Z6991 u94 94),Z275⟩,⟨(R Z1071 u87 87),Z4899,(R Z7744 u98 98),(R Z1071 u87 87)⟩,⟨Z2108,(R Z5495 u87 87),Z2108,Z2108⟩,⟨Z3093,(R Z6308 u94 94),Z3093,Z3093⟩⟩,⟨⟨Z486,(R Z4286 u106 106),(R (R Z7126 u94 94) u118 118),Z486⟩,⟨(R Z1285 u90 90),Z5061,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2351,(R Z5750 u96 96),Z2351,Z2351⟩,⟨(R u127 Z3257 127),(R Z6530 u94 94),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z692,(R Z4544 u96 96),Z7289,Z692⟩,⟨Z1411,(R Z5219 u87 87),Z1411,Z1411⟩,⟨(R u113 Z2535 113),(R (R Z6022 u68 68) u118 118),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3500,(R (R Z6702 u116 116) u118 118),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3794,(R (R (R Z6881 u68 68) u116 116) u118 118),(R u1 Z44 1)⟩,⟨Z917,Z4797,(R Z7646 u98 98),Z917⟩,⟨Z1897,(R Z5398 u106 106),Z1897,Z1897⟩,⟨(R u113 Z2946 113),Z6184,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u15 Z315 15),Z4060,(R Z7024 u116 116),(R u15 Z315 15)⟩,⟨(R u24 Z1090 24),Z4925,(R (R (R Z7794 u99 99) u116 116) u118 118),(R u24 Z1090 24)⟩,⟨Z2146,(R Z5603 u96 96),Z2146,Z2146⟩,⟨(R u63 Z3128 63),(R Z6410 u98 98),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z544 79),(R (R Z4326 u87 87) u96 96),Z7151,(R u79 Z544 79)⟩,⟨(R u26 Z1302 26),Z5087,(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨Z2367,(R Z5851 u106 106),Z2367,Z2367⟩,⟨(R u63 Z3273 63),(R (R Z6563 u98 98) u118 118),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R Z721 u94 94),(R Z4664 u106 106),(R (R Z7350 u94 94) u116 116),(R Z721 u94 94)⟩,⟨Z1466,(R Z5262 u96 96),Z1466,Z1466⟩,⟨(R (R (R Z2593 u98 98) u116 116) u118 118),Z6051,(R (R (R Z2593 u98 98) u116 116) u118 118),(R (R (R Z2593 u98 98) u116 116) u118 118)⟩,⟨Z3575,(R Z6731 u68 68),Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z149,Z3861,Z6909,Z149⟩,⟨Z973,Z4836,(R Z7683 u118 118),Z973⟩,⟨(R u38 Z1944 38),(R Z5431 u87 87),(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R u26 Z2984 26),Z6219,(R u26 Z2984 26),(R u26 Z2984 26)⟩⟩,⟨⟨(R u104 Z383 104),Z4140,Z7052,(R u104 Z383 104)⟩,⟨(R u24 Z1184 24),(R (R Z4955 u87 87) u96 96),(R Z7851 u118 118),(R u24 Z1184 24)⟩,⟨(R u108 Z2275 108),(R Z5661 u96 96),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z3197,(R Z6451 u94 94),Z3197,Z3197⟩⟩,⟨⟨(R Z590 u44 44),Z4424,(R Z7216 u94 94),(R Z590 u44 44)⟩,⟨Z1363,(R Z5142 u96 96),Z1363,Z1363⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z5956 u68 68),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3351,(R (R Z6595 u99 99) u118 118),Z3351,Z3351⟩⟩,⟨⟨(R u79 Z745 79),Z4728,Z7426,(R u79 Z745 79)⟩,⟨(R u26 Z1506 26),Z5300,(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R Z2668 u36 36),Z6072,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3632,(R Z6760 u68 68),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3885,(R Z6968 u116 116),(R u65 Z221 65)⟩,⟨(R u24 Z989 24),Z4877,(R Z7708 u94 94),(R u24 Z989 24)⟩,⟨(R u104 Z2065 104),(R (R (R Z5457 u87 87) u96 96) u106 106),(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u127 Z3045 127),(R Z6252 u94 94),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u65 Z452 65),Z4224,(R Z7105 u118 118),(R u65 Z452 65)⟩,⟨(R u24 Z1200 24),(R Z5007 u96 96),(R u24 Z1200 24),(R u24 Z1200 24)⟩,⟨Z2318,(R (R Z5734 u96 96) u106 106),Z2318,Z2318⟩,⟨(R u63 Z3235 63),Z6492,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z634 15),Z4504,(R (R Z7245 u94 94) u116 116),(R u15 Z634 15)⟩,⟨(R u26 Z1395 26),Z5190,(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨(R u49 Z2509 49),(R (R Z5990 u68 68) u98 98),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3451,(R Z6662 u116 116),Z3451,Z3451⟩⟩,⟨⟨(R u15 Z762 15),(R Z4753 u87 87),Z7574,(R u15 Z762 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5324 u87 87),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R Z2750 u118 118),Z6106,(R Z2750 u118 118),(R Z2750 u118 118)⟩,⟨Z3684,(R (R Z6808 u68 68) u98 98),Z3684,Z3684⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3708,(R (R Z6819 u68 68) u98 98),(R u1 Z5 1)⟩,⟨(R u15 Z767 15),(R Z4761 u106 106),(R Z7582 u94 94),(R u15 Z767 15)⟩,⟨(R u24 Z1617 24),Z5344,(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨Z2775,Z6124,Z2775,Z2775⟩⟩,⟨⟨(R u65 Z233 65),Z3958,Z6974,(R u65 Z233 65)⟩,⟨(R (R (R Z1019 u68 68) u88 88) u116 116),(R Z4886 u106 106),(R (R Z7721 u94 94) u118 118),(R (R (R Z1019 u68 68) u88 88) u116 116)⟩,⟨(R u104 Z2076 104),(R (R Z5462 u87 87) u96 96),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u127 Z3057 127),Z6264,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u26 Z465 26),Z4240,Z7110,(R u26 Z465 26)⟩,⟨Z1235,(R Z5029 u106 106),Z1235,Z1235⟩,⟨Z2330,(R Z5739 u96 96),Z2330,Z2330⟩,⟨(R u63 Z3244 63),(R (R Z6500 u94 94) u99 99),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4529 u96 96),(R Z7253 u98 98),(R u79 Z648 79)⟩,⟨Z1400,Z5204,Z1400,Z1400⟩,⟨(R u49 Z2517 49),(R (R Z5996 u68 68) u99 99),(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨Z3458,Z6670,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3760,(R (R Z6844 u68 68) u98 98),(R u65 Z32 65)⟩,⟨Z864,Z4782,(R Z7631 u116 116),Z864⟩,⟨(R Z1786 u36 36),(R Z5367 u96 96),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u24 Z2877 24),(R Z6158 u116 116),(R u24 Z2877 24),(R u24 Z2877 24)⟩⟩,⟨⟨Z287,Z4028,(R (R Z6998 u98 98) u116 116),Z287⟩,⟨(R u24 Z1077 24),Z4904,(R (R Z7756 u98 98) u116 116),(R u24 Z1077 24)⟩,⟨Z2128,(R Z5502 u87 87),Z2128,Z2128⟩,⟨(R u108 Z3100 108),Z6334,(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R (R Z509 u90 90) u106 106),Z4300,(R Z7133 u98 98),(R (R Z509 u90 90) u106 106)⟩,⟨(R u26 Z1291 26),Z5070,(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨(R u38 Z2356 38),Z5824,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R u127 Z3262 127),(R Z6538 u98 98),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨Z697,(R Z4552 u96 96),(R Z7305 u118 118),Z697⟩,⟨Z1429,(R Z5240 u106 106),Z1429,Z1429⟩,⟨Z2541,(R Z6028 u68 68),Z2541,Z2541⟩,⟨Z3524,(R Z6710 u118 118),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u98 98),Z3811,(R Z6890 u94 94),(R (R Z87 u68 68) u98 98)⟩,⟨Z952,(R (R Z4806 u87 87) u106 106),(R Z7652 u99 99),Z952⟩,⟨(R Z1922 u102 102),Z5404,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u113 Z2956 113),(R Z6192 u94 94),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z335 79),Z4092,(R (R Z7034 u116 116) u118 118),(R u79 Z335 79)⟩,⟨(R (R Z1123 u88 88) u94 94),Z4936,Z7814,(R (R Z1123 u88 88) u94 94)⟩,⟨(R Z2159 u44 44),(R Z5636 u106 106),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u127 Z3153 127),Z6428,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4343 u87 87) u106 106),(R Z7168 u118 118),(R u79 Z556 79)⟩,⟨(R u26 Z1307 26),(R Z5099 u87 87),(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨Z2384,Z5865,Z2384,Z2384⟩,⟨(R u127 Z3295 127),(R Z6570 u99 99),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u15 Z728 15),Z4684,(R (R Z7359 u98 98) u116 116),(R u15 Z728 15)⟩,⟨Z1490,(R Z5267 u96 96),Z1490,Z1490⟩,⟨(R u49 Z2598 49),(R Z6058 u94 94),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3593,(R (R Z6738 u68 68) u98 98),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3868,(R Z6921 u94 94),(R Z165 u36 36)⟩,⟨Z978,Z4846,(R (R (R Z7688 u94 94) u98 98) u99 99),Z978⟩,⟨Z1990,(R Z5441 u87 87),Z1990,Z1990⟩,⟨(R Z3013 u90 90),(R Z6227 u118 118),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u1 Z414 1),Z4168,Z7067,(R u1 Z414 1)⟩,⟨(R u24 Z1189 24),(R Z4964 u87 87),(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨(R u108 (R u100 Z2286 100) 108),Z5701,(R u108 (R u100 Z2286 100) 108),(R u108 (R u100 Z2286 100) 108)⟩,⟨Z3203,(R Z6458 u99 99),Z3203,Z3203⟩⟩,⟨⟨Z603,Z4452,Z7226,Z603⟩,⟨Z1370,(R Z5147 u96 96),Z1370,Z1370⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z5963 u68 68),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3372,Z6615,Z3372,Z3372⟩⟩,⟨⟨(R u79 Z750 79),(R Z4736 u87 87),(R Z7440 u94 94),(R u79 Z750 79)⟩,⟨(R u26 Z1512 26),Z5310,(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨(R Z2673 u36 36),(R Z6090 u116 116),(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3641,(R (R Z6768 u68 68) u94 94),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3719,(R (R Z6826 u68 68) u116 116),(R u65 Z20 65)⟩,⟨(R u79 Z788 79),Z4767,(R Z7587 u94 94),(R u79 Z788 79)⟩,⟨Z1659,Z5348,Z1659,Z1659⟩,⟨(R u63 Z2814 63),(R Z6131 u98 98),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z244,Z3986,Z6981,Z244⟩,⟨Z1023,Z4890,(R Z7729 u94 94),Z1023⟩,⟨Z2086,(R Z5486 u87 87),Z2086,Z2086⟩,⟨Z3068,(R Z6286 u118 118),Z3068,Z3068⟩⟩,⟨⟨(R u26 Z473 26),Z4262,(R Z7116 u118 118),(R u26 Z473 26)⟩,⟨Z1254,(R Z5039 u106 106),Z1254,Z1254⟩,⟨Z2343,(R Z5743 u96 96),Z2343,Z2343⟩,⟨(R u127 Z3250 127),(R Z6518 u94 94),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4537 u96 96),Z7268,(R u79 Z659 79)⟩,⟨Z1404,(R Z5209 u87 87),Z1404,Z1404⟩,⟨(R u113 Z2527 113),(R Z6007 u68 68),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3467,(R Z6691 u116 116),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3764,(R (R Z6861 u68 68) u118 118),(R u1 Z37 1)⟩,⟨Z906,Z4787,(R Z7635 u94 94),Z906⟩,⟨Z1871,(R Z5371 u96 96),Z1871,Z1871⟩,⟨(R u49 Z2920 49),(R Z6164 u118 118),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R Z296 u102 102),Z4040,(R (R Z7007 u99 99) u118 118),(R Z296 u102 102)⟩,⟨Z1083,(R Z4910 u96 96),(R Z7765 u98 98),Z1083⟩,⟨(R Z2134 u106 106),(R Z5506 u87 87),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3110,(R Z6344 u118 118),Z3110,Z3110⟩⟩,⟨⟨(R u15 Z513 15),Z4308,(R Z7139 u99 99),(R u15 Z513 15)⟩,⟨(R u26 Z1295 26),Z5075,(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨Z2360,(R Z5841 u106 106),Z2360,Z2360⟩,⟨(R u63 Z3266 63),(R Z6548 u98 98),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z708,Z4636,(R Z7333 u98 98),Z708⟩,⟨(R (R Z1442 u90 90) u96 96),(R Z5247 u96 96),(R (R Z1442 u90 90) u96 96),(R (R Z1442 u90 90) u96 96)⟩,⟨(R u49 Z2545 49),Z6034,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3546,(R Z6719 u68 68),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3827,Z6897,(R u1 Z91 1)⟩,⟨(R Z965 u87 87),(R Z4810 u87 87),Z7663,(R Z965 u87 87)⟩,⟨(R u38 Z1931 38),Z5411,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨Z2966,(R Z6198 u99 99),Z2966,Z2966⟩⟩,⟨⟨Z353,Z4104,Z7041,Z353⟩,⟨(R (R Z1127 u94 94) u118 118),(R Z4945 u106 106),(R Z7837 u116 116),(R (R Z1127 u94 94) u118 118)⟩,⟨Z2204,Z5652,Z2204,Z2204⟩,⟨(R u127 Z3164 127),(R Z6438 u116 116),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z567,(R Z4354 u87 87),(R Z7172 u118 118),Z567⟩,⟨(R u26 Z1312 26),(R Z5127 u96 96),(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨(R Z2397 u106 106),Z5871,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨Z3319,(R Z6580 u99 99),Z3319,Z3319⟩⟩,⟨⟨(R u15 Z733 15),Z4700,Z7387,(R u15 Z733 15)⟩,⟨(R Z1497 u94 94),(R Z5293 u106 106),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u113 Z2633 113),(R Z6063 u98 98),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3613,(R (R Z6746 u68 68) u118 118),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3876,(R Z6935 u94 94),(R u1 Z200 1)⟩,⟨(R u24 Z982 24),(R (R Z4852 u96 96) u106 106),(R (R (R Z7694 u94 94) u98 98) u116 116),(R u24 Z982 24)⟩,⟨(R u104 Z2007 104),(R Z5448 u87 87),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R (R Z3017 u90 90) u106 106),Z6232,(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩⟩,⟨⟨(R u65 Z437 65),Z4188,Z7095,(R u65 Z437 65)⟩,⟨(R u24 Z1193 24),Z4987,(R u24 Z1193 24),(R u24 Z1193 24)⟩,⟨Z2295,(R (R Z5725 u96 96) u106 106),Z2295,Z2295⟩,⟨(R (R Z3225 u94 94) u118 118),Z6470,(R (R Z3225 u94 94) u118 118),(R (R Z3225 u94 94) u118 118)⟩⟩,⟨⟨(R Z612 u68 68),(R Z4469 u96 96),Z7234,(R Z612 u68 68)⟩,⟨Z1381,(R Z5176 u106 106),Z1381,Z1381⟩,⟨(R Z2477 u44 44),(R Z5978 u68 68),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3420,(R Z6622 u118 118),Z3420,Z3420⟩⟩,⟨⟨(R u79 Z754 79),Z4746,(R (R Z7450 u98 98) u116 116),(R u79 Z754 79)⟩,⟨Z1516,(R Z5315 u87 87),Z1516,Z1516⟩,⟨(R u49 Z2717 49),(R Z6095 u118 118),(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3649,(R Z6775 u68 68),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3735,(R (R (R Z6830 u68 68) u94 94) u99 99),(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4772,(R Z7596 u98 98),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5356 u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u127 Z2837 127),(R Z6136 u99 99),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u38 Z263 38),Z4000,(R Z6988 u94 94),(R u38 Z263 38)⟩,⟨Z1057,Z4895,(R (R Z7733 u98 98) u99 99),Z1057⟩,⟨Z2104,(R (R Z5491 u87 87) u106 106),Z2104,Z2104⟩,⟨Z3082,Z6298,Z3082,Z3082⟩⟩,⟨⟨(R u26 Z478 26),(R Z4270 u96 96),(R Z7120 u94 94),(R u26 Z478 26)⟩,⟨Z1280,Z5057,Z1280,Z1280⟩,⟨Z2348,(R Z5747 u96 96),Z2348,Z2348⟩,⟨(R u127 Z3254 127),(R (R Z6526 u94 94) u118 118),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z677,(R Z4541 u96 96),Z7282,Z677⟩,⟨(R u26 Z1408 26),(R (R Z5215 u87 87) u106 106),(R u26 Z1408 26),(R u26 Z1408 26)⟩,⟨(R u113 Z2532 113),(R Z6016 u68 68),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3495,Z6698,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3773,(R (R Z6878 u68 68) u116 116),(R u1 Z41 1)⟩,⟨Z913,Z4794,(R Z7642 u94 94),Z913⟩,⟨(R u38 Z1879 38),Z5395,(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R u49 Z2932 49),Z6172,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z300,Z4048,(R Z7014 u118 118),Z300⟩,⟨(R u24 Z1087 24),Z4921,(R Z7772 u99 99),(R u24 Z1087 24)⟩,⟨Z2143,(R Z5600 u96 96),Z2143,Z2143⟩,⟨Z3124,Z6404,Z3124,Z3124⟩⟩,⟨⟨(R u15 Z531 15),(R Z4322 u87 87),Z7148,(R u15 Z531 15)⟩,⟨(R u26 Z1299 26),Z5084,(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨Z2364,(R Z5847 u106 106),Z2364,Z2364⟩,⟨(R u63 Z3270 63),(R (R Z6559 u98 98) u116 116),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R Z718 u94 94),(R Z4652 u106 106),(R Z7341 u118 118),(R Z718 u94 94)⟩,⟨Z1447,Z5257,Z1447,Z1447⟩,⟨(R u49 Z2549 49),Z6042,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3570,(R (R Z6728 u68 68) u116 116),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3854,Z6902,(R u65 Z128 65)⟩,⟨Z970,Z4832,(R Z7676 u118 118),Z970⟩,⟨(R u38 Z1941 38),Z5415,(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R u26 Z2978 26),Z6210,(R u26 Z2978 26),(R u26 Z2978 26)⟩⟩,⟨⟨(R u24 Z367 24),Z4120,Z7049,(R u24 Z367 24)⟩,⟨(R u24 Z1135 24),Z4950,(R Z7841 u116 116),(R u24 Z1135 24)⟩,⟨(R u108 Z2219 108),(R Z5658 u96 96),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3194,Z6446,Z3194,Z3194⟩⟩,⟨⟨(R Z587 u44 44),(R Z4364 u87 87),(R Z7191 u94 94),(R Z587 u44 44)⟩,⟨Z1343,Z5137,Z1343,Z1343⟩,⟨Z2401,Z5886,Z2401,Z2401⟩,⟨Z3325,(R (R Z6590 u99 99) u116 116),Z3325,Z3325⟩⟩,⟨⟨(R u79 Z742 79),Z4716,Z7422,(R u79 Z742 79)⟩,⟨Z1503,(R Z5297 u106 106),Z1503,Z1503⟩,⟨Z2656,(R Z6068 u99 99),Z2656,Z2656⟩,⟨Z3618,(R Z6752 u68 68),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3881,(R Z6944 u118 118),(R u1 Z211 1)⟩,⟨Z986,(R Z4856 u96 96),(R (R (R Z7702 u94 94) u99 99) u116 116),Z986⟩,⟨(R u104 (R u100 Z2062 100) 104),(R Z5452 u87 87),(R u104 (R u100 Z2062 100) 104),(R u104 (R u100 Z2062 100) 104)⟩,⟨(R u63 Z3024 63),Z6246,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u65 Z447 65),Z4208,Z7101,(R u65 Z447 65)⟩,⟨(R u24 Z1197 24),Z5001,(R u24 Z1197 24),(R u24 Z1197 24)⟩,⟨Z2314,(R Z5731 u96 96),Z2314,Z2314⟩,⟨(R (R Z3229 u94 94) u118 118),(R Z6483 u116 116),(R (R Z3229 u94 94) u118 118),(R (R Z3229 u94 94) u118 118)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4488 u106 106),(R (R Z7238 u94 94) u98 98),(R u15 Z621 15)⟩,⟨Z1392,Z5186,Z1392,Z1392⟩,⟨(R u104 Z2494 104),(R Z5984 u68 68),(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨Z3437,Z6628,Z3437,Z3437⟩⟩,⟨⟨(R u15 Z759 15),Z4750,(R (R Z7486 u116 116) u118 118),(R u15 Z759 15)⟩,⟨Z1520,(R Z5321 u87 87),Z1520,Z1520⟩,⟨(R u113 Z2743 113),Z6100,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3680,(R (R Z6782 u68 68) u94 94),Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3742,(R (R (R Z6837 u68 68) u94 94) u118 118),(R u65 Z28 65)⟩,⟨(R u113 (R u65 Z847 65) 113),Z4778,Z7611,(R u113 (R u65 Z847 65) 113)⟩,⟨(R u38 Z1730 38),Z5361,(R u38 Z1730 38),(R u38 Z1730 38)⟩,⟨(R Z2855 u87 87),Z6147,(R Z2855 u87 87),(R Z2855 u87 87)⟩⟩,⟨⟨Z276,(R Z4007 u96 96),(R (R Z6992 u98 98) u99 99),Z276⟩,⟨(R Z1072 u87 87),Z4900,(R (R Z7745 u98 98) u116 116),(R Z1072 u87 87)⟩,⟨Z2109,(R Z5496 u87 87),Z2109,Z2109⟩,⟨(R Z3094 u44 44),(R Z6310 u98 98),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨Z496,(R Z4288 u106 106),(R Z7127 u94 94),Z496⟩,⟨(R Z1286 u90 90),(R Z5062 u96 96),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2352,(R Z5751 u96 96),Z2352,Z2352⟩,⟨(R u127 Z3258 127),(R Z6532 u94 94),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z693,(R Z4545 u96 96),(R (R Z7290 u116 116) u118 118),Z693⟩,⟨Z1412,(R Z5220 u87 87),Z1412,Z1412⟩,⟨(R u113 Z2537 113),(R (R Z6023 u68 68) u118 118),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3505,(R (R Z6703 u116 116) u118 118),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3795,(R (R Z6882 u68 68) u116 116),(R u1 Z45 1)⟩,⟨Z922,Z4798,(R Z7648 u98 98),Z922⟩,⟨Z1911,(R Z5399 u106 106),Z1911,Z1911⟩,⟨(R u113 Z2947 113),Z6186,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u15 Z318 15),(R Z4064 u87 87),Z7026,(R u15 Z318 15)⟩,⟨(R u24 Z1091 24),(R Z4926 u96 96),Z7804,(R u24 Z1091 24)⟩,⟨Z2153,(R Z5604 u96 96),Z2153,Z2153⟩,⟨(R u63 Z3138 63),(R Z6411 u98 98),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u79 Z545 79),(R (R Z4327 u87 87) u96 96),Z7159,(R u79 Z545 79)⟩,⟨(R u26 Z1303 26),(R Z5090 u87 87),(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨(R u38 Z2368 38),(R Z5852 u106 106),(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R u63 Z3274 63),(R (R Z6564 u98 98) u118 118),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R Z722 u94 94),(R Z4668 u106 106),(R (R Z7351 u94 94) u118 118),(R Z722 u94 94)⟩,⟨Z1468,(R Z5263 u96 96),Z1468,Z1468⟩,⟨Z2594,Z6052,Z2594,Z2594⟩,⟨Z3578,(R Z6732 u68 68),Z3578,Z3578⟩⟩⟩,⟨⟨⟨Z152,Z3862,(R Z6914 u116 116),Z152⟩,⟨Z974,Z4837,Z7684,Z974⟩,⟨(R (R u38 Z1948 38) u40 40),(R (R Z5432 u87 87) u96 96),(R (R u38 Z1948 38) u40 40),(R (R u38 Z1948 38) u40 40)⟩,⟨Z2986,Z6220,Z2986,Z2986⟩⟩,⟨⟨(R u104 Z394 104),Z4144,(R Z7057 u94 94),(R u104 Z394 104)⟩,⟨(R u24 Z1185 24),(R Z4958 u87 87),(R (R Z7852 u116 116) u118 118),(R u24 Z1185 24)⟩,⟨(R u108 (R u100 Z2276 100) 108),(R Z5662 u96 96),(R u108 (R u100 Z2276 100) 108),(R u108 (R u100 Z2276 100) 108)⟩,⟨Z3198,(R Z6452 u94 94),Z3198,Z3198⟩⟩,⟨⟨(R Z591 u44 44),(R Z4428 u96 96),(R Z7217 u98 98),(R Z591 u44 44)⟩,⟨Z1364,(R Z5143 u96 96),Z1364,Z1364⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z5958 u68 68),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3352,(R (R Z6596 u99 99) u118 118),Z3352,Z3352⟩⟩,⟨⟨(R u79 Z746 79),Z4732,Z7430,(R u79 Z746 79)⟩,⟨(R u26 Z1507 26),Z5303,(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨Z2669,Z6079,Z2669,Z2669⟩,⟨Z3633,(R (R Z6761 u68 68) u116 116),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3886,(R Z6969 u118 118),(R u65 Z225 65)⟩,⟨Z990,Z4879,(R (R Z7709 u94 94) u116 116),Z990⟩,⟨(R u104 Z2066 104),(R (R Z5458 u87 87) u96 96),(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u127 Z3049 127),(R Z6254 u98 98),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z455,(R Z4225 u106 106),Z7106,Z455⟩,⟨(R u24 Z1201 24),(R Z5008 u96 96),(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨Z2319,(R (R Z5735 u96 96) u106 106),Z2319,Z2319⟩,⟨(R u63 Z3237 63),(R (R Z6494 u94 94) u98 98),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z643,Z4508,(R (R Z7246 u94 94) u118 118),Z643⟩,⟨(R u26 Z1396 26),Z5191,(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨(R u49 Z2511 49),(R (R Z5991 u68 68) u98 98),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3452,(R Z6663 u116 116),Z3452,Z3452⟩⟩,⟨⟨(R u15 Z763 15),Z4755,(R Z7575 u116 116),(R u15 Z763 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5325 u87 87),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u38 Z2761 38),Z6110,(R u38 Z2761 38),(R u38 Z2761 38)⟩,⟨Z3686,(R (R Z6815 u68 68) u116 116),Z3686,Z3686⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3710,(R Z6821 u68 68),(R u1 Z8 1)⟩,⟨(R u15 Z768 15),Z4764,(R Z7584 u94 94),(R u15 Z768 15)⟩,⟨(R u24 Z1620 24),(R Z5345 u106 106),(R u24 Z1620 24),(R u24 Z1620 24)⟩,⟨Z2806,(R Z6126 u94 94),Z2806,Z2806⟩⟩,⟨⟨(R u65 Z237 65),Z3976,Z6978,(R u65 Z237 65)⟩,⟨(R (R Z1020 u68 68) u116 116),(R Z4887 u106 106),(R Z7722 u94 94),(R (R Z1020 u68 68) u116 116)⟩,⟨(R u104 (R Z2080 u102 102) 104),(R (R Z5463 u87 87) u96 96),(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨(R u127 Z3061 127),Z6272,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u26 Z469 26),Z4244,Z7112,(R u26 Z469 26)⟩,⟨(R u26 Z1236 26),Z5034,(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2331,(R Z5740 u96 96),Z2331,Z2331⟩,⟨(R u63 Z3247 63),(R Z6503 u94 94),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4531 u96 96),(R (R Z7254 u98 98) u116 116),(R u79 Z656 79)⟩,⟨Z1401,Z5205,Z1401,Z1401⟩,⟨(R u49 Z2524 49),(R Z5998 u68 68),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3460,Z6671,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3761,(R (R (R Z6845 u68 68) u98 98) u116 116),(R u65 Z34 65)⟩,⟨Z887,Z4783,(R Z7632 u118 118),Z887⟩,⟨(R Z1787 u36 36),(R Z5368 u96 96),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R Z2880 u40 40),(R Z6159 u116 116),(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨Z290,Z4032,(R (R Z6999 u98 98) u118 118),Z290⟩,⟨(R u24 Z1078 24),Z4905,(R Z7758 u98 98),(R u24 Z1078 24)⟩,⟨(R Z2130 u106 106),(R Z5503 u87 87),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z3101,Z6336,Z3101,Z3101⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),Z4301,(R (R Z7134 u98 98) u116 116),(R (R Z510 u90 90) u106 106)⟩,⟨(R u26 Z1292 26),Z5071,(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨(R u38 Z2357 38),Z5828,(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R u127 Z3263 127),(R Z6539 u98 98),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z702,(R Z4624 u106 106),(R Z7321 u94 94),Z702⟩,⟨Z1430,Z5243,Z1430,Z1430⟩,⟨(R u49 Z2542 49),Z6030,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3525,(R Z6711 u118 118),Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z88,Z3813,(R Z6891 u98 98),Z88⟩,⟨Z953,(R Z4807 u87 87),(R Z7656 u99 99),Z953⟩,⟨Z1923,Z5405,Z1923,Z1923⟩,⟨(R u113 Z2958 113),(R Z6194 u98 98),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4096 u106 106),(R Z7035 u116 116),(R u79 Z341 79)⟩,⟨(R (R (R Z1124 u88 88) u94 94) u118 118),(R Z4937 u87 87),(R (R Z7815 u116 116) u118 118),(R (R (R Z1124 u88 88) u94 94) u118 118)⟩,⟨(R Z2162 u44 44),Z5639,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u127 Z3154 127),Z6434,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4344 u87 87) u106 106),Z7169,(R u79 Z557 79)⟩,⟨(R u26 Z1308 26),(R Z5100 u87 87),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2390,Z5867,Z2390,Z2390⟩,⟨(R Z3316 u96 96),(R Z6571 u99 99),(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩,⟨⟨(R u15 Z730 15),Z4688,(R Z7361 u98 98),(R u15 Z730 15)⟩,⟨(R Z1494 u94 94),(R Z5285 u106 106),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u49 Z2606 49),(R Z6059 u94 94),(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3595,(R Z6742 u68 68),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R Z166 u36 36),Z3873,(R Z6922 u98 98),(R Z166 u36 36)⟩,⟨Z979,Z4847,(R (R Z7689 u94 94) u98 98),Z979⟩,⟨(R Z2001 u40 40),(R Z5442 u87 87),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R (R Z3014 u90 90) u106 106),(R Z6228 u118 118),(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩⟩,⟨⟨(R u1 Z415 1),Z4176,(R Z7071 u94 94),(R u1 Z415 1)⟩,⟨(R u24 Z1190 24),(R Z4965 u87 87),(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨(R u108 Z2287 108),Z5704,(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨Z3209,(R Z6460 u99 99),Z3209,Z3209⟩⟩,⟨⟨(R u108 Z604 108),Z4456,(R Z7227 u94 94),(R u108 Z604 108)⟩,⟨Z1371,(R Z5173 u106 106),Z1371,Z1371⟩,⟨Z2454,(R Z5964 u68 68),Z2454,Z2454⟩,⟨Z3375,Z6616,Z3375,Z3375⟩⟩,⟨⟨(R u79 Z751 79),Z4738,(R (R Z7441 u94 94) u116 116),(R u79 Z751 79)⟩,⟨(R u26 Z1513 26),Z5311,(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨Z2700,(R Z6091 u116 116),Z2700,Z2700⟩,⟨Z3642,(R (R Z6769 u68 68) u98 98),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3722,(R (R Z6827 u68 68) u118 118),(R u65 Z21 65)⟩,⟨(R u79 Z789 79),Z4768,(R (R Z7588 u98 98) u99 99),(R u79 Z789 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5350,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u63 Z2815 63),(R Z6132 u98 98),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z247,Z3988,(R (R Z6982 u94 94) u98 98),Z247⟩,⟨Z1025,Z4891,(R (R (R Z7730 u94 94) u116 116) u118 118),Z1025⟩,⟨Z2087,(R (R Z5488 u87 87) u106 106),Z2087,Z2087⟩,⟨Z3071,(R Z6288 u118 118),Z3071,Z3071⟩⟩,⟨⟨Z474,Z4264,Z7117,Z474⟩,⟨Z1273,(R Z5040 u106 106),Z1273,Z1273⟩,⟨Z2344,(R Z5744 u96 96),Z2344,Z2344⟩,⟨(R u127 Z3251 127),(R Z6519 u94 94),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4538 u96 96),(R Z7269 u116 116),(R u79 Z660 79)⟩,⟨(R u26 Z1405 26),(R Z5210 u87 87),(R u26 Z1405 26),(R u26 Z1405 26)⟩,⟨(R u113 Z2528 113),(R Z6008 u68 68),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3488,(R Z6694 u118 118),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3765,(R Z6862 u68 68),(R u1 Z38 1)⟩,⟨Z909,(R Z4788 u96 96),(R Z7639 u94 94),Z909⟩,⟨(R u38 Z1873 38),(R Z5372 u96 96),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u49 Z2921 49),Z6166,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R Z297 u102 102),Z4041,(R Z7008 u99 99),(R Z297 u102 102)⟩,⟨Z1084,Z4917,(R (R (R Z7766 u98 98) u116 116) u118 118),Z1084⟩,⟨Z2135,(R Z5507 u87 87),Z2135,Z2135⟩,⟨(R u108 Z3113 108),Z6346,(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R u15 Z517 15),Z4310,(R Z7141 u99 99),(R u15 Z517 15)⟩,⟨(R u26 Z1296 26),Z5076,(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2361,(R Z5843 u106 106),Z2361,Z2361⟩,⟨(R u63 Z3267 63),(R Z6555 u98 98),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z710,Z4640,Z7335,Z710⟩,⟨(R (R Z1443 u90 90) u96 96),(R Z5251 u106 106),(R (R Z1443 u90 90) u96 96),(R (R Z1443 u90 90) u96 96)⟩,⟨(R u49 Z2546 49),Z6035,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3550,(R (R Z6720 u68 68) u94 94),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3829,(R Z6898 u116 116),(R u1 Z92 1)⟩,⟨(R Z966 u87 87),(R Z4811 u87 87),(R Z7664 u116 116),(R Z966 u87 87)⟩,⟨(R u38 Z1932 38),Z5412,(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R u26 Z2969 26),(R Z6200 u99 99),(R u26 Z2969 26),(R u26 Z2969 26)⟩⟩,⟨⟨(R u24 Z356 24),Z4108,(R Z7042 u94 94),(R u24 Z356 24)⟩,⟨(R (R (R Z1128 u88 88) u94 94) u118 118),Z4947,(R Z7838 u118 118),(R (R (R Z1128 u88 88) u94 94) u118 118)⟩,⟨(R Z2212 u44 44),(R Z5655 u96 96),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3165 127),(R Z6442 u118 118),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z576,(R Z4356 u87 87),Z7176,Z576⟩,⟨(R u26 Z1313 26),Z5134,(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨(R Z2398 u102 102),Z5872,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨Z3320,(R Z6586 u99 99),Z3320,Z3320⟩⟩,⟨⟨(R u15 Z735 15),Z4704,(R Z7392 u116 116),(R u15 Z735 15)⟩,⟨Z1499,(R Z5294 u106 106),Z1499,Z1499⟩,⟨(R u113 Z2635 113),(R Z6064 u98 98),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3614,(R Z6747 u68 68),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3878,(R Z6936 u98 98),(R u1 Z201 1)⟩,⟨(R u24 Z983 24),(R Z4853 u96 96),(R (R (R Z7695 u94 94) u98 98) u118 118),(R u24 Z983 24)⟩,⟨(R u104 Z2013 104),(R Z5449 u87 87),(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨Z3018,Z6236,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z440 65),Z4190,(R Z7096 u94 94),(R u65 Z440 65)⟩,⟨(R u24 Z1194 24),Z4988,(R u24 Z1194 24),(R u24 Z1194 24)⟩,⟨Z2300,(R Z5726 u96 96),Z2300,Z2300⟩,⟨(R Z3226 u94 94),Z6472,(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨Z618,(R Z4471 u96 96),(R Z7235 u116 116),Z618⟩,⟨Z1382,(R Z5177 u106 106),Z1382,Z1382⟩,⟨(R Z2478 u40 40),(R Z5980 u68 68),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3432,(R Z6623 u118 118),Z3432,Z3432⟩⟩,⟨⟨(R u79 Z755 79),Z4747,(R (R Z7451 u98 98) u118 118),(R u79 Z755 79)⟩,⟨(R u26 Z1517 26),(R (R Z5316 u87 87) u96 96),(R u26 Z1517 26),(R u26 Z1517 26)⟩,⟨(R u49 Z2719 49),(R Z6096 u118 118),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3651,(R (R Z6776 u68 68) u116 116),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3737,(R (R Z6831 u68 68) u94 94),(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4773 u96 96),(R Z7604 u99 99),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5358,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u127 Z2840 127),Z6139,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u38 Z267 38),Z4004,(R (R Z6989 u94 94) u116 116),(R u38 Z267 38)⟩,⟨Z1058,Z4896,(R (R Z7737 u98 98) u99 99),Z1058⟩,⟨Z2105,(R (R Z5492 u87 87) u106 106),Z2105,Z2105⟩,⟨Z3086,Z6302,Z3086,Z3086⟩⟩,⟨⟨(R u26 Z479 26),(R Z4271 u96 96),(R Z7124 u94 94),(R u26 Z479 26)⟩,⟨(R Z1282 u90 90),(R Z5058 u87 87),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2349,(R Z5748 u96 96),Z2349,Z2349⟩,⟨(R u127 Z3255 127),(R (R Z6527 u94 94) u118 118),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z688,(R Z4542 u96 96),(R Z7287 u116 116),Z688⟩,⟨(R u26 Z1409 26),(R Z5216 u87 87),(R u26 Z1409 26),(R u26 Z1409 26)⟩,⟨(R u113 Z2533 113),(R (R Z6018 u68 68) u116 116),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3496,Z6699,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3774,(R (R Z6879 u68 68) u118 118),(R u1 Z42 1)⟩,⟨(R Z914 u90 90),Z4795,(R (R Z7643 u98 98) u99 99),(R Z914 u90 90)⟩,⟨(R u38 Z1880 38),Z5396,(R u38 Z1880 38),(R u38 Z1880 38)⟩,⟨(R u113 Z2940 113),Z6174,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u15 Z308 15),Z4052,Z7015,(R u15 Z308 15)⟩,⟨(R u24 Z1088 24),(R Z4922 u87 87),(R (R Z7792 u99 99) u118 118),(R u24 Z1088 24)⟩,⟨Z2144,(R (R Z5601 u96 96) u106 106),Z2144,Z2144⟩,⟨(R u63 Z3125 63),(R Z6406 u94 94),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u79 Z539 79),(R Z4324 u87 87),(R Z7149 u116 116),(R u79 Z539 79)⟩,⟨(R u26 Z1300 26),Z5085,(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨(R u38 Z2365 38),(R Z5848 u106 106),(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨(R u63 Z3271 63),(R (R Z6560 u98 98) u116 116),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z719,(R Z4656 u106 106),(R (R Z7344 u94 94) u99 99),Z719⟩,⟨Z1452,(R Z5260 u96 96),Z1452,Z1452⟩,⟨(R u49 Z2551 49),Z6043,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3572,(R (R Z6729 u68 68) u118 118),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u99 99),Z3858,(R Z6906 u94 94),(R (R Z139 u68 68) u99 99)⟩,⟨(R u24 Z971 24),Z4834,Z7677,(R u24 Z971 24)⟩,⟨(R u38 Z1942 38),Z5416,(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u26 Z2980 26),Z6212,(R u26 Z2980 26),(R u26 Z2980 26)⟩⟩,⟨⟨(R u24 Z370 24),Z4128,(R Z7050 u116 116),(R u24 Z370 24)⟩,⟨Z1155,Z4951,(R (R Z7849 u116 116) u118 118),Z1155⟩,⟨(R Z2241 u99 99),(R Z5659 u96 96),(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3195,Z6448,Z3195,Z3195⟩⟩,⟨⟨(R Z588 u44 44),(R Z4366 u87 87),(R Z7200 u118 118),(R Z588 u44 44)⟩,⟨Z1356,(R Z5140 u96 96),Z1356,Z1356⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z5918 u99 99),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3327,(R (R Z6591 u99 99) u116 116),Z3327,Z3327⟩⟩,⟨⟨(R u79 Z743 79),Z4720,(R Z7423 u94 94),(R u79 Z743 79)⟩,⟨Z1504,Z5298,Z1504,Z1504⟩,⟨Z2658,Z6070,Z2658,Z2658⟩,⟨Z3619,(R (R Z6753 u68 68) u94 94),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3882,Z6945,(R u1 Z212 1)⟩,⟨(R u24 Z987 24),(R Z4857 u96 96),(R (R (R Z7703 u94 94) u99 99) u118 118),(R u24 Z987 24)⟩,⟨(R u104 (R u100 Z2063 100) 104),(R Z5453 u87 87),(R u104 (R u100 Z2063 100) 104),(R u104 (R u100 Z2063 100) 104)⟩,⟨(R u63 Z3025 63),Z6248,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4210 u96 96),Z7103,(R u65 Z449 65)⟩,⟨(R u24 Z1198 24),(R Z5004 u96 96),(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨Z2315,(R (R Z5732 u96 96) u106 106),Z2315,Z2315⟩,⟨(R u63 Z3232 63),(R Z6486 u118 118),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z622 15),Z4492,(R Z7240 u94 94),(R u15 Z622 15)⟩,⟨Z1393,Z5187,Z1393,Z1393⟩,⟨(R u108 (R u104 Z2497 104) 108),(R (R Z5986 u68 68) u94 94),(R u108 (R u104 Z2497 104) 108),(R u108 (R u104 Z2497 104) 108)⟩,⟨Z3443,Z6659,Z3443,Z3443⟩⟩,⟨⟨(R u15 Z760 15),Z4751,(R Z7488 u118 118),(R u15 Z760 15)⟩,⟨Z1524,(R Z5322 u87 87),Z1524,Z1524⟩,⟨(R u113 Z2744 113),Z6102,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3682,(R (R Z6791 u68 68) u118 118),Z3682,Z3682⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3756,(R (R Z6838 u68 68) u94 94),(R u65 Z29 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4779,Z7622,(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1736 u36 36),Z5362,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2859,Z6148,Z2859,Z2859⟩⟩,⟨⟨Z281,(R Z4008 u96 96),(R Z6993 u98 98),Z281⟩,⟨Z1074,Z4901,(R (R Z7746 u98 98) u118 118),Z1074⟩,⟨Z2121,(R Z5498 u87 87),Z2121,Z2121⟩,⟨(R Z3095 u44 44),(R Z6312 u98 98),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R Z506 u90 90),Z4290,(R (R Z7128 u98 98) u99 99),(R Z506 u90 90)⟩,⟨Z1287,(R Z5066 u106 106),Z1287,Z1287⟩,⟨(R u38 Z2353 38),(R Z5752 u96 96),(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨(R u127 Z3259 127),(R (R Z6534 u98 98) u99 99),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z694,(R Z4546 u96 96),(R Z7291 u116 116),Z694⟩,⟨Z1413,(R Z5221 u87 87),Z1413,Z1413⟩,⟨(R u113 Z2538 113),(R (R Z6024 u68 68) u118 118),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3506,(R (R Z6704 u116 116) u118 118),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3799,(R (R Z6883 u68 68) u118 118),(R u65 Z66 65)⟩,⟨Z940,(R Z4800 u87 87),(R (R Z7649 u98 98) u116 116),Z940⟩,⟨(R Z1918 u102 102),(R Z5400 u106 106),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u113 Z2952 113),Z6187,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u15 Z320 15),Z4072,(R Z7031 u116 116),(R u15 Z320 15)⟩,⟨(R u24 Z1092 24),Z4933,Z7807,(R u24 Z1092 24)⟩,⟨Z2154,(R Z5605 u96 96),Z2154,Z2154⟩,⟨(R u63 Z3140 63),(R Z6412 u98 98),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4328 u87 87) u96 96),(R Z7160 u116 116),(R u79 Z550 79)⟩,⟨(R u26 Z1304 26),(R (R Z5091 u87 87) u96 96),(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨Z2371,Z5853,Z2371,Z2371⟩,⟨(R u127 Z3291 127),(R Z6566 u98 98),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R Z723 u94 94),(R Z4672 u106 106),(R Z7352 u94 94),(R Z723 u94 94)⟩,⟨Z1469,(R Z5264 u96 96),Z1469,Z1469⟩,⟨(R u49 Z2595 49),Z6054,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3579,(R Z6735 u68 68),Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z158,Z3863,(R Z6915 u118 118),Z158⟩,⟨(R u24 Z975 24),(R Z4838 u96 96),(R (R Z7685 u116 116) u118 118),(R u24 Z975 24)⟩,⟨(R (R u38 Z1950 38) u40 40),(R (R Z5436 u87 87) u106 106),(R (R u38 Z1950 38) u40 40),(R (R u38 Z1950 38) u40 40)⟩,⟨Z2992,(R Z6222 u116 116),Z2992,Z2992⟩⟩,⟨⟨(R (R Z400 u68 68) u88 88),(R Z4148 u96 96),(R Z7058 u98 98),(R (R Z400 u68 68) u88 88)⟩,⟨(R u24 Z1186 24),(R (R Z4959 u87 87) u106 106),(R u24 Z1186 24),(R u24 Z1186 24)⟩,⟨(R u108 (R u100 Z2277 100) 108),(R Z5692 u106 106),(R u108 (R u100 Z2277 100) 108),(R u108 (R u100 Z2277 100) 108)⟩,⟨Z3199,(R Z6454 u98 98),Z3199,Z3199⟩⟩,⟨⟨Z594,Z4440,Z7223,Z594⟩,⟨Z1366,(R Z5144 u96 96),Z1366,Z1366⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z5959 u68 68),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3353,(R Z6598 u99 99),Z3353,Z3353⟩⟩,⟨⟨(R u79 Z747 79),Z4733,(R Z7432 u118 118),(R u79 Z747 79)⟩,⟨Z1508,Z5307,Z1508,Z1508⟩,⟨(R Z2670 u36 36),Z6080,(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3635,(R Z6763 u68 68),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3898,Z6970,(R u65 Z226 65)⟩,⟨Z998,Z4881,(R (R Z7710 u94 94) u118 118),Z998⟩,⟨(R u104 (R u100 Z2073 100) 104),(R (R Z5459 u87 87) u96 96),(R u104 (R u100 Z2073 100) 104),(R u104 (R u100 Z2073 100) 104)⟩,⟨(R u127 Z3050 127),(R Z6256 u98 98),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z459,(R Z4228 u106 106),(R Z7107 u94 94),Z459⟩,⟨(R u24 Z1202 24),(R Z5009 u96 96),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2326,(R (R Z5736 u96 96) u106 106),Z2326,Z2326⟩,⟨(R u63 Z3239 63),(R (R Z6495 u94 94) u98 98),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z645 79),Z4512,(R Z7247 u94 94),(R u79 Z645 79)⟩,⟨(R u26 Z1397 26),Z5192,(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨(R u49 Z2514 49),(R (R Z5992 u68 68) u98 98),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3454,(R Z6666 u118 118),Z3454,Z3454⟩⟩,⟨⟨(R u15 Z764 15),Z4756,(R Z7576 u118 118),(R u15 Z764 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5326 u87 87),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u38 Z2767 38),Z6118,(R u38 Z2767 38),(R u38 Z2767 38)⟩,⟨Z3697,(R (R Z6816 u68 68) u118 118),Z3697,Z3697⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37350 ok37350)
