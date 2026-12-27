import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1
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
private def s28440 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342691) (lf 57349) (lf 57349)) (node (lf 4362346521) (lf 100066027552796) (lf 4362346521) (lf 4362346521)) (node (lf 6241787917) (lf 738671709124853780) (lf 6241787917) (lf 6241787917)) (node (lf 68727597867093) (lf 7305739392490930634764) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 9731907719) (lf 783715955829489692) (lf 9731907719) (lf 9731907719)) (node (lf 26941055082509) (lf 136351656640566) (lf 26941055082509) (lf 26941055082509)) (node (lf 1843415) (lf 990896932791222314) (lf 1843415) (lf 1843415)) (node (lf 9298289549712696230074) (lf 9002920916466635718676) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1812111379) (lf 1008913531397734458) (lf 1812111379) (lf 1812111379)) (node (lf 135802102669479) (lf 7084369475098456277038) (lf 135802102669479) (lf 135802102669479)) (node (lf 1827031) (lf 1098989367538212938) (lf 1827031) (lf 1827031)) (node (lf 3318163) (lf 828753596270444582) (lf 3318163) (lf 3318163))) (node (node (lf 6107144219) (lf 783705505637187600) (lf 6107144219) (lf 6107144219)) (node (lf 12953526433) (lf 1008923970718318676) (lf 12953526433) (lf 12953526433)) (node (lf 197920146923622) (lf 990866690986606600) (lf 197920146923622) (lf 197920146923622)) (node (lf 3350935) (lf 1098999263142838320) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1335435) (lf 3424633) (lf 1335435) (lf 1335435)) (node (lf 1335331) (lf 6715398554930970476572) (lf 1335331) (lf 1335331)) (node (lf 1071978770998051014) (lf 990873288258060308) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 8121147479) (lf 7748542315054057996300) (lf 8121147479) (lf 8121147479))) (node (node (lf 13624500363) (lf 13087719478) (lf 13624500363) (lf 13624500363)) (node (lf 1071961176664227982) (lf 123159127523406) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 121510733439179) (lf 129749620613168) (lf 121510733439179) (lf 121510733439179)) (node (lf 16980549853) (lf 9002776810074652622884) (lf 16980549853) (lf 16980549853))) (node (node (lf 83418980732527781374738436) (lf 1008919577168183374) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12953526455) (lf 9298023799943902789678) (lf 12953526455) (lf 12953526455)) (node (lf 1990885) (lf 1044956066809110620) (lf 1990885) (lf 1990885)) (node (lf 3408153) (lf 1098971775351783466) (lf 3408153) (lf 3408153))) (node (node (lf 51129237020685) (lf 1134986279256752144) (lf 51129237020685) (lf 51129237020685)) (node (lf 15369543813) (lf 105015709261880) (lf 15369543813) (lf 15369543813)) (node (lf 16040943787) (lf 1062924286098538504) (lf 16040943787) (lf 16040943787)) (node (lf 3293511) (lf 1044936275599687736) (lf 3293511) (lf 3293511)))) (node (node (node (lf 9463472261) (lf 1335363) (lf 9463472261) (lf 9463472261)) (node (lf 1368103) (lf 1134992876326518812) (lf 1368103) (lf 1368103)) (node (lf 102158438020456222074355730) (lf 909832139095752740) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 66528306077753) (lf 738671708118220820) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 3154255887) (lf 107214866432044) (lf 3154255887) (lf 3154255887)) (node (lf 16308953267) (lf 138553498501216) (lf 16308953267) (lf 16308953267)) (node (lf 6241869909) (lf 891820484734795844) (lf 6241869909) (lf 6241869909)) (node (lf 2105567) (lf 9002839860469435924516) (lf 2105567) (lf 2105567))) (node (node (lf 10268893331) (lf 1135026965952036954) (lf 10268893331) (lf 10268893331)) (node (lf 12550824107) (lf 7896071254737473241142) (lf 12550824107) (lf 12550824107)) (node (lf 7047258149) (lf 630578719991365640) (lf 7047258149) (lf 7047258149)) (node (lf 3227941) (lf 9003074050948594499626) (lf 3227941) (lf 3227941))) (node (node (lf 10537312397) (lf 10201235480) (lf 10537312397) (lf 10537312397)) (node (lf 13356277897) (lf 74773166686216) (lf 13356277897) (lf 13356277897)) (node (lf 1958063) (lf 8707529812508821061644) (lf 1958063) (lf 1958063)) (node (lf 3293521) (lf 8707854102468317904964) (lf 3293521) (lf 3293521)))) (node (node (node (lf 11208302727) (lf 1116999919636250640) (lf 11208302727) (lf 11208302727)) (node (lf 32438747488267) (lf 16643981356) (lf 32438747488267) (lf 32438747488267)) (node (lf 64327672045589) (lf 860288695038050342) (lf 64327672045589) (lf 64327672045589)) (node (lf 9445854497302812360888) (lf 1098959680723877908) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 26939175837705) (lf 1008913530592428078) (lf 26939175837705) (lf 26939175837705)) (node (lf 16443187365) (lf 105558753935404) (lf 16443187365) (lf 16443187365)) (node (lf 139103322218715) (lf 108858027147334) (lf 139103322218715) (lf 139103322218715)) (node (lf 8657838145) (lf 1044925280483409956) (lf 8657838145) (lf 8657838145))) (node (node (lf 10268893333) (lf 100065222246416) (lf 10268893333) (lf 10268893333)) (node (lf 138551351525532) (lf 1135012667535818816) (lf 138551351525532) (lf 138551351525532)) (node (lf 7047274567) (lf 8707529810309797806088) (lf 7047274567) (lf 7047274567)) (node (lf 3244337) (lf 1062957271447273520) (lf 3244337) (lf 3244337))) (node (node (lf 1319063) (lf 783709903683698712) (lf 1319063) (lf 1319063)) (node (lf 1053955576127045770) (lf 882782499154460684) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 7852679219) (lf 6567806579146423091212) (lf 7852679219) (lf 7852679219)) (node (lf 3359067) (lf 1044950569250865232) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 286727) (lf 3342697) (lf 286727) (lf 286727)) (node (lf 6510092321) (lf 10469670940) (lf 6510092321) (lf 6510092321)) (node (lf 7315431437) (lf 860285395295158292) (lf 7315431437) (lf 7315431437)) (node (lf 13724936101522781798484) (lf 8707691942095406694412) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 10268844169) (lf 927848736091652124) (lf 10268844169) (lf 10268844169)) (node (lf 11068532859376786292748) (lf 12482936890) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 1761433) (lf 105015708942384) (lf 1761433) (lf 1761433)) (node (lf 114852675792889672658419804) (lf 8117513229723985657876) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 5570453523) (lf 105564055699520) (lf 5570453523) (lf 5570453523)) (node (lf 7010591510958326464662) (lf 7084387489496965791790) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12987084341976450695200) (lf 122610311200848) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3260681) (lf 1044926379995037734) (lf 3260681) (lf 3260681))) (node (node (lf 10537361555) (lf 9297978747454954586128) (lf 10537361555) (lf 10537361555)) (node (lf 565315) (lf 1117015860944044116) (lf 565315) (lf 565315)) (node (lf 16712016101) (lf 7453367386077380771848) (lf 16712016101) (lf 16712016101)) (node (lf 3506497) (lf 882806687403638840) (lf 3506497) (lf 3506497)))) (node (node (node (lf 7158066364012550996100) (lf 3187075) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 417827) (lf 783712102706954268) (lf 417827) (lf 417827)) (node (lf 8781650092016033906830) (lf 1062930883168428052) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16712130791) (lf 945832893065330700) (lf 16712130791) (lf 16712130791))) (node (node (lf 1946296333) (lf 13087801408) (lf 1946296333) (lf 1946296333)) (node (lf 35737416622097) (lf 14630469716) (lf 35737416622097) (lf 35737416622097)) (node (lf 121510733373595) (lf 909832140035276850) (lf 121510733373595) (lf 121510733373595)) (node (lf 1056887) (lf 90165322580004) (lf 1056887) (lf 1056887))) (node (node (lf 10268876947) (lf 117660831105108) (lf 10268876947) (lf 10268876947)) (node (lf 136902151184567) (lf 963865983540953134) (lf 136902151184567) (lf 136902151184567)) (node (lf 1990887) (lf 1098999268176199772) (lf 1990887) (lf 1990887)) (node (lf 3391773) (lf 9002839863767970807850) (lf 3391773) (lf 3391773))) (node (node (lf 10478164982626875817996) (lf 85772107743256) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 12027736550504854511682) (lf 129755190755423) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1941613) (lf 8560280116893024223240) (lf 1941613) (lf 1941613)) (node (lf 3244363) (lf 7748524331441874059332) (lf 3244363) (lf 3244363)))) (node (node (node (lf 10000375941) (lf 13087408144) (lf 10000375941) (lf 10000375941)) (node (lf 10847144912193109418018) (lf 8265123215508996046876) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 981902380672499858) (lf 945860936114782244) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 13872528070710259417144) (lf 9002749779680795328532) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 5301985295) (lf 10939433004) (lf 5301985295) (lf 5301985295)) (node (lf 8929061901273685835922) (lf 95663149137964) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 6241869853) (lf 107758515519556) (lf 6241869853) (lf 6241869853)) (node (lf 2056383) (lf 8117450188125295378468) (lf 2056383) (lf 2056383))) (node (node (lf 12282159251) (lf 1135043458626453624) (lf 12282159251) (lf 12282159251)) (node (lf 138001260109995) (lf 8043744286519220420662) (lf 138001260109995) (lf 138001260109995)) (node (lf 7852564549) (lf 9002641686692668473352) (lf 7852564549) (lf 7852564549)) (node (lf 3162407) (lf 909828284765110320) (lf 3162407) (lf 3162407))) (node (node (lf 8117288054694580748428) (lf 136349643374616) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1908933) (lf 1062924286098661384) (lf 1908933) (lf 1908933)) (node (lf 16040911023) (lf 6789140486433576091660) (lf 16040911023) (lf 16040911023)) (node (lf 3227987) (lf 9003074065242245660740) (lf 3227987) (lf 3227987)))) (node (node (node (lf 11208417415) (lf 878301993096364056) (lf 11208417415) (lf 11208417415)) (node (lf 129205167055019) (lf 105564793733166) (lf 129205167055019) (lf 129205167055019)) (node (lf 12544308434414017740820) (lf 105014501179430) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 8389615707) (lf 7748461254658811691028) (lf 8389615707) (lf 8389615707))) (node (node (lf 44533509398537) (lf 107214598209590) (lf 44533509398537) (lf 44533509398537)) (node (lf 2007189) (lf 1135012667535654956) (lf 2007189) (lf 2007189)) (node (lf 138553499295962) (lf 1062958370959122502) (lf 138553499295962) (lf 138553499295962)) (node (lf 17249050817) (lf 9002956954059747770404) (lf 17249050817) (lf 17249050817))) (node (node (lf 10805780629) (lf 9664364560) (lf 10805780629) (lf 10805780629)) (node (lf 516151) (lf 9298167925027583557696) (lf 516151) (lf 516151)) (node (lf 16040927463) (lf 738665111048454152) (lf 16040927463) (lf 16040927463)) (node (lf 3309875) (lf 111056043720752) (lf 3309875) (lf 3309875))) (node (node (lf 1269903) (lf 9298023787849274884120) (lf 1269903) (lf 1269903)) (node (lf 7315529803) (lf 1004413776973873164) (lf 7315529803) (lf 7315529803)) (node (lf 16846332147) (lf 8560054939110678544396) (lf 16846332147) (lf 16846332147)) (node (lf 3539291) (lf 9003002015344788996178) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 1204357) (lf 3178869) (lf 1204357) (lf 1204357)) (node (lf 15100813469) (lf 138548935098396) (lf 15100813469) (lf 15100813469)) (node (lf 12249124504285399777292) (lf 891817739512496148) (lf 12249124504285399777292) (lf 12249124504285399777292)) (node (lf 16980549875) (lf 882782498147827724) (lf 16980549875) (lf 16980549875))) (node (node (lf 9597722763) (lf 1008913529384468508) (lf 9597722763) (lf 9597722763)) (node (lf 25841409253391) (lf 113262583201856) (lf 25841409253391) (lf 25841409253391)) (node (lf 136354475983000) (lf 12818448432) (lf 136354475983000) (lf 136354475983000)) (node (lf 14020102025498824900700) (lf 765702099828031524) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 14161207443) (lf 981890282822516800) (lf 14161207443) (lf 14161207443)) (node (lf 9076653868811560468630) (lf 9150422825756193669166) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101304993) (lf 134148203995216) (lf 15101304993) (lf 15101304993)) (node (lf 3457297) (lf 801734195516145706) (lf 3457297) (lf 3457297))) (node (node (lf 12550627475) (lf 7896071233846752313360) (lf 12550627475) (lf 12550627475)) (node (lf 1614019) (lf 9150593984532266614870) (lf 1614019) (lf 1614019)) (node (lf 7315742795) (lf 8117459179931387346952) (lf 7315742795) (lf 7315742795)) (node (lf 3195205) (lf 9002893914660080746552) (lf 3195205) (lf 3195205)))) (node (node (node (lf 2483101701) (lf 3416479) (lf 2483101701) (lf 2483101701)) (node (lf 1466531) (lf 9297942725255005323292) (lf 1466531) (lf 1466531)) (node (lf 6510223377) (lf 860280998322323492) (lf 6510223377) (lf 6510223377)) (node (lf 16577880247) (lf 1098955282677628940) (lf 16577880247) (lf 16577880247))) (node (node (lf 86321394720901) (lf 14362894422) (lf 86321394720901) (lf 86321394720901)) (node (lf 1466419) (lf 119861129461846) (lf 1466419) (lf 1466419)) (node (lf 9224371956933029675162) (lf 1062954527366152242) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1007727) (lf 1098968476816900132) (lf 1007727) (lf 1007727))) (node (node (lf 10268876933) (lf 136352529055828) (lf 10268876933) (lf 10268876933)) (node (lf 136902151184537) (lf 9298122879135705120814) (lf 136902151184537) (lf 136902151184537)) (node (lf 1925315) (lf 1099005860212703327) (lf 1925315) (lf 1925315)) (node (lf 3522845) (lf 9002893906963499352106) (lf 3522845) (lf 3522845))) (node (node (lf 10537361549) (lf 7895909108658213191704) (lf 10537361549) (lf 10537361549)) (node (lf 14430101703) (lf 666607518017028104) (lf 14430101703) (lf 14430101703)) (node (lf 16980484325) (lf 9003056017858387312648) (lf 16980484325) (lf 16980484325)) (node (lf 3457357) (lf 7748542345840383574084) (lf 3457357) (lf 3457357)))) (node (node (node (lf 13221666949) (lf 837748699420712976) (lf 13221666949) (lf 13221666949)) (node (lf 127005875364007) (lf 12214255660) (lf 127005875364007) (lf 127005875364007)) (node (lf 51132995625029) (lf 1044925280483532836) (lf 51132995625029) (lf 51132995625029)) (node (lf 136905775456441) (lf 765693303735009300) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 13892722831) (lf 123158389325868) (lf 13892722831) (lf 13892722831)) (node (lf 1466517) (lf 837769590141796396) (lf 1466517) (lf 1466517)) (node (lf 53332555767837) (lf 990899676537126980) (lf 53332555767837) (lf 53332555767837)) (node (lf 1958079) (lf 891802891542118436) (lf 1958079) (lf 1958079))) (node (node (lf 1253401) (lf 7895891089861657165840) (lf 1253401) (lf 1253401)) (node (lf 16980123835) (lf 8265105217603160948794) (lf 16980123835) (lf 16980123835)) (node (lf 16443580645) (lf 6789068426640514777096) (lf 16443580645) (lf 16443580645)) (node (lf 3162411) (lf 1044936275599491120) (lf 3162411) (lf 3162411))) (node (node (lf 778273) (lf 864774695634173976) (lf 778273) (lf 778273)) (node (lf 127556637982856) (lf 666609717040283660) (lf 127556637982856) (lf 127556637982856)) (node (lf 140753462198504) (lf 738667310071709708) (lf 140753462198504) (lf 140753462198504)) (node (lf 3391829) (lf 990902974870585418) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1122313) (lf 963859940656201752) (lf 1122313) (lf 1122313)) (node (lf 1053944578863022218) (lf 123156980039726) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 12618104422856248573974) (lf 1062954526560845862) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16980599019) (lf 7453367392674450538516) (lf 16980599019) (lf 16980599019))) (node (node (lf 88520417976457) (lf 1008913531129298998) (lf 88520417976457) (lf 88520417976457)) (node (lf 31339772796967) (lf 117653516222508) (lf 31339772796967) (lf 31339772796967)) (node (lf 138553499295900) (lf 945866978798223434) (lf 138553499295900) (lf 138553499295900)) (node (lf 2105569) (lf 9003056033251550101540) (lf 2105569) (lf 2105569))) (node (node (lf 10805780617) (lf 138548129792016) (lf 10805780617) (lf 10805780617)) (node (lf 1564855) (lf 8043744299713359953998) (lf 1564855) (lf 1564855)) (node (lf 16040911015) (lf 765686706665242632) (lf 16040911015) (lf 16040911015)) (node (lf 3506487) (lf 120952453726256) (lf 3506487) (lf 3506487))) (node (node (lf 1564815) (lf 1008889885857841176) (lf 1564815) (lf 1564815)) (node (lf 5033730061) (lf 990868890211549196) (lf 5033730061) (lf 5033730061)) (node (lf 16577880243) (lf 882782497342357516) (lf 16577880243) (lf 16577880243)) (lf 3440993)))) (node (node (node (node (lf 1204359) (lf 3342709) (lf 1204359) (lf 1204359)) (node (lf 12953329809) (lf 927827290380140572) (lf 12953329809) (lf 12953329809)) (node (lf 100949364644900102929465358) (lf 81370236452884) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16980549861) (lf 9002893890470824935436) (lf 16980549861) (lf 16980549861))) (node (node (lf 11476787339) (lf 1597484) (lf 11476787339) (lf 11476787339)) (node (lf 131403384971431) (lf 123158187999296) (lf 131403384971431) (lf 131403384971431)) (node (lf 104575551798932480008470554) (lf 120952655151152) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 141304224719069) (lf 765702101975515172) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1220629) (lf 1135014321366990912) (lf 1220629) (lf 1220629)) (node (lf 66524279136281) (lf 7896071250339426730030) (lf 66524279136281) (lf 66524279136281)) (node (lf 942183) (lf 1062964968028889170) (lf 942183) (lf 942183)) (node (lf 3277077) (lf 945849385739485226) (lf 3277077) (lf 3277077))) (node (node (lf 14698373275) (lf 9150512881256066826256) (lf 14698373275) (lf 14698373275)) (node (lf 1613893) (lf 105012756471820) (lf 1613893) (lf 1613893)) (node (lf 16846266603) (lf 8707773004689676255240) (lf 16846266603) (lf 16846266603)) (node (lf 3162439) (lf 9002902921859335503928) (lf 3162439) (lf 3162439)))) (node (node (node (lf 4630618117) (lf 3359103) (lf 4630618117) (lf 4630618117)) (node (lf 10773348923200854310916) (lf 8265006121918684200988) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 102158438020456222141603906) (lf 860288694903832612) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 9150697582724241866934) (lf 6272631656766815633428) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 85771571798154) (lf 16644595832) (lf 85771571798154) (lf 85771571798154)) (node (lf 11289920813158002606098) (lf 123159932829786) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 53332555817045) (lf 945860937456959544) (lf 53332555817045) (lf 53332555817045)) (node (lf 115457138689183988937637950) (lf 7453313358275015016484) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 3691192343) (lf 1117010368419266646) (lf 3691192343) (lf 3691192343)) (node (lf 67623924949035) (lf 9298276001523035996206) (lf 67623924949035) (lf 67623924949035)) (node (lf 1876069) (lf 6051162634893771505672) (lf 1876069) (lf 1876069)) (node (lf 3490079) (lf 1044928579018293290) (lf 3490079) (lf 3490079))) (node (node (lf 121506840682645) (lf 100065759117336) (lf 121506840682645) (lf 121506840682645)) (node (lf 127008023109831) (lf 105012487651336) (lf 127008023109831) (lf 127008023109831)) (node (lf 7449731119) (lf 6789068428839538032652) (lf 7449731119) (lf 7449731119)) (node (lf 3457359) (lf 990899676335702084) (lf 3457359) (lf 3457359)))) (node (node (node (lf 2617319431) (lf 107212048072720) (lf 2617319431) (lf 2617319431)) (node (lf 1035927981061849222) (lf 688172) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 46734814781461) (lf 1098968476817285156) (lf 46734814781461) (lf 46734814781461)) (node (lf 17249018089) (lf 882786895388868628) (lf 17249018089) (lf 17249018089))) (node (node (lf 13892706439) (lf 878307492130979886) (lf 13892706439) (lf 13892706439)) (node (lf 16443138197) (lf 1135007169977434156) (lf 16443138197) (lf 16443138197)) (node (lf 8389369941) (lf 1062957271447494724) (lf 8389369941) (lf 8389369941)) (node (lf 8658067553) (lf 8560199067492894195748) (lf 8658067553) (lf 8658067553))) (node (node (lf 10330320810210796666888) (lf 7084252365015470014480) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 1581213) (lf 963875879145603136) (lf 1581213) (lf 1581213)) (node (lf 15906676933) (lf 666607517010395144) (lf 15906676933) (lf 15906676933)) (node (lf 3506477) (lf 107757508788272) (lf 3506477) (lf 3506477))) (node (node (lf 188431) (lf 6715398552731947221016) (lf 188431) (lf 188431)) (node (lf 129207314800843) (lf 105012756086796) (lf 129207314800843) (lf 129207314800843)) (node (lf 17181819112) (lf 9002749775282748817420) (lf 17181819112) (lf 17181819112)) (node (lf 3424599) (lf 9002956974950468698186) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1188959098322862084) (lf 1116999920173121560) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 59926672416811) (lf 105565330604086) (lf 59926672416811) (lf 59926672416811)) (node (lf 16577650887) (lf 860288695306485802) (lf 16577650887) (lf 16577650887)) (node (lf 16846315707) (lf 9002902902068126203924) (lf 16846315707) (lf 16846315707))) (node (node (lf 87970662170764) (lf 927848738104918074) (lf 87970662170764) (lf 87970662170764)) (node (lf 93696104730989123407757334) (lf 1117015860944044076) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 778327) (lf 1062960575552520266) (lf 778327) (lf 778327)) (node (lf 3187075) (lf 882796790993518630) (lf 3187075) (lf 3187075))) (node (node (lf 1269787) (lf 1116971880478507024) (lf 1269787) (lf 1269787)) (node (lf 11806208975238511067168) (lf 8265123242996786741326) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 1908841) (lf 801715503818473480) (lf 1908841) (lf 1908841)) (node (lf 3359035) (lf 990907372917112880) (lf 3359035) (lf 3359035))) (node (node (lf 2214830097) (lf 9298122867041077215256) (lf 2214830097) (lf 2214830097)) (node (lf 6241787973) (lf 1062972117002059788) (lf 6241787973) (lf 6241787973)) (node (lf 9224480056519836713138) (lf 1044912086343614476) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3539297))))) (node (node (node (node (node (lf 155653) (lf 3178857) (lf 155653) (lf 155653)) (node (lf 6509830169) (lf 102265050841116) (lf 6509830169) (lf 6509830169)) (node (lf 7315529741) (lf 860278798225293332) (lf 7315529741) (lf 7315529741)) (node (lf 66528306045013) (lf 7453313345080875483148) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 84122371432581) (lf 878297595318222876) (lf 84122371432581) (lf 84122371432581)) (node (lf 59926672416805) (lf 138550679928886) (lf 59926672416805) (lf 59926672416805)) (node (lf 16711950551) (lf 990885382885965866) (lf 16711950551) (lf 16711950551)) (node (lf 2072701) (lf 990873288056635412) (lf 2072701) (lf 2072701))) (node (node (lf 3422724115) (lf 1116999922454822970) (lf 3422724115) (lf 3422724115)) (node (lf 135802102669463) (lf 819750795330633774) (lf 135802102669463) (lf 135802102669463)) (node (lf 1827023) (lf 115461539381328) (lf 1827023) (lf 1827023)) (node (lf 3350935) (lf 7453367402570055188518) (lf 3350935) (lf 3350935))) (node (node (lf 3959644179) (lf 8264925050528321617936) (lf 3959644179) (lf 3959644179)) (node (lf 17248559289) (lf 1117010363385823316) (lf 17248559289) (lf 17248559289)) (node (lf 197920146923620) (lf 1062924286098276360) (lf 197920146923620) (lf 197920146923620)) (node (lf 3408193) (lf 9003001997752602951730) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1597579) (lf 3449251) (lf 1597579) (lf 1597579)) (node (lf 303139) (lf 6862972507520915324956) (lf 303139) (lf 303139)) (node (lf 999912930287337614) (lf 1044940126843371540) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 8121147447) (lf 8117477196528920117260) (lf 8121147447) (lf 8121147447))) (node (node (lf 1155085) (lf 12483584058) (lf 1155085) (lf 1155085)) (node (lf 8781505959233624260750) (lf 136353267253326) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 138003542139091) (lf 134153237332016) (lf 138003542139091) (lf 138003542139091)) (node (lf 16980484317) (lf 828752495148138532) (lf 16980484317) (lf 16980484317))) (node (node (lf 10182981044251920580612) (lf 1008919579315667022) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 12416639129) (lf 927837186387722286) (lf 12416639129) (lf 12416639129)) (node (lf 1876163) (lf 1062970471157170268) (lf 1876163) (lf 1876163)) (node (lf 3424537) (lf 7231952432688632627242) (lf 3424537) (lf 3424537))) (node (node (lf 10477894764999764770828) (lf 8265105194513416765456) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 125357547602052) (lf 107764958093380) (lf 125357547602052) (lf 125357547602052)) (node (lf 16846250187) (lf 1098953083654373384) (lf 16846250187) (lf 16846250187)) (node (lf 3342663) (lf 1062950674377605176) (lf 3342663) (lf 3342663)))) (node (node (node (lf 10000343173) (lf 123156241842243) (lf 10000343173) (lf 10000343173)) (node (lf 30239724199943) (lf 8043744272225569259548) (lf 30239724199943) (lf 30239724199943)) (node (lf 133605361377491) (lf 909817291058266148) (lf 133605361377491) (lf 133605361377491)) (node (lf 13872528070710259515496) (lf 7748371182666264117268) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 5301739535) (lf 105564055535660) (lf 5301739535) (lf 5301739535)) (node (lf 16308986035) (lf 138555109113976) (lf 16308986035) (lf 16308986035)) (node (lf 68725718605909) (lf 909834889686761540) (lf 68725718605909) (lf 68725718605909)) (node (lf 2105535) (lf 7453367401470543560740) (lf 2105535) (lf 2105535))) (node (node (lf 10268893319) (lf 1117015863829921888) (lf 10268893319) (lf 10268893319)) (node (lf 16845856947) (lf 8265069186607118663734) (lf 16845856947) (lf 16845856947)) (node (lf 7852630117) (lf 8117197971152999383048) (lf 7852630117) (lf 7852630117)) (node (lf 3260709) (lf 97861903990832) (lf 3260709) (lf 3260709))) (node (node (lf 121506572181645) (lf 117657945423896) (lf 121506572181645) (lf 121506572181645)) (node (lf 1908935) (lf 990866690986729480) (lf 1908935) (lf 1908935)) (node (lf 16040943823) (lf 9002677717688710758412) (lf 16040943823) (lf 16040943823)) (node (lf 3342673) (lf 9003002007648207601732) (lf 3342673) (lf 3342673)))) (node (node (node (lf 13355786375) (lf 1135014318145765392) (lf 13355786375) (lf 13355786375)) (node (lf 58827831894059) (lf 16912449580) (lf 58827831894059) (lf 58827831894059)) (node (lf 64327135043605) (lf 882810541465698342) (lf 64327135043605) (lf 64327135043605)) (node (lf 2056315) (lf 7231952420594004721684) (lf 2056315) (lf 2056315))) (node (node (lf 44531361882121) (lf 1116999921649516590) (lf 44531361882121) (lf 44531361882121)) (node (lf 16443187349) (lf 963875879145439276) (lf 16443187349) (lf 16443187349)) (node (lf 123709890977949) (lf 945864779774967878) (lf 123709890977949) (lf 123709890977949)) (node (lf 17249050873) (lf 1062939679261327396) (lf 17249050873) (lf 17249050873))) (node (node (lf 10268893321) (lf 102264245534736) (lf 10268893321) (lf 10268893321)) (node (lf 1564735) (lf 8043744292016778559552) (lf 1564735) (lf 1564735)) (node (lf 7047274535) (lf 9002677715489687502856) (lf 7047274535) (lf 7047274535)) (node (lf 3309873) (lf 1098986069003108400) (lf 3309873) (lf 3309873))) (node (node (lf 1319055) (lf 9297942723055982067736) (lf 1319055) (lf 1319055)) (node (lf 1053962173196812426) (lf 891817738975625228) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 8255332403) (lf 6789167508031340363788) (lf 8255332403) (lf 8255332403)) (node (lf 3391835) (lf 1098993765584617552) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244397) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10805813401) (lf 117658213859356) (lf 10805813401) (lf 10805813401)) (node (lf 7315628045) (lf 860288693830090772) (lf 7315628045) (lf 7315628045)) (node (lf 13724936103172250566740) (lf 9002839847275296391180) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 684626317392527492) (lf 107212853379100) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 11068532859376786243596) (lf 123157785346106) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 2040033) (lf 107764957872176) (lf 2040033) (lf 2040033)) (node (lf 14020102025499227619420) (lf 9002956945263654748180) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 10134659219) (lf 105558753960000) (lf 10134659219) (lf 10134659219)) (node (lf 9076653869361651925158) (lf 7600896323561772761134) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 106390194929471084095471648) (lf 127550328922192) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3293449) (lf 1098969576328790054) (lf 3293449) (lf 3293449))) (node (node (lf 10537361547) (lf 7084387473004291375120) (lf 10537361547) (lf 10537361547)) (node (lf 581699) (lf 8265123247394833252438) (lf 581699) (lf 581699)) (node (lf 1908965) (lf 882780299124572168) (lf 1908965) (lf 1908965)) (node (lf 3522881) (lf 7748515317645549535288) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1089541) (lf 3219847) (lf 1089541) (lf 1089541)) (node (lf 1351843) (lf 8043564128240474112028) (lf 1351843) (lf 1351843)) (node (lf 6510223439) (lf 1098983322371915796) (lf 6510223439) (lf 6510223439)) (node (lf 16712130775) (lf 990868890010124300) (lf 16712130775) (lf 16712130775))) (node (node (lf 3020038157) (lf 13826023502) (lf 3020038157) (lf 3020038157)) (node (lf 35737416605713) (lf 15033172052) (lf 35737416605713) (lf 35737416605713)) (node (lf 138003407855819) (lf 105015306485810) (lf 138003407855819) (lf 138003407855819)) (node (lf 1056879) (lf 990882084149395492) (lf 1056879) (lf 1056879))) (node (node (lf 10537312403) (lf 119859854393428) (lf 10537312403) (lf 10537312403)) (node (lf 12953526425) (lf 981880382318870574) (lf 12953526425) (lf 12953526425)) (node (lf 1892547) (lf 1098999263142862940) (lf 1892547) (lf 1892547)) (node (lf 3440925) (lf 882798990822244394) (lf 3440925) (lf 3440925))) (node (node (lf 10478164980977407000588) (lf 702645107706527768) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 12027664488512300269574) (lf 860264503768612872) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 8389500973) (lf 8707854069482969071624) (lf 8389500973) (lf 8389500973)) (node (lf 3342667) (lf 8117459212916736180292) (lf 3342667) (lf 3342667)))) (node (node (node (lf 11074117765) (lf 89619861700624) (lf 11074117765) (lf 11074117765)) (node (lf 10847144907794593103878) (lf 9298140883638609985564) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1089988771729391762) (lf 945846088077295652) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 13872528070710125199416) (lf 7231871355800711905300) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 9731956875) (lf 13086916652) (lf 9731956875) (lf 9731956875)) (node (lf 1515699) (lf 981880382318559276) (lf 1515699) (lf 1515699)) (node (lf 68725718605853) (lf 122608700489796) (lf 68725718605853) (lf 68725718605853)) (node (lf 2023663) (lf 8560172045895129923620) (lf 2023663) (lf 2023663))) (node (node (lf 12282159239) (lf 83572547584016) (lf 12282159239) (lf 12282159239)) (node (lf 9224227823600260169882) (lf 8265105215404137693238) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7852564517) (lf 6051198663690790535176) (lf 7852564517) (lf 7852564517)) (node (lf 3211559) (lf 101160438923312) (lf 3211559) (lf 3211559))) (node (node (lf 270363) (lf 138548666662936) (lf 270363) (lf 270363)) (node (lf 1613961) (lf 1098983321566609416) (lf 1613961) (lf 1613961)) (node (lf 16040714415) (lf 7231862344203410636812) (lf 16040714415) (lf 16040714415)) (node (lf 3277139) (lf 1098987168514834502) (lf 3277139) (lf 3277139)))) (node (node (node (lf 13355901063) (lf 878304192119652376) (lf 13355901063) (lf 13355901063)) (node (lf 837765199679471754) (lf 113261375242286) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1761367) (lf 945860936248999974) (lf 1761367) (lf 1761367)) (node (lf 8389615675) (lf 8117396136133673811988) (lf 8389615675) (lf 8389615675))) (node (node (lf 82209907356971112272592904) (lf 963877534855512118) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 16443023509) (lf 113255335444524) (lf 16443023509) (lf 16443023509)) (node (lf 123160135155868) (lf 1098987168514957382) (lf 123160135155868) (lf 123160135155868)) (node (lf 2105593) (lf 8560280132286187012132) (lf 2105593) (lf 2105593))) (node (node (lf 10268876937) (lf 117657408552976) (lf 10268876937) (lf 10268876937)) (node (lf 516143) (lf 9298276011418640646208) (lf 516143) (lf 516143)) (node (lf 16577798375) (lf 8117306057544056471560) (lf 16577798375) (lf 16577798375)) (node (lf 3326259) (lf 990902974870536240) (lf 3326259) (lf 3326259))) (node (node (lf 1564827) (lf 7896134288639582126104) (lf 1564827) (lf 1564827)) (node (lf 5436432397) (lf 76972189941772) (lf 5436432397) (lf 5436432397)) (node (lf 16443662547) (lf 8707628891700623392780) (lf 16443662547) (lf 16443662547)) (node (lf 3318163) (lf 9003074078436385194076) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1335429) (lf 3195253) (lf 1335429) (lf 1335429)) (node (lf 10805780625) (lf 819740897712635932) (lf 10805780625) (lf 10805780625)) (node (lf 1695823) (lf 891794096455729172) (lf 1695823) (lf 1695823)) (node (lf 139104933028069) (lf 7748515293456293724172) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 10403029131) (lf 1116999920441557020) (lf 10403029131) (lf 10403029131)) (node (lf 91277957943850287122169870) (lf 12885590080) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1794139) (lf 6375997488) (lf 1794139) (lf 1794139)) (node (lf 139105067245805) (lf 6567806592340562624548) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 14161240211) (lf 981891934036115520) (lf 14161240211) (lf 14161240211)) (node (lf 1515577) (lf 9297996778346138517550) (lf 1515577) (lf 1515577)) (node (lf 1153045214564941984) (lf 990907379560972370) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3490065) (lf 828755793683021866) (lf 3490065) (lf 3490065))) (node (node (lf 14698111123) (lf 8265006115321614434320) (lf 14698111123) (lf 14698111123)) (node (lf 1630403) (lf 9298167937122211463254) (lf 1630403) (lf 1630403)) (node (lf 7315742763) (lf 9002902895471056437256) (lf 7315742763) (lf 7315742763)) (node (lf 3260741) (lf 891813886658396216) (lf 3260741) (lf 3260741)))) (node (node (node (lf 4630585349) (lf 3441021) (lf 4630585349) (lf 4630585349)) (node (lf 1351717) (lf 7600923335263932383260) (lf 1351717) (lf 1351717)) (node (lf 1513262256791076880) (lf 105014366699556) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 16577781975) (lf 9002956940865608237068) (lf 16577781975) (lf 16577781975))) (node (node (lf 702640716170477700) (lf 14631067738) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 32439284424723) (lf 123159664394326) (lf 32439284424723) (lf 32439284424723)) (node (lf 9224371956933029609626) (lf 1098983324385181746) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1007711) (lf 7231925407792333471780) (lf 1007711) (lf 1007711))) (node (node (lf 10537312389) (lf 138551552344148) (lf 10537312389) (lf 10537312389)) (node (lf 1116998273120780440) (lf 9150566940944269787182) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 1925283) (lf 1099008064269221996) (lf 1925283) (lf 1925283)) (node (lf 3359007) (lf 8117477213021594533930) (lf 3359007) (lf 3359007))) (node (node (lf 14832345243) (lf 8264843990133075312664) (lf 14832345243) (lf 14832345243)) (node (lf 15503843527) (lf 860277697908342792) (lf 15503843527) (lf 15503843527)) (node (lf 138554371817700) (lf 9003074032256896827400) (lf 138554371817700) (lf 138554371817700)) (node (lf 3490125) (lf 8117477227315245695044) (lf 3490125) (lf 3490125)))) (node (node (node (lf 13221798021) (lf 837748700024881168) (lf 13221798021) (lf 13221798021)) (node (lf 819750800901554310) (lf 12482723884) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 64327672045651) (lf 1062954526426628132) (lf 64327672045651) (lf 64327672045651)) (node (lf 17249018101) (lf 8707628896098669903892) (lf 17249018101) (lf 17249018101))) (node (node (lf 11745222795) (lf 136350381572140) (lf 11745222795) (lf 11745222795)) (node (lf 2007219) (lf 864791188308672556) (lf 2007219) (lf 2007219)) (node (lf 8389402717) (lf 1004423676336767044) (lf 8389402717) (lf 8389402717)) (node (lf 9445859000902036996286) (lf 8117459195324550135844) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 13745439023113) (lf 8264825971336519286800) (lf 13745439023113) (lf 13745439023113)) (node (lf 1532061) (lf 927847081992372288) (lf 1532061) (lf 1532061)) (node (lf 15638241477) (lf 7231790284410349322248) (lf 15638241477) (lf 15638241477)) (node (lf 3391789) (lf 1062950674377408560) (lf 3391789) (lf 3391789))) (node (node (lf 221207) (lf 927825091356885016) (lf 221207) (lf 221207)) (node (lf 1663051) (lf 860277698176778252) (lf 1663051) (lf 1663051)) (node (lf 140753462198504) (lf 8117306059743079727116) (lf 140753462198504) (lf 140753462198504)) (node (lf 3424597) (lf 1062960569982255178) (lf 3424597) (lf 3424597)))) (node (node (node (lf 13745036271623) (lf 963877532842246168) (lf 13745036271623) (lf 13745036271623)) (node (lf 8633913991695749628042) (lf 136351119769646) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 14430134471) (lf 1098983323579875366) (lf 14430134471) (lf 14430134471)) (node (lf 16980599003) (lf 7748515297854340235284) (lf 16980599003) (lf 16980599003))) (node (node (lf 720655664502898824) (lf 1116999922186387510) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 65424767508531) (lf 119852807913516) (lf 65424767508531) (lf 65424767508531)) (node (lf 1826911) (lf 990902975072010314) (lf 1826911) (lf 1826911)) (node (lf 2105537) (lf 9003074047650059616292) (lf 2105537) (lf 2105537))) (node (node (lf 12416458905) (lf 927820693310373904) (lf 12416458905) (lf 12416458905)) (node (lf 1564847) (lf 8265105228598277226574) (lf 1564847) (lf 1564847)) (node (lf 16577781959) (lf 7453250292487068925960) (lf 16577781959) (lf 16577781959)) (node (lf 3522871) (lf 127550328799280) (lf 3522871) (lf 3522871))) (node (node (lf 8191210140627507527822) (lf 8043744270026546003992) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 7315628107) (lf 1004423672578670604) (lf 7315628107) (lf 7315628107)) (node (lf 16846315731) (lf 909804095509233676) (lf 16846315731) (lf 16846315731)) (lf 3473761)))) (node (node (node (node (lf 1335431) (lf 3252619) (lf 1335431) (lf 1335431)) (node (lf 15100813457) (lf 85767544471580) (lf 15100813457) (lf 15100813457)) (node (lf 100949364644900102929432590) (lf 945860935041040404) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1135043461982863588) (lf 8560181039900245147660) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 13624270987) (lf 11678277678) (lf 13624270987) (lf 13624270987)) (node (lf 855780147877691534) (lf 136352327729216) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 104576584825608357357961242) (lf 127556167467056) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 17249050861) (lf 8117333094534983532580) (lf 17249050861) (lf 17249050861))) (node (node (lf 46730922074131) (lf 113262784577614) (lf 46730922074131) (lf 46730922074131)) (node (lf 66524816023577) (lf 8043645202929371578414) (lf 66524816023577) (lf 66524816023577)) (node (lf 106994141370981130044981282) (lf 1098993770618060882) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3293461) (lf 990885382684278826) (lf 3293461) (lf 3293461))) (node (node (lf 1286173) (lf 963849490866536464) (lf 1286173) (lf 1286173)) (node (lf 6778691653) (lf 105014367084580) (lf 6778691653) (lf 6778691653)) (node (lf 15906726091) (lf 9002920909869565952008) (lf 15906726091) (lf 15906726091)) (node (lf 3211591) (lf 909828285167910968) (lf 3211591) (lf 3211591)))) (node (node (node (lf 2483200005) (lf 3383707) (lf 2483200005) (lf 2483200005)) (node (lf 1315106069256880132) (lf 9298023790048298139676) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 102157552558725185994768402) (lf 882810541331480612) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 2039929) (lf 6789140490831622602772) (lf 2039929) (lf 2039929))) (node (node (lf 85771370446980) (lf 16912769148) (lf 85771370446980) (lf 85771370446980)) (node (lf 11289920815357025861650) (lf 136354072559706) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 6510321755) (lf 990896933730746424) (lf 6510321755) (lf 6510321755)) (node (lf 2105595) (lf 828752496758816804) (lf 2105595) (lf 2105595))) (node (node (lf 5838675991) (lf 1135024766928781398) (lf 5838675991) (lf 5838675991)) (node (lf 11585104751532957909034) (lf 7084387493895012302902) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 7315726437) (lf 6272523563778688778248) (lf 7315726437) (lf 7315726437)) (node (lf 3522847) (lf 1062942977796210730) (lf 3522847) (lf 3522847))) (node (node (lf 10805813389) (lf 102264782405656) (lf 10805813389) (lf 10805813389)) (node (lf 8486466157489704943750) (lf 74773166424072) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1958123) (lf 7231790286609372577804) (lf 1958123) (lf 1958123)) (node (lf 3178833) (lf 1062957271447371844) (lf 3178833) (lf 3178833)))) (node (node (node (lf 4764803079) (lf 981891930814890000) (lf 4764803079) (lf 4764803079)) (node (lf 8486322024707295297670) (lf 14362001452) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 64327135158293) (lf 860280998456541222) (lf 64327135158293) (lf 64327135158293)) (node (lf 141303956185273) (lf 81369229557780) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 13892968591) (lf 107214061338670) (lf 13892968591) (lf 13892968591)) (node (lf 1515685) (lf 864793387331960876) (lf 1515685) (lf 1515685)) (node (lf 6241820701) (lf 1098986074036666436) (lf 6241820701) (lf 6241820701)) (node (lf 8658067521) (lf 9002920925262728740900) (lf 8658067521) (lf 8658067521))) (node (node (lf 10330428900450345598996) (lf 702640712344371216) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 2072769) (lf 981890277923520576) (lf 2072769) (lf 2072769)) (node (lf 15906676901) (lf 7748299118475156291592) (lf 15906676901) (lf 15906676901)) (node (lf 3359023) (lf 945863679390810160) (lf 3359023) (lf 3359023))) (node (node (lf 778263) (lf 6862972505321892069400) (lf 778263) (lf 778263)) (node (lf 120410416439435) (lf 860285394758287372) (lf 120410416439435) (lf 120410416439435)) (node (lf 17181802728) (lf 6272640659568023879692) (lf 17181802728) (lf 17181802728)) (node (lf 3473751) (lf 8707854105766852788298) (lf 3473751) (lf 3473751)))) (node (node (node (lf 1188963496369373188) (lf 10940022812) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 24741897609229) (lf 12214501430) (lf 24741897609229) (lf 24741897609229)) (node (lf 14430036119) (lf 882810541734133802) (lf 14430036119) (lf 14430036119)) (node (lf 16846250203) (lf 909808493958610964) (lf 16846250203) (lf 16846250203))) (node (node (lf 87970662170760) (lf 107214866645050) (lf 87970662170760) (lf 87970662170760)) (node (lf 101717107957927) (lf 1135030259721961516) (lf 101717107957927) (lf 101717107957927)) (node (lf 778319) (lf 1062960569982378058) (lf 778319) (lf 778319)) (node (lf 3219847) (lf 91264834207782) (lf 3219847) (lf 3219847))) (node (node (lf 1946378259) (lf 1134986279256424464) (lf 1946378259) (lf 1946378259)) (node (lf 11806492703664705568800) (lf 9150593980134220103758) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1621361843598311524) (lf 828737101985349640) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3391803) (lf 1098993765584617520) (lf 3391803) (lf 3391803))) (node (node (lf 4362346525) (lf 8265123213309972791320) (lf 4362346525) (lf 4362346525)) (node (lf 7315529797) (lf 1098983321835044876) (lf 7315529797) (lf 7315529797)) (node (lf 2007157) (lf 1062926485121531916) (lf 2007157) (lf 2007157)) (lf 3162467))))) (node (node (node (node (node (lf 548869) (lf 3211625) (lf 548869) (lf 548869)) (node (lf 4362346513) (lf 105563585773596) (lf 4362346513) (lf 4362346513)) (node (lf 7315628101) (lf 860280997248581652) (lf 7315628101) (lf 7315628101)) (node (lf 13724936103172250681444) (lf 828739302619283468) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 9731907717) (lf 878304192388087836) (lf 9731907717) (lf 9731907717)) (node (lf 59926672416781) (lf 105565599039546) (lf 59926672416781) (lf 59926672416781)) (node (lf 15101255833) (lf 1098983323848310826) (lf 15101255833) (lf 15101255833)) (node (lf 68727732084845) (lf 1044916484390387732) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 5570207763) (lf 1135014320964337722) (lf 5570207763) (lf 5570207763)) (node (lf 100617327796375) (lf 8264961095818015064110) (lf 100617327796375) (lf 100617327796375)) (node (lf 12987084341976450695248) (lf 115455096930384) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 3178761) (lf 7748515307749944885286) (lf 3178761) (lf 3178761))) (node (node (lf 3959644171) (lf 9150368766067990708240) (lf 3959644171) (lf 3959644171)) (node (lf 1153027620231119008) (lf 1008926169741606996) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16712016103) (lf 1098953083654111240) (lf 16712016103) (lf 16712016103)) (node (lf 3440961) (lf 7305793459875714990136) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1335443) (lf 3506553) (lf 1335443) (lf 1335443)) (node (lf 319523) (lf 7084333436405832597532) (lf 319523) (lf 319523)) (node (lf 1071978770998050958) (lf 1044916484390510612) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 7986667575) (lf 8707773006888699510796) (lf 7986667575) (lf 7986667575))) (node (node (lf 1946263563) (lf 13087752250) (lf 1946263563) (lf 1946263563)) (node (lf 35737416622125) (lf 138552290541646) (lf 35737416622125) (lf 35737416622125)) (node (lf 121510733439131) (lf 882810542271004722) (lf 121510733439131) (lf 121510733439131)) (node (lf 9445872513900345131228) (lf 882795691481890852) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 10182981046450943836164) (lf 1117005970372755534) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 16711622839) (lf 8265069182209072152622) (lf 16711622839) (lf 16711622839)) (node (lf 1876131) (lf 1062970465587028060) (lf 1876131) (lf 1876131)) (node (lf 3490073) (lf 828755795293700138) (lf 3490073) (lf 3490073))) (node (node (lf 85837127537679366701088780) (lf 9298140877041540218896) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1630279) (lf 115461539487826) (lf 1630279) (lf 1630279)) (node (lf 16846250155) (lf 8117513223126915891208) (lf 16846250155) (lf 16846250155)) (node (lf 3162443) (lf 9002956965054864048184) (lf 3162443) (lf 3162443)))) (node (node (node (lf 11074084997) (lf 878287698908119056) (lf 11074084997) (lf 11074084997)) (node (lf 56628540203047) (lf 8265105201110486532124) (lf 56628540203047) (lf 56628540203047)) (node (lf 120410953375891) (lf 105014366961700) (lf 120410953375891) (lf 120410953375891)) (node (lf 13872528070710259515448) (lf 8117306064141126238228) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 3154239499) (lf 105557613084716) (lf 3154239499) (lf 3154239499)) (node (lf 102816619585683) (lf 819750793317302316) (lf 102816619585683) (lf 102816619585683)) (node (lf 51133398294557) (lf 909834883244310596) (lf 51133398294557) (lf 51133398294557)) (node (lf 2056439) (lf 882795692287361060) (lf 2056439) (lf 2056439))) (node (node (lf 12282175639) (lf 1117015865977405536) (lf 12282175639) (lf 12282175639)) (node (lf 12550758555) (lf 1008906378532257846) (lf 12550758555) (lf 12550758555)) (node (lf 7315693637) (lf 8559919828922833928200) (lf 7315693637) (lf 7315693637)) (node (lf 3309861) (lf 882806686598234160) (lf 3309861) (lf 3309861))) (node (node (lf 14832345237) (lf 119856968712216) (lf 14832345237) (lf 14832345237)) (node (lf 1630345) (lf 990866691188293640) (lf 1630345) (lf 1630345)) (node (lf 16040943791) (lf 6272631652368769122316) (lf 16040943791) (lf 16040943791)) (node (lf 3162451) (lf 8707908145663846449220) (lf 3162451) (lf 3162451)))) (node (node (node (lf 11208351879) (lf 10939990040) (lf 11208351879) (lf 11208351879)) (node (lf 90068884478223274941366282) (lf 100067235512366) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 12544200348022960848916) (lf 891817740720455718) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 8389615731) (lf 7305739396888977145876) (lf 8389615731) (lf 8389615731))) (node (node (lf 44533509398541) (lf 878307492667850806) (lf 44533509398541) (lf 44533509398541)) (node (lf 1351829) (lf 981890277923356716) (lf 1351829) (lf 1351829)) (node (lf 139103053766813) (lf 990900776048754758) (lf 139103053766813) (lf 139103053766813)) (node (lf 2105597) (lf 1098968476817162276) (lf 2105597) (lf 2105597))) (node (node (lf 12416393367) (lf 105562780467216) (lf 12416393367) (lf 12416393367)) (node (lf 532543) (lf 8265105220901695832128) (lf 532543) (lf 532543)) (node (lf 7449927719) (lf 6272631650169745866760) (lf 7449927719) (lf 7449927719)) (node (lf 3162419) (lf 108857020432432) (lf 3162419) (lf 3162419))) (node (node (lf 1564833) (lf 7084387477402337886232) (lf 1564833) (lf 1564833)) (node (lf 5436432453) (lf 891789698409218060) (lf 5436432453) (lf 5436432453)) (node (lf 7718199347) (lf 765688907835981836) (lf 7718199347) (lf 7718199347)) (node (lf 3473755) (lf 1062970465587003472) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 1106053) (lf 3285391) (lf 1106053) (lf 1106053)) (node (lf 10805813393) (lf 123155772080156) (lf 10805813393) (lf 10805813393)) (node (lf 12249124504285802479684) (lf 882810540257738772) (lf 12249124504285802479684) (lf 12249124504285802479684)) (node (lf 139104933028083) (lf 7305793435686459179020) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 2885787659) (lf 981891931620196380) (lf 2885787659) (lf 2885787659)) (node (lf 1433647) (lf 136351925076026) (lf 1433647) (lf 1433647)) (node (lf 1843353) (lf 107758515421232) (lf 1843353) (lf 1843353)) (node (lf 14020102025499227553884) (lf 9003001981259928535060) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 12013707411) (lf 107215269298240) (lf 12013707411) (lf 12013707411)) (node (lf 9076653869361651925142) (lf 837765193840148526) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12987084341976450596896) (lf 129749620613200) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 3326217) (lf 9002956955159259398182) (lf 3326217) (lf 3326217))) (node (node (lf 12550643867) (lf 7600896307069098344464) (lf 12550643867) (lf 12550643867)) (node (lf 614467) (lf 9150566962934502342742) (lf 614467) (lf 614467)) (node (lf 2040041) (lf 7748515291257270468616) (lf 2040041) (lf 2040041)) (node (lf 3547567) (lf 8117450199120411656248) (lf 3547567) (lf 3547567)))) (node (node (node (lf 872488965) (lf 3375485) (lf 872488965) (lf 872488965)) (node (lf 1368227) (lf 8264925057125391384604) (lf 1368227) (lf 1368227)) (node (lf 5436465169) (lf 1098959680724262932) (lf 5436465169) (lf 5436465169)) (node (lf 16712130743) (lf 1044912086343876620) (lf 16712130743) (lf 16712130743))) (node (node (lf 3020136461) (lf 1597524) (lf 3020136461) (lf 3020136461)) (node (lf 1369121227842879504) (lf 16643981396) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 9224371956933029675210) (lf 97862910869554) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1056863) (lf 1044925280483147812) (lf 1056863) (lf 1056863))) (node (node (lf 86321931657349) (lf 123156241842260) (lf 86321931657349) (lf 86321931657349)) (node (lf 16711688377) (lf 1008901980485746734) (lf 16711688377) (lf 16711688377)) (node (lf 1892515) (lf 1062977062656868447) (lf 1892515) (lf 1892515)) (node (lf 3473693) (lf 8117450191423830261802) (lf 3473693) (lf 3473693))) (node (node (lf 10478164982626875768844) (lf 6420169582758764707864) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 12027736546106338197510) (lf 630578720997998600) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 13429788191944845590572) (lf 9003001974662858768392) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3375437) (lf 9002902928456405270596) (lf 3375437) (lf 3375437)))) (node (node (node (lf 13221601413) (lf 107212047745040) (lf 13221601413) (lf 13221601413)) (node (lf 10847144912192639614982) (lf 9298167905236374257692) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1089990970752647314) (lf 990896932388569124) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16712130805) (lf 7748380189865518874644) (lf 16712130805) (lf 16712130805))) (node (node (lf 9731956871) (lf 119859854393388) (lf 9731956871) (lf 9731956871)) (node (lf 16443187379) (lf 1008901980485435436) (lf 16443187379) (lf 16443187379)) (node (lf 6510321749) (lf 945863680263340100) (lf 6510321749) (lf 6510321749)) (node (lf 2023615) (lf 8707745998485074772004) (lf 2023615) (lf 2023615))) (node (node (lf 14429905047) (lf 684626311150501904) (lf 14429905047) (lf 14429905047)) (node (lf 1581243) (lf 864793388674187322) (lf 1581243) (lf 1581243)) (node (lf 6778560549) (lf 6272559592575707807752) (lf 6778560549) (lf 6778560549)) (node (lf 3227943) (lf 945857082320945200) (lf 3227943) (lf 3227943))) (node (node (lf 270359) (lf 819738698689380376) (lf 270359) (lf 270359)) (node (lf 15637979273) (lf 1098953083654496264) (lf 15637979273) (lf 15637979273)) (node (lf 16040960233) (lf 7305649320498383061004) (lf 16040960233) (lf 16040960233)) (node (lf 3293523) (lf 9003002008747719229510) (lf 3293523) (lf 3293523)))) (node (node (node (lf 13356032135) (lf 878307490654584856) (lf 13356032135) (lf 13356032135)) (node (lf 1053944579064422562) (lf 11677630510) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 47834326425623) (lf 990896932522786854) (lf 47834326425623) (lf 47834326425623)) (node (lf 8255135803) (lf 8560117993903508357140) (lf 8255135803) (lf 8255135803))) (node (node (lf 82209907429036952849072140) (lf 981891933365026870) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 1098979476094877844) (lf 1008919572671741996) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 1135030266232520860) (lf 111057050402890) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 17249018081) (lf 9003001990056021557284) (lf 17249018081) (lf 17249018081))) (node (node (lf 12416393365) (lf 123154966773776) (lf 12416393365) (lf 12416393365)) (node (lf 1581247) (lf 963883575726997582) (lf 1581247) (lf 1581247)) (node (lf 15638257831) (lf 8707601867903835865096) (lf 15638257831) (lf 15638257831)) (node (lf 3359031) (lf 1062960569982206000) (lf 3359031) (lf 3359031))) (node (node (lf 1237135) (lf 8265069170114444247064) (lf 1237135) (lf 1237135)) (node (lf 6241738821) (lf 122604942393356) (lf 6241738821) (lf 6241738821)) (node (lf 16443662515) (lf 9002776796880513089548) (lf 16443662515) (lf 16443662515)) (lf 3375457)))) (node (node (node (node (lf 1597573) (lf 3277173) (lf 1597573) (lf 1597573)) (node (lf 12953329817) (lf 837755296490553372) (lf 12953329817) (lf 12953329817)) (node (lf 44535523139655) (lf 909832138022010900) (lf 44535523139655) (lf 44535523139655)) (node (lf 16980582645) (lf 8117450174931155845132) (lf 16980582645) (lf 16980582645))) (node (node (lf 11476770955) (lf 1135014318951071772) (lf 11476770955) (lf 11476770955)) (node (lf 91277957943849737030778894) (lf 117660629778496) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 51133398278219) (lf 115461539381296) (lf 51133398278219) (lf 51133398278219)) (node (lf 16980599021) (lf 6789167521225479897124) (lf 16980599021) (lf 16980599021))) (node (node (lf 14161436819) (lf 1008913531800387648) (lf 14161436819) (lf 14161436819)) (node (lf 35737953558553) (lf 7600923345159537033262) (lf 35737953558553) (lf 35737953558553)) (node (lf 843877) (lf 990907373118521426) (lf 843877) (lf 843877)) (node (lf 3178773) (lf 882798990016774186) (lf 3178773) (lf 3178773))) (node (node (lf 12550627467) (lf 9150449830861283524624) (lf 12550627467) (lf 12550627467)) (node (lf 1663171) (lf 9298276023513268551766) (lf 1663171) (lf 1663171)) (node (lf 7181262891) (lf 909801896888844296) (lf 7181262891) (lf 7181262891)) (node (lf 3293509) (lf 7748524324844804292664) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1409392645) (lf 3506557) (lf 1409392645) (lf 1409392645)) (node (lf 1315075282931302404) (lf 864776895999770652) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 1728595) (lf 90166329212964) (lf 1728595) (lf 1728595)) (node (lf 16577781943) (lf 8707854071681992327180) (lf 16577781943) (lf 16577781943))) (node (node (lf 702640716170477700) (lf 14631329882) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 63225878470707) (lf 136353804124246) (lf 63225878470707) (lf 63225878470707)) (node (lf 9224371956382669815962) (lf 882810542673657912) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 974959) (lf 7231952429390097743908) (lf 974959) (lf 974959))) (node (node (lf 702645114753925252) (lf 981902379597906006) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 1531963) (lf 9150593962542034059310) (lf 1531963) (lf 1531963)) (node (lf 1990851) (lf 1099008059235991647) (lf 1990851) (lf 1990851)) (node (lf 3408159) (lf 8707773023381373927466) (lf 3408159) (lf 3408159))) (node (node (lf 88521223348365) (lf 10200907800) (lf 88521223348365) (lf 88521223348365)) (node (lf 13893165191) (lf 738665112055087112) (lf 13893165191) (lf 13893165191)) (node (lf 1957999) (lf 6051198665889813790732) (lf 1957999) (lf 1957999)) (node (lf 3359055) (lf 8707773037675025088580) (lf 3359055) (lf 3359055)))) (node (node (node (lf 7231862348606289805445) (lf 878304191582781456) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1035927981531652258) (lf 12885426220) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 51132995624981) (lf 1062939679261450276) (lf 51132995624981) (lf 51132995624981)) (node (lf 16712114409) (lf 9002776801278559600660) (lf 16712114409) (lf 16712114409))) (node (node (lf 13892706443) (lf 136352529055788) (lf 13892706443) (lf 13892706443)) (node (lf 12013838485) (lf 100061195714604) (lf 12013838485) (lf 12013838485)) (node (lf 6510321693) (lf 1044942872669577284) (lf 6510321693) (lf 6510321693)) (node (lf 2105473) (lf 8707755005684329529380) (lf 2105473) (lf 2105473))) (node (node (lf 18143619751945) (lf 85771570872336) (lf 18143619751945) (lf 18143619751945)) (node (lf 2072763) (lf 7896134310629814681664) (lf 2072763) (lf 2072763)) (node (lf 15638241445) (lf 7305577260705321746440) (lf 15638241445) (lf 15638241445)) (node (lf 3440941) (lf 1098979471933243440) (lf 3440941) (lf 3440941))) (node (node (lf 221199) (lf 1008889885857513496) (lf 221199) (lf 221199)) (node (lf 6107553867) (lf 738667311078342668) (lf 6107553867) (lf 6107553867)) (node (lf 15973843176) (lf 8560027917512914272268) (lf 15973843176) (lf 15973843176)) (node (lf 3359063) (lf 1098989367538090058) (lf 3359063) (lf 3359063)))) (node (node (node (lf 13745036271621) (lf 981891931351760920) (lf 13745036271621) (lf 13745036271621)) (node (lf 26941055131685) (lf 138550143057966) (lf 26941055131685) (lf 26941055131685)) (node (lf 16577650899) (lf 105014769352746) (lf 16577650899) (lf 16577650899)) (node (lf 16980598971) (lf 8117450179329202356244) (lf 16980598971) (lf 16980598971))) (node (node (lf 720655664502898824) (lf 864793393975787578) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 65424633258023) (lf 138546787287084) (lf 65424633258023) (lf 65424633258023)) (node (lf 794719) (lf 1004423676739420234) (lf 794719) (lf 794719)) (node (lf 17248821441) (lf 765703199339659302) (lf 17248821441) (lf 17248821441))) (node (node (lf 12416393353) (lf 79170474704912) (lf 12416393353) (lf 12416393353)) (node (lf 1581121) (lf 9150548944137946316878) (lf 1581121) (lf 1581121)) (node (lf 16577781927) (lf 8117333079141820743688) (lf 16577781927) (lf 16577781927)) (node (lf 3277113) (lf 129749620490288) (lf 3277113) (lf 3277113))) (node (node (lf 1318945) (lf 8265105198911463276568) (lf 1318945) (lf 1318945)) (node (lf 6241738765) (lf 1044912086343999500) (lf 6241738765) (lf 6241738765)) (node (lf 16846315699) (lf 76971183046668) (lf 16846315699) (lf 16846315699)) (lf 3490145)))) (node (node (node (node (lf 1597575) (lf 3375481) (lf 1597575) (lf 1597575)) (node (lf 15101075617) (lf 981870486713892892) (lf 15101075617) (lf 15101075617)) (node (lf 131405532717255) (lf 945837291984273428) (lf 131405532717255) (lf 131405532717255)) (node (lf 2023543) (lf 9002902897670079692812) (lf 2023543) (lf 2023543))) (node (node (lf 11476885643) (lf 13087653934) (lf 11476885643) (lf 11476885643)) (node (lf 1071961176664260774) (lf 138551351017536) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 104576584825608357357895706) (lf 127550328922160) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 139104664527069) (lf 8560054952304818077732) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 46731190542357) (lf 963883583041880142) (lf 46731190542357) (lf 46731190542357)) (node (lf 1405158271937331224) (lf 8265006131814288850990) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 1892581) (lf 1098993765584724050) (lf 1892581) (lf 1892581)) (node (lf 3326229) (lf 1044928579018031146) (lf 3326229) (lf 3326229))) (node (node (lf 15944730714125) (lf 981863889644453904) (lf 15944730714125) (lf 15944730714125)) (node (lf 5704818693) (lf 105014501302310) (lf 5704818693) (lf 5704818693)) (node (lf 15906726059) (lf 945830694042075144) (lf 15906726059) (lf 15906726059)) (node (lf 3227975) (lf 8707773031077955321912) (lf 3227975) (lf 3227975)))) (node (node (node (lf 4630683653) (lf 3408255) (lf 4630683653) (lf 4630683653)) (node (lf 10773348923200854310916) (lf 7896134290838605381660) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 102158438002440724053245970) (lf 882795693293994020) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 66528440393785) (lf 7231862348601457147924) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 85771571798148) (lf 16913031292) (lf 85771571798148) (lf 85771571798148)) (node (lf 12550856883) (lf 138553095848026) (lf 12550856883) (lf 12550856883)) (node (lf 68725987057755) (lf 1044940129259290680) (lf 68725987057755) (lf 68725987057755)) (node (lf 2105591) (lf 8117396144929766834212) (lf 2105591) (lf 2105591))) (node (node (lf 5838659591) (lf 1008926176385433690) (lf 5838659591) (lf 5838659591)) (node (lf 11585104751532957909018) (lf 837769591886659638) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 7852597349) (lf 6789032397843495747592) (lf 7852597349) (lf 7852597349)) (node (lf 3178789) (lf 1098971775352045610) (lf 3178789) (lf 3178789))) (node (node (lf 121506840682637) (lf 105563317338136) (lf 121506840682637) (lf 121506840682637)) (node (lf 1630405) (lf 882780300131205128) (lf 1630405) (lf 1630405)) (node (lf 1958119) (lf 666609716033650700) (lf 1958119) (lf 1958119)) (node (lf 3211601) (lf 1098986069003206724) (lf 3211601) (lf 3211601)))) (node (node (node (lf 4764852231) (lf 1008895936393117712) (lf 4764852231) (lf 4764852231)) (node (lf 1400875) (lf 14630469676) (lf 1400875) (lf 1400875)) (node (lf 64327672045637) (lf 105014500917286) (lf 64327672045637) (lf 64327672045637)) (node (lf 17249018041) (lf 945837291111579668) (lf 17249018041) (lf 17249018041))) (node (node (lf 7600842263877932630150) (lf 981891932828155950) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1515669) (lf 102260219002924) (lf 1515669) (lf 1515669)) (node (lf 68725718556701) (lf 1098986069003329604) (lf 68725718556701) (lf 68725718556701)) (node (lf 8658034785) (lf 945846087204864036) (lf 8658034785) (lf 8658034785))) (node (node (lf 10330428900450345598984) (lf 9664036880) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 16980123805) (lf 1008911876090396736) (lf 16980123805) (lf 16980123805)) (node (lf 16443547845) (lf 8117233999950018412552) (lf 16443547845) (lf 16443547845)) (node (lf 3178801) (lf 990899676335603760) (lf 3178801) (lf 3178801))) (node (node (lf 86441664369572614215221262) (lf 7084333434206809341976) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1053962173398212802) (lf 860288693293219852) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1990771) (lf 747674509326467084) (lf 1990771) (lf 1990771)) (node (lf 3490135) (lf 9003002010946742485066) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1188963496839159814) (lf 13087506460) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 59926403964965) (lf 117659958689846) (lf 59926403964965) (lf 59926403964965)) (node (lf 135804116164807) (lf 882798991828877354) (lf 135804116164807) (lf 135804116164807)) (node (lf 16846250171) (lf 7748542319452104507412) (lf 16846250171) (lf 16846250171))) (node (node (lf 87970662154376) (lf 981891933633462330) (lf 87970662154376) (lf 87970662154376)) (node (lf 135802102669491) (lf 1135043453861691436) (lf 135802102669491) (lf 135802102669491)) (node (lf 1843423) (lf 1062972121162809418) (lf 1843423) (lf 1843423)) (node (lf 3285391) (lf 1062940778772693030) (lf 3285391) (lf 3285391))) (node (node (lf 1946378251) (lf 6715398548333900709904) (lf 1946378251) (lf 1946378251)) (node (lf 11806492703664705503264) (lf 9298167932724164952142) (lf 11806492703664705503264) (lf 11806492703664705503264)) (node (lf 197919140266084) (lf 882780298319101960) (lf 197919140266084) (lf 197919140266084)) (node (lf 3506491) (lf 1044956066809086000) (lf 3506491) (lf 3506491))) (node (node (lf 6509830173) (lf 10469343260) (lf 6509830173) (lf 6509830173)) (node (lf 5436383245) (lf 1098955282677751820) (lf 5436383245) (lf 5436383245)) (node (lf 66528306159701) (lf 1098955282677366796) (lf 66528306159701) (lf 66528306159701)) (lf 3195235))))) (node (node (node (node (node (lf 155655) (lf 3309929) (lf 155655) (lf 155655)) (node (lf 6509830161) (lf 113260167282716) (lf 6509830161) (lf 6509830161)) (node (lf 6241689613) (lf 105013292957716) (lf 6241689613) (lf 6241689613)) (node (lf 13724918087124272316500) (lf 8117396131735627300876) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 10268778629) (lf 878307490923020316) (lf 10268778629) (lf 10268778629)) (node (lf 59926403915789) (lf 113262180548666) (lf 59926403915789) (lf 59926403915789)) (node (lf 2040023) (lf 105015306240048) (lf 2040023) (lf 2040023)) (node (lf 68727329366109) (lf 1098959680724140052) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 3422740499) (lf 927848738507571264) (lf 3422740499) (lf 3422740499)) (node (lf 135801968418983) (lf 9297978763947629002798) (lf 135801968418983) (lf 135801968418983)) (node (lf 12986944728738600452128) (lf 120952655151184) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3211529) (lf 9002893904764476096550) (lf 3211529) (lf 3211529))) (node (node (lf 6107389979) (lf 6863008529720864587792) (lf 6107389979) (lf 6107389979)) (node (lf 1597507) (lf 1135026961187029076) (lf 1597507) (lf 1597507)) (node (lf 1908967) (lf 828737103596027912) (lf 1908967) (lf 1908967)) (node (lf 3473729) (lf 7453367412465659838520) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1597587) (lf 3539321) (lf 1597587) (lf 1597587)) (node (lf 352291) (lf 7600842270470639566876) (lf 352291) (lf 352291)) (node (lf 1071978770998018190) (lf 1062954525352886292) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16712130803) (lf 9002920912068589207564) (lf 16712130803) (lf 16712130803))) (node (node (lf 24740957921293) (lf 12886237248) (lf 24740957921293) (lf 24740957921293)) (node (lf 26941189365777) (lf 14362001492) (lf 26941189365777) (lf 26941189365777)) (node (lf 138003542139083) (lf 882803389875388466) (lf 138003542139083) (lf 138003542139083)) (node (lf 1056891) (lf 909817289648767012) (lf 1056891) (lf 1056891))) (node (node (lf 86321931657363) (lf 1135020368882270286) (lf 86321931657363) (lf 86321931657363)) (node (lf 106115288719513) (lf 9150512897748741242926) (lf 106115288719513) (lf 106115288719513)) (node (lf 1925351) (lf 1062972122370768988) (lf 1925351) (lf 1925351)) (node (lf 3375389) (lf 8707691958588081111082) (lf 3375389) (lf 3375389))) (node (node (lf 10478164982626875818004) (lf 9150593946049359642640) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 56630687948871) (lf 120959097626716) (lf 56630687948871) (lf 56630687948871)) (node (lf 15772246187) (lf 9002956938666584981512) (lf 15772246187) (lf 15772246187)) (node (lf 3195211) (lf 8707854095871248138296) (lf 3195211) (lf 3195211)))) (node (node (node (lf 13221568645) (lf 10939924496) (lf 13221568645) (lf 13221568645)) (node (lf 10846928735012479320070) (lf 9150548916650155622428) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1089990970954113218) (lf 90166329475108) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 13872496543863466164280) (lf 8707601874500905631764) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 3154239495) (lf 107215269134380) (lf 3154239495) (lf 3154239495)) (node (lf 133603213598867) (lf 864786790262095916) (lf 133603213598867) (lf 133603213598867)) (node (lf 8389369947) (lf 1004413780731969604) (lf 8389369947) (lf 8389369947)) (node (lf 2056431) (lf 7748515306650433257508) (lf 2056431) (lf 2056431))) (node (node (lf 14429659287) (lf 1135030264486920288) (lf 14429659287) (lf 14429659287)) (node (lf 16845856939) (lf 1116992771199762486) (lf 16845856939) (lf 16845856939)) (node (lf 7315693605) (lf 8707493781512778776584) (lf 7315693605) (lf 7315693605)) (node (lf 3326245) (lf 891813885987192880) (lf 3326245) (lf 3326245))) (node (node (lf 14832345229) (lf 123155503644696) (lf 14832345229) (lf 14832345229)) (node (lf 15637995657) (lf 1044909887320743944) (lf 15637995657) (lf 15637995657)) (node (lf 16040911055) (lf 738667307924226060) (lf 16040911055) (lf 16040911055)) (node (lf 3195219) (lf 9003056050843736145988) (lf 3195219) (lf 3195219)))) (node (node (node (lf 13355835527) (lf 13087473688) (lf 13355835527) (lf 13355835527)) (node (lf 102816082649227) (lf 102266258800686) (lf 102816082649227) (lf 102816082649227)) (node (lf 12544308438262509879316) (lf 909832139229970470) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 8389615723) (lf 828743700665794580) (lf 8389615723) (lf 8389615723))) (node (node (lf 44532435656713) (lf 927848737836482614) (lf 44532435656713) (lf 44532435656713)) (node (lf 2007205) (lf 1116998268757737516) (lf 2007205) (lf 2007205)) (node (lf 139103322218653) (lf 1044943972181205062) (lf 139103322218653) (lf 139103322218653)) (node (lf 17249050849) (lf 8117513238520078680100) (lf 17249050849) (lf 17249050849))) (node (node (lf 88520954912905) (lf 113259361976336) (lf 88520954912905) (lf 88520954912905)) (node (lf 516155) (lf 9150593972437638709312) (lf 516155) (lf 516155)) (node (lf 6912794663) (lf 7453223270889304653832) (lf 6912794663) (lf 6912794663)) (node (lf 3195187) (lf 990900775847247920) (lf 3195187) (lf 3195187))) (node (node (lf 1269911) (lf 8265006119719660945432) (lf 1269911) (lf 1269911)) (node (lf 6241787979) (lf 909804096918732812) (lf 6241787979) (lf 6241787979)) (node (lf 16577896691) (lf 8117333081340843999244) (lf 16577896691) (lf 16577896691)) (node (lf 3490139) (lf 1099005860212703312) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 1138821) (lf 3482023) (lf 1138821) (lf 1138821)) (node (lf 12953329821) (lf 136349911810076) (lf 12953329821) (lf 12953329821)) (node (lf 12249124504285802479628) (lf 882786897200971796) (lf 12249124504285802479628) (lf 12249124504285802479628)) (node (lf 16712114419) (lf 7453367388276404027404) (lf 16712114419) (lf 16712114419))) (node (node (lf 5033517067) (lf 1008895937198424092) (lf 5033517067) (lf 5033517067)) (node (lf 26941189349415) (lf 138550948364346) (lf 26941189349415) (lf 26941189349415)) (node (lf 2039961) (lf 5369225264) (lf 2039961) (lf 2039961)) (node (lf 14020088513050675347548) (lf 9003056024455457079316) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 14161191059) (lf 963877535526600768) (lf 14161191059) (lf 14161191059)) (node (lf 9076653869361651826838) (lf 8264979110216524578862) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 17248821469) (lf 129757338239056) (lf 17248821469) (lf 17248821469)) (node (lf 3375377) (lf 9003001991155533185062) (lf 3375377) (lf 3375377))) (node (node (lf 14698127515) (lf 864770298930003984) (lf 14698127515) (lf 14698127515)) (node (lf 680003) (lf 9298140915524447191126) (lf 680003) (lf 680003)) (node (lf 1925227) (lf 9002893888271801679880) (lf 1925227) (lf 1925227)) (node (lf 3178821) (lf 8707746009480191049784) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1409359877) (lf 3391869) (lf 1409359877) (lf 1409359877)) (node (lf 1400995) (lf 9150368772665060474908) (lf 1400995) (lf 1400995)) (node (lf 53331750412305) (lf 860278799299035172) (lf 53331750412305) (lf 53331750412305)) (node (lf 16577880279) (lf 1062926485121794060) (lf 16577880279) (lf 16577880279))) (node (node (lf 86321394720907) (lf 14362632278) (lf 86321394720907) (lf 86321394720907)) (node (lf 1369129474381430800) (lf 16912449620) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 8191345281055680184474) (lf 990896933328093234) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1007735) (lf 1062939679261065252) (lf 1007735) (lf 1007735))) (node (node (lf 10537345173) (lf 123158389325908) (lf 10537345173) (lf 10537345173)) (node (lf 16711622809) (lf 1116988373153251374) (lf 16711622809) (lf 16711622809)) (node (lf 1990891) (lf 1099005865245966440) (lf 1990891) (lf 1990891)) (node (lf 3490077) (lf 8707746001783609655338) (lf 3490077) (lf 3490077))) (node (node (lf 121506572230805) (lf 7084252369413516525592) (lf 121506572230805) (lf 121506572230805)) (node (lf 12027736550504384708614) (lf 666607515869544456) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16980484331) (lf 8707908112678497615880) (lf 16980484331) (lf 16980484331)) (node (lf 3391821) (lf 909834882237677636) (lf 3391821) (lf 3391821)))) (node (node (node (lf 11074183301) (lf 878297594512916496) (lf 11074183301) (lf 11074183301)) (node (lf 100617059360903) (lf 11677319212) (lf 100617059360903) (lf 100617059360903)) (node (lf 8929206034056095482002) (lf 990882084351082532) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16712130793) (lf 9002758786880050085908) (lf 16712130793) (lf 16712130793))) (node (node (lf 11745239183) (lf 123156241842220) (lf 11745239183) (lf 11745239183)) (node (lf 1466533) (lf 1135002771930857516) (lf 1466533) (lf 1466533)) (node (lf 68725987057749) (lf 990899682979577924) (lf 68725987057749) (lf 68725987057749)) (node (lf 1958111) (lf 9002893903664964468772) (lf 1958111) (lf 1958111))) (node (node (lf 7896026202252887867526) (lf 7084234350616960499728) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12953542813) (lf 9150449853951027707962) (lf 12953542813) (lf 12953542813)) (node (lf 15906709733) (lf 666607514862911496) (lf 15906709733) (lf 15906709733)) (node (lf 3309863) (lf 990893079265738800) (lf 3309863) (lf 3309863))) (node (node (lf 270351) (lf 837753097467297816) (lf 270351) (lf 270351)) (node (lf 1908873) (lf 860268902083624972) (lf 1908873) (lf 1908873)) (node (lf 17248919785) (lf 7453223273088327909388) (lf 17248919785) (lf 17248919785)) (node (lf 3342675) (lf 945866977925791818) (lf 3342675) (lf 3342675)))) (node (node (node (lf 7305658333200028598407) (lf 927848735823216664) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1053937981793255562) (lf 117659421818926) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 12618104422856248672278) (lf 1044940128051331110) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16980599027) (lf 9002839851673342902292) (lf 16980599027) (lf 16980599027))) (node (node (lf 79724190736521) (lf 1008906383028650038) (lf 79724190736521) (lf 79724190736521)) (node (lf 1499191) (lf 1117005965339246636) (lf 1499191) (lf 1499191)) (node (lf 138553297944732) (lf 122609103142986) (lf 138553297944732) (lf 138553297944732)) (node (lf 17249018049) (lf 8707908128071660404772) (lf 17249018049) (lf 17249018049))) (node (node (lf 101715631349897) (lf 136349106503696) (lf 101715631349897) (lf 101715631349897)) (node (lf 1564859) (lf 1008919572671791182) (lf 1564859) (lf 1564859)) (node (lf 16040911047) (lf 9002749773083725561864) (lf 16040911047) (lf 16040911047)) (node (lf 3424567) (lf 115454224498736) (lf 3424567) (lf 3424567))) (node (node (lf 1564823) (lf 963853888913047576) (lf 1564823) (lf 1564823)) (node (lf 7315480645) (lf 945832893937762316) (lf 7315480645) (lf 7315480645)) (node (lf 16577880275) (lf 828739301008605196) (lf 16577880275) (lf 16577880275)) (lf 3408225)))) (node (node (node (node (lf 1138823) (lf 3309941) (lf 1138823) (lf 1138823)) (node (lf 15100813465) (lf 864776894657429532) (lf 15100813465) (lf 15100813465)) (node (lf 61028197556295) (lf 909808494965243924) (lf 61028197556295) (lf 61028197556295)) (node (lf 16712114405) (lf 8707745985290935238668) (lf 16712114405) (lf 16712114405))) (node (node (lf 13624254603) (lf 1335340) (lf 13624254603) (lf 13624254603)) (node (lf 96218744414351) (lf 119859653066816) (lf 96218744414351) (lf 96218744414351)) (node (lf 67626072694859) (lf 120959097602096) (lf 67626072694859) (lf 67626072694859)) (node (lf 141304224719085) (lf 7231889378995314442276) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 7748434236364146507923) (lf 1116999922857476160) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 66524816023607) (lf 864786791604420654) (lf 66524816023607) (lf 66524816023607)) (node (lf 942181) (lf 1044950569250971730) (lf 942181) (lf 942181)) (node (lf 3195157) (lf 93463857463338) (lf 3195157) (lf 3195157))) (node (node (lf 14698111115) (lf 927820693713305616) (lf 14698111115) (lf 14698111115)) (node (lf 1728707) (lf 9298167939321234718810) (lf 1728707) (lf 1728707)) (node (lf 16040960235) (lf 7748542312855034740744) (lf 16040960235) (lf 16040960235)) (node (lf 3342661) (lf 8707755016679445807160) (lf 3342661) (lf 3342661)))) (node (node (node (lf 2483134469) (lf 3539325) (lf 2483134469) (lf 2483134469)) (node (lf 1315106069726666786) (lf 7896071240443822080028) (lf 1315106069726666786) (lf 1315106069726666786)) (node (lf 50033618231379) (lf 860285396368900132) (lf 50033618231379) (lf 50033618231379)) (node (lf 16577650871) (lf 9003074034455920082956) (lf 16577650871) (lf 16577650871))) (node (node (lf 79174300680324) (lf 15033983072) (lf 79174300680324) (lf 79174300680324)) (node (lf 11289920815357227327522) (lf 138552827412566) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 1810525) (lf 101161445752888) (lf 1810525) (lf 1810525)) (node (lf 974943) (lf 7305739405685070168100) (lf 974943) (lf 974943))) (node (node (lf 1237015) (lf 1008923977362178134) (lf 1237015) (lf 1237015)) (node (lf 32439015923739) (lf 9298167915131978907694) (lf 32439015923739) (lf 32439015923739)) (node (lf 8929278100447367282850) (lf 5460866824533992112136) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3440927) (lf 990885382684540970) (lf 3440927) (lf 3440927))) (node (node (lf 10805813397) (lf 95667712540696) (lf 10805813397) (lf 10805813397)) (node (lf 15503909063) (lf 860278797419986952) (lf 15503909063) (lf 15503909063)) (node (lf 7449927727) (lf 6272559594774731063308) (lf 7449927727) (lf 7449927727)) (node (lf 3408207) (lf 9002920942854914785348) (lf 3408207) (lf 3408207)))) (node (node (node (lf 1105927) (lf 878307490117713936) (lf 1105927) (lf 1105927)) (node (lf 1035923583015338118) (lf 13825065004) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 64327135158341) (lf 1098983323445657636) (lf 64327135158341) (lf 64327135158341)) (node (lf 16712114361) (lf 828743699055116308) (lf 16712114361) (lf 16712114361))) (node (node (lf 11745222791) (lf 864786796906020910) (lf 11745222791) (lf 11745222791)) (node (lf 16443138213) (lf 1116992771199516716) (lf 16443138213) (lf 16443138213)) (node (lf 68725987057693) (lf 1062957277017636932) (lf 68725987057693) (lf 68725987057693)) (node (lf 8658067577) (lf 7748542328248197529636) (lf 8658067577) (lf 8658067577))) (node (node (lf 31337759285257) (lf 6420169578360718196752) (lf 31337759285257) (lf 31337759285257)) (node (lf 16980074653) (lf 8265069192104676802624) (lf 16980074653) (lf 16980074653)) (node (lf 16443613413) (lf 7453151213295266594824) (lf 16443613413) (lf 16443613413)) (node (lf 3457325) (lf 909834881834975280) (lf 3457325) (lf 3457325))) (node (node (lf 778267) (lf 1116976278525018136) (lf 778267) (lf 778267)) (node (lf 99740291233317385788735498) (lf 860278797688422412) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 17181819116) (lf 8707601870102859120652) (lf 17181819116) (lf 17181819116)) (node (lf 3408215) (lf 8117513259410799607882) (lf 3408215) (lf 3408215)))) (node (node (node (lf 9739988966106397196292) (lf 1008895936929988632) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 26941055131661) (lf 102266795671606) (lf 26941055131661) (lf 26941055131661)) (node (lf 14430134423) (lf 860285396771553322) (lf 14430134423) (lf 14430134423)) (node (lf 16846315739) (lf 9002893894868871446548) (lf 16846315739) (lf 16846315739))) (node (node (lf 79724123619464) (lf 878307492936286266) (lf 79724123619464) (lf 79724123619464)) (node (lf 93696104730989123407855638) (lf 1008923970718318636) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 778331) (lf 1044946171204460618) (lf 778331) (lf 778331)) (node (lf 3162371) (lf 828753594659766310) (lf 3162371) (lf 3162371))) (node (node (lf 6789122479188201341064) (lf 1008885487811002384) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 35737953509409) (lf 9298122896727891165262) (lf 35737953509409) (lf 35737953509409)) (node (lf 15503777959) (lf 8707628889501600137224) (lf 15503777959) (lf 15503777959)) (node (lf 3326265) (lf 134148203872304) (lf 3326265) (lf 3326265))) (node (node (lf 2214830105) (lf 9150548914451132366872) (lf 2214830105) (lf 2214830105)) (node (lf 7315480589) (lf 1062926485121916940) (lf 7315480589) (lf 7315480589)) (node (lf 16309182643) (lf 990868890009862156) (lf 16309182643) (lf 16309182643)) (lf 3514795)))) (node (node (node (node (lf 1204363) (lf 3408249) (lf 1204363) (lf 1204363)) (node (lf 8265006124671490523280) (lf 1134992876326191132) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 113813078204559) (lf 990896931314827284) (lf 113813078204559) (lf 113813078204559)) (node (lf 8121147495) (lf 909804095912099852) (lf 8121147495) (lf 8121147495))) (node (node (lf 13624369291) (lf 12215148598) (lf 13624369291) (lf 13624369291)) (node (lf 1071961176664260750) (lf 13825114190) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 104576584825607806998102042) (lf 129755190755376) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 16980549869) (lf 8707628904894762926116) (lf 16980549869) (lf 16980549869))) (node (node (lf 10182728842672787832836) (lf 981897981551394894) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1405189058262908952) (lf 9150449847353957941294) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 1925349) (lf 1044956072647655516) (lf 1925349) (lf 1925349)) (node (lf 3375385) (lf 1062942977795948586) (lf 3375385) (lf 3375385))) (node (node (lf 18143888187405) (lf 1008885487811330064) (lf 18143888187405) (lf 18143888187405)) (node (lf 11953940565910645915652) (lf 105015306608690) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16040943819) (lf 990866690986868744) (lf 16040943819) (lf 16040943819)) (node (lf 3260743) (lf 990893079265935416) (lf 3260743) (lf 3260743)))) (node (node (node (lf 4630814725) (lf 3506559) (lf 4630814725) (lf 4630814725)) (node (lf 125355399856260) (lf 8265069172313467502620) (lf 125355399856260) (lf 125355399856260)) (node (lf 102158438020455122562727954) (lf 891802892548751396) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 70926621122617) (lf 7453223277486374420500) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 1171471) (lf 95668450738220) (lf 1171471) (lf 1171471)) (node (lf 12282388627) (lf 136354475212896) (lf 12282388627) (lf 12282388627)) (node (lf 53332555816989) (lf 1062954527768805432) (lf 53332555816989) (lf 53332555816989)) (node (lf 2105583) (lf 8707691955289546227748) (lf 2105583) (lf 2105583))) (node (node (lf 5838921751) (lf 1117012567442522202) (lf 5838921751) (lf 5838921751)) (node (lf 11585104751532957843482) (lf 864791189650931766) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 7047258181) (lf 7305541231908302716936) (lf 7047258181) (lf 7047258181)) (node (lf 3195173) (lf 9003001993354556440618) (lf 3195173) (lf 3195173))) (node (node (lf 14832378013) (lf 113259898847256) (lf 14832378013) (lf 14832378013)) (node (lf 15637995717) (lf 891787499385962504) (lf 15637995717) (lf 15637995717)) (node (lf 1958095) (lf 7748299120674179547148) (lf 1958095) (lf 1958095)) (node (lf 3244369) (lf 9002956971651933814852) (lf 3244369) (lf 3244369)))) (node (node (node (lf 4765048839) (lf 1008913528579162128) (lf 4765048839) (lf 4765048839)) (node (lf 32438747504683) (lf 15033172012) (lf 32438747504683) (lf 32438747504683)) (node (lf 51132995510293) (lf 860285396503117862) (lf 51132995510293) (lf 51132995510293)) (node (lf 16712016057) (lf 990873288056373268) (lf 16712016057) (lf 16712016057))) (node (node (lf 1187857) (lf 1008901984982138926) (lf 1187857) (lf 1187857)) (node (lf 2007225) (lf 927847081589604396) (lf 2007225) (lf 2007225)) (node (lf 8389369885) (lf 909835982755938374) (lf 8389369885) (lf 8389369885)) (node (lf 8658034753) (lf 990882084149657636) (lf 8658034753) (lf 8658034753))) (node (node (lf 84122774184073) (lf 95667175669776) (lf 84122774184073) (lf 84122774184073)) (node (lf 2072733) (lf 1116998268757901376) (lf 2072733) (lf 2072733)) (node (lf 15369543845) (lf 8559955857719852957704) (lf 15369543845) (lf 15369543845)) (node (lf 3211569) (lf 1044942872669356080) (lf 3211569) (lf 3211569))) (node (node (lf 1319067) (lf 7600842268271616311320) (lf 1319067) (lf 1319067)) (node (lf 981897982089117834) (lf 882810539720867852) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7852679251) (lf 765688905688498188) (lf 7852679251) (lf 7852679251)) (node (lf 3539287) (lf 990907372917112912) (lf 3539287) (lf 3539287)))) (node (node (node (lf 1188963496839159812) (lf 107212853051420) (lf 1188963496839159812) (lf 1188963496839159812)) (node (lf 59926403964941) (lf 123157516910646) (lf 59926403964941) (lf 59926403964941)) (node (lf 9076798001593970114710) (lf 93464864358442) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16846119099) (lf 8117477200926966628372) (lf 16846119099) (lf 16846119099))) (node (node (lf 1204243) (lf 1008908582051905594) (lf 1204243) (lf 1204243)) (node (lf 101717107859607) (lf 6863008546213539004462) (lf 101717107859607) (lf 101717107859607)) (node (lf 1827035) (lf 1098989372571549770) (lf 1827035) (lf 1827035)) (node (lf 3293443) (lf 7231952430489609371686) (lf 3293443) (lf 3293443))) (node (node (lf 3959660571) (lf 7084333429808762830864) (lf 3959660571) (lf 3959660571)) (node (lf 96718788228421268019740704) (lf 981902372551442516) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 1621361843598311524) (lf 74772159791112) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3522875) (lf 1062970465587003440) (lf 3522875) (lf 3522875))) (node (node (lf 2214797329) (lf 95667980976156) (lf 2214797329) (lf 2214797329)) (node (lf 7315628113) (lf 860277698713649172) (lf 7315628113) (lf 7315628113)) (node (lf 68727597867109) (lf 7231952416195958210572) (lf 68727597867109) (lf 68727597867109)) (lf 3309923))))))
set_option maxRecDepth 524288 in
private def p28440 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xe8a1efc39507bd0f761ca83dc8847140c21144218a061082213c503084d0c2e1b8830a861f0dc4187431186e20c42223c397088d0d2e1b7834a84b308b412c4255845a095212dc22d04b509c61178270889f0e5c2274449872e1122129c22d04a511fe280847e86130dc4184430d86e20c32164c231059109ce117827287770e4c1dd43e1872a0f821f1c39507c511361cb844c896b13fc25a44b189fe12c2257c4ff095d12ce27f84b28a2713f428950d38726434a87ac55b20d5422e117908a82cf0dc40b345db845a176a3bbc0510eed43ce2e085d8a1e303ec877c06504ad43b60ad90eb8fe21c8e4118722853f094c12c8571053d1cd639a81dca1d30494873d079073d1f763fb87dc8edf208c3b750e58b82174a871c0cf21c3084c07d50df8c0e43761cf8795102d393e0818f0c9c97392c72750db8e36205a86cc06521a2095a86bc559074543562d785b10a6d065e0cb9012a1a701b42bb83baa1a3035c0698028873f0e241cf50cf802a148c05e4f058a56007412b4e4d89ea1b84284444b872e112a725ce4b1c9a118c7824e4b88b6115c72550cd89a242a2865c373019e405a864c22b008a426c28e80bca18f08ac2b69071001a0962862c1fb02fe069a861c6dd09f23b2421b87e10fc620ec41887ed0fae14240e6846ea1831b7426890b703fa1fe40d387318f1a1cc2854c20921513b260c3866d086e126a722c21302ed11567228ec71c7a1154764450d89ea143285fc5bd0b7614da85ec371028a0c2285dc1fd09a2190e27a86dd0a12190c85cc7f11043208c41050b789ea07f42688508a16b42d44de8317137142d618d831914f142ce433831b115142c65498a95086e2a5a857c043011541de2af9076a1473a347e184591fd13c361c4803d024641e41cf444b8bee112a783d0a31391393e7278f0d08b23c1a856cf631cc211647bd444b822a112a855c6e52096426429b50a989ea1b84284905306f912660c084370931429e1ca85a70a6d42960ef81e702ed428e54d831515014286087844ca13f005400e808aa13b426484dc06104b142662ba85710da50ae611482b8a12f082c0bb4ee7872e043c2254e459dce390c2288e449dcf117c22c8ee6a0971b948255095872e112a849c56100b615fc03d9091900e1c2e3f5870aa11f3eb47db84151f794236116856d04a9422e2d380a104e10a861b982a0a10f14fc2bf50858b92171429b43858dea0e1271ad085210e38541f78e34a10f421484383ed1c2d422629f839ea10f0fcc842ce251c461014707508388020ff41f58fb2a10342046bd80e31bdd420607280e91a7941fe1fa83f11f811e563f58794a0fb041401d845b204a41ee81081228e371fac38d50798f2e1c763c0871ca0ef014c05e4ff58aee3fd2212c4fd01a2109283ac0cf01f11d9636d837a8cb7418c37186d2847f086c11f46518ca2196c36940fd90521d9207bc0fd03c603da839c0d101e90bde1b482f6a0e3155405e505186ca4142837c39300ce036c1dd506d8aaa41ae02580bca0d3025c1ef5067805206240f9475b90761d6a832c7ef0e5320c439450638ce219bc29b5061843208fe06780fa817b08ac11f40b98172003c05e4257845a095a82fc09707c13fd61168ff4a0af3dd41f78f689fa70db4377832907093eee7e98fbb20ae3eba7e9cfd307e20fbc7174fd39fa6102470f4d8b9b1636841f78d94a0bb0db41c2505b83aa03b282cc1810939415e1fb83ef1c21403e28180db201d415604b83e2a0a71e243fac7f70fe94146104837ea09f19b40c3833ca09b0dbc33e904b8b761b4a824c46302060492823c541047541162b3805f075d410e03c90418e7e1c1e4158706a07f17042eb503d8336124c81dc68309dd40e6111873d047519d633a86d2a06f071c05d50358df21e3a819c275047140c63518360a05f1a1c2308608847b088c01b82870479202e40d880aa05b03c405941678c6e0534186415f82ce057c0f9502b8a6a14841d150298b9e1734369502788b6041409250258a9608f2811c1fd03ba1424399883b0fd940863a18719901a1c6280fc13b0c4240760ae864920371c943fb8824a03316fc2eb50178b820a8280ac3690272188c17c86490eda20ec40e50138ce612c26a3d01305060a046a350139a720a146b65011812a02ca32cc64f0cb21b4a380c3950e01176e2b682ff00d209622eac5d50d7e176a380c5a701420f8237dc53d0e0e1c2c37d87011026201c30387cb8a3215fa3a4c7cb0e91403e2e58424a01b0dcc14f500b828a0c8c0bb50098a0610923d2c2e51cb51e863f587a08f3320a43d246f98df21e62802c7990f9720a440147b1901e1ec23bbc39120091d464148750828f051c0f947038e061dda37ec6fd0f95001600280010ac20eb2803c57f100b1bec402479b8df61e6a3a5c74b10561d9a802c55d07450a6e1b9829a9d6b38f416e8eb4a00720a43a450018fe61c4640787109fff052c0a480289ffb050c0a080289ff719cc0c784b09ff316ac055840e9fef175c2a785d89feb01b412c4ff38ef220ec416437d86ca0df278fcdeb1bbe0a1c78f4deb85060a0413a8dea84ff371c757827f1d213bce7798eb1050a376211cc22304713fc636186c100ca01a40f94fef809a0e8a69bcfef1a6e00b40188db49a6f3fbc6a580371a6d3fbe0178035007634e27f6c20906f5) (q (ReplayFast.packedGroup 6 0x416e1378099012a03e2389c1f90e261cbc82d51f9818607e42179193200203b28fbc0d7049e0a828fac0410165477e2e591dea3e707b418851f18b4a09c28f7c6690d1945568aa81aca3db02a48a751eb883247a63dc87f2a3cf133c10191e5a1f6440434551418db245028f1d0d1054147861cb8395095d477e06d82a0a3bb189417b51dba01e422c88547218e42068a8ecc6f50a25475e0f49008a3ab1cc40d4514f82fe19ac8a781a8a3a71cc4345510b81b6442a8e8c13b22a1473e108918ea39b028413751cb809a435a8e4d10121f5471e0f480faa247082489151c5a0ae3d628a9c26f04d6169c8a943b5876a109a8e1c481088d470608e81a4a37f1f8c3f751bd86fa06a48ddc72f0f1146e606180eca2eb45d41cf51b78bae46d604a91b38b7609ba8d8c7d50fda14328d7c07102b906260c4818b005146b63f187b6a35737dc6f883ed1be546a631786d2a34f0f548d2c5b9083117c62f886d284cb16e413251a38afe4686402873ea33f467c20383f51ead467e7ae83f11ed5467639e8238a3371b6c1be51998e221fcc28351978dfe46563f68506a327135c36c850aa32305fc335833ea31f1bc4289518d8b3a09b26f2c2811bc9462e10486e10a19051e2808146a3131b6c8c251878de617628c2c37d0d1a20343c15183840a0aac055912ca30304b40938028a2ff097c19f513d8dce44f2875c50d21d605728bec29b05421714138517b80e203ea8bcc17f22ef06a439487ef0a0d45d63a38796a2e7400428651718eb61c3a8b7c1ed02ed45b633683d5093945ae1bd911302b945a67ff830ea2cf032420d51658cfe12d28b1c4f1096545860bf84d703fa1fbc39480a90351457e10980f2a2bb0514186515b9ba2379413a8df4a2b3012405a512d86fa44b407642c78cf20b1a8abc0cd01f50b1e0c882c706954556395872302b5454e0cc84b2a2a31ca439a514f8d1a1cc63988836a29b034407d514b828a0c3a8a4c08921c1451e0308256a28b034421385d9078f0f1c07d51438db2134c2d59141a206142a82dd05b035144fe2b68256a27b08442738512a277063c25940f583d203d289cc669093944de1e280faa26b0ec42115133823a069a898c33f04ba4032897c7890fea1432896c7130f1144ae067900ca25341940d45127830206a2892c0cf2219448e370837d20a6142a890c17f0351447e020911d812e02ea88dc3fb1be144660d490650a15445e39781a8a22b086c28947218e521c82889c7250f1144460c08669221f10dc24d510d8b824032885c5cb2019442637e8792a20f19a424d5105901a1ae2881c68d220320343f750ff901a1a321c2c36d0709437e3c487f51c9943660058738a187085482e50b383ba1ffa855c5bf084d427600b808aa113152486f507f8b7e174283ec669101d41662df85d8a0973a942a48eb0a0931b64823c4d721f540ce22b8e58a05f170414e5025867e1dfe3bf87f8a04720343485015814603da7f6c22d21553c1e27a9022853f08b414f4ec98c42430a41fc22d213920f611690d8893313dc24c45098dba142241dc543205d20e618c9014906313dc764482f87ee41fa415c033211119c6338904a905342cc45c43a3872a0e8a411d0b51e0d1d961b287649037088c83e48158de6175a407c4f720b11fde01d90248fd7088c82347e7807a41221bfc541206508d6111823485270d941bf426586d60a4a113c22704c90f5e1c683d68a1713d428543a987160ea21d7c38b075d0be61b482f8849b08941264249844a0922125c2250495091e112824686770d9c19d429586d60a5211dc223047508de1118236857708a415d42b784520ada3c6c3651fd90dee1b2837a86f30d941bc443d871e10f21d5c38b07550eb61c583ac88730e3c21c4441871e110221dc38f0875127627b849c883313ec20c47378f1a1cda3c5c78d0f151dfe3c6877e8ee71e343b941dd8fee0772397c7f70e5d1ece3fb87b28f031fdc3f347138fee1c4a392c7f70e491d1e3c087468e1b1e04386476b8f021daa005c7eb00151f063f587c08f9b1fac3e647b9901e1ee23abc80f0ead1f4e41187d28fb3208c3ec480d906220ba3f1c8310fc51f4641887d08f5f20c43d7477b90621dea3a9c8310ea51ff641d87fc8dff20ec37f47e190761f823eac83b0fa91ed641d87b48ef320ec3bc476d90761db2400c80d10291dd640687748f7f206c3df47a990361ea23b0c81b0ec11ef641587bc8ebf20ac3af47fb90521fea37bc8290ded1f1641487c48d7320f435c47ff907e1ae23fec8390d71146e3fe851a8ff71fec28d473b9002146a39cc7ff0a35077639c81dc8e6f1cec0ee47338e6e077237fc73303b9002e37f800a8def1bdc00550fd80a243da19ec36706790cfe1b3833e893f13dc24f449b89ee126a237c4f908dd11c627c8470883713ec20d443f871e10fa87dc4f50a11141627a85048a0f13d428350d78722435a0cbc4ff032d39361048e4ca02713fc8094385843a0e1284dc22d21353fbe1c88feea14f08bc85350a1872e4282828c6e120a141d610c9074a0d30e548345055872a415211ec5470479413e1b3904ea0bf0e5482f504587164112815c04d2055405e1b990169ff713947fd429d86e60a72151c373054510a6281842884d708bc135426f845e09ba136c22f04d943e61ca8fee895b13fc25650f78722) (ReplayFast.packedGroup 6 0x31bc2a0881b0d9a00ec11c87450e3648941b7836d081231c420383f118da319c351859b06c216cc0cd8557024a118c6394b9d86de0dcc2ce90d7001e09ca5afc55d1fdd1b3660182dd0d991dc63b8872502b52c060b683328d9b0ba436649dd86e20dcc1b68b0106322772366c0c718de318436186cd06da31cc33086411535206e2a1881b185d27965db811903de07941b6926518c1031e2a18c2f018e206e40d8c5c9217055c4f2481b8a8630bc5a7926124950bce0cd836f06da0d82063c543185e49242a18c2f05e600ec1b682390e8a206c6399269018a49cc063835f142d031e35084db18d9031638d92250a8630bc01d8223173a0dbc1b1837106e60db4091812503ee2d845a68b17167e242c30a817f02722d7c17c877103ba031c062800aa4d3206c639868324e649a41b7837106da2d3459f82b505a6317a939c2f31036491c63952718aa21164635865524df17ac30d52478aa2195430d85eb18d611649235269903631cc2a18c2f05e600ec11c87450e361cf407e922506da048c16f82d318c2317c15c83190caa2d7a931c36d15c123162f088c518bd4896082810318d649b462f481b8a8630bc179803b04721d0c40087450e361cf407e881b0596317c08185e10572498c3048543185e00ec2bc860702461b5c41c481b8bf6150c61782f302323184176926d18d6206c0ab8bb724d248945eb526d86de0dc4935c1150bee0b22934c3cd18c60ff4634525f880631a2912c543185e0bcc01d922504721d143ca83c9249b0e7c631522588c6318c2a98fee918b0dbc1b885dd0bbe0b2408a8c6a85e7300c9268c7105e6497c5eb42f398064934638859105a2317c1748c730bc2150c617854b05ba31845ce86c906de1b0c1b1837106e60db405181c1169e0d8462d86830d4a09f425b8ac7118a2b6c5698a1706720cdc17981ab0e4e489430288190e8e0f2411c803f18c548962a582230c7e1ff411b85b7244949362a18c2f249a498462ecc5b04ea3172926d24d05a2317c1748c730bc2150c617854b04721d0c40092690c0e181434182e918e60dbc1b68361038a49aa934c2e918e60db4934860115d21a8c935cc6d07921174631526986da2a4a926c543249a30ba2c8c5930b22316a92fc40918c6154c92f45438a86012c83892678da21b0c2ec49e586de0dcc1b689e513ba097c4e84b4f86de0dcc92d454385b631841b786c30d9a0dcc1b68bd705ce31cc933854324d231bc3308641169e2c7c12f8c5b24c231c41428c5ca4d3150c1728c0305b631840f781e506da41c40228bb724cb05dc0ab89bc8a87499c5eb82e5180600d41738c73059e317c16d8c6124d231bc93287690a8631c49308c5b04ee3172932c2e724c949a65eb82e5180600d41738c73059e317c16d8c610a7a1da42319268a4cf0b9c63982db18c2499c9358c6f0c822982935d26d17ae0b94601803505ce31cc1678c5f05b6318493592630ed149b61b68a54a4cf2f5c1728c03006a0b3c62f82e718e60b6c630836d24ce49ac3b48a54a4d70b9c639854924d341dc631526785ce0b6c36186cd0cc2499663982e51806498e231924695cf2b9c18a8ad6a4c30dbc1b9918c8ed31784081926105721da407e871b1022048c18d8606a4c30c5c18a90db8246436c303525f881243f4631459186de0dcc2c7859104e60284633525d80fe038c634525b812a09aa92cc56100b60eba92bc03b02464956810823aa10f1584843525388e63b9a928c55d2489493e1e290870ac23192926c03f248d492e638828717ad49262a692478792318a922c04721ed490e2f08606a4831d14385807f0552317291fc37106e60184129523d86ce19ac3fe523b845e08b414e45f5886e0f542608fd68be317d42f852398cd61a3291bc03b046948d63789114a34b03248d252338c4204ec23852318fea1e0428581cb093947ae10380c323d61432917c07b208208ea916c62102761b74101815b0e3e1c943ea882508e219241d2857907a1482e0cc867f0961479636c91e482fb032c0668028814b02940be81a8867b05fc335833ca3b308748ec51b989760f542158fd09fe31afc7f882a0a323081c21791b8a0eb097c8c8506184320db4067907520c2403414d86bf20ba0d64905522b89ae06a2914c13b0c4211ba912c7470e7547de2a6839ea2fb0cb4377905ca28319ac8a0477f8efe43ea830c35920c11dce3b987f8a0c308640679075012a45f414c822f244a0c848fb905d0d7a0d341388531244e010483052279ffe00a415f830ca2fb0d348be5225a0ea0254067834d22fa09c42938259001a02ea911c1fd030212fc894d12921f5485618c9214a04b05fc0fe91930cd6409217cc3190272188c17c5221a44237bc1418dc8a4430a1c1428ea2a43f38241408ebe8c87180432141cd839a11ba90ec14d08fd486e3349140a433080c0ae52178c42191290ac1392419484e71a882f1f6610247ed4113822604440f952118cd6450a525c4d309aa12ec5254a4189a613542668a40a41f26a405689b4a41b1b74875c20321d5482e190829f2413003400b80ba934f037c05c4999a412269c2158998a41310c42168b7aa30b1b6c33484c72309481e1b7818d03e548162718512876b03642df83b4a4071aec33c867d1fee14da900c5cb01b6109a8ffc27b1865477609f91dca3fb02548fdc59d04dd))) (q (q (ReplayFast.packedGroup 6 0x115c22e863f0c7a3124626810f038604d40b58bb324c601645a78c310b26041c4d38076820f031417882250e0a1c2480180fd0ff61dd412382b90aca0c7408382b7018a0a441b18371066e0ce412f87ff142607ec0ee4c4197fe1164231845f1892315c62686a10bd630dc06282f106e20dcc30d851f18ce30c4619828f14c92b2e31d8acb210e2ffa565c36f06da0ba462b845d189a070c818471d8e3a2f4a4dcc15713711f36124851905711c766198c450e3a0fec629471d986e0314178837106e649c4618828f16051a1e56582cf0d0e0b4c62b4687959649b41678c490bbe49dc5e98c3b08ae1a1c9208bff06de0dc4164801101fe007c01e8c410f9a314c3e58493087e1f3c38e8125033602ea3e6cacb24da0b3c62485df24ee2f4c61d84570d0e49045ff836f0f9a1824341836d10761b32620cc4908ae177c3e68609007a1b240f584b518821e4c1cf4c418d0600f438c86fd024a10fc0cd84cb09de31323e6c03d08ae4372343d26d1892115c2ef852f0a421a1c62987cd24ba182440887c5087e124c82a8c41092a4a14626525d8a5e148434185b28d0f1a1c3e6d25d0f991a1e34387cd85a22ffa343c52f24da312422b85df0f9a205c30486830d0d1f362ef87cc8d0f0dbc1b686870d9b1b3462647cd88b21f3421f849307de4154620528b82ae3c3293bcacb24ee15241678c3aa4ef2b2c16982cf18ad2b2e565854d0a9649da944c03f04754a1e22c86551a3549f600b80b6a493004400f80b4a45f01649174acba4fa00fc168926d06de0db49248c1b179e0b4c61584570bbe08ec3a18c07100218243418361018a1b240f58373038e2d3c2588c1f180a131c14782751595492693e803f24da08ec3a287952492493422c82d31a354a1635185b2a507118c635528186e20db40ba927f8cbe0cca93ecbdf191603141b98b4f18f609d41478a4e98cf0dbc1b98c66a4f719043035279a2ea1faa93bc2d319b549d663d9273851e322a938c36f06e61674633526980f242442be52658ac215f2129c5eb21290316062837106e642341295263807e00cc5d9525f85da300e2a886550bd6300a92ec103020a30dc9368c48a49f1524926c03f18d51ce63d08738a4970c6418d8ad2a48f149c2d949e5949e0aa452a4253818a094c4f2524186de0dc408682c8a46f04ec90b9225a036056a4f2c9e5247e0f428d1c59b20bd421e22c846308be312462b8c4d0bd640e62ab869d0c353b9e25084469c9f118c7274c6d807e31b411d4c7380b601ea638c03b02ae48ba637c5eb1dcd31b639f8805210d31ae8ba823a98d3016c0ab807a98cf02541394c65838e02d2129c0c506e20dcc129851d04a9318e01887ea98c346842be4c5f802243da617c6f72071300e350861a84a7094c0624bd78dfa1e7a5dbc54123461faa5ced04100f52d7e27d80c903b92d1e3e6874484a70dc41b990f7001a094a4f2c37106e615dc036825a8f97166c82a40c5818a300c3e58c6d13ca318c0288c6907fe435c63849fb802e02d24f2c7cb18da0fe463447cb8f96318c63480c518060ff41f28bd718ce231602481c322391f2e63480c518061b440f8805121fa435c28f8c7108060fa45eb8c6720be0ef42134543a2ea08e2063c5610751031663480c7018a31cc2318c630a861564638851f08c231b422d8c6b08060fa45eb8c670b23128482a4543818e0314639846318c616443a2870b0a8630bc01d8fef248a2f5c5db83bd18ca31a402d80e300f1031606392250a8630bc01d811903de1b2436181e503d61f2c0628c6d08be318c2ae92450b221d1438d811f034213442628bd705be43e40bb84b30a2627ea062c8c505be0312462c55d0aae318c63883fb18d103162c8873f100a1f2c06388c518c6116463585eb0d4249c430d8c6f0c76493c2a18c2f0076046406281ef03ca0dcc5db8177248226da462c5910e8a1c2c3e58543185e00ec5af924517ae49745db47cb85be031c6308157176e4944631845f18da031418d80c7244a150c61785910d421cf439f924701fa20146378b9d0a821f2a063d2250a8630bc01d80c506e2164439e87450e8603f438d8801024a048c4f288c518e60b7c630831506362d1c30b80c6973b031416f82d318c2317c18a82b8918b03140fd88c50c12181c36d831b06f631843c282cb0ede317c17c82b8818f031c5db89e50a8630bc01d85910e8a1e54922924c818f150c617803b244a031a4f2c543185e15342a08c63079231ba40dc6a30d9b071c1b042f38e8a1d0c38d880105e5031e2c887450e36048c0ab80c68b23150c617881b246d031e16f8c60818b150c61780c718de150440d86cd0076489411c87450e3616446368b9d18e6279409284df018927963668b9d18e60b7c4f2859118da117c9288c62973b16446368543185e031c637854110361b3401d82390e8620043a2871b244a231423082f3824a182434182f28b232e742a18c2f018e31bc2a0881b0d9a00ec11c873d0446492c63988c524be318c02690d718e20ef42c88c65071615843fd525fa49631cc40d86cd08c6498a925cb9d18bb071c1b7836d18b71a841b04b9da49631746318bd70a8630bc0638c6f0a82206c366803b04721d149128223173a435c62d8047011a2edc1de8c650716016c005524b98e2497c5eb4c5d98ba2f5a924c463073d31762a18c2f018e) (ReplayFast.packedGroup 6 0xe84023802b001e0e3c0cf819d03422f145e187030e0a35d413d808d0fee1cf43a187c50dee200421e843f027a182430386690dae1a3441a83bd03ba01746c847058b3a16ca381c1a10a96088c341860910321d1c3fb827b1aea16741aa82708d9b00ac366854b04751b362a5845b0bbe0414381463d808e08f41d0863c8d0b18cc29b463d9b4618f46d1859b07d6366a31ec401250a36b2179c59b07c108f61e4804700a600ac007863d047a35b42018d68847b116c2ef81050a960bcc6d7823d0e7a1d143a187c50e36200421f902710761824249819b207636a2179c54b08b6177c08282f30d0a36ac36687038e7a1d143a187c50e36200421f9027207a1822366c2230fee0a046c146858446116c2ef81050342409c38a87190f8a1d0c21f87f70926125413d8d991aee0eb62d383e285e7152c22d85df020a08f417983ad0e8a1d0c21e843f0e36200409d902710761824303819f033a1a14320815d0e3e1f841fb849c8c7b011c029802b1b6636c46b78287077a364c29d9265234208e22c9c17302ca07ca2b2c4e9031e13c22a1c18f09690eb63e787470fd50cde2b0805b07590bd62b0857e85e741ec11e42b78c6e4872156c24b055a1d843a642b3803e02ea148c54d251109861bd82910c8909261b7836d103501de03b8687018a09846528bdf181a2d3c01d810318f60acc9398248856b007c05b4249856a1cf411d85170a2a0ae43a58248856b400c07e87cc856701dc1598bdf0d0e329406282f1196a0ad415b82df19b50ade5a78c7b08c2333c0e38461199e0dbc1b9836d06c21a8c66b827d149d0ad60628bdf169e49d2159cbdf05e61a1c65280c517be0acc1788cb502060dbc1b98b0d05be0ad415b8cda85e72d3c63d927301890ade01d854b05e50ace5a78c7b018a0dc41b992731605098603b8687018a00fc2a6826117b62f3c08182b705662f7215bc2b708c60bd215bc2b705eb0b7c5fd42b78d0e2f6c081854d007e0bd2159c2f104761cf480180fd05721464126805900be2eac1e28be284c30dbc1b68261056e302422f8463195e0acc65942b784c2150c15b833708be11742288c231856306c2a885eb0caa186c34f8405184d0cde1308543056e03141b7837106e60db42b2845908c6164c6948d1f1a2615442f586550c360b7c1af869f1976348c178827d15a22b4c5098ad7158a0cdc0fd86df051e46f22c9c46308b2040c2a1854d007e0e2406282250da207c411d873d01fa164c6978d1b05da4a045e580590dee023c67f84a10b2241a4297844708e6109a2c9c459018a0dc41b986a105be164c147863d197a0bc4532463d88c6116408180c50aa2497c9438cb90c360bc42ee82b88b27326c92f8c948acb308c60f8c5d1856031431e85670786304215bc0c50ac6164c15b8c1f038e1594605863d05be30aa31ec54d007e0e2406282250bc2115c11d8c1b0e7a1fec2c785950b2230522b2c0c50ac6153401f82f104761cf480180fd049a001c15c85e10ac90ade06285630a9a00fc22e8c2b05be302c178823b0e7a400c15b82488b27153401f845f08c608ec39e90030aca071c69482df018a158c65d82f10c7a09222b2c54d007e08ec3a0880b06de0db41b086830b261a8434f85651a4516b60fd91bc8b270db41b783610d0634a43518d330acb09f42c985ac8a872d3c1b7836d180a117c2318c81190a0ace0e38c5a84c32d3c1308c05169e31dc081854d007e0acc63c82df190a0bd62f082f385e608ea159c0c506e20dcc1b682f116062cfc56a82a518e909861308c87018a0dcc1478a6c84c3153401f927904c20acc2b2854d007e150c13a8ca28567153401f80c504761784081873d0e8a1d0c07e871b10020ae415d87e70246182430382f105ea0cdc0fb84df0dae06a432488210e5509861308275180d098638180c506de0dcc56e8ac90566098438245658aca03141b7836d07de1b3438182f105be32fc34f8361038e0fb465d47058a9a00fc1c48225048630ba381c36f06e20dcc59e8b0304be2b52366c36f06da32c434f8361038e0fb465745658aca153401f8ca9182a040c3668cf904fa150a366c54d007e0dbc1b6869f06c2066c30245658aca0c7c65880c506e20dcc64f828f16060b7c1788cbe8c0b4954092431f8d3e0c7a2b2c27d0c0a302431f873d0f8a101460f81c70d4213bc24984a1183604242b2463f8a9a00fc11c460584fa153401f82df04721cf43e283fb080a1814062837106e632bc65d82f1160618f61478c968c0b071c35084ef092612846818105195615962f2843e86c72d7c3ff4339969e31ea18fc557063b166c2d942b7851e301a148c78b104d091e15d876b0e75041e3c5829280ef1a1c61d8077187230dc083836f06da0b7416f8bff18ae040c01e85e10522205c38d81250336091c1b042918a9200f41b7836d0c121a0c1b0819b21d1091e62b85e10a9200f434190dd0c11041e16e82df17fe118c62b407797a61c7403b836f06da041c5ff845f0d99041e1b7836d03820d8203bc683020e31241af807705d21854620407780ee30dc06282f10626315c17685490bc21814024810f103204d43818151063d041e22b845118ae1a846264077986e0314178807702a20c6c4ee837106da0dbc59d8b4f15a6097c61840778c7631040248acb18a6151461b80c507122e6c1748c570bc2)) (q (ReplayFast.packedGroup 6 0x15642d8916d225a0d646308f3d1c5a252c4b7895509be1b5c0fb80ad229e0d344b14e2d854e26dc53989ff03fe02ac26f86d7229e37761a68a6698c3257452b842d12ba02e44fe80a91c2237746e88e2d0ac6318431f51938856484279eca75054e25c2785cf3d051e3c2a8b6d1471b220f421d0d1c90741409e0449026a2d713540548e2aa2ab0cac8615131827e11ba896c6bf0d960cb433051199d4209dc6ec5065a0ca43ea40bc05b24b2205c03c51139c5a1904718474f8e9e372413a8de28e9f0a0413b8e94811b1d3c04651118db2133c87d50ff841a2f8a681c31b1a0532ee18b8cbaa1d304e417b4d299a52297a873cd331a05437e25984ad0326425286ed11317b9207e406881e8e4307dc390815aa173135488c4e559caa09d472450b389aa352a843c34b15b541ee27084b2a07b15845db4cff80b633fc932503b8c460c64324503189b21a42813c0d121c1408e8118782a003188c09c901c9ff7053418740eba00203aa046c56701193fc60fd87649e731f8c3c14f09830247548f741ad82fe0d5456d41ab8356072c0d64e9f83a6069a6ebc17f0cd6359a6e5c4d70fee41940d64dc5a1a641bc14d4db384f23a526d7c6df1b5d36c603482589aeb0d4c05d47499aea1d2263cc5ab18f136be100916a8f43024c3d04dad812e02da6d5cecd050a372a6d4c0411aa9368e77182851ba12c0e21b8b029b37135c6894d9383320d2a6c8c06d04ad35660348d588e933a7c13b8dd68afb0d6405c424b8ac6092c3a4857c9acb09e46b24d75850a09e46e24d739dc609e474c4d6f840219d26b5c6230479359e3118139216535862ed81f29abf1b74101850c93f700344fd4d5d8856340a3d0c1b101651d3e3a787a12089356617f82589aaf033c8a44d55812606c405d4d4d85a60c326a5c17f1679273618b89cc8ceb0dec33a87849a0708046814d3386362952697c35d017134a61048d029a47083c05c4d1f94a2298418c89b49a3707b40794d139c9a414c3c64d038dc244bc3c64cffa12201e267cc21920b9336e1a6835b14a648e45314ccfa0ba06ec05c4cbf83ee455265ec1c7017132ee31186489973066425a4cb5819e0a6a659c0cf041a03ea658c095016d32be02080b6995700f423185e1211132a62f081030575329610680f2993f14fc9454c978d8e480a642c2052259320629e927a907700fc41d423d8dae08f263cc4bd243531de21791ea98db14fc6364c6b83fa48aa634c6d923cd20fe91f883e98cf30ac423487383fa21ca5d5c4bf1755317e01d823a844f0dbc1134b5f86d62d7a62ec0d71fe1316e06491a698af061c8b64c53898a444224cc4c50931142627a8508989b1bcc82e4c4980621dd2622c211240920ae0fd919a8fef07f48c94389871220aa111c2230fed1e36370878c988301148384c3981a242aa61bc4ff1ff530c679c828f1e1130be0ef81e901f130ae1538896984f229c15288969847004c00a90be983f013488e4c1b89420f8a60ac4b91c9915a62b4856b0da50bde31182f69823138c8e74c0d812a02448064c0b8a1647a420d4c09831e12c2602c6cb0d8e17e485f4bff80ce07ca5fdc20d019a07ca5f1c50301a207ca5eec20102b52f6e11683930aee418a439c4bf21f521c643888730a6d2f4e27a84f917212f3e2e18536979717b430d4bc5813e12a41f14bc3812a09c2198c6ef06612ece10d80f8975f05e40f491309757060459ec1fd03512cee0fd91208e3b1c742244b038dba080c8d892288c0b00ec302481d8faa207256bc6dd24452b463d08744959700bc6344ac5838245624eec35f0171269e2a087ff234208ea41dc51518d5206e29785210b65206604a826e902f1c343d1480b87ca34223ffc5410af91b0636786c10bb11f3601b8541050208e2125c56300b2092a3bac54104711d862ce82708ea3082437090df05251d3610186dd21f61d2e85c86488e77071c275471d8a42317a38ac51d248d1c0e2ac90fc8243041487381208def13f427f84eb06be13a2366c4ff0a060f7c1ee800f0a3e43da346c6ab0a1519d641086488c7b0b7c35242658192099230fc52f0b6516de3c88497900a499224ac4ff0a060e9e2cd83dc87431b64348438fa33e46aa198c2150662417211ec4f5099e180428490b90c89089e372867481eb077c07a408d80be092a02ec04700a201746b1804700a202346b0804700a2100c6ac408d808e01441d0808d08a63574113819f1a99089e0288047077a35541e48d5f0ac2014c6a5854b0056353c630837e811b014c02380511a9600ac006823d1a9a0234028804707424a146ae84011ab10236046827b0b1e149c2cd8d5707ea3574351838f044e2bd21c7cd570bbe152c1118493233a0e3c3cc87c50ff60f5c21c8413074e11ac1dd8d54844f16a42ef854b04462ebc5d8838f15e6125c11c873d0e861d443fd8801044e181c2db86d70c3e43fc35c423d808e01441d0800f086a167411e8d5707c616740cf920b04e108f602380510742067c1fa8d5c833f1a8c382405d847a18f4029804700ba0e840cf843d1ace0fac6b4443d8b364a120cfc04700a601746b584011ad104f633984ac80bb116c2ef81050742011c01582230a961b3402e90270e2a1c6438d87c50e86205c21f87f70c1209ec34185b30b3a166c6ba84951ae50176366854b0446116c2ef85a9020a) (ReplayFast.packedGroup 6 0x3a7a906c22d04620c2a74fc1f721f61fc43f787230e521f4674f815a88cf48a423387d10fad481691e91e78cd620b43454c5389f2314c33486b98fc61ae28eec6bf239143163c4872f218947261908cf8979f171c5e751b182fe1cda8d6c6d70c0219128cec015004602ea876c19906c1419e7fe9066a037406c5ee50eb9042192c2fd9216a03f01c480f4ae78c1e198246ad24b15cd234e11883970bee14da468c8d311aa14da467c8cf11a214da464c8c9119614da858c2c10619192e312813f0d8e1b2c3ec876f0c95408e160915c9e77080c08e90ed216d3cae117822d1969192e23791dd086a0ac42fc46478c961aa43234ec586b6298a425c84d109614da6f5c6210c912c866f58b209ae729b41528a92935726ac6b94e83a3ce0a9c58e47218db23a0a004c0090b7e3b143908f0b8b822792771c66b0c021a2a762c51d0b16450404484890ab243841e880cd07753a0e26985049c5b29cc153896e9bbb022407b4cdb8d7e4552390c6bf22aa00268a08721001216c44e54c61813209ba390c721001217048a085b1103f298c53a82a515391c86630881f00121afc67c8313228212042d88a63156e2abc09d8359069a28443908a8e903f207c35f8c6119f200242df85c10a3e14748a085570ab615642d88ddd19b6298a6eecac108562a9266dcac1155e133410c89cf1c5a336c1ac82dd08c613c47414b0b98ae46b462d49c3896a079c23f481f8b16207a4d5c2831615207e00485d50b62170453a433b840604e48ce40098b1626ac19d85c121ce3184004833b0d7e33e418985d50b52122c24089c91386207c4e04a7d9bba29f2716cec504ea0a047718f2a903f1b5c40f433b8b160cea6eec28324090cee004848b13563774004833b1c593b8e40c8e109c5b0a942ea85570b7e1704290851f15de1b5c5488481152618043988a0518220f742238a9721620f547ec4ddd8012122c6308009067637744d54deb963e180458b4ddd8baa16a491a84b70b822bbc536860114d21b5c100902307190cee004848b0b160cea6ebd07502fe1dea585cf3b04ea3b8a53ec6d72362192a19dcc61001217542d486bf19f248d44d5831309020cec1ac8321069a2ab45858a8086770c4c25b86d706b20c841a6833b0d2220cc41092170c8a188c53e477b8ef61cd266dcee51e160a0440c8e309617283c54681390e4305fc056811d0e410cee36b860114122a240fb921a801317044d5800921ce00244e3858b0db200242ea85a909a60d641a6920f135226ec0fe914e801326ac0048b0b0675302e0068017041a02ea585c5890d961afc2ea85570cc20c4c2ac85bf0b8216d454586d904062c2c1528a91019210ac2698c0b074a121c1e88a9500e2336a585c6d909a643ec3fc878b06f61704534433b801226ac2e0833b151737ac538433b801226ac10186d90b7e17042da86cb15de2a2c1528a910192134c21590fb18161fc43f683a50e461de428e858b228215648b683d100e2485453c833b06160c44189813724310cee15882bd150a097c335833a9517080c36c85c109a643ec3fc878b14d20e3618d8764801338b435f8c6119f216fc2da8009071a1fee1b58aa1157e13ec36b835906420d345068a7f1bae2a2a1c6c5c114e1002663089ab16161afc67c85bf0b6a16ac269838d085614e42c591410ab200221c6c2030db20e341d7d1c92471002626982030db20c4c8a1850b0d5e19ac33286670fe21fb441087b5071a459c1d283d100e243ac09c800906422a02004c0090c910e361a68a86801346948b3838d074a158493283d1100601c437c87fb241a002409d83ae961726ac2e085bf0db2080c2698b0b08563772585c5ab06b20d345138b0b243702b48a74ddd8b82450c3358ddca40b3bcc13c88191d4120d61ea866923de48c441a50f187aa3cd2873c9b7054a26f26f5c2a515312bbe53982a5153526ae577848b13562982699c81904de02640794cdb82762be636c90ea95df45042ac85570b1626ac2df85c10d7e16d43658aef0db626d44e98201149e295c5308a5914be032433084d918160c4c24383a514b60f4409d807121d5091e3338245048d18160828604935731848a085a91356120466d89b51a662be266dc6bf19f20c4c57cc6d714b6296440fc6011bd6207c90b49aba28216fc87889ab136a274c8738a5e95df2954630914121e21afc67c8af915de0cb44eb4af9865a2be2577c5bf0406134c66d842b065a2bba66dc6d90b52142c3f7880d19b543c687891418b161752878c9ab14a9275636b921093a7297c2158a56939f451c87849ab8b5216fc90289d313aa134c2158359069a26ac4e781fd2281481663086bf240a33e2908c4d304060e826ebc0c903ee375a6b3c17f1acd4816189920394be47ac52c503182fe04e47834d7784ea35da6f5c6d70c0240c2398c0ad023a1cc23a4cdeb0e913cb61478f2ca3d7080c11e86010d5e31a28f3c993054a260a8eac11d035546f6272913a959f2b3c1548ae8a363207c348497392e610ac4bb51aba44a19128d3c34104d91cc62d584df03561cc434851a1886210b4576519f8dba14328ced0ed0a0d31862e08c6113cb27944ae895f054a25924f2c9e505560a9c5344e55823a180472a519b829a0c42716c5891c5931862c58c610ba938b630b912c98c3162c2df85c10a7214742d485570ab6)))) (q (q (q (ReplayFast.packedGroup 6 0x29c1a68a6502fe2bfa427c5bb0da21b1c36786bf0d964834186830f2132234c85890bf072a213c25a80a711ba2b5c470495f8b822b6c57185b503ee16fc1a6895f13062cdc5928b05161e1b5c33584fb01860da46b34a6589ae4194635495f8dba257c53a8a6b14ca299c26b80c306d240c2571c359035a002435f86cb069a0c8456e905d241a078418690b1059e308c85f802301661d3a50ec6dd14392b861af8a2495bf0d545844add8b4209b256dc35913fd2b662d091cc95ab489432447318dae1cc2567c6d7159d2b4e14182811b812b3e0fb811d0c022bea398c6010e612b26910921e958f0a0c50fc2751ca5287679d81d314330474860474b90da0c6447242f7a33e18843a541ad835a123c17b81ad117f122c52f464b85823b1217bc9b5035a163417b85d50b5216f42dd85c100121afc36582030c9633e43308a59117e17ec306881f0db2133c1d0464b85ee28640d685bd0b7617040048313143a22fc307848714b62954528864b0f0a1e3250ec32d035928660d6858d0b7a16ec2e080090d7e1b2c50c8cf90cc23b142f688be94330c940d642f785ee06b435f86cb0b1a2b9c0d685c1065a279250ac20d2299284e09880ba91871a742d941ad918612340d648c394c2297c0d688c314aa284c18b86cb142a25ec5284a17825205da50ac5bd0b76170400488be9427230c52c920f14a922fe44c88bf0a6d25ee19190229193081c217850c9187336c0d647338dae180490241ad936a298450f81ad0e6600242dd923509ce16cc46147338e663c2a461c1c70baa212e1e780f68e670d640d6446789f619ac31191050d1506b661585c100121b1c36585bf08ce06b4189831b2496483456388c7142e2b7c85f836b019207dc27d8611058242c40b385f9026e2b8c21a835524522b6c8d887de835b119c50f8c2b0b7e170400485b51e1648d425b84e1109606b450b8a19143a284c1b286df0c461ae41aa8a148d7313ec62b866d0d7106b691a84e1096e16fc399811d118606b2399c1f70b7a16fc2dd8ae115922bac4648ad515e60d9436f80c909f604e40c0873321d61204578484b9856119c78589fd143e29642e088bf246a138425b821b0012047442588c38dbe1db2425c5bd0d8e1b2c46390bf0c220b044e785f90622053490e476d83ee1db41bd4765823a07dc1bd87850f121c8c397815b03a6136c0d341ad83ee2b1c56f8ad306d6032427d813902b61c7c0d686fe88cf30ac2df85c100121b1c2da86cb0eca0c4c18d924b158e230c4638a1715c22ba41b590bf023a137430086d721620b040f3814d15c61884629846715ca10d41b084b50e020d2a3b2c9fd24821b1c00485c11856287c2dd85bd0b7e07dc56e884b0436416c1b0876515d22bd456c86df06f604744bd476583ee2b3c08e8ae115922bac4648ad506ca1d9406484fb058604e43c4834b02f20772567c1f7159e2b8456a876512f704e486e484b909625ec08e8ace95bb16ec50f85c1001222fc91b821b246a12dc82d881f0b7a16ec3658add023a2b8446490b1026e07b48bd8dae95bb07dc2de85bb0d8e1b2c84388c915ba42c41609216a10f1b5c0fb86cb210d2b765708add218a1d9291bc6cb0b8222fc0fb8009109625ec36b811d210f18043e89237118e2b8c84390bea4831b1c2e08c2b143e16ec4f2821b246a416c1b082cb069606642774acf8dae07dc30087d115f62b4a4bdcae115920aa44ba484b959e25ea3e8c11d040213743b2876d8f0a1e24391872f0fa10bde44c884a848f188c09c836b0dae07dc3b686ff0ffa0be417b817b048d30ae1ad8a1f070a0c4c1908c2aa09f13ec36b86010c464812615c9fd14b2298c0fb811d0dae18045288afb8272188c8d5484b8b7a16ec2e08009109630ac85f4a1f936a298450f8a5e893f0f540c3866d209e127c21a82b11809287e57d835f143d48760a48448a41f13346894a1f95f6287c90788d524821b7490e8a16a41f170400488bf241e16fc9235255a0d602f402280f6a48f274c68152418b7e48fe18d8d13099a3574575520f8dba1b1c36588c7142e42fc30882c10bf210d4570920f216e0c4c3f881670fb248a4571520f942e483c570520389aa344a57dcafb14bd421e0a690b0917f309c45f501589a6344a762c30d0616052c12b4afb943e170457d88d51d892bee50f86dd040613d400485b50d962bec1a9908706260c6c90688c715d22b8456d90bf099e0b0428481670fda405457150878b82287c762d203103d2bee50f85bf0dba080c27a85c100121b1c2da86cb15f60c4c18d920d158e231c5708adf142e0dac85f80c9216e0b0485887ed061604dc0f3875b04821bfc14a817f04ba421a57dca1f0b821b74101881f15f61804267823d0a121abc3f887ef1042203432386890af216a42ea4afb95c2366c50d4acda0b60d2a50fc9b514c23b142e08a1f06b616fc56686bf19f216d43fd8afaa44707b407d4a1f8d7e3b1467c8313247e0d641ad86dd2406488c50f523f8d7e4724762523183da03e2762c5c11d8a279290ecae1243a2b4a762ca611d8a297a915d0b1217d3b161ac89b513fa25741a68ec50dba080c26b90fb22c2294a615cc2b117d31a63008c68a4472b6457a921d82723cea80ac621247905660ac8071202a06aa90dc32d19f1485e0f3834aa42b04748d54c698cd631a2907c4d1023a) (ReplayFast.packedGroup 6 0x281454888a9217e12645458a1d0626192c4114499823a07dc152923509c212dc54b80ad03020f540d287270fc212642408a948ecb01243adc0bb003e04d2398ca33085628e22f1c35b02b1119e5458a91048f10ac4d541d383be471a0acc159071a0dac0d181d30bc60d6450886bf19f248d425b85bf0b6a091a14ac5d50af229f2123c6d7069a0c845048a03140e2804300846683a7170440f8159035a0e3415281a30b8200240e9821b0b76416c2df86bf140a0d4c62285b307ba2a1412f8a910efe2a5a0e9c1ad071a0a940ac85c103a61b5c51a82471471074e1a981d2848f16ac300921083a735cc5458c69150905660d18159246a12dc10d85c10b76416c0d6838d0d7e074c67c82dd048e0c4c1a6832105b62abc5478a83023a097c09c8e39050232fa123d2350d7e33e416f84b703ee06b436b8295069a0b6c72a8a8883a7170440f8009035a17041c682a50346056491a84b7043616ec82d81f703361b1c36b829509de124c0e98247217e1d6c3988b4c8eb70b0c6c944d186322b3a14ad07502fe1fec3be8285222d091e1cb8395122632e447b4159848e06b41c682a502b22da43988b5c82b317041c6824702b2068a0e9c22f046224446c988f482b307dc2dd85bf035a0a9400486c70b6a1b2c36e815916a624244868b61019242fc42884d7169a43ec3f887ed0fde074c391875b101a234c1618b5b03320d2c12e881912be0a5407b81e1048201c4188921902722cfa0e9c6c70d960c4c18c8b3f058242c40f381e11599056636e81f7023a42dc2688a190fe21fbc0e987230e52056224fc6df06361d921c6c38d06b6127a323c42b0a0d127e323838d0b82127c32385c1167206b400481a3071a16ac2dd85b30d7e33e4597811d069a0b7416d8e4715ba287a42ac11d09ba1b6474f4647871a0d6c0d1838d0bc61afc67c923505be17042dd81ad0012191c2d985d50af212dc189835905b628c4514860114f9191e0cd81a3071a178c2dd80090b66175435f8cf9246a0b7c25b82190b82416c0d682dd05b6191c3a48c23233a02ec01090be8c8f07dc2bc8313035a1b1c365834d05b60b2c42a87490bf212040bf80a3086a06a439587d9104248a43238b310c022ca242acb131caa2c321c6c5bf034617040d6838d10aa2c9c58f8983166a48d44bf84b709c22cbc5178b33023a02b40d587270fc2315c4c0498393060d7c51749838b7e2c9c21586e104021354056850b0fde1ca459d898186aa2c4242ac38d0346170442a898113060c6c10086df06f61e243c0835f0b7e289c5169235096e13845158c571309260e4c085bf130526161aa8a2293070c6c6898d5d099a2c8a4c0c85515c125fe273923490ab06b442a89570dbe0c6c0fb837b0f121cbc4bf9235096e13843b6811d165602b4893497f86361b7c3b28b2c92af0c6c901485583ee16fc0d68b15015a215458e9235096e138458b8b1b023a06040d287270fc2315c56f4855815a16fc58a81f7085613548cf87ef0e520d546a58b08871b17040d6838d15dd213e0f09230871b170440f85bb001216cc42785bf034617040d686bf10aa255c100831b071a1e1441081ad0b8217542bc864712b318046b94957962a2c74512821b246a16ac622905b07ba2c6c1ea8f3504ee071c71248558b8206b442a88d78636405242acb210b562752427c5c1035a207c3988d728fa30c6c3e841a3909e068c0d68853854e252a428c4d720ea1fec3be82850e5e352a427c5c1034626da3fdd0751fe648e20d1c5c1034627943fd8e2d0359127e1ac8a2e834717040d680090d8e16d41ad85bf109e214442982ab162a068c74186dd119231dc3f7872906aa2c241e980ab07aa2c6c8de90b31449068e2df8b15018607fc21680ab15c2235c46c90bf06aa2c241b386110b7e2c5427d86c70b6a05fc58b811d03461c9c3bc87b50fc21bfc24f841902762c6c1e98b1909c2110c256485390a206b42e0835b109e25fc18d86df06be255c3b2898090a306b42e0835b054e0a941aa898b15ba097c42881ad033602e44c780ad023a136c6db8de705ca1a8c3a4485186be2562427c84f130a0aac58f484f854e0a944ca47fb8bc617040d687fb054e0e1419083131e7a25844b48359159e25523fdc3590b82178c1c281ad13fe0d3416f82dd05b62b7453a8e5514d9178e1ad8247909e1afc2da82470b7e178c67c87fb15811dfe2d590f08bc706b4153896c848f06b442782a70d7e080c12383590bc633e41898321140228446b58a088bc70d644aa433d8856450a123c203035a213c2e086bf048e33e4189834d143a2abc36e84d721f61fb43bc90751511091e36e8203035a0a9c00486bf069a091c189831920ba078419e8989130e135c3bf9074867b1b2c858830d241a42fc158886310aa0cf426b877e848f0d342df81ad054e16d457189710dba080c27a836b09ae43ec3f887ed0ede20843bc907510a2214c4c3898d0c4643a406487fd0c8a178c2ff824692fb12fc0c08f0692bf1b44367826f012a032c0f980f3026e46ba469c4d70dba2b5c14291ee909f0d6c42748819c7209e4723484f8b822b6c35f884f19f20c4c2e091dd11022cdc5828acf1659220650e8a6c909f170400486bf0d96257c189831920ba0784107884f1442220c440922a909f1afc82e81e103be07d40d68009109e2c144be8b070dba)) (q (ReplayFast.packedGroup 6 0x21a474649af810a020404480f101760acc4d74b078d4648d4165863d0b82022450d835b0d962cca56ec3f907ce3d5a13fc27f16523c7c13d8dfa94fb29f41f583fd1f6929f670b83e51c49286e0308b188f2f0fb470f46cf88b6384a31fc63f161a392231fc45708c6390a305cb0714fa42b20d0cb110d060d54351835f05ba2b745ae86cf16be068401f839f0f2e1e4c3a388010c7e182c50d4c2b8ab602f2611c401080e3d620d0c1a11cb12e1e6fb8f7107fa3d7250dcf2104f637f20d0cf151be209ec0d08a1a96bf2d7c730845d1cb12d7e230845f1ec52d767be8eab1ece31b47ae4b5b85960c425a9c31714f5065e86f82f3003e42540cb4b4d843641ca5a0c11d167f0f5459dc4371cf909562b882549673057409c813b16810b361668b32966b0adc2484b338666466c2484b318a82016c570476d823a1db2597ca5514c20c5c5284b2b94aa26d418d8a60965309fc13e8f1e964f11cc08b4b25953229fc18b8abe964334a452a4b178a962b92367cdc71d4a101c755463d81ee18f448481d30b7e03cc2c685d52396121c1e886cf13092c5654883d5152d2c1631f854d007e45d257ac5491de11fee7318e6f08ae39a231ecb050baa0f2458285d50b1a4504835890906b6037c3658b250c7a2bd4187882313aa1fea31ecb25160a450483585bf0b76037c31e905f0d422c4458a8b1720ae2c844e88ae51df92c5658a8d7c964b24240e985c10d9e2c62582d0f503a6242436791cb12120d6c2e685c10b7e16f406f86cb22da0f441c98b25164e26142438b050666208c7a885411d451b3e36886cf17f64822582c33316092c9e87080cd0b692c96188823105824352591c10508b23c3245cc64118d922a645c88a1062e22a2590cd8b07ca0fec6cc45458a8a14fc7774b1f8a82151c2a68fc4963b033c4e74b198ae2095a58bceaf07de3a9a58acea515ca3be2589c563176d2c46825854b0a9a3d8a112c22508c611647d242259f22116c7c5405f80be089404790d8961f2c3c6a98d5b08ae358a587cb0f08c611646d34b0f9b1e116c6c64b0d88b23ba2584c47f0921261e0248986960f42b422d84631eb52c164118ef71af62b9475142b380220aca304c5df0c112bfe7638e3d08b63b3a57dc2a514d51fee10987fa95eb3d4c77b8d7b15c63a8a579cf7504fa3c5a578c1fd22ed024e04980ba95d7186430890be95d3297c8548a5495cf0ccc165919a8b87170c82a898095cb01645704ae380b22b8a14cc29923652b8e2a38ae18062410c11d49d9807a118c84445f78bee276256fc54704752b6e6d182831c5e0a046d149d78062205a4e8c3e907f63d5a4d9cf1504fa3a9247ac9b311e9235646a89d08c7b1b1c35f863c939b23544e689d691eb257c47a4ad78da21b3c567c11308912b360098021017523ce3a588f295133a24434c4571ce91d2e434831b0e952a067b48f5907da3dc253ed0331cb9299e897905094cb07dc8e04a358d7e1b2c509c6150cc117e64c385f88ff705dc3fd8a129367257c10081fb1365064e0c99162855b159c15648f391e621e2519c3f11f35289e2188207144d28c61fb9238945f180426791e4905f38d4909882f0816101c7da4a2b896a13a2514cc5b23d2191a513c0a92171289670280e11b0d288e1ea8e1e81d702a40754a2189ba44ca50fc6d7208d2866271913a942f16a48a74a0389be132426d8b8693c7130435c49e1840e467a4efc80d0d1103ae075850a85ef1b7417b49db8376087a4ecc1150899275609790969387188c18b86749377077c28949af829e1fea4d6c013004202d24cad05d03c20c3a4c6c6c70d96270a434c74b062e21a2479c917062a23ca156c05f05590ebe26b83ae9317034407c45a1813a16824c4c6df06f5261e0878134930b15bc1dd4983876212424c0c0d1084519d636f867492ff151c63849678dbe35ba11ac031208608d24afc20903fa080c4d745a18b4209ca488c1e11a3524260f0922291eb279c0fb8a3891a70fbc7cd48518b3e0f823fdc6d10d9e1dfe049809103e50566218842b12cd03ce2e080f302b21afc8aa89e48efb29b4153896888cf34bc2d9424792ce10ac4b640dd801a003c06e40f382b202240ac90e3035a119c152837502b2084c36886c70d9e1b2c3bf8a8b0b7e16f42dd8a6b1a6603cc07b80fb019a1df4814824688cf056424684668eff12340ac44999aee35b2233c1590d7e12640048ddd20d606b410985c1011216ec69986c70da21b3c36590270b7a03ec066877d2052119a3bec5d5239616d61e88489077512661958cf881e7084c00480bd20d6013c07981ed05b605da14acffd142e00a20d1c1fd1b9505660d18499035a05642e090e70d7e33e491a82df096e272418985bb0b7e16d41ac834d06b60c8416d829513be278c4f089db209e276214ac77d1382272c2d4860105291df64d489bb13961b5c3fd44998b8205644e481a3138e1afc0d690e719f21b7418990e706b20d341ad83210932278c4d689e113b207f46b54499935226ec42889ca871b167c82f4159835a17040ac838d06b22bba1c6c1590b7e06b41c681a30b821afc24c464b8b7616ca24ccaef141e2a8c67c835b069a07dc1908ac3151a2a0483a817f02722d7c3be415982b20d7c24c45e3922a10ac48344998bc605642de85bf035a0e3415281a30b8200243658c271ae6) (ReplayFast.packedGroup 6 0x13d464e8283100e02d406f84330f761f0c3e28747044630941ff83e91a4233dc2c8905f1a2e409c2ef844101fe04d2403c09707d233da02bc51f0e1a13ec27a8057100e320c66c840307d22f8466280970b22417c82a8ccd095228543e387bd180330042194c838a9e33542ad8c3d19062f8464687cd89f613d43e680e50e81320e35181c7191a37f437884f09737071c61680b508b62e6a600c0df19792ff628785d0900f015c4038cd50a9e33645e6c3ff19a12e6e0248c0e900f015c66883ff19b2156c61e8c8d0a7213ec27a880724ca33041e28bbd107703a421987c30e8e318a403c4fb09ea200c40386f90f82031c2198cc101d20f145de410b95a2031a02bc70d17fa015c085437f87f63492085c10b07f60fe4692410b8a42147c29c855b07fa0fe41f28c4f19e62fc401f905f19ba345403192531842118c41d89a680c700fc6729201018e47f43d18c830e8e0dfc64c405787fa34ac5fe870d0a4a148c28f853909e634c469a845719ba30b40158033007a1f1c3cd80c707f60f94031855b185233a45d48bc919f6070c02b810a80c71494291851f09e62e6c5da8c01187e310c03181c30217025c82f802902162f3269acd2b1a62147c69a855b189616441f28c429a6b12dc28f83fb07ca3162698cbd50ab60fec5fb4d2b8e1a0ff41f28539007e337428f8d311a6a02e40e18d2b007e4a0a69ac539007e3374290851f17de2f9c60d84a1003e1132698c03f09f613d406f84330f861d1c29c823a9a57305c2c88c1c9a3b118c6754d0189420f9467b4bfd97fa1c32675c4f709f213d45bf84811709015e27d84f900ae018c1d58ce899bb115c6754bfd97fa117422b83fb07fa0f9466e4bfd8a720ff41fc83fb07ca2ff466e8ceb873e44246164cdd8a3e31642a78bf51a4233dc2c88d1698b334945fb8cfb0b223462616c4f709f2177c21c4bfd807e2ff42a7855518a92ff601f8c510ab60fec6964bcd8082415420f8097095240b40f94a158bbe2e8c292852309ee13e422080ff020a303c02481c3005202d409a814302d22f8a462c09700511c364628c2d09ee13e43868cdd007a0ff41fc83fb07ca2ff46958d351a02166c82f80970b223474082845908761bf43c9839f0a7e15346988c590096310405b8a1501751c361e483cb179a34c41de8e5519d61e8c71a805b0e1a43dc0268bfd01c638f271ac5391c69397e2cd8c1a8123024404b9008818f13ec27c80c69cbb442427b84f9020a10ea72ac4f907960ef45e6925919d5394e08780289c87016c1d548c5918a390c68048c5918a33741f48e529c8739547218bfc9cb31d1c6244e55918a33742018e529c87231466e80971c86070c69583ff1ca71c0c69a4e43918a337402880ba918b0ff41fc83e517fa34ac4628d008e8310cc3df87409c7b00b403c4e358df2200c9324e2f89c2476253ec3710c5a1b4a0c5c6f1224a062c81f8ff7047e303453e8704875b02841d64e258b12161429b4e098de216fc28981e3084d37f60048ff69bdb446414082751bd90ad600882b4868f0d1c8f84da78b82405c6d3829c9bf3170437985d71bfa0e142e084fd0de60db429385990b3a1b4c14e900d060237e26fed1d90b821bcc2eb86a31fee16ca6b0cd61202d37e606b82589bcf005c0698259202d36de3808db707c1372e2f985ef0da5371e31786d30be611fa6e0c2f30e0236de069900c9b4f034c1384da38ada096219fcff3067d36662d4903e9b2317a42f386d29b1f07e405381a89b1b04ac09990d09b171bac81f4d77840a0aac1be46278c52189c29b4d6f8dd64354313860d0cc1359e37885d897bb04ec31086df05261e1439187d910422f74914845b0c8935763778cf89ab70ec49004d53863641426a5c6e50ce21b4c33990549a6716fc372820d22892ece06883c7187101fe37985bf01a23fdc2eb831d201101f603f800100f9062e0678bb2825b15cc3694127825a049c1b990d103e6062c8c04d2fa47600a48688061054134a6102837c9a3705140bb411f807608ec810811e99b73d647b8845f1cb52d7e5af8f5d1f02118c72f4cbf8b0e162c8314a678412299a65cc6c70d76175a63bc5890b0a418a635c6eb0bb131a62a68459020a495a582c4631609314e6fc827b1e3930ae25c8ec884ff1d2413f45458a9a15124c3c1c3130d2d76339907a96730c648744b338b72459a4bdc63112f52ca633991bc961b18dc7fd4b078aee364253ec04114f92bae34f82ec94fb44f405d4a359f7626be53e83fb08060fa470747318e6226bc1fd84031bfd26be70284091f111cc67d18f8f07fa382231ec3e91f0d068631e82cd0c7a06844d7808501120d6c36580f30b621cc434e90f710d2208c414920d15d521a67a58b071e9d1cc6351863d078a0f2c2e08a1b0b9a16f40d089af01e61854044835b0d961cc41af8a35104621a2583c3f91e8928d6906830b061e0b0486a919d109d26be1e78a349173101c1fc8e0490d33d141fc8f4a8e633d3c7c08f7d1d563d9c45c8f5c8c2b011461541a1834218f4166c3cf0ba9068631e80890b82286c1ad86cb0342185434e92350599068631e83c50796021461585cd011217041ad85bf062601c4351835f05ba48d447a8b070c76121c19289af034206b46b98a8b21ce13345458d13152a2ce409d871f0e461f543f8850721f61cc4354811d08de))) (q (q (ReplayFast.packedGroup 6 0xfec1fe82490746088c6964249973209245d443a380ae0e540de84f5125a08a41fd8263094213cc1d182231a310e8e1ca81bd04521c341fe83fb094e0e8c5fb8433038e13c2219cc2d0f8a20442a486830c110e8e02b84f5125a1074279902884c7015c03181bd0452129c1ca84f307c2417c01083fb07fa2fdc5fa8b99083a40a2114c4810451009600980250269091687e83c91a2e116c61242298452129c0de806300ae1c342448487086612a425384a1072a1ab427c84f507620adc90090ab03da11fc3178633214e14dc00982210462250c421887711be23bc1d1834b0c0617f441c8c7d198223fc122904504c61ce2219c06300ae0f8400783a319aa2e8c1ca84fb09e613d482f892117c210742194229894212041144433880640a466c441d8ad618bc29b4229890e13ec27a8b6f00c6015c38681d103b61ab45c48489076227c415b9201168a2cb441c903b0632090c412872502ba08a47f79077079231445fa854b01c62b82114c4f9199a33046168bd7208906f62d1859b0b3e06f425083d90452120427d84f516dd08a61148403096e120424380630e1a13ec27981d703a2076c35684f516f618045be8c37147e12244f6811d23821cac391882102b640ec18d8b4316ae0dc431b86e90da508a6031870d1a5a34641e48cd90a92337401983cf179106f62cd81bd00c634b41e48cd90e1a120427b84f5170a13ac1fe846317ee070c61441bd837a12041fd840307921cec5f041bd8902167c2cd85d10dca13a2031c70d09e615e403183fb0452146c2b98ba307d2100c6628be1012e15ec6668433083a11e40de85a30b3e1b4c28783b109f613cc27a84870ce22dbc4cc860116f906f623d8ba309e6417c82a841f095207cc0de80b8883b33142d486fd20be107427c84f517fa2e0450a85d10c021b945c946fd89f613e427a85270b3e163c1ec83bb16e6138c4fd458f89ee13e427a8bfd171515ee23984a1183614bc223443387f6071c06f84fb09ea15ec3e387bd086515ee616845b181e012488e4573877a08a228dc229077a018c1fd8cd107fe018a114c06307f608a45e680630452015c1c5c3ff080643dc0268bf08453018c1fd80570452330420185728453018c1f4870d07f614f402b84fb09ea0e2c2b080c70f3e1e7437c879b0dfa1efc40184330af6100c06f82290ae633346628be1012e2e6a114c53d0ae633145f084a10b2217dc675858f194e17f4114851a8ae749147f790770f75109627b84f916fd018e031857308491d062cd85368ae7015c386857321ee41dc8e58703248a00ac1de87bb0f4e116c23087408f772eb45f28bd50216318a3a0c3bd00ae43dc0079245239641dc3a047a789f22ec460980e3102d1d063d387bb018e1f343d187470f8115ce02b870d0ae643dc007804d008e014c1de8741185a1e9c2b080c70df2200c3ff87ba8f83318c5dd47bb97aa312c62783eb1cbe310a3d3cce517ca338c1f58e5f19bd1d063e787c70e8e1e6c0638bbf18c630fa2b9c05721ee0134023805308022f545d6880718c5157e2008bf6884b018c02b90771fde491462a89d717ee038c5e44063884a0ff421280630e1a14f42af845719ba30b401987c717921e6c06383c519d1157e2af83e519f5157e1fc83d31a32349462c84a10a5e428468e8c2880c71c3402b83fd07f20f9421e806319e64a142af84fb09ea30022afc53d0f761ef437c87c50f22031c2b98c2d073e00f42af457388c6115c2af40638a7a13cc1ca859b0f96417c2d985bf0dca1d04009802b0096012466e80771a96088c3d385911b96313c29b857300c51e9e27c84f51a2a30742708463170110f65f3843d17e11d0688e809720be34cc05b455f8a5e166c6788cdf24a6305a212c05719b210945f083eb0802331421e8cd0884b15e402b84250abe16cc372874120b213ec27b84f520be2ca45bc47418af213ec27a80b901be10cc3dd87c30f321d1c87991fd18fa023c662911d0082012c5de8c631879023e27d84f7011e16541eb455f89f613dc2c7859b0b3a331463e808f07ae1e9c3de855f19891a1627d84f709f213d45c583b116f1157e27d84f508660f9c06f8cbd19a1109602b870d09f613dc27c82370b1e149c2cc85970b3616746628c7d011e0f5c3d3879b018e3304212913d143233ac240848b171e18045c6442581724824212855389020eea11bc4fb09ee13e42d9913d017248d424084e116e21f2c2df8424844716cc2df86e50ce61b4c317868480af015c2af8539044620ec11b8741186a14e42af883b046e2ed4631883b07d2154c02684fb09ea1cf43a286f90f82031c21980df17a60ef466f4bd3812e31925dac3ff19311d0602b87410445285627d84f909ea2dcc5e985bf0dd617423a0c5390abe20ec11b83cb177508de27d84f5079608dc5da80e9142a10ca11bc2830e8208dc39e86f9018e2efe1de8bbe8e8313ec27a80e90e82312241dc5590abe13ec27a8c5519420f2c41d8bc89907006409a49d789f20f2c1de8bc913ae33a22a9c5590abe154c62a840317a928563dd86f9018e0ef461f45538ab2154c5fb83cb175a00c456f88078e7a1be406383bd17c9154e2ac87cd08063282111c0570aa6088c5fa85530ab2100c696422380ae154c2ac8d2d04460ffc0e38d208447015c026855f0aa631442ac8d2d0a3e1c3427d84f709f2) (ReplayFast.packedGroup 6 0x1afc00085eb09f2018c5c542498746009435d86bf000217ac124920b181212c40ef81e9084e074435684f909ea0ef41bf85a90d2e0ec489b8b81172629145a889a309b647b21d1c6f10049092601280010d321acc0e886ad09f213d412483ab17262e042fd86eb0de62e445b283a3106e1e2c4c4831b062e27d44bd8b4a8757143c0124249804a00042f586bf0d7a018e1d88063084d009600082490bce00942df85ed09e613d46c88371018a2e7c2af8b44849311e42f3802509ea17f4124892d077e2f3c1d583d90a6e18cc25583b884930e5c1ca8393049117f62f3802509ee13d45c245e7890211e60128478848b187c30d40258b7e009211bc4f709f22d8c18d89f2804b0914012851303c6109c1e185d8804b08dc122802509ee13e42708ab08bbb0c5c4198821235908de00082370c760efc30d85e70bd617a42ee8bcb09ee13cc27c85bf0da603145d28b9f021211043e7876b0572157e17882df174111f620183fd19b10efe000855708f9091611b863b004a000427b84f909ea2e2c12283bf0abe29142e8861b0aba155c1bf45d18bd217ac604455f89f213d45c984f309ba2e9c2df8d9100af015c30d43bf848a08dc31d8001077e40e429785570b650efe00083bf08fb154483f43bf8002091411b863b0c3612dc27984f108fa16fc2e88d91077e07c4213447d89ee13d427c8025171600042f585e90a86179c37485bf0ce1091601284f709ea13e45c5867300021a8434f824506fe157487c838b8716157c6924245a1be17ac2fe4237804a091411b43a389b21a2a122c0250002123427b84f909162e344fb8c45148e136c08e824509c2144c61081df18de404a122c4f9148e27dc2fd86b303ae0744356868517290096012848109ee13d455c40578aae11f2012c481074616fc25584750b7e0e8c255824508420f641ca86330c561b140f884f30002364406881e909ea12c481c84890cf6186c29b8c3710ba21dc4478025135a015a33dc00108fb15442e842458d8a11f412244ab83e207b427986d3076211fc255842086ff19ec1bf46e997460fec5d4468589ba474c510467b87f20ffc66c467189e61b4c253837f86fe33422e3c5510c350ee62e383b9084d10f61ca85570e81107e00085570aba107c67d83e519b1107e1f483fb198909160f4841f0969015e08e80a917a1000627d84f709f213d4000824500ae2e2c5bc843d08e6163a21ec001048a13ec27b84f500ae2de427c8b8b0d0a08a621084230d96018e0f6847e80af0004031870d0452015c21e842108461b1c0f484b480af08a40008057084216fc114405780ae018c38683c3077a335422e8d011a4118be33984b48bfb12b425786c723ad08a602b82450e1a13ec27c84f516e608a45be8601090e2dea2b9c19922c908a612280630002015c27a84fb165228fc27c8b73091213e427a84fb16e627b408e848716f608a4221c31b06b62d5a02bc2450002015c2b984fb09ee13d45b7892d170a24bc1d883ab131a110c5e74573846e09162458244884b1d1c56f42458902018c38684f709f212341228b8d084a27cc3008b8f227a290c08e822906360d6c5b144a98dce12a2122c001048a15cc2fe8cc507f233ca2fec3e507ce33422b9c00100c6015c2b94245890209122b9cfef07922fd41f58cf6848b1c3412280010b1e0ef42b9458f8b7e10822b9c0630e1a0f0c21e8d0119a912a627089bb16b90eae210900908e60ee40f48223096909264c68420844719dc33d8536820f16fc8044001820e120400080630446348412483f919a90926111806300ae092487c8bf484930004031822308023482111c10700ae1c34279824907f20ffc20084a907922e8c66c87cb0756025c17987cb0b362e8c1ca84f309ea3334229822289530f245f0424987920004083839500ae1c3466883fb07fa34945f8859b0f96417c12487cb00022e9c08384f31a2a0eae23a84ab205109265d384f309ea115c111c92d0445041e083823789f213d455941078de21234245800123b2018c35b81d10d5a13e488a823717062d644f7899b06361924124882701d2041a11bc001091a122c2b9806300ae1c3425483ab0a26084488a91d909ee13e4300858f13e625444fc89b107b202a433986a509b608dc5f8458f89f208a418d8a948953118425483c91a4115ce00080630d6e13ec0e884f909ea2dcc8ec8b550a362dd424689eb063619d228dc4f909ea13ec2458b728953118c2308cd084531adc0e881db0d5a2b520dec0d1084d00060de806300ae1c34114800108f313e45534001894200042c684f909ea2acc27c84e10756180455b43ab89f22ad2122c4fb09f213d45b9848b09c22db45ba860116ed000621e84fb09f2339c68b8245079633542a4845719ba30b400083aa848b345c21e8ce709f613e41e88bc7048a016c61683ab97ae0eaa21ec3bd078a0f0c5e38cd51a2e00cc219c54919b908a60de84f909ee13ec5b884b707a6018c02b85bf04520ef41e1858f19aa1f2c1fe843c845313e427b84fb16e216fc27a8b8b0a1e42ac04d83e30b36175a0dec1bd04520f741f1809b07470ec48554263813e0f8a124c6b703a2076c356901c8453120413183db0e1a08a4250824908c6115c60e83a307fa2fba1d1c1c3009213c405a80d107620684213424984c6015c03181bd04520e5427984f5125a)) (q (ReplayFast.packedGroup 6 0x245c36e87cd118d18ae53e862b11ca243c09f91968a8724a425b8857040e10a4483842d0186150c35584190f6a46522a1c8570852241c2168929096e030c103868d12a2103c2d486b11226142c3f687ef0f6a1ca420c86b50a8624644a9c6e5207d150e1cb83950ae623dc25b9121110e150c48686bb21ca15e42c68643122d2546214890710ae030c2168207125212dc34686b112260e441ca8397014602a44438b290a86246448686630db2142c3f7880d081a16a451a440d872a0e5c2068689125b115c7e746b1925212dc42b82070852241c21680c307aa1ac42d4868d081e1eb605588c68d1b1eb43d887b50fe61a3420c46b18852241c1ea8929096e215c103842d018624b428587ed0fde1ed43f087af0832315c4638ff90d6223dc48c880f12870d5c443492d8daa1b74872858d122d24a6214890710ae10b40118015072a46e44898877110e02d48b5492190ae008c00a8395227a12a444380b5122602a451148ff83fe23be246886c91d3138c43b48df8916245a214c5cb0851235647b86690ae6244a214c393072a036c21448c58b1a0f42447c393072a108a132c25f04c921de0c791e090bb136426089409087215c46382a711b109968c8917104c920ee15e83be906f23a415b892890630ca4316830d03c23f4a405c621063648a440e86448ee7080c50f87731671201e7fa91de8f7b1ef44b64327842a1bcc193905c8ff7372c22647d78dca1c523e6c17f09aa02b4012415f82be07223e1cfbd1d0e11647f14037806e373c01c8ec2806f00dc01f8e0e8f83134c2668aae8f7f165c2cc86d28f7b0aac54c47bb953e46e455445e78bce2ae237ac5c10de91e9e84285370b3a40323cfc2ab15351dae0c4820d03e603e40578ffe8e83165c2ce912a8a8b297c52a89fd1b36298a1c1c34707061b4a29dcb1f0a8a3b3429d8eca8c27183430985368e773aec1418fa28e731bac0cb46c18b3a1b02392c42d15411c3606880cb07c10aee2f082ba8dfb175407985b30deb1b942ec46ed981a02ea374c965062e2582366c6bd0d961762360c76104da026415046b78a9a4932359c5bf13091ab60688106897f07f425f850a8d4315b433846858b3a2f0a33dc6eb0b1a43ca338c1451b61001e2f080068cdb18dc8cd45fd876206f2253c5a3094e0f8a2fbc259211a019480645ed8df20cda2f4c4a10899179e2658f088a0314048d445d1864209622e4c6f10bad15fe2f882c8893b02b42d641cf87aa19b40c38c57093a1f940e787b90831157e2ef810521b515760218e528a671b6c0c084cb0b59146e31882c10621127628591bf093913ce15380c101d90a2e05685ab051513963798cf88987095484685d88957033c65a900d03e617246d844a38946111a24dc2250ff5120e2fb82b688fb190470e44798b360f8a237c20117b9110e29985250b6510f621e8dff1c0a0f94701443d887a3e241f58f86887b0ff451942b98572235220fc53f15e90fde1b986f10b821b4a1dfc62d06190ee615f830887571b7c09d901b1bd50ce61dc8cd719160eac142827906722f7a1d5cc8b0772335c1b983ab06de422c5a78bdf07ee330a1d5c3ab149d0ee66459261075631ec1b983b917be43d461d8275149d0ee66459261075631ec1b98277149d0eae062828f18f50ae61ba89cc849b08041028952800f158c178857f1006400c07e824d000e0ae21d0c04f20e10dfe360837f0792334a1bfc50306fe13fc405906919e90dfe5f9837f19ea0fac684437f892a349c20486cd19a5098636c83a084931bcc2e94237897230548df88308423130c41841db83c241720ebc6a90d4e10dc237849b0fc61f5a0e8c3730b921b4a0cbd0bf0bb100960fe9128800313ec000802509ee076c27c848116e10006124826103b600940008197042244f4622818f0ba21aec259861b0a3e417c17481c8832f09240ed80250002074437386730a26077c25885eb03ae0dfc240819683af17ac2ae90f70022120484a41d183b6009400085fb0d6613ec0eb81d10d5a13e411b426183b60094241851a8493076c01280010bf61acc27d81d703a21ab427c84e309c208de240848d16ee28f45b6868513d5076e01284fb09ea13e45b9848709f213d427d802516e608dc51f824900021adc0e881db0d5a2dec5b782610bf617b424489ed075648521c5c0411189098627c84f509f62dcc2fd86b703a2076c356848709122dbc30d8b7b13da047422191aa846f0e2c27d84f5004a13dc5bc826109ca2df425b824909f22dcc00085fb0d6e1acc35684870912186c5bd8bcb13da14bc2f485eb0a86417c11b86891066208432283ab86260c640b38b42846f100c11b438b804a13ec27b84f516f20984272824909f22dcc00090f7001e121c30d852f0bd217ac1f0854284c30eac1248fef00020eac27d84f5004a13dc5bc8249071617440c78923124209821d5c001004a13ec27b84f516f217440c78249124624841bf826184c2149c1d1c69f0b650986111843d0965092620f80010aae157428f802520be092400085570aba11f2124cbf7046f0fec5f040638dd61b9430d40258002009432980630dca186c2ab85510ba9018e01286bf0d7a00042fd85ed0bd609241d186ed0dea018c35e86b709ee074435684f916c62e3413084f909ee2d8c1898237062e45745a443a389ea092427b80250d7a) (ReplayFast.packedGroup 6 0xbd20d2c543124a24c429a8523072a0e5c0d292350f5a120449c87b911d244f449f861b07aa10dc7e78fd907fa1f962318e21038639f23dcc931090224e424688790a8624940138015072a0e5c4498135023a1ee43d88b3f127d1ee62468879112607dc0d29235072a0e5c4a484ef0ae6240c0bf87b88f5b1eb449f87b111d212fa3f1c48502691ee62a189250fee238c064836b09f624c4246848110f224e48e88a208f5b150c492893107220e541cb83d50f5a3ec20d2c543124a21842168023002a0e541cb87e30f723f3c1ea83f1127e069471447e38a862494430842d00460e4400a83951f5e0f5449f88e9112602d40548e108f7324c429a80270a46005422b8459091a120449c8437127e1ec4608861b026a3a1a3dbc4571c611eb621b8481127117d61ca83970be91de618d8dae8e9f0d6c09f47338e9e3c4c751827b1bdd1ad636c8d7720a62322346c393072e188431186b48c5f13e427b89348bc70e541cb87ac8b5b066c25fc5230a620e441ca85b3233a28d223fc393072e239c15b891c8577188c59c82bb0c890d8e2dc836288db0d6409f4465926a0adc476444193be1fba20dc2ab014e16b220cc3130562090417888a10c5a0c2a0efc4f909ee11020d2c8e9016904fe23f813f07260e544c0413f8c5e245427a847f0d1a246420688d906d60e5c48385e30b72032425f8913186e04f43158887096e24340bc81df03fa141c3f887ed0fde1f4c3da86ff0e52106c20c8733121e04ec236813f10da2394044900b023206941f884648e670e4c1cb82b709121de225fc62f0bc6241c48a868d1232103446c84bb07aa316c58587b70f6a23dc3f187ed1286203c35384be8c5f11fc3468919004e00541c98395072e1ec4489848d090224344c0913d10da04d448789071682221a23fc47f0e6518ae1ca83970c5d11fe42b847f122a1ee4103862b096e103446c87e51452244a3f2c68d12321ee410384b7072a0e5c2b98c3711ee221c054917888ff1a3448c854308fe241a315c62b081a0e441ca8843071d1a3634685ab118d1ee621787338a86241a346c68d0e66150c2f147338e661a3439089148e671a3448a84d30db21ccc881468d8d1a221c48688e912261a0c29a8523072a0e5c2a1890707aa1204245890f122e186c21b86011fb11de6472813910d91cce1ca83970cd62352346c7b911be1ee42a189070ef224341cb83950ae623dc20688d90b7213ec26f868d0e651ee61c983950b1e24540fe86d909be103446c8395072e241c2f1850b0fda1fbc3da8729101a316c8d289130ae623dc51891208ef3244c26f819b0d06103446c83d520fa1f943dc8c5b085a215c27792348a870e4c1ca858e881b150c206877920c2221c3fb891503fa449412e8919072a0e5c431902511ee15cc4898c79118d218e20690610fee10a42f147f78b82062a3bcc40d20c21fdc489813d0d461de23fbc7790d461fdc48a8429120e20d61ca91b88fef10a448387b112260f542a18887004e00541ca8397121a1234240886d026a243c08e8b3a8f63138409e47798a86008c1c88015072a02ec51a4543885210348308907004614c41ca8397118e150c48c85c1224a062c13889150bc615cc2d584d30db220d44894543881a008c298912506ae09c2206c54310fa0d6420645d1860209622a1c40d0a861de444c85d1085237e445b90cf014e066c0118015016607e425b85310f62249c36c834d04e223e450b827e8f63029c0fc842f072a0e5c45e87f70fde1ca48908bab114a15cc45a47ad90ea15cc435477986b6103235ac8f1056e24da2e8c5d11bf2217a2e8c6f3003a008c298852b0d6a369c138910d03c6174482e46b58d6a1fbc1ac8845072e0e542b9885b06a2218c36c88728d6b0d64422884d072e0e542b9885b030212dc39480ad1679150e20683590a851ac61ca8927128246e44a34543881a008c00a80b50a851aae05391f8827b0e541cb813c8a870e441ca882f0a4614c41ad85b289bb150c26e84d7125d150e44584cf112110362e08429120e215c1ca8397085a103447b857312260f5431587ad0a8518ae0118015016d150e1ca8e1e882f473c05a440d882e245442b8429120e10b42068921123110362068417122a215c2148907004600541ca866b239e221c05a81f90152137c4c48e230e4e0f543bc8baf23c2244a206c417122a215c214890708fe246447f840c88ff215c2168920881b12dc1b38429120e030c27d8393072a0e5c335840d110e05fc4c487270ef21f8437f8c57026e244c5d784b50d8a11fc487813b11dd103633584b70de210a4483842d018623a4489890d07aa315c3f287e10f621ee441684190d563664206441790ae10a4483842d0a6a148c1c88393072a0e5c1038929096e1ac4489857311ee150c31589190db219ac28587ef101a254420b86b5122e243430d86010d120fbc7d649898152448235ac58d0852241c49484b710ae10b4103862b12321b6428587ef101a0e5c1ca86b1122615cc35a88f692a324a425b88570852241c21682070c56246436c850b0fde20343f68397072a1ac4489857311ee13ec91e868d122e163435ac6eb247216a4872468d87260e5c311862111ca0adc487462b872e0e5435889130ae623dc1b384ff125212dc42b82070852241c21680c309f60dcc3728c370ce6221c369817f0c56))))) (q (q (q (q (ReplayFast.packedGroup 6 0x13a42bc835d05de19221bac3d5034a1b7428287f30e220cee46684f30156237428691908237017c2a1811b10de0f542f1411b834a150c15d802502360cec1ea8b0308fd0cee1c98397166a23b215dc93d07aa248a08dc1a50632188c012805f07220e4c1cb86dd0a0a0cec3f8811b0ede208415d903b0c8a1d9c29e845b08c620149328fa8867f0e541cb8fd907ca3f8a177c313105222a40a289d4856f0fc47de427387220e5c3db41fb83f613641bd889484b709cc7e0422986ae13aa0e7c48d0269062e26684c1127904760d085d6804b06940e786df072e0e5402f88fb0ae624ac465811d1116060426480ad0452106c01282a501e62164497818b11b5047608e893300be0d5c47d42298302132424e41cf823a24cc02f88fb06a204fa08ec11d0d0616b208ec05f11f60d4c445405f834a0d9c0e784bb0dae017c445880f045223a449584c7023a16a4378854312361ae42dc903f11b5047625d805f039e08a408e888b11d224ac263825b056e148c29883910b663f0212dc88b11d224ac26385230a620e5412d85b304e73f6c1f28fe484b70adc4454229839e12ec0d286d700be24bc26982290b56232a114c92f111611b4108d239220239320e5c4d307ca0fbc220872080bf12ec29a8523023a186c19a81a5004e00740118531070e0e442958393072a0e5c30084d903960b241088229081a09cc12d805f034a12ec26c81cb042208a409f811d06b213c2114c74f0d1a1b5c3a78ee30bba23c2108c1a5023a12ec0e584bf11d20cd401385350592136430085230c3600740118531070e0e442958393072a0e5c1148211081a09cc12d82b700bf3f747f48fc31f9a3e0c79f8f0f0bca04241cd839d0ace165402f42b78a4614c41c88395038e16cc51a422989b2180436b866b07220e4c1ca83970c42188c23288eb030e1374847822908fd084626c86010dae0dd47718833104246b418b874b11da121410888ea839712ec26c81a50c0214d4291811d0c36009c1c88015072e0adc1778877214604d424681ca85df0adc0e782ef11d221f2177c4bb034a04742788359027e1d3c45b42b785de12ec26c81a50c021b5c33585350a46047430d8391072a0adc3108465030e137419f8fb689bb0e5419f91390fc220b47ea83fb0d110cfe1ea854308fd0ade25d84d9034a180429a8523023a186c2988391072a0adc7ee8fc307de16cc7f542b787260e5c15b84bb034a14d4291811d0c3613a431784d90dae19ac1b38543067e247c26e87fd0b72237420687f710b610b406191831199137630086d723cd0cfe26c86010dae084448e8c570fc220b4771421189b219ac1c88395072e10dc1088fbf1fb21f841f7882d0d11072e0e781a509762244445860109ba1b5c335876d145e1a2c0e5833e8edb073c0d284bb1122222c3a7840d1106097c43f474f8cd6082451744bb823a22f21bdc4b710ee21721b1c4fb06c5085e240893a83f7137c26d8932839f066c25f811d823a0e5c61b8023002a02ec0e7811d185e18aa0e7c1cf072e047461b88450f62224410381a50dba04f425b90fb0ff21e2c36e835b027e35dc43f41cf834a073c36f874e839f0d6c09f811d027a12dc31581790f62073c42f87cd1099073e29a85230a6214ac513841b119d069e1c88395072e3ecc7eb84591cfd047625d81cf0dce008c00a8393072a44f43f48513222a078c10b80b5084604744458889108a13041ea842d1fa104768ec84c9023a216448d80a9085a38aa08ec13f0992069429a85230a6214ac08e81a710e217d443741a78dbe0c6c3b6411d827e07ec0d286df030e0e4c1cb82b7090a23cc1bd87890e5e1e040d38c57023a21ba407c1a507260e5c40747e9839e44f41c88395233a1fa23dbce110f6e38a23f4c6a3146912ee49581cf09760692286c2ab081912ee4668391072a44f4446817f233a136c51a835b0d4604fc91a86df0836216a0e7c1a5039e24ac49e88cd0dba1f34266888d0976216c218820709e6143446e87f9081a1e2c6bb44bb866a008c2988271072630e41ae9125123e04fc46e842b054a448a0e7c1cf09761d3a279c431040e278405587f30e2213ca25dc4bb1c9a1fb43f08c570a86069448d8c2b08fe0c5c68941cf906e069436f892f09820cd429a8523004614c429585431246315c0e787e90b721e2c47088cf04e235dc892885e906f24bc26083350a6a148c01185310a560e54206813f04e623842a1892307aa0d7446784eb04be3cca41ac4372261203e3108623106d11961c983970c42188c23241cf901e12ec21581ce901f0d9c0d2868d13c624ba0d2c843101e06944a28931099a0e4c1ca8397187224942158835127e15cc61b890312921b6439087ef101a48e44218397106a24fc61b89490a6a148c298852b0b56234241ac1a5128a0e4c4078c39124a10ac421820d12621334249883509d20d7409f8e4d0fda1ed462d88e3019e1bd41e780fa906b0e4c4078c39124a069441a89449087203c0d2894507260e5442184eb127e30e48dc892490870e541cb85731206210c0d28945112607f44078931099a0e4c61c8925085645e2421c8930a6a148c298852b015a2342407c8610a62148c29a852b11a206944a284311262133410385070fe61c4405584f311c610a42068925055646423dcc0f3102915961ca8397096a159425647ada00a) (ReplayFast.packedGroup 6 0x148e00a85368a1b143413a8de48a1b3a6413b8dd089e713cc7794505802a0dcc606906723e913f614082831c2d13ce14082831c6d139e118822d064642f226ec33310461cca25fc6c70bb10e460fe839086d31b6c91c422984060da20c8c1910451128e2f984a2883f153420f44bb8de640fa25ac54118bd0936104824c87ef13f41fb43b982920ee2257cc67054d127661382a6890b02541a340018002306223fc001192511b60008cc888cb00045e044418002342a214c0011a0d106e0008cac8833000465b4417800231fa206c001188d0f560008bea875f0004686439d800233b21cdc0011a090e5e0008d10872b00046704393802a0a3415390d087231b641d743878db248421bdc5c303790dd618d896686d3133432343658dbe32ea19fd10b1b890c560e381a885df2bcc75442c5846208b409c813b113e19b445742bb8a26078418842b78db635da153c89b04e708b4117902e83b70c2c18486bd03b505e60cc8178846f1a44353868e84530b141a542179bd6207491942118c9a194c36941fb8386025c8ac40578de244f402b4121807a04820e7c6eb0cbe17620d4ca8115ba3dac1f28f5c834b005433c867d1c4905e6118822f0cfe0d2a075c1fd09aa10c4075411b896a12bc33984f081932aac5048a931b362aba012c35304e1008e2a4839e803b1bac90d4015802a123c00e811b0a5609640e788a10046427c012402386d2008c00a83931872432c455889d09f603240d481a5091622c443388b70276189490c8203115a1c7c39187d50dfe1fc441a8179222222d431588bc839f01c4012411b802a0c9408d413f8dc2299a08dc899027e005433d858d09163c1408d81e7002a1bac0118395072e1764363889d115a22dc25a82a50ea212e445a413f802a04fc377840d1e0a076c08d41cb89a60842011c023034b123c00a40238046219a012c01507220e4c46240238046009418980151aba04fc24581a5114a22dc31686e10b1a069c2ea88ad117a16a426782108353121c00a41a78dc6284a0d2c3151141062e7548c6d1eb104f6053825f1bbd008e00a848b090e0094011853104e20e5c4528849113222c445688b7027a10a420688ab0556433411b86b510fa22d461b88bc827b229400a8391072e3c1444e825f054e3bd478c8f150832115c22c8f111e420b647284025804a0c54450813d004a0054189883b026e0d541cb8365072a15cc45a88bd0db6062c45b897d06a621f20c5c48b002904f609e867b002904f605f888f113a0324455411b8c5a0c3a02fc6d921f5009e06091511b1d00961a6813e802b017c0d28535004e148c1c8801507260e541cb80250236150c09e861b0316069c2b988e9120a23e4300908f07ca0cfc2468459026a3a020d3c025023614d4291813d0c3607ec0c581a7034a0e541cb84ef0352072c1fe81cf1fb209cc71341cf872a0e5c22b87e483970e441ca83971f623edc3008941086e085a0d4c13d004a046c29a85230c36150c0d2853107220f941f482ef0c0216cc7e441a780460e4400a8395210606a491a91cf07ca02d470a418b804a04f40fd85350a46186c08d854300be06941c88395072e069c2b984e90d6206a430083e51f8504f608d854300be0e541cb813d0316069c2b98228834f240421588f8831704f408d80250a6a0e441ca83970316069c1fe81cb135e388481c84571c4d072e89e919c834f062c3728391072a069c7ab80f30bad069e1ca839103160e5c7d8913d027a009429a8027002a40e47db845b039e39c20c5c11b227a1ec409e8543004a14d40138391002a0e4c1ca839707ca0fac0e589af1c1a384c81c84151c32247c22d84371b761f8c48e413d8316046c0118391002a0e54841813d227a48d405a8e2307ca385209ec11b07220e54841818b0a86017c15d842b11f204f41f28e1506ae467209ec13d0236150c15d842b123e017c47c818b004a009c00a8395072e3f5c0d38437056e247215dc543027a062c012805f004e0054480893d12460aec2fa81a7126e0ade2448357026909ce22c81c31d0106a61c88395072e3ecc7eb84571fb9046e08d802507220e541cb8faf1f9e06a422c8fd505d239ea0d4c391072a0e5c4968fae8237009402f81a50a6a009c2918391002a0e541cb811b035215cc3d888e90c3624143008fbd1fc611640e78e868353046c2a18025034a14d429181a90c360bbc30082730046005415b9235082d0ade1c8839709de070c3e1427387220adc13942ef92820f5449341a980be150c1aa81a88397139c8ce41a991fa0f5447c418b804a017c25b84c109b607ec09e88fd06ae223208dc025023612dc0c5813d03f5046e02f8395072e046c2b9890103960e5c1ca857300be30dc44281fd0c5605e40d286dd0a0a1fbc3948397072a15cc44288c1015a06a20e5c1a500be0e5c1ca811b0ae6240436e80250a6a148c1c8861b0aca2414331860103963ef208dc54300be0aec08d88f9123e0dec177433b8c460c5c32242ef834a1b7401285350a460e44177861b124e180433481cb1f850bbe02f835511f1046e1ea811b05de0dd419d437b86a613aa19dc1a50dba14143f987110676216a1bac05f11fa0d4c0d28465004a0e441c984eb111a02241e88fb90af2115c85d42ef87aa0e4c1cb81a508ca1b7428287f11042046c1c8837510b602247ef83d109d6)) (q (ReplayFast.packedGroup 6 0x26823afc203129d1d765258d1281fb1d743b1875f01fa1e5439f839f04763b3c7598ca91d69184e3098514858f0b1c1a5867d0a4522060258cb090ff1dbc5878157093521f622c84631c6521ee37f81138226425243ccdbb1b86115c6df4877837e144410f4875868a06c41b046358c6a18c4291452b851a0a9c1b98267068a14ac0f94873958e22022d1c5a306fd21c67cb82831d6d13f627e8daa8b6f2b4c6da82851c8d14ee29d8eef1daa35b42db8ecc90df118c2308fc090db38141408eba82bf082c0af486b8d820a72433c59d0a4521966e0843c90c7382c1408ec084ef3a7413b8dd48d93157436448619d7609d4792485f9d8209d4794485d86fe0d2c2f886388b270dcc8068593013b0d1404e876090b707a40f68393164e41ba42cc6950d360dfa42bc3730a561eb2012c5c5004907c60f281f101f519be2d9866f0a4521360b0816903e5001e320853d000d212623d83d0908f027c1794093812603d2422c6390ed5191688980e91a8a19046a445b78b6e0e22306c2ab014e28122e8c5750ba1174e37285d3001203cc2b2860d0a2913ae0ab8b0e860f090406285f1060e1dac291411b88ee046c275418984b2062429881f2803300643224843809a1704606883e908338e4750877b1d2520fe05b8cb3017520f61e19200907711cc8694505808201848fa808b0416141241bc14f03e520d62ab88c29067082c0a34831809a02da416c51d0a4e14a400a86fc9053121c1dd4171843203e202cc0590ac649a20b1c16302e207ca40ecafb1521204e38f80b6901f37543208dd890171b942eb410d821a00a2256ca05054a27fa111c22309591ff635e86cb0bad1b2693582ec89671b2425947fb850609e474d427d9d563c6c13e8f7e8ff3152c62f47ed8b3a469a177c9ab05dd14368ad80a30a1a3aa413d8f168fd31bcc8aa47e7844612ca0d2c36f034a0dfa3f2c6d324111f8e6f88f5907d63d5a3ead1c50f9b27447b683e51ec105260a481168f87078c8b747bf86e205140f947b79abe414c6a947b1825204c41c947ad8426033c0f947a7864627523c0c5590ca51dfe034806503e51dee23187e720f2008a3b7c76f0ef63a2c22e8e728ef711442298e768edf2a24746476d8d2a16ca371c36d06020bfc1c18663813a07ca284c36d10621b8c2f88508830b061433145a7830a169a096c185025908460c282108a0b0614282415f830a057a3b5c1850f7d1d9e0c287fa870706141c1464d830a193232cc1850cb1164e0c285928aff06142bf44ab830a12aa0e8c18503a11d3e0c28ace8e9706146e34127830a049a39cc1851ac11c7e0c2877e8dff06146e546f7830a3642371c18514f91b4e0c28bfa8ad306142b44227830a089a2f8c1850be11ae60c29206822706140894543830a150a358c18521311a460c2883e8ca306143284537830a14da303c185205112560c2904c86ff061436941f3830a07ca0cec53d092a181a080c101033a04920c2c1850dee0dfa30bc031176d183e0718b308a0700c491744ff92ca2a64273c42f152112be2a4928a892b401c409405380a6435a205c5491c9d01ee018805900f50fce32f8b00878f00ec5db42c5933a133c4d242218ef645fa0eec71504b106160c281dd07ce0fb46658221030a07741fa83e723962fb20c2c4950309077616281dd19de10048e58be8858b331c1fc8cee84bf003493e4221830a07760ee83ff07e633ba0eeccfd07ce343a0c2c4ff0a0641a40c283ff08162fb20c2cbf90802343a068c0d1078e109a0c1c4e1222905e64e78c0b04ad04f630b860f0a4502ce10086df200101d618984e5104501ce0dd901080431eb492c401b82ae157a005c0210036002c45d4021912e12bc1538231045608b4117815109ce227c010887b06a604bc451825f1ca23a4477a8f1102060bc408f8f130a960b7c790402189ce227c00d88bb112e12bc42382a704620084116822f0026066c05380b302f20d3419588a304be37846ed82f11bc5006e44b84af108e0a9c010822f00260d541af88a3016604f443d400b908e21940ff82c50036004c0458897095e0a9c060884106d608ac110822f0d2221ec1ac8353114e228c23f82b704be1e243c18d711e2e3a440ee875301c601cc03a818503060a24005874515bd1a4642381ff058a225c25782a701820dac01080130336029c05983d502f20d346eb88a282f3066c34188a706c214cc0bc88b28d1b10c4346468f840e03b2346c4d32245169e0358bfe84df029c1558c84814302842d3826e8d1703640144689840e28ba331c34b03e60a5c87745838302441c79c8ff08b0300fc5ce8290887f041421f456f8cd212f43fe87ed00bd145636586bf0cc114262d28522886f160c28a8580825b15bc09641cd8c4212e421b81cd0a11196e21b880a802b005439c4653802a1e9a326c0150ed5184e00a86128c8f00548f1455d802a15721c5c0150715088e00a8222883b005420e4197802a065a322c0151a5d062600a81888c5f005463b462d802a35ba313c0150c4d18ae00a8d8c824f00540934625802a45a22fac015197d0a5600a82948be700545e745e3802a30120bec01502f9177600a92268b87005484245ad802a325a2cac0151079159e00a90d48acb005485f4543802a3fb229bc0150cb514d600a90628a6300547ff452b802a3ff2014c0150051) (ReplayFast.packedGroup 6 0x9dc0798279a30e279213bc5d504ee1a6c13c427784ee0ac637582a684ef03cc13b869b0bb10a7e38f80ba84ef0ac42728009053e02141588aef0112439c0798d67151617643618387109e1af430a8277014216748d3830d097242d421e427780122bbc13b8d4d09b90e1e00491fd053e03bc07883c51872207440f85a900e21c540bc8d5503e604dc3bc8a6908560e1c57c864118610ac6079918701e60a7c04280810112002424e83330492176416586bd03ce0c44416914683cf0dc40f381ed109e19348fe8342853f17541588009053e12ae1ad89e48563002414f82b113c909de6f682770c821cca24cc5a707750a0637f909484ef09dc13a82811bd10d0e1a58360858b0aac16242c396d20a9459b41a3a396068a14fc5d501ee0a7c1af82c3054f0a9c2ec42c3853e02c41af8443041a00240d8871502f207c448487e5038e48d41ac8a8b229a02bc35e86eb05860eec8e583d085872bbc1af881f0912439c57385dd104647ac6b942b18de6461c153cdfd0c950a7e2ea80f7053e08648be80f3230d0a7e14d800923fa0d8440f84ad0492074c1a582b105960b4416182bd093a00244848e45053e37f40cb429fa1ce1bac3788aef10462a2c3b98d9b14f10a6e372827983421762124c6bb097d024e5258a2d09be2cda045c00d0f421dfa034c6c506860c4201bc49905063592004c009006e170481785d50116461c034408b8dca063434a869080d3024c01b910d01a600242e08019051a0a9c03480870646177435e85d880d300dc817809304a244942e0910d03da078c0f48068801300dc004808b221a078c1908c4c8117175401b910d0012063404581dd83c61ec4805418d8b820a341538373030b16bc37285b10d2a03f631a837e811700dc88681ed03c607a4004902f04a21704892806986e6176435d808b057a0612004c009006e4434817806504b2147425e85750a520dcc0348749031a024e01b902f221a01940ee4069801200dc034902f221a019412c84890a52149c28e80d303da078c7fa8ac5017241ac65e80b7056a05dc0cd802b009a0b7c165909506be09e42d988830a7501a61b980cf196a084c034915e801300dc00480fd0125089e032825881fb0a34153917d03c60a6c80685710b8a04f48964093806e0024079829d201a01941ad81dd049101a614f84ab001a06c40494009806e40bc886806504b2147429380090dd603f43b690e4801300dc004902f221a019412c85750a5214741998069044e17046b380372216020a113c037205e0a3415383730ba6063634a854280d3208c1998037205e443403282590aea07a42e0822700d21ccc0ee82cf21ca1aec1a5406980120d4c05c4009806e0a341538373019e44ac65a829f0d8e002400680690b8606342c186d3036232922c1c1a106c106362c1818d0125160e161834a84cf094414682a706e60d0413383450a62061200cc0170031087610e8481106d15761c086e28347068c1e8453983da139e5ad830e897b1ec416d87c2806f00dc2ea43358d7207cc84581b3105d068e243898483270a34153837306fe0a8431a857504b103f62e0828d054e0dcc375862706fd010e2738964806f167401b83550d361a543b08017051a0a9c1b985c10b6222246d340378b82461c38a809d008600dc1a9820b0ec2034c3df8de6806f0d841a08037008616742d985570ab614e42e085d90daa1af437586f102f6054444587bd01fa0aac4aa896f12c20c5c6cd417b8646457207ec0b912ca281454d8431144e1834889817b1ba2068c3449256808700dc0218353011717042ec91db0dd61bc4041c88b0f7a056404182ab1296340c4b7408392ca2a1425e8a9080870d841a080370b3a16cc2ab855b0a72170425c809d0b520a342ec86d50dd61bc410f8c5d010601c41e2808b240200ac02182ed062623d41b0833511161ef407e8193140a2a44157c0c301d5020e44587bd0106064e155896f12aa255c4a540838172259450289bd153610c4306864510aa374435b8e10806f033c04e828d054e0abc030836104ce00dc0418856806f033c01b806186a6083434280f8806f0abc1e28c390e02432c0308715213617042ec86eb0d761af43fb859d0b66155c2ad8539097202742d483610682099c1b08335111e23d41e280df051a0a9c04286ed00521774298855d022e064c1898435006e283454c8ab909be160a01bc0fd0eba2c5401b42af8b82176437587f70b3a16cc2ab855b0a7212e42d482ae89af17f48d19162893f28ec4f48b6b16d228745b042af81ee32cc376804906c20d0417683130056033c87080df111e0d8419a88f5051a03f45068a99157e271c24f80c881fb03f480a8a0481fb135c6cd826115360abc30080fc911f284454e89cb1586255c560488d91161ef44aa8d9b12c9222e54e82ab12e122261bf86b10c6a09622aec55d1611221e10f833305fe07ca437cebb1d6e105475c484188be118c79f4279850609e44208e968a7714ec13a86b71e5d1fee3fd846108be3f241418ece8ff71fec4378fea910b1dbc23190a289d302dc0e48491088a13a2072c0e501d234e413a8d3a910721cc22a8275050621bc7a0479585960d2a3b1c5990cf319e42914019801a0062319c5010c66148a2fcc2e90bf11a2610386890d5e08f225ec207232512e62ac8704858b344c16284b9097a))) (q (q (ReplayFast.packedGroup 6 0x242bc82a515920f3c24683c30912351c3de85d715b6480437280e90086222c4b5896906ee18842678642855700943cf896e854b17040058c0d158a0a1480b856d0a0a19c484b80b8850b0f3c3e14283806e00940048c4105b60b9416787c30fd227942e09017218e457435e85d684ef0dcc1c1800f002e007c6d1864684eb09c46d3856d1bcd00de01b84bb04e900de004858d006e0a0c00483cf1a8e09d42e082030786175c56d92010de203a413b428384ea1704101803700120b6c62082e50786175c90086f1004a1ef413b82ab01c2010c6a082851b41038607080e91c0a055c6de4277804a1ef44b7896502b2340a13ac0090b1a00943dc89e484cf078c377800b0b1216142e0910d202e1424039800d1b4500de01b858d001100de0798815006d09860128853136d00de012800901e641b44f2803706660b2c1e185d724021af437887bd04b609840ac89aa84b747cc80b4037804a03cc4f28c0d158a080c00483cf20da00dc1e183c90bae480437886e50f7a222c05c81c70e02134c2d5825a84c30dcc242829706fe0fdc37289db10ea1ce2101c203055626f2101c025129507361b98651090a0a720c8c37305420a7432c80d3068d06261b984b9053902ee1078c4c815f07940f78176811b1e541b0402580120f3c07b808d004a0cac04680090b1a355c00480af0a9e12740468025062615e45778189038e06c48e78a8b0b0e409c36e8489234635cc05d87e70c42192441288270fea1f743c581cd0f1a2a5a0c4caef015e47f400485cd0b9e12740468151004a41b40c4869f0d460acc904913f05ba161c04491490ace07c40be86ff009a35cc7258b0f08aa1dbc28182751082180c7984189815e47f4004854f093a00941b082cb0b0e1d8c0c440af811a084c0128009015e0dcc06791250e72254c43a40af80121634079880b004a002483680af038e0704058827710e60f246b982df0ff502be07985c9093a00940048361059602bc2c385ad031312fc1a540af8566009416e82df103e2a2c577808d103209dc297804d09e235cc24484cf0c024254851408d811a0dcc0678f2b2196449404a80090ada00942ed8189090a170490480af0ba21b941bf4189841a06c405886d3031102be0468373004a00242e09125090a1944865856d0fee3cac06783130146482412c85d10aba0dfc1b088750daa09a42c584f1078630e482f87e711ea223c0578a97153246e454840af8eba16ac2f38a0c812702048ab4069a27e00a40348190811b00242c68093004a023405781c7036202c400491cf041a173c2a7835906be1274873833315de2a2c40f85b30a620dc42cc859b0ed62f8c89d861d04c220720d2c76309560bf41a5408d80120f3c0d2835b0012024c2e7836d04321c542a785b30a5e0094190876b0c7212042e68599097e135c235807f2346423416e82df23fa242414f804d078611d4276808d155629c45068a030405023652587bb1c962214101808d1f55080e72588851e59069600480930b9e47f42a78025093a0ccc1658371097e482489f8587034a0c0c16141a58622146c36285670685024e01280090126205432f80f2812732e40d280250012080c07980930bae0b2c2b69147139e1b940e9820d0685080e012865f0011024e87380f30b92175c1658a8b0daa1af41018092834b00940048485169e206492d91b50ca2149c1a085c9102a175c54586d50d7a0d4c4af81790127439c5778333062600242bc8ae7062202ec80f8908804b13940498d570126033c1b9849d0012069410680af036202c414182a1004a32d20d2c093224a069424280930e8200242a780cf0b82173c9048192834b024c00490cb0b0e099c0068041034a0962133c093207e1b941b09125090a00242c390cb20da0a94078826721350a96004858b0b0e1274892903f0dca0d84134852306821af42c687f7219606944848ff5054a17e417642a58bd62c22141c56d0efe06220d2d03f12121af437284ac8127127404980cb842602248a480cd01960a543e140d18b0a069429b8360817729bc1528a948127024c0e087648127439c24e800920da028c049820d015e071c0d89235151602ec2e785cd0a9e47f42c6858701a22bbc40e82f30fce0a0c40f86950b5e0cf429d837e867b48d4545849d0c6a01d421588608507080c13086af0679098636e820309ea00242bc837504c20dac2dc856f152d09868dc8b1a8177024c05880af041a439c24e800920da16342c380f302f2175c06886bd103a189405d807501421cec1e1886f10e20a0c20a4093893a002483680a30126173c2e691fd0b0e12fc130856715d617c429dc1f1079a01da130c0090a9e207c1b085b30cfa09841a544bf9b52074a130c0090b1a2bbc16982bd00ea256442f4093a1ce024c05dc00920da0f3c01b409399720024836809524b646d405083410176175c2e486ad00821af437586e5151623d440e8909061a207c1e184f100ea0bb443791530bf60a0c0498260852b04c414a44bd82ae31a214cc485012a0a6432c44b9890a1962256c30d057a0d8213bc0951aea496a01bc03704ee055c4394415882a3e72255c36f06fe125433c42c38c0e1dac3b640939496024c16182a509be28e21c3c3e51c450ac633f8d92801300242ea427784ee3c9c13a8ebe84ef0a0c6d9400984ee002425582b10012) (ReplayFast.packedGroup 6 0x17342e78009159a098448481f10ad20dfc08e85670bde12c43e5827504260a7c02681a884eb002419980751e9e3d2c1f38f4884c3212c0c68acd0566482400483cd0d460e2c0d4424789ce13720c6c18d0ba908565078a01062e2812101c02f00b107d61b082bd0695073615e8310803700bc00d418d878630e41e48009039a212c8368eaf1eea161c06f8f610faa15341fc87011efe44940e38179223e06320e6c3c3187207342c3884b03ea44940bc41f58b0e212c00480950e021f540bc804d079a20fa0edccb302f107361e481cc83a3071c88e41cd909641b40e681d107f603920e8c1d1039a212c836800907f63a920e8c1cd219602841e780df07f60fa46c48ae31e050736425906d05de432c05080090fa906961b082cb0561039600480e483270dc429186350be23b120c8ca83153a0c5c56140e581ca3d820c6ceaf1dfa2b946c141898ad618e20b7c213052a39120b2c3d103520eec2398a2a8133498404c411d8b5e16c429a80fc822f1a542cc85b281cb00244d940e1838e1a8c04640d78dca0472068c6e50b62065a04cc00918ea47fc5ec408b8fc60ff41f28df280e7279c5b3923316c900de004802589e206a200cc30d01c21af43658ff6801300241e780250fd20062012c08b00320db401b80090b9e153c04c8025221a40bc06b85d11b461dac0c685b2804b0264045807300120b6c2c68019004a38b41ad82df1bda1df43008f3c8133022c00c8073001200dc2e78025070a41740f183c32156026428680e5048d026600480370b9e006482e81e30116443413083c90b1a161c2a7835b0c3e0262064c31912c1026600c8009059e022c01b85cf20ba078c8869071001a44fc0ed82e706b60b94107838506da153c012800b0a461dac278863908ea21fc3be408b806e002400c854f06da0344064809d07021ce404c808b0ec1034606480370b3a00641b680090b9a173c2a78025001631340f081e3202e15b429185f101a2038631a830c81a300640648009006e153c2ce808b04e9032601b80190012153c8c6808b86a21c1200cc037001217342e7854f004a002c141808b0b0e0b7400c910d205e07a40f680d71b460634183830d0d8a0d2c3158360803300dc04e80190506022c1b987b110990066004808b050600dc2e680250192006485740c9806e167404e80090506153c068816504820024101858d0556022c172811905060dcc03988231b4621b4840877f019207d409c877105f10346004808b0792080c01b85cf05060dcc2e680250016153c2c385230dee163415582e5023201cc2bc886b202e1d8c25581e30a02187431a83751046218c4369081132248b43de8513131e1a8c300888a819300944b0408b8506002404580c90012161c045828306e601cc01b85cd0b9e153c012800b013a167429185f10dfe038416d80d1022e05bc1e4859300aa0e4a0b7c373010e05bc1c9873881c3002401b85cf05060dcc2e680250016153c2c3859d0a461bdc2f8808b05da185483887c312f600346d19016811700241e4828306e601cc01b80090b9a173c2a78025001616342c382030116443481781e903c607b406980d71b460c1c0c680e1079e01541c982c7022e0d8437f84e91822470a070c02500160024141910d01ae40bc6d180370b9e17342c3854f060e07b4885858d055601cc2bc82db0c2a0c3430e837512ca2a4405580e1085a3502045c0090b1a161c1418373006e17342e7854f004a002c2ce85230be21bdc04582ed066605960c687048117002401b854f20e2003c3b083550e09020e2a785b280e700dc00485cd0a9e009415280730322022c0418215064e31342c980d71b4621ac1a780b881070f0c65e91d90b9e020c1b985cd0a9e002c0e88d23221a40bc62681e903da035c3f38da30ba206340d286070ed60a6434040838ad615b40e64073804a00dc00485cd054a0b0c0418c0d158a01cc064d10d205e0a1406b82c480e7009401b80090a9e173c2e682a50586020c0c483cf05563034562859d0ec201cc18989dd06a60322039c485050a05940c9800d00e50b0e65e82c28107002401282a506e60f0c2c3858d006e17342e7854f0016074488681ed01061dac14c85228107009400582a5006e00242a785cf0b9a0dcc2c6858703a240bc88680d71b460c1c0c683c3240207a4362834b010507462ce84850a46140424841cd839a0742161d1cf01710a9614180250af90a663a58490850700944f2426783de079403b82db188205da0e6c485205d022e1b68267189a3f4c0e6808b1b4506462cd846682cb0a140bb86a1054103460f685db054100de01b80d106621ee2068c283006e0094005800913ca0dcc2e081650b0a1bac2c481890e92193c32c819101a20d1c33882970416198a0c4c5c106e63034562865f03120a1414c910c82cb00944f285c106e60a0c01b8009054a05d40b2816d02e60b0c3a485b70792175c27e80550dca0bf414b852b066a0d8217ec02511160aac4f2800b0c8e03fc141803702a20b7c27985490c023c32161c2a5006e05cc01289e506e60024161808b058b0c8c6d142c3804a27942e080090bae1b941e19201197200dc244848d054a0c4c817802511160aac3de80c9038e0d4c5e1908b0a5e437c2d584d3058a010c7f240c9804a222c3de80c90d122232152c2ab004a27942e08283006e)) (q (ReplayFast.packedGroup 6 0x4fe03f913f139e1c542ea40cd8dd60c9433d84c280ff01fc3f480cc81af02240f882130126377406b86e50baa09248e5805881af1ab44c5914d1a66447a066c0cd00fe0c4c00a832f01ae0a6c52a8a61002a15e42d7854f112e022424690270bea07c452f8a570c0e0824215841d05ee296a066c07f0fd2033403f801506462944531801514c2295403f8313091a297c10480fb9ad62962066c48f00fd02361b886e5023a175a03fc08d00fe0d6c93f8015112e02c61b881a10dca161c08e80d680ff005403f8a63064a298436b89b50642295405886f10902296452d86010fa2196c4fe8c4514b902c600a807f136a0c8452a832514c202341898a5f0a8a08345d9923e80ff02348658015149e197c03f408d853602340588015064a0c845308a55136a298c4fe87d114b102c609f808d002a225c10680f712121b3407d80b106220afc0be408d853604fc86580f703a6175412491fd019a0864106808c819b432c09f80fb019a45342ea80f7002a293c03f86eb0346176209fc29b03ee04fc038801514c2298c36b89b50baa16a43668313064229541008261246a1bc425b82a705261e143c18723101a05741b48137039a294a130ca5514be366c114c17b06a627f209fc313002a1bac19485d914aa06b42df8a57117e10ac09f41f7a1960054527807f002a26d4528813900e20c4c114407f802a0ccc0fb835b00fe295a114c0150dd608a42ec85bf14ad07de00a89b514a204e41b58a610666188c1a6835b06b2294c53189fd0cd61b5c0fb817f06c508a600a848b14be296490c87230fe208a212ac56d048f084c58e9148843b1dfc12b41eb8b16148a0f3c6a3103500a609581330051076e36f86db15f9072e34985b2834f295453089b514b611bc52c418d94be2ba426984d514c60d7c4fe417b94be295452986d9039505c63168629034d04f62dd85bd027a14520b7d20b08960ac20b2c0c50d6103d6293852f0c72125200ac18d002a156c92a40e19f72420c70a409183d612ca030c0910775009626980f4803b155c30d4015802a0074012401580c20634123881b08860094375816f001243cc12484bf0bb2005407c91fd01c216fc2ac91a3035103e637586cd002a155c330409988020f9c1fc8e0e80c30634123816f004a1bac879881b0886092436685d9013200543b585570ab219842458c2f00120184286808d041a03e4386808a80c32b64630806109e20e3a01bc2bd02f500960b78025006e0634123871501ee409c109818d23960f442da80cd226d053e79b827b1dbd04b626a84cd141101661e8812d0b6900de02c802502de059401b40759586272c54e8aaf156e01ce18d846e806f009402c8371006e086c3fb818d246a1a8c38a814f02de12041e8807523fa071c90484ef07761ab403f81a500e5053e12b800d029e1dfa01bc059004a05bc01b816586e203dc36681d31212210c3f284e7031a2c640bc87d70bb100de02c80370de6472201bc059004a05bc01b407386c20af415883090f96244202fc017077500de1e883a5031a16a400486cd01ee242405184e7160e15dc0ed86f5224a23d41b0825d06820a2418687550eb21d5c18987d90fea1e1c1bc849f006e468c6ad807309a6017a08dc6f70c350166012816f031a046c221881b00b21bcc1ac816501ee461c0cb92090ab2120435983d082cb00940b78059031a046c38a86f300fe086440d84430012092407b81d3032e024c8d1855902c903d626f8a0c80eb086c07a8b4d093101661998075004a05bc00480df1af63d44751854100622cc402c8f471fea3bda08dc35b004a05bc199811a829f355407a411b8dca01d400480df1af63d4475185410062016437a85d904aa3bda078c8b91f3e0ff470340ef8b82286a040cdef1e960ff47a24025804a03bc25f808101e2009407784bf010205bc2ec86c302c503c6368816281030f2c0128081097e05bc12480ef01e201040c682610d7e1b442e081f30236091c221864d2392079c15e85828237063413080250b7e468c07884bf01de1b440f98081001205c41ac82b3029e087408d81a884c3009404084bf02de092407780f10082063400491870bb21b0c37281f30886098403a83331e963d141f283f91e9207447a742618a6219346068361057a079a0b8c00900ea0ccc13a40259bba0f2c012884f0b82286c36584e7004a16ec2e0800904c205c4630870d01161432130c3c504c1091e0b7829a804b0f140c6816f0d9a213c8c385d90dca377412385590a3e0214040871508861bc404c8009187209842739147019e36dc3268024850737d47ac84071ee1098661c807509ba0ccc380843c848f1c542d987050e82451c123416f8b1a05bc1ac884b031a09840b783cf121208641b6829f009a153c2d9852f022e181c2e7871503a601fc8d18cf90b9a002419086390902135c27681a882df09840c6854f0506022448481f102de045c2d987150912181c29787a70c7105be0c6884b04c20a0c04481d303e224243d690e1019a47f4109871f0a9e045c221808d02dd0a0e130884b031a153c0048283038e16cc2cd83c90351052615f8148850706344258261079e074c1b0854f0012037c08b85b30e2a1c14046834b0e8205e415e82d300ea35ec7518ef7162e3d52130c35b06be098213acf4b1e920f947a242619096063435184bf0d2a) (ReplayFast.packedGroup 6 0x5465e80b9037641744f2886881970acc2a7832f033e032a197c59d0a9e005434280b906ae16ca15cc32f24c90ace3988015197a035a132c09b07c5088e2d980c98b3613c403f40b786b60acc1a6835b0572032405b80a704ca088c1c88a86816f283c18c8a0080c302dc00b8060844710bc8c8870f0e221ed43f983351666088c53a4345813607ca125cfa11f123c046c3853f049509961ad834d04c90d0e18582c10ac90326064896e867f29645578a93155625a435a8a9e84d309a407e863506920c2a19eca930ea22aaa049c5ab0cd6024a19dc24d0ce9099653a8a8f12e22a941328ac0866b281c59989fe86631a3c8c880c114d50cbe72c8808816b1c7c05a4329a1ee00443b342738dee171a11ac5c10469010e1628043085e09cc551415982b21c944b6413f827e3e3c31e8f88815b02b4055895a843b059410e4327838602e2192c6e912dd0c5e52f895d13fa298c529916104450c461ac835b069a09f217ec42701b244fa17dd081144a3d2a17cc0ad01562552151c5cb05450b3631a84aa858f005405c42a381b60a8a162c94b12de0c6c4b242b994fe0c6455f42b38012271c4a589a913961aac4df42b18ada17da079c0f321a50abe004837c81e3013c05e40cb819603c47c442ab8be6108214cd08b201d026631f8afe80ff01fc04c82ab05310ab64b48aaf15261a3455542ab880e1e5a154c1bf036607ca0d8c1bb036207ca153d01713c90a9660d852f0bd10a7e1f1859f0b450a6e2508448853338441fa8fae85173d647548f77160a396a050c28b014103f61b880fc852b2b448224293900e4802147c4a706fd0a2e900870085133d1472b84591e990a1652c8a63136a298452884d113f909f64fe8a5f14c60e44529427b8be6109a13ccf591e863ddc0808e5a84ef19b42484273863626fa130c01501de09e212dc2730f010956296882c848f002413e401b88b6006a090c4590241090e1398652824f082c0934101807a1dea01ac035020108d691d8646844b0024144422383fa412210cc1450f4d060e3738182842f00fc8fb42138942147c1f1801f0a4211320fcc5b10b5e0054005852282cb09040b2402783f2009a106c45b0abd080e004828a840348342ee41ada1da07d2079d00f160d033e00a81db195e0f2c1e7801503b6033c8c385bf10a2022c077c0090359033e00a81db079e033c37582130bb1033e10080cf01e6022a067c0ef0402033c19983cf0d9a0b3400a820d04b60af443540ef8402033c19983cf04920b3400a81db0b5203bc17d8d670bb21b9438a9147040644340f4834b011605ee004817b14c5080e1998371002a1d8414b8353068a221a100c01503b60b3417980cf079e16fc2ec86e50e2a080419986cd078a14e48554201802a0f3c2df8d6706660dc416691472402356c06d833f23b60d4c04e8886819f0f2c1e786cd059a00540ed80710016080c1b686f3070a41748c3876b041e16fc2de88510402184c0674203802a076c10182138b7e1704428820d93ca022a101c2cd079e176437287150dd600540ed83c504060bcc0fb42038d9a00541da90ab240207b412b89e5061e208c040420181160024530895d14be295c4fe86dd055d07de21e808b00122caa0f8c563078d009652080251581022e04587e31ed20fc46fa41db801e427209fc13f07f6234a09fcf9d07ca3e8a06bc13f01ad073637990c2834f2a4c4b482a914d9068e2028f70813301fc7e88e2b07e23ee203fc09900fd05f60be8dfb223637d20bec17d1eb210247ba417d88060ff47b0413f827e0fe41ff8f8e82f32ab4549831b1381057654c8abf0636271a0adc6dd16d504e609c8f22827f3e8c7c484051f3d04e67c2813f1dfd032e07880cb080237fa070caad16a62a4a06bcfa71f1a0fec7cf40cd950a29dc18b8a8c819703c47c640b3a37606aa058c6ff0445024e26986d922061c8203fc0e121060e1a00ac01500fe225c06580150166294444b80cd0162024a059c015136a02cc530807f09ca295410080cd0af2270a066c29b012502ce2c6807f01261b942ea85d90d3e1452049c07f09ca00540668b2b01261fdc03f84e5002a2954531901514bd024e059813901ae0f2410d8579019a01fc27280150b1612041e7809314aa26d4530913f14b62964484831b06120eac2258bcb044902ce09c8015019a01fc27282b90436035c2bc80df0b1612041e7925514aa26d45278a6114a2069c52d81f1121203dc0ed88390166090c0d682170e3e04fc11a85c923f63a5209fc28f055904e6066807f09ca005452a89b514c6298446b8a5e81af175406b813901ee1c540bc41398baa035c38a914681af035c2ea40f99036065a06bc5a9019a01fc272801514aa26d45318a6103b60c6c06b81ad1ace15141a9817a81af005403f84e514aa0c6c10086cd01be3bdc1498f510f0a1c8c41080f9061e035c52840f9826e46bc48440d78636080409c833b02ba056c2ff8202819f206c07c40cd80fe00542c686eb0bb2225c09e40858c660dfa03fc07f010a095403f80850baa091c06b8714810b021410c809304321bcc03f822d019a174489285c1019e43cc3718276810b01fc09f8085045a0a6c058927e827f086c3fb86f10126033612080c5139e44fc12486b0810b01fc0668241018a08b41898015066615141068093027e033c65980850c99)))) (q (q (q (ReplayFast.packedGroup 6 0x88e1178866842b005400540698a6201a2107c36f10b9009e1b58026823b1b9408e420b84620c1a068c0d10ba9073600a89dc83972afc53f8319138d06e60548974836b06d414541218c1605e204cc09902422c3a0dac2f91be902be057834508f106be29486311d8906b64db8a73063629a20d5c16b019d069e74083eb1b85062626f81888163350402e8d9c812314a404880b081b3403c58380d8833f37dc7be8eab1b02183c7b341138226107c767853d1d95064e16e8b5e83230354213418d82ea033a044c089019d06262648b96828f118c7ac4145a0de0a820a1cf5b1ec6114c7ae41418a1e0a3a093cac1153a2b0c3db89ca81af049c06b40d98846108406c8b18826f11cc2254131970e308c6f883f91be904066a78d7d1af204046c2412f8726403204dc09b05e5035606a868a8253109c06a8478824f06e40d781f28243140c7254113883e152c2a08fc6820f136c26c8a1081e309dc19940d7801a320a065caab0f820cf2057c59b04c5024e9008ff5054501d619180ce80c3093c0a28127212d017e05c8133036a204a021c043091e017c1af807480bf01d4021812f008602bc03a820b214a1f0c0a390970282024c06581c910361c5402f81431a360d4c16487c3002a0f442da86b3020e018418f82ec812701d4021812f01ae010c246801500ea082c68d835306b204c4592818d0322064c04940d781ae032e03a81c501e2032c090804300ea02bc10590a50f86051c68d8015103640e408982a70c160382090c043015e01d410590a50f86051c07880cb0336017c0a88015054e206c7a88f451cae14fc09081131e99033643c887d0d9e3862049c093019901d6065813702521b94163805f0086005400580f10b6216bc03a8189165e1224004838f07a2176435985bf002e21420c9c32508622c920c4c1290d4603c209fc0170ec104de163819e8253010c246805f0086073416380150d9a067c8a58b2f001213c4094819104460ab2098c009165d04a65978325014e0852078c05f0ba9032e0e6804280bf04a4065805f0aaa010c0e68015017a03c400887c3015e0a9c09885cd0b9e0b9c16790bd09120384140860a8263005402181cd0f860a9c0be41298196017c2aa8043039a005407887c3054e0202065d06d00bd01d631a914a80bf010c02f8129026208d40978015017207344f2817d0b9a16a4246808100ea0b4485e4075864a085459280a909aa083a02fc0430f86405c05781cd002a0a9c02f817d0b9e00542468587078609d485582ed02b21fb4286828a80bf010c05787c3214a005405c82b5043220cc02f85cd0a9e173c03a86f703121dac0e5860680eb0bb41a9857e80bf010c3e18015039a0a9c3e18015091a0f0c85581591e963d947ba8ea91cb635fc02d897e8087010c245805e8037190429e801a80c3012c030405f802a017c0658b2b04d2002416280ab10460ee458681930b52010c0bc8137182244f48e78449103601d481c81c5034e26f44e28205230904de09f804307a20e9400a805f01962cac16280ab1046064c378824700120ee458685a9096e1a8c40d807509de0d8481c90950ae619fc15e859b035a0c2418585b304ba04dc30e855b044a0bb43aa87590eae04643ec872f0f0e11c40d582b7146d091e28981e103771b3418741a789d621e202fc13f00861bc4134843d0bb216f42df88510902017c1e841938baa04fe2c681a7008604fc1c2854f0b9a1bc40c985870375064e021813f070a069c2e6854f10461bc400a800b048e40bc1c2854f0b9a1bc400a800b0b0e064c2cd80b913ca0c520d3c58d008604fc1c285cd002a069c04089e523be219213ac5cd0dee07e413941a7808604fc24082ab070a153c00a80b9056a304489e91cf08921f2c2d981c30b3a126c81781a704e90aae2e68015017244f440d8056827f163409f80cb00861bc400a800b055504fe39880cb00861bc400a800b027e0aae411858b0ffa0d0c2eb413f80861bc42eb90190b76417c09f428d81de175a134c043002a0b0a125c5650bad032e1c280438196010c09ec6eb002a002c09e85d8844713646fb420f8862081c28387ef0fe61ebc388840f06621a3c1e980bf201107de84a849a81971634021c0cb0086208c586849081cb3aa405bc6b71eb1010e07285a90622010c07280090de641740f19017041e16a406580150d9a0f448c38995074a16fc05b40e58baa010e06580430b9a153c2e7858701ca088c0ddc0150016208c0dd902f0326166c0fb422386b20d6c11141bb802a002c2ce82cd0d81039602185a9019603941888b2a81cb161c2e7854f0b9a0054005800901ca208c65e8247205e06ea123d1fd04d21a120ddc1930b3606a2072c5cf002a333a021c0cb0b0e162c3fe83c3008606ec004817c80871ff406581bb0012032c3fe906b0376005402182ef01ca32f41fc82468087010c7ac80a120ad06ee5958d1f0de62652021c7fd002a002c0dd882302ba0c2c1608043214e0aaa0ddc6f3097646da065c0cb033f005417d808100122572065c0cb033e40bc1e8801504c23d2c4c18158833f032c159801523fa0a348ef8159049504e64b6895512e20e444b140cb833e032c81780150272279404041398566153c065819f022e0f0c17d8579002a0db4303861d0102002409c8979129a25dc45c874c833f032c81782b30b9e) (ReplayFast.packedGroup 6 0x2c4c0628c330a9605dc644819502a205d42818bb8832b18ec0bb8c8906e20db4199417782ee326c0bdc3c900ed05de0bb8c8705a605dc64382d1180e49b464a80c50ac6328c32085df08b606720bbc17b05d205da0bdc195018905de06282f102ee05ec0cac007194505de603831302ed05ee928807682ef07bc0f28371177205dc4dc407780ee15e4933407782da06540bd8339180e00f40d38bd90d0e01dc5a78c8705ce0b6c63a8ca31882099c644854908c61da44858bb8834f0ce41fe8c90832b08ec0bdcc9b02db0dcc1b6819482d317ac929416188e6094a0a7c64105e9007e239829b003e15ea03cc05b00f104fe10990f7001e004415240fd8a8e1f3c3e28747102203f411c412f812a40da07ec5ab0c1103a6262817a80bf090402f40bd802a32c2057c3990fa902a632a827281270be44fe80a912b902462a7859b0ad2024c00a85cd0122002c02c80fd010a0f3c1e190a5008604fc050820e8123153c2cd80150b9a002c067805901fa010c04883ad0561024e2a7859b012600542e6800b01fa016406785cd048e0f0c05082b08127166c00a816b02da05840b480af012315a42a7800b0a46173402186ff01fa0244846920b012501d62ac831c80cf002452c4045829e38aa00cc20722e6019a002c0051ac60054730800912ba03a4743400580ea20243a388030df20f3c74780451cee0f0473c8e87011200647248e6100121dd44ae842d000901d61e78e8f008a39dc1e08e790ac200643ff8e48808b0f3c74780191c9200fc1e28e790ac2269a00cce61008a03bc06783c5017a00540fa851f003248044408db7034d006602280ef019e07d405e851f0a3a08ac14e812f219219c403a82bf0031069e0d38e86808301046d6424d82ce082c58642478792010a048c67701221bfc42384b0844f07b4186822684831b4436185d904770314120837106da0f3c1e483f3008508d62cd883484431bc4879421fa34225ca108c44b1edd08265958b20835f0b040d741f5802a1fa44f241cd8d3a20d440d87150b2e40e42ab81b5042104a609483a6836b1664337413f9b4604fc15840b5802a05a40b080b480fb12d40ab807c8367152c018823a80fb410403e407580ea426a0ccc5410571065e00a8cbc832b00544f24193802a0f2402c418b81aa44d20a4c3bd0841019e076868f00cd050e31c8447029101ae0a1806b048d05ee0c0910e82e706a48d18130828b0d9c0608220822f108421381ed015d04066d2805d1a8501e603c909105e903d610d914c81e33dcc7548d7f16623d92073ce651f32116c7ca40d788960bb2049c299012503462418166813f027c1f04067849a019c0ff899280cf093403389e681970fe47b040c9852a0a4204ecc531d59026675686b71ebd01fe7b186b71d6101be7b9818b1ec9019e103875e80b3016432f80590cae0164247806680d711742288f7a80cf016406783d1090e122c033806b00b2197424585d90b7e03bc0e68159050501ae02c832d019e0f44243848b0cba019c2ec85bf01de064c19f40678d46197419684b70626176436885bf0b8203bc4c2833d002e01ac03391fb01ae182c43b82a9034a2b5a034d10d044e0a7202cc2df031a01a400580590b0e173408e806f066605cc03f81cd00d20d54351886b13ca04c2037c35b00d1016603485b10b5e1b9400583d104921bf437a80d10bb22c1c36885bf06b601bc02c801704be2144045406f8666146c160814b036901a60c68069091201a403785870b9e17342bc8323065612340a8817302da01fc04e819b05b60b2c1a9886b13ca2c4408082790412038c0738077019202645af86ff094618e430340c9955a29ec4e18a92813b01a4191806f0b9e0cac1b080f5010501fe12082590562031404e877e80df01a4244832307a23fd40b6832b091a0c4c38a881b00de1afc0a282610196182c5af8ee7032901be1e885d90b7e03bc359801704be09a2034c07f0b9a173c2c3800b059601a40cb866d06660d64240808301720322034c07f078601fc2c3817b06420dc407882cb05ba0b6c2e685cf0a9e15e418980830e0a045c2cd876b205e108430e830313ca01a40cd827900de473c0caccbd011501be27f833b133101a6005836103ea02e40f4819500aa01bc034417b8b9e0ccc041881b02f503c62e685cf01e2020a0cbc54f0482356407880c50a460f0c3a5417b86da0c8442240f1848203142ce876b06020ac203fc19901e2473c0cb83d109220ec41998637239e16a41a98ae7160e01fc8d1817b035101fe2e08dc100fd03c60cc8197059606cc07886f10d9a08d20d9c19706c20664199837107a20bfc036825d043e1244239920b017202bc03f4199832e0ccc1b883d105b60b741658877197a01540cc81b30b4e0974199837107a2124407883b710922c1c42d82a8833321dc19983d109e213bc1b083710332169c12e41b58bc611cc359419790360f44379800b230e0d640cb85bf01de02e42ad82dd036a056412e801704d30bcc045411b8aae046a0cfc19f1ee108f61e78042831306245258a4d098e2922104c96112d225b44b2897112de0c9431182090479098e131899f085a2dba131c42b0862265a12ecd6709021aca123cf7908ae3e0211ac333057603c2118c3b304f508be1e88b07008504761b8811c831313540c442258db60aba086c2310219)) (q (ReplayFast.packedGroup 6 0x1aec2d2800306a609c4007907105da07940f54055859e015201fc58d036e0c4c06783c9008602541e181330ada04ac2ca803f0de212440a680d1031e069a01fc3130176162c09980cf0792010c2b6812b0b2a05e404a835f07422cac004803f0b9a093408d8195038a01aa01fc03f1972175c81f83530b42087204ac359104500060c380008123064c062408f8c5e05da044cf4b1afe396c7ac84bd1edd021e05a817c808b1ca4022404d82ca095a000c0010289009e0008026808b000439a404180021cda01fc1c104fd00e601c8f7501963dfa01cc0391eb20ffc7ae403987f6068a014c1b502ed009601f8015011e0104044800b078a04a4012818f00720ed41ed842703c600a40e440398b36005404483e1011e01041e28129004a063c01f809b02be076a012c08f0b36005401283e1013e026c04840258112023c1e281290b36005401f804d0142010403a80590b66156c38a80390b520ed41ed920104ae033c1e2800b091205ac043816f004a064413e81390772011417c86c908620334555404d8142382402683dc807f00fc2cd80830112359c278403f811e0f142cd8bc5002a01d40418039011207140df803f182212848c380cf02c6026c06d89e50c160ab2047c0750b36020c38a808907a2005402c804300da1b346358d6704ae09646e091db1ab6442c1a0915d092102262cd80150b7e17042e6809f013601d402c822f02c6033a026d1d9182212040b783608077166c2d886a3007603bc2df885120be003c87b8130807716c400a800b0b36090431386950d4617641e4803a807f045c1d340398aae0e8a001c55103e6148a000c0010786000c1ca400180060e5422080fd077a11b401f840d0a82042420c8095007201341cd816902c2000407f815700fa047c06f8088809b023c00080c705222d1c026410982120ef4236410981fa00fc01c840d0882195c0848001011e0e6c2f586b708be10a400f9039073a0fbc1d7410985c600e207ec46500060f141ca408f88b239741c440898336492201fc2e70071000e13d8003012a00e4236839b007e147c2ab83af07de0e742028591085100fe13d846d007e022404a803901fa10a408483af011e0742084c00b039903f6044809507da01041ce408f838e025201fc03900060e6c2f5827b08da0e9404a846507a209cc32a879d24de1ea404783af07de0e7420280970852128401f8ee6811f00e432a90390d2e1a4c0f7803b04460e740478416800709ec236800308b2042407e804c82130004063c03905b2106a001c0030f1e1be4063400389ee13e407e843b0872000c28b839e81fb1f1c3cd80c7818e08e41e78440812b0f5404a803908120ebc07e83f1046a0e7207ec095073209da04ac09508da00e49288465000241dc1e483bd081a11041ca854100b631c416f8418812b00e43bb846c809b179408481de807f11d434c825c807302541cb83d504ca00e401f839b021611b42318001009701240e180b5130d00fe22b845b08da000402681c3016a1d6a01cc265012a0f541cb803908da013401f839b185a1f243d4812f038e105c0478c1f073900fe132809507aa00e4236804d09f613dc27c84f5027e43dc292803f16de2e145c08445031500fe01c846d04ca02541ea84fb09f200fc2408b6c807f40ac240823d212a09a42528111043607c201cc265072e00e41d7809507aa012c206803f073603f40e383ef073a164429792490bd103f61f7839d094241a400f837a807f00fc07e8c2c809702541ea82650072012c1d741d187de447c1ce404b80960fbc0e8839c84cb00e41d7842902161014236410b80720ebc83b840d02160f2c232410b8792110401883bd072a031c21287a2812b00e41d7840908da0f241e590770882119420683bd012a042c1ca4095850e312201cc397012a09ec23683d5007210cc1cd83f1073a166c0fa844104ea117421484a1003e0f7413290aa83eb020c2c386e503f217340fa4275807209d41ca801f080e10a213dc3c907960ef42208465072a031c3d1874718c641dc20642798a92008c84487910a32401a13bc3d50852101c2364275804640d4063423984e6119204ac095072e105c23f8009239611b42a4827704ea0e7487a808f081a1eac01f8747047109de23f800909ea297a13ac0150f96304405c409588fe005404a88310012016413a848b070a1234595841884eb47f400484fb09f213d45768d5b15ed09ce27d84f91c8509a6223909509c6492211ec71d088d03161e183c9018a08f2048c16303b500ee01d809084cf00ec87f40b5807602d20e6c03b0399098601d8328822f00ec08b411b8076046a0c2c03b0309050601d8140815300ec054421d8076087212fc03b0501097601d829e848f00ec15441b1807606c2120c03b10b1021601d8084847700ec42641638076058a0afc03b02bd084e01d876a841f00ec3a741f580761bfa0f9c03b0ded07c601d8be283df00ec2b441e5807617c20dcc03b0c0d069e01d81f2832b00ec43d417b807622220bbc03b0cb105d630886190a4505b61ac89fc818b16fc90082fc815b02b40dc89fc80ef3dcc2b08f64807705b40bb8c8905b600ec651807724a230cc0ba817b1936150431d8177191203141b8836d17720ccc0a8850282eb01dc1e480c5193630cc12081f1180d00ee6198241180e00ec062817b1936) (ReplayFast.packedGroup 6 0x3dbc082803d1afe00bc16f8f4b02ae048c38b870700c23dcc64f8c73011a3d62030c03d0786023c6bf404f87923dca01ec18d07963d2c0d58e5b1eb20f3c7b9803d1e86013c7bb86411955013e1e78f5905ce012201ec3cf1eb2012401e82d71eed00f67ac81ab1cb60f3c7b9853f007a3d2c32080cf02a208342448210809301241cc81ab009d01261cc806100920f42030c399008501267fa8b0700da08b41cc804f00de0124043801500c20c9c0414049826206a402491a3017a442a043cf4b0006065c07b8083812637d2037c399015e00e40be8097038601240fd810d0a62021c11f8167077e1242027c06f1cb5007e057801f0071001e019857907a208ac7ac80831cb6013c1758f7708ba115c7b88f6f05b611cc0878449094a0a6c09b8f431eee15e47a580071df620ec06a823b201204d428a84e30921020e2bc83d11afe3d6423184591eee3dbc17081611e96045404140339eb235fc0198f59013e396c29f86b71d520b6c7a580a11eee0b5c7a181031e1a327c0a880cf1afd02863208278813f3d6429f839f0d6e1e4c754880105aa0bac7a18f770bc20b6c6408f4a81373ddc7b783cf1eb2026c16d8ea908b21ada04dcf591ede11640828d7f095e3d2a037cea91eb20a443a2806f00f73d2c3858ea9023235fc04480e502ae2b2c03d8cdb1eca3bec239801f01e501be7548f590522026c7bb873d0df20464037863b016e336c22c8f6f078a17ac7b2807720721f540be8ee70942025c23583df08260ea2037c3c500dd026e7ac846301c9023e6398f64811b0ef47b240839e863d640ab840b05ce3dda00cc157003101160c0804514c901c67518f4505121ada034cdf707d63daa033c3c923961752032c58f02b101563e08ac109b22aaa01bce6700aa398c1e48e5700aa00dc731405587fa36e41fc81971cd500de01b83cb1aa100de0048e6d077a39940cc90771c7500a60328029001200dc3f4805506b20a1202ac48b00120154531806586b600a202ac009005200543418359069a0c5a01bc009005205b40048029006e298c379821501de06142eb4037833600a400480150d060d341908385062d00a600a8009006e00a414686f1043e00a42ea883d13c900a64f2849d0052015437286f50bea07ba02ac715005300dc4f2849d01de0024014811d00aa0f2403a8221201e087a02ac05900a900a6014805900ce173c032402993ca03bc034859d00520f242ac86fc80cf00dc4f2822100120a4c10f405580ca1bc42e786e5006e279400482551036274c02a900e80cb00a44f280ef00121764033835f01720f2404885871b8207e4032843c80cf03bc2ec8ff7005200dc4f2849d0012020c38a881b0b3a166c121910b00d20f240f181ed043e0934289848d039a2cac033843d056a017c0fb4065965625ec597402993ca12740778c6b0b1216140148d8a806f03bc01b81cf006e01c44f28065032640fa032c06500121bc4104406580ca0a343788009006e0c4c0388579091229544ae8a6114be296c10282f6806f01c41e7808d051a1bc437287fd13ca362c0388579001229545308a5f23161fc4410836514a2082401b8219062d02360388065093a03bc004808d06be023c05c809316563812046c00912ba295410285cf0af2020c109861d0c9e2cac33a8a6080e327940778009044231ac10485d500cb27940778009001601941af86f50172023c0c983c90122161c6e0808d165e10f2032c071091a0192038c07113ca088407785d90daa31ac36685a9001229544ae8a5f14c6298410284d30a161fbc406836914a600dc59780fb14a101c640d871513ca03bc2a78223048607740344065879e03bc2ec86d50fd227941e2920100e216a4004895d14ae297c53180c301d608a202bc4df016620aa02ac1f9004900fe72d8d7f1eee3dcc7b28157005e006629e9092802f1bc400a800b01f21752001c313002e000c09e40178626000c04a801903760c4c04a8019019e010c02a8559161a000c00a800b03da405c0d78565002d006600185d5062602ec00a82c5007e000c0d680c1012a06bc58380cf00160d7c59589e5045e01d42ac858f0aca006202ac0030ba900fe18980bb06be2cac00485c1002a0b14001803f201a442c05f80198156359c162815d02b2049c36c8018807f000c2ea8313012a02ec1a9908b052e2cac004825100061a1401f83050582091c12d838e807f17040b380179ace1242001c3130176163404a80cf0792010c2b6801500162cac00185c10b76173458c8353035e148c136814b00ca155402a40038b1a0c4c05d8b2b012a033c1e480430ada000c12b800d002e052c0329071007e0af413580550a9e173c1054055836209fa01fc0cf06260f24021856d0006095c00690710b1a02540a5803f06be0c3417686bd0151000e06783130b1a02541e480430ada000c35e86311fee175c12183130176163404a80030c6e2cac00481e90922163404a86310c6e1af418980bb007e033c1e480430ada311402b8143089e0482001c58d012a033c18983c90086093c05d8b2b001200fc2b680150006403488580bf01a6089c100805501361bc41fb8cb90ada153c105409b86be057404d86e10db2056a04dc15d058a028c0ac80188007163418983c901762cac004800303720d4c84587d48007033c189803f0792010c2b680150016))) (q (q (ReplayFast.packedGroup 6 0x15e401887eb0e7e201421b80410c82038c03e8004802715043f5873f100a499421b8f930c823f2a008d26519fe200c21685ec800f0ef42ac90f700220054009807510364254240802900ca001a009c0150ab243dc009801107960ef4033800d0dca16bc0b886fd0076007c2e085bf02b203740cf84810a221384107403b84c2097c339808480733b6c76b801b1c7d00b60338dd3005a0ef4769853d0c8201e40718ede804f00a401c40179ad23b445658e40801b0114006802723b20f242ac8016801b011401383c90ab2003400bc6a3002d00360228027231e0784246848b06661bc41e486cd049243cc273804d001a00ea022c02103260114013801502b216fc1af80750291011600a80270ab202e401480450b7e0562022c6cd0046461c1208705034a062427680688077435c013403980660f2401d83cf007203d41e181bd1212074c13381a109e100e61e4804500670f240198173007100ce00a83c9008e079c00580330b36065c0454047803e0f243e6817d071a025c3fe814102b1011601d8091197a05f201dc0910071009e00a8058800300041af800100aa30440138aaf09822af2013c4d9098e2aa2000c001020e282426f8aae800304b402284db1556011426484db096e2aa40c1800b0ce61b9c0008a9f0952144c1ec81e3007605d40134001891625a4717842d0186000454986df04de2962022c12d141a122c0968a0d091a282400089a90902282c1ad802900e62812020c47d1c3500ee28e803a807f011c080403d8012027201dc529046100d601d8035005218541e783cb031a033c366816b091e12240a88001007a4574225860b00e20264320807e807b035c089860b01c2395c7a28b231e9900ee3f480ce806b033c2ab848f0079009e372803b0d49000601f8abf006a00046fc8a72800301241b58a61007e2afc01a80c10902123455a8aad1392476409d81ff015612dc0208ac3004e283c6088abb0cd20d3c0008a8c804f298401a802702fe0d345464041806a00fc55f91d9096e0d7c7178a0f008a2aea01ac03f157e00d4507835f15862a6c00a896f040a00a453085ab230a304455d403594c2066c00a896f153600fc55f8009014e010456180b9155a136c24689c923aa1cac39387290fb21f843c18d290d4e1aa4025842d1546120455a813b01d211c455d83a50069012e004820509b6029c8ea87290f0634a43968711007e2afc71580ed09c207540ec84811576075c55a4041802a25bc10282250f0620343a987890f661cbc05380090a6616ac02b84df0406462411b8713014a1fe43338665085a1cf44ec879907ae104201fc01512de10c4530803f141e1354053802903fa01048cc80ec808300fc50781d515e100fe0208a9b0052005401f896e808329841a7835d151a2b0c3358041009300544b74041840e10c48a1403f86be1a34561403d8d3e091201ac4e11c1100ce2c381ea8047166c2d9869b00750086014801f80c2008c00383c307923d6401080331ee211747bb82eb0caa31bc01a8ea908d6007c77d4033804201840258007006601841e4808b0b3607d2019c02105ca008400383c91eb200f46bf806107863d9402d8ea902fa261c0a885808043001c1e48f590046018472d8cdb08c6300c7bb401f9eca03247ac40078046008472d8033000e007c7bb8463077a3d6200fc03d1afe3dcc7548e5b00c2318c3a285eb077a3d6403d8cdb0cae40e400f4033804200cc0208e5b00463ddc01f814680830b9c019cf731d52150401e8d7f1eca318c24b873e80433dcc0118061086a00f46bf8119021e0b9475480310a820b747a580491eb20ef47b2802f1eee11a412987d308d611d423b84810912121c16c87f10042205c18689e1039500be320903c8047008c72d80411ee600cc01782db077a0bac7a580771eee0b54320819d0bc23d0a017c0231cb6010401980511ee601840878ea9005e3d2c0278f7704a611d423b8489090e0b6418680950269013e2a08061007a35fc0d986410e861cfc40088052486053c7a181371ec900ce7b9803d006501060118e5b07920b947ac8ea900de493c7bb402f80460b7472d4023807a35fc01181571e960b6c0178ea9079202da01ac56d045a17ac2e3855100c607e4125402f807a35fc01181571e9605540a98061086a323c7b982db1d52013c01787191eca01dc63180f10c2e1cf437c9259066e48a406187db0fbe1c44020803501d900be1de80e48047018401e8d7f005e008c38c812302063d0c2258489138100fe7bb803d077a0b6c1e48f4b1ee6190401f40238046013e3c98743007a35fc754808318c6013a041c2171eb1008e3c98709007a35fc01782e71eee008c1de82db1eca2b2c7a5402380463d62030cf6f007a35fc0308f770bbe020c75480310a96021c72d810508b6022439e87450e861f1438d8801087e049430484930336132c34184ef1ee102260438e5b01063aa403087f91eed021e16e80610106021c7b98f771d52152c01e8d7f1e9601240d98f590e7e20140a7808c810f3dbc0308f7701060f247ac8457249e3aa2041c7a500c2001c1e4809a800f00f47b99077000d01867b7806101060ba472d845920ee3d62041c08305d2396a041c03d1afe3aa401882df1e9604640ab808907923dcc25a87450e1631cc046406180c2396c3bb806f9eb21adc1758ea880c3) (ReplayFast.packedGroup 4 0xef4021802501b1001e00a800b001a16c437285af077a001c2df83c5008601b45ed817a800f0ef40068007078a010a003c5af0dca16c400a800b17b6434c04285c1160d001601a83d0800341dc00283c9002a002c92883bd0052472c0e68001033d00160068067077a0f2c002800f096e435c02983c90056001c058801700260fac00c400f8022003a00cc05d1b2d004600283cb0e060ef4033800d20ee0f2469b80110802005e6a48d391a7a35140178d3e8023019c83b83c90ab243dc0028007007d003e00283cb00ce367c6a083f500263652002d077079200141e58703077a019c0088019001e005c2008eeb005a3bb200bcee11dca390476f8641002e118437d400f801a019c1de8703079600141e48011003212dc00d8007001d006669b8dd51b9a36d46ec880f0031006e25b8067000a00441e4870307d6004c76c80070071004e2ac8022802300346e48ebb08020fac75e8eb90d4601d2007cee11dca3b7475d801b1c8100161198005079200040034005800a1c0c1de85590792003c0118010801f08cc00283c90ab243dc0078067007a156438286f523f5004600a8a5912ba0044216858f14ad00467f38fe108b63a12002c2330af200040038703077a019c00680150a8200c40098011000a00dc7ca80e71c0218140cd80ac800b)) (q (ReplayFast.packedGroup 2 0x1c0148032800f000c2df858f0122176437280248007008400680070e2a002c1e283bd008601b42a983c3001e13c440d8829003a434c23d85b51076005413189d30012182c001805f0101003e003881b001a002c38a83c5077a010c0368829003a154c41d80150042098c4e9800900d5002e1e28007001a) (ReplayFast.packedGroup 0 0x1385d50002001c2e680030009001e0038021002a00246b381588013))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28440 : (runProg 6 (evenMask 217) (s28440,get4 s28440 0) p28440).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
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
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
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
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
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
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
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
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4001 := (m.poolC true [7, 28] [16] 0 0 (by decide))
  have Z4003 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [30] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6013 := (m.poolC false [3, 45] [30] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h20 h38 h84 h86 h88 h90 h94 h100 h102 h104 h106 h108 h120
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u30 := (R u94 Z1500 94)
  have u36 := (R u100 Z1818 100)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u56 := (R u120 Z2859 120)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s28440 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3774,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u15 Z764 15),(R (R Z5060 u20 20) u84 84),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u38 Z1939 38),Z6103,(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨Z2977,Z6973,Z2977,Z2977⟩⟩,⟨⟨(R u100 Z174 100),Z4130,(R u100 Z174 100),(R u100 Z174 100)⟩,⟨Z1088,(R (R Z5245 u20 20) u84 84),Z1088,Z1088⟩,⟨(R u108 (R u100 Z2273 100) 108),Z6334,(R u108 (R u100 Z2273 100) 108),(R u108 (R u100 Z2273 100) 108)⟩,⟨Z3175,Z7151,Z3175,Z3175⟩⟩,⟨⟨(R u1 Z411 1),Z4500,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1376,Z5432,Z1376,Z1376⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6627,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3326,(R Z7336 u104 104),Z3326,Z3326⟩⟩,⟨⟨(R u15 Z622 15),(R Z4806 u106 106),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u94 Z1644 94),(R Z5839 u106 106),(R u94 Z1644 94),(R u94 Z1644 94)⟩,⟨(R (R (R Z2672 u20 20) u36 36) u56 56),(R Z6802 u88 88),(R (R (R Z2672 u20 20) u36 36) u56 56),(R (R (R Z2672 u20 20) u36 36) u56 56)⟩,⟨Z3613,(R Z7563 u88 88),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3860,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z811,Z5089,Z811,Z811⟩,⟨(R Z2024 u104 104),Z6155,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u63 Z3024 63),Z7010,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4204 u20 20) u84 84),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1180 u88 88),(R (R Z5288 u20 20) u84 84),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2326,(R Z6395 u88 88),Z2326,Z2326⟩,⟨(R u94 Z3222 94),Z7201,(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩,⟨⟨Z481,Z4634,Z481,Z481⟩,⟨(R u90 Z1421 90),Z5463,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u113 Z2527 113),Z6691,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3433,(R Z7410 u88 88),Z3433,Z3433⟩⟩,⟨⟨Z689,(R Z4888 u106 106),Z689,Z689⟩,⟨(R u100 Z1754 100),Z5907,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u113 Z2739 113),(R Z6867 u104 104),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3649,(R Z7670 u104 104),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z3907 u20 20) u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z917,(R Z5177 u106 106),Z917,Z917⟩,⟨Z2109,Z6202,Z2109,Z2109⟩,⟨Z3086,(R Z7046 u104 104),Z3086,Z3086⟩⟩,⟨⟨(R u15 Z308 15),(R Z4268 u86 86),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u90 Z1265 90),(R (R Z5309 u20 20) u84 84),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R u38 Z2353 38),Z6535,(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨(R u127 Z3251 127),Z7237,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z539 79),Z4708,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u94 Z1478 94),Z5602,(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R u49 Z2545 49),(R Z6724 u104 104),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3491,Z7488,Z3491,Z3491⟩⟩,⟨⟨(R u94 Z714 94),(R (R (R Z4930 u20 20) u84 84) u106 106),(R u94 Z714 94),(R u94 Z714 94)⟩,⟨(R u100 Z1848 100),(R Z6003 u104 104),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u127 (R u120 Z2841 120) 127),Z6899,(R u127 (R u120 Z2841 120) 127),(R u127 (R u120 Z2841 120) 127)⟩,⟨Z3694,Z7764,Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4044,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1037,(R (R (R Z5206 u20 20) u84 84) u86 86),Z1037,Z1037⟩,⟨Z2155,Z6246,Z2155,Z2155⟩,⟨Z3119,(R Z7094 u88 88),Z3119,Z3119⟩⟩,⟨⟨Z365,Z4356,Z365,Z365⟩,⟨(R u90 Z1329 90),(R (R Z5366 u86 86) u106 106),(R u90 Z1329 90),(R u90 Z1329 90)⟩,⟨Z2377,(R Z6575 u104 104),Z2377,Z2377⟩,⟨(R u63 Z3274 63),(R Z7275 u104 104),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u108 Z595 108),(R (R Z4771 u20 20) u84 84),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u94 (R Z1550 u86 86) 94),(R Z5737 u106 106),(R u94 (R Z1550 u86 86) 94),(R u94 (R Z1550 u86 86) 94)⟩,⟨(R u49 Z2597 49),Z6746,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3547,(R Z7529 u88 88),Z3547,Z3547⟩⟩,⟨⟨(R u79 Z743 79),(R Z4959 u106 106),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1920 u102 102),Z6063,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u49 Z2921 49),Z6933,(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3733,(R Z7820 u104 104),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3800,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u15 Z768 15),(R (R (R Z5066 u20 20) u84 84) u106 106),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u38 Z1943 38),Z6118,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R Z2990 u26 26),Z6980,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u100 Z185 100),Z4160,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨(R Z1100 u30 30),(R (R (R Z5251 u20 20) u84 84) u106 106),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u108 (R u100 Z2277 100) 108),(R Z6354 u88 88),(R u108 (R u100 Z2277 100) 108),(R u108 (R u100 Z2277 100) 108)⟩,⟨Z3198,Z7159,Z3198,Z3198⟩⟩,⟨⟨(R u1 Z426 1),(R Z4526 u106 106),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1388,Z5443,Z1388,Z1388⟩,⟨(R Z2477 u44 44),(R Z6640 u104 104),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3355,(R Z7380 u104 104),Z3355,Z3355⟩⟩,⟨⟨(R u79 Z645 79),Z4837,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5848 u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u120 Z2684 120),Z6840,(R u120 Z2684 120),(R u120 Z2684 120)⟩,⟨Z3618,(R Z7645 u104 104),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3866,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z5095 u106 106),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2029,Z6163,Z2029,Z2029⟩,⟨(R u127 Z3049 127),(R Z7016 u104 104),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u38 Z262 38),(R (R Z4212 u20 20) u84 84),(R u38 Z262 38),(R u38 Z262 38)⟩,⟨Z1190,(R (R (R Z5293 u20 20) u84 84) u106 106),Z1190,Z1190⟩,⟨Z2330,Z6418,Z2330,Z2330⟩,⟨(R u63 Z3233 63),(R (R Z7208 u88 88) u104 104),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u90 Z488 90),(R Z4652 u106 106),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1427,(R Z5488 u106 106),Z1427,Z1427⟩,⟨(R u113 Z2531 113),Z6698,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3452,Z7433,Z3452,Z3452⟩⟩,⟨⟨(R Z695 u30 30),(R (R Z4904 u20 20) u84 84),(R Z695 u30 30),(R Z695 u30 30)⟩,⟨(R Z1786 u36 36),Z5947,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2753,Z6878,Z2753,Z2753⟩,⟨Z3665,Z7735,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z3984 u20 20) u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z939 u20 20),Z5183,(R Z939 u20 20),(R Z939 u20 20)⟩,⟨(R Z2131 u106 106),Z6210,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R Z3096 u44 44),Z7052,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4286 u86 86) u106 106),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1287,(R (R Z5320 u86 86) u106 106),Z1287,Z1287⟩,⟨(R u38 Z2357 38),(R Z6543 u104 104),(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R u127 Z3256 127),Z7253,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4732,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1491,Z5638,Z1491,Z1491⟩,⟨(R u49 Z2549 49),Z6730,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3498,(R Z7504 u88 88),Z3498,Z3498⟩⟩,⟨⟨Z719,(R (R Z4935 u20 20) u84 84),Z719,Z719⟩,⟨(R u108 (R u100 Z1858 100) 108),Z6023,(R u108 (R u100 Z1858 100) 108),(R u108 (R u100 Z1858 100) 108)⟩,⟨(R u127 Z2850 127),Z6905,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3701,Z7768,Z3701,Z3701⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4072,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1064,(R (R Z5211 u20 20) u84 84),Z1064,Z1064⟩,⟨(R Z2160 u44 44),(R Z6266 u104 104),(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R u63 Z3127 63),Z7112,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z372,(R Z4444 u106 106),Z372,Z372⟩,⟨(R u94 (R u90 Z1333 90) 94),(R Z5372 u86 86),(R u94 (R u90 Z1333 90) 94),(R u94 (R u90 Z1333 90) 94)⟩,⟨(R (R Z2395 u102 102) u106 106),Z6595,(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,⟨(R u127 Z3294 127),Z7282,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u108 Z604 108),(R (R (R Z4777 u20 20) u84 84) u106 106),(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5749,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2621 113),(R Z6757 u104 104),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3560,(R (R Z7539 u88 88) u104 104),Z3560,Z3560⟩⟩,⟨⟨(R u79 Z748 79),Z5011,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u38 Z1927 38),Z6072,(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R u113 Z2943 113),Z6943,(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3741,Z7839,Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3842,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u79 Z788 79),(R (R Z5072 u20 20) u84 84),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u38 Z1949 38),Z6134,(R u38 Z1949 38),(R u38 Z1949 38)⟩,⟨(R u90 Z2998 90),(R Z6994 u104 104),(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R u65 Z221 65),Z4176,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1141,(R (R Z5260 u20 20) u84 84),Z1141,Z1141⟩,⟨(R u108 (R Z2291 u106 106) 108),(R (R Z6374 u88 88) u104 104),(R u108 (R Z2291 u106 106) 108),(R u108 (R Z2291 u106 106) 108)⟩,⟨(R Z3203 u30 30),(R Z7188 u88 88),(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨(R u65 Z447 65),Z4534,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1393,Z5452,Z1393,Z1393⟩,⟨(R u108 Z2493 108),(R Z6651 u104 104),(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨Z3395,(R Z7398 u88 88),Z3395,Z3395⟩⟩,⟨⟨(R u79 Z656 79),Z4853,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5858,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2706 49),Z6852,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3633,Z7651,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3875,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z5101,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u38 Z2045 38),Z6174,(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨(R u127 Z3057 127),(R Z7021 u104 104),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z284,(R (R Z4232 u20 20) u84 84),Z284,Z284⟩,⟨Z1235,(R (R Z5298 u20 20) u84 84),Z1235,Z1235⟩,⟨Z2344,Z6442,Z2344,Z2344⟩,⟨(R u63 Z3238 63),(R Z7214 u88 88),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u90 Z499 90),(R Z4668 u106 106),(R u90 Z499 90),(R u90 Z499 90)⟩,⟨Z1439,Z5498,Z1439,Z1439⟩,⟨(R u113 Z2535 113),Z6707,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3458,Z7452,Z3458,Z3458⟩⟩,⟨⟨(R u94 Z705 94),Z4915,(R u94 Z705 94),(R u94 Z705 94)⟩,⟨(R u100 Z1796 100),Z5959,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u120 Z2790 120),Z6882,(R u120 Z2790 120),(R u120 Z2790 120)⟩,⟨Z3675,Z7742,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4001,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z961,(R (R (R Z5195 u20 20) u84 84) u86 86),Z961,Z961⟩,⟨Z2141,Z6223,Z2141,Z2141⟩,⟨Z3106,(R Z7068 u88 88),Z3106,Z3106⟩⟩,⟨⟨(R u79 Z335 79),(R Z4300 u86 86),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u94 (R u90 Z1320 90) 94),(R Z5340 u86 86),(R u94 (R u90 Z1320 90) 94),(R u94 (R u90 Z1320 90) 94)⟩,⟨Z2361,Z6555,Z2361,Z2361⟩,⟨(R u127 Z3261 127),(R Z7258 u104 104),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z565,Z4745,Z565,Z565⟩,⟨(R u94 Z1530 94),Z5694,(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨(R u113 Z2569 113),Z6736,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3517,(R Z7509 u88 88),Z3517,Z3517⟩⟩,⟨⟨(R u15 Z730 15),(R Z4941 u86 86),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R (R u100 Z1867 100) u104 104),Z6031,(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,⟨(R u120 (R Z2906 u104 104) 120),(R Z6910 u104 104),(R u120 (R Z2906 u104 104) 120),(R u120 (R Z2906 u104 104) 120)⟩,⟨Z3708,(R Z7799 u104 104),Z3708,Z3708⟩⟩⟩,⟨⟨⟨Z141,Z4098,Z141,Z141⟩,⟨(R Z1074 u86 86),(R (R Z5218 u20 20) u84 84),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R Z2214 u44 44),Z6286,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3152 127),Z7129,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z390,Z4456,Z390,Z390⟩,⟨Z1343,(R (R Z5397 u86 86) u106 106),Z1343,Z1343⟩,⟨(R (R Z2400 u102 102) u106 106),Z6607,(R (R Z2400 u102 102) u106 106),(R (R Z2400 u102 102) u106 106)⟩,⟨(R u127 (R u120 Z3298 120) 127),Z7291,(R u127 (R u120 Z3298 120) 127),(R u127 (R u120 Z3298 120) 127)⟩⟩,⟨⟨(R u108 Z609 108),(R (R Z4783 u20 20) u84 84),(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5823,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2633 113),(R Z6779 u88 88),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3578,(R (R Z7548 u88 88) u104 104),Z3578,Z3578⟩⟩,⟨⟨(R u79 Z754 79),(R Z5038 u106 106),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u38 Z1931 38),Z6087,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u113 Z2953 113),(R Z6949 u88 88),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3849,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u79 Z792 79),(R Z5080 u86 86),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z2001,(R Z6143 u104 104),Z2001,Z2001⟩,⟨(R u90 Z3009 90),Z7000,(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R u65 Z232 65),(R (R (R Z4192 u20 20) u84 84) u86 86),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1168,(R (R Z5264 u20 20) u84 84),Z1168,Z1168⟩,⟨Z2317,(R Z6387 u88 88),Z2317,Z2317⟩,⟨Z3215,(R Z7195 u104 104),Z3215,Z3215⟩⟩,⟨⟨Z459,Z4552,Z459,Z459⟩,⟨Z1404,Z5458,Z1404,Z1404⟩,⟨(R u49 Z2515 49),Z6667,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3417,(R Z7405 u88 88),Z3417,Z3417⟩⟩,⟨⟨(R u79 Z660 79),Z4881,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1712,Z5879,Z1712,Z1712⟩,⟨(R u113 Z2731 113),Z6861,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3642,Z7659,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3880,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z887 u20 20),Z5144,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z2104,Z6186,Z2104,Z2104⟩,⟨Z3068,Z7038,Z3068,Z3068⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),(R (R Z4248 u20 20) u84 84),(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨(R Z1259 u26 26),(R (R Z5303 u20 20) u84 84),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2349,Z6470,Z2349,Z2349⟩,⟨(R u63 Z3247 63),Z7230,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z518 15),Z4688,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1465,Z5508,Z1465,Z1465⟩,⟨Z2541,Z6714,Z2541,Z2541⟩,⟨Z3465,(R Z7471 u104 104),Z3465,Z3465⟩⟩,⟨⟨Z710,(R (R Z4924 u20 20) u84 84),Z710,Z710⟩,⟨Z1808,(R Z5974 u88 88),Z1808,Z1808⟩,⟨(R u63 Z2826 63),Z6889,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3684,(R Z7750 u104 104),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4024 u106 106),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z967 u84 84),(R (R (R (R Z5201 u20 20) u84 84) u86 86) u106 106),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2145,Z6231,Z2145,Z2145⟩,⟨(R u108 Z3114 108),(R Z7085 u88 88),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u79 Z344 79),Z4328,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u90 Z1324 90),(R Z5351 u86 86),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R u38 Z2365 38),Z6563,(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨(R u63 Z3267 63),Z7269,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R Z587 u44 44),Z4757,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u94 (R u90 Z1538 90) 94),(R Z5732 u106 106),(R u94 (R u90 Z1538 90) 94),(R u94 (R u90 Z1538 90) 94)⟩,⟨(R u113 Z2573 113),(R Z6741 u104 104),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3533,(R (R Z7524 u88 88) u104 104),Z3533,Z3533⟩⟩,⟨⟨(R u15 Z735 15),Z4953,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1911,(R Z6046 u88 88),Z1911,Z1911⟩,⟨(R u120 (R (R Z2910 u88 88) u104 104) 120),Z6916,(R u120 (R (R Z2910 u88 88) u104 104) 120),(R u120 (R (R Z2910 u88 88) u104 104) 120)⟩,⟨Z3719,Z7807,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z4116,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨Z1080,(R (R Z5236 u20 20) u84 84),Z1080,Z1080⟩,⟨(R u108 Z2223 108),Z6302,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u127 Z3163 127),Z7144,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z4484,(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨Z1366,(R Z5413 u86 86),Z1366,Z1366⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6622,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3318,(R Z7310 u88 88),Z3318,Z3318⟩⟩,⟨⟨Z618,(R Z4797 u86 86),Z618,Z618⟩,⟨(R Z1627 u30 30),Z5828,(R Z1627 u30 30),(R Z1627 u30 30)⟩,⟨Z2647,(R Z6793 u88 88),Z2647,Z2647⟩,⟨Z3589,(R Z7553 u88 88),Z3589,Z3589⟩⟩,⟨⟨(R u15 Z760 15),Z5046,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u38 Z1935 38),Z6096,(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨Z2961,(R Z6956 u88 88),Z2961,Z2961⟩,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3793,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u15 Z765 15),(R (R Z5061 u20 20) u84 84),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u38 Z1940 38),Z6106,(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨Z2979,Z6974,Z2979,Z2979⟩⟩,⟨⟨Z178,Z4132,Z178,Z178⟩,⟨Z1089,(R (R Z5246 u20 20) u84 84),Z1089,Z1089⟩,⟨(R u108 Z2274 108),Z6335,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3177,(R Z7154 u104 104),Z3177,Z3177⟩⟩,⟨⟨(R u1 Z414 1),Z4508,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1377,(R Z5436 u106 106),Z1377,Z1377⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6630 u104 104),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3328,Z7354,Z3328,Z3328⟩⟩,⟨⟨(R u15 Z630 15),Z4809,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u94 Z1645 94),(R Z5841 u106 106),(R u94 Z1645 94),(R u94 Z1645 94)⟩,⟨(R (R (R Z2673 u20 20) u36 36) u56 56),(R Z6804 u88 88),(R (R (R Z2673 u20 20) u36 36) u56 56),(R (R (R Z2673 u20 20) u36 36) u56 56)⟩,⟨Z3615,Z7629,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3861,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u49 (R u1 Z821 1) 49),Z5090,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z2025 u104 104),Z6158,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u63 Z3025 63),Z7012,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z247,(R (R Z4206 u20 20) u84 84),Z247,Z247⟩,⟨Z1181,(R (R Z5290 u20 20) u84 84),Z1181,Z1181⟩,⟨Z2327,(R Z6398 u88 88),Z2327,Z2327⟩,⟨(R u94 Z3223 94),(R Z7203 u88 88),(R u94 Z3223 94),(R u94 Z3223 94)⟩⟩,⟨⟨(R Z483 u26 26),Z4636,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R u90 Z1423 90),(R Z5481 u106 106),(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨(R u113 Z2528 113),Z6694,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3434,Z7424,Z3434,Z3434⟩⟩,⟨⟨(R Z692 u30 30),Z4890,(R Z692 u30 30),(R Z692 u30 30)⟩,⟨(R (R Z1763 u102 102) u106 106),Z5915,(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R u113 Z2743 113),(R Z6868 u104 104),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3651,(R Z7671 u104 104),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3959,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z934,Z5178,Z934,Z934⟩,⟨Z2121,Z6203,Z2121,Z2121⟩,⟨(R Z3092 u44 44),Z7047,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4270 u86 86),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u90 Z1268 90),(R (R Z5312 u20 20) u84 84),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2354,Z6538,Z2354,Z2354⟩,⟨(R u127 Z3252 127),Z7249,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z543 79),Z4714,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u94 Z1480 94),Z5628,(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R u49 Z2546 49),Z6727,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3493,(R (R Z7494 u88 88) u104 104),Z3493,Z3493⟩⟩,⟨⟨Z715,(R (R Z4931 u20 20) u84 84),Z715,Z715⟩,⟨(R u108 (R u100 Z1852 100) 108),Z6013,(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,⟨(R u127 Z2846 127),Z6900,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3696,Z7765,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4048,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1038,(R (R (R Z5207 u20 20) u84 84) u86 86),Z1038,Z1038⟩,⟨Z2156,Z6254,Z2156,Z2156⟩,⟨Z3124,Z7108,Z3124,Z3124⟩⟩,⟨⟨Z366,Z4364,Z366,Z366⟩,⟨(R u90 Z1330 90),(R Z5367 u86 86),(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨Z2378,Z6579,Z2378,Z2378⟩,⟨(R u127 Z3291 127),(R Z7276 u104 104),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u108 Z600 108),(R (R Z4772 u20 20) u84 84),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1553,Z5738,Z1553,Z1553⟩,⟨(R u49 Z2598 49),Z6747,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3550,(R Z7530 u88 88),Z3550,Z3550⟩⟩,⟨⟨(R u79 Z744 79),Z4965,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1922 u102 102),Z6066,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u49 Z2930 49),Z6934,(R u49 Z2930 49),(R u49 Z2930 49)⟩,⟨Z3735,(R Z7822 u104 104),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3813,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u79 Z785 79),(R (R Z5067 u20 20) u84 84),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u38 Z1944 38),Z6122,(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R Z2991 u26 26),Z6981,(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R Z188 u84 84),(R Z4164 u106 106),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R Z1102 u30 30),(R (R Z5254 u20 20) u84 84),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u108 (R u100 Z2285 100) 108),(R Z6362 u88 88),(R u108 (R u100 Z2285 100) 108),(R u108 (R u100 Z2285 100) 108)⟩,⟨(R Z3200 u30 30),Z7162,(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4527 u106 106),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1389,Z5446,Z1389,Z1389⟩,⟨Z2478,(R Z6643 u104 104),Z2478,Z2478⟩,⟨Z3357,(R Z7382 u104 104),Z3357,Z3357⟩⟩,⟨⟨(R u79 Z646 79),Z4838,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5853,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u120 (R u100 Z2685 100) 120),(R Z6841 u104 104),(R u120 (R u100 Z2685 100) 120),(R u120 (R u100 Z2685 100) 120)⟩,⟨Z3619,Z7646,Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z35,Z3868,Z35,Z35⟩,⟨(R u113 (R u65 Z847 65) 113),Z5097,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u38 Z2032 38),Z6166,(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨(R u127 Z3050 127),(R Z7018 u104 104),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u38 Z263 38),(R (R Z4224 u20 20) u84 84),(R u38 Z263 38),(R u38 Z263 38)⟩,⟨Z1196,(R (R (R Z5294 u20 20) u84 84) u106 106),Z1196,Z1196⟩,⟨Z2338,(R Z6422 u104 104),Z2338,Z2338⟩,⟨(R u63 Z3234 63),(R Z7211 u88 88),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u90 Z491 90),(R Z4656 u106 106),(R u90 Z491 90),(R u90 Z491 90)⟩,⟨(R u90 Z1432 90),(R Z5489 u106 106),(R u90 Z1432 90),(R u90 Z1432 90)⟩,⟨(R u113 Z2532 113),Z6699,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3454,(R Z7446 u104 104),Z3454,Z3454⟩⟩,⟨⟨(R Z696 u30 30),(R Z4905 u86 86),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R Z1787 u36 36),Z5954,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u38 Z2773 38),Z6879,(R u38 Z2773 38),(R u38 Z2773 38)⟩,⟨Z3670,Z7737,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3986 u86 86),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z940 u20 20),Z5186,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z2133 u106 106),Z6211,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R Z3097 u44 44),Z7058,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z4288 u86 86) u106 106),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u94 (R u90 Z1315 90) 94),(R Z5322 u86 86),(R u94 (R u90 Z1315 90) 94),(R u94 (R u90 Z1315 90) 94)⟩,⟨Z2358,(R Z6544 u104 104),Z2358,Z2358⟩,⟨(R u127 Z3257 127),Z7254,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4734 u20 20) u84 84),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1499,Z5639,Z1499,Z1499⟩,⟨(R u49 Z2550 49),Z6731,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3500,(R (R Z7505 u88 88) u104 104),Z3500,Z3500⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z4936 u20 20) u84 84),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u108 (R u100 Z1859 100) 108),Z6026,(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,⟨(R u127 Z2852 127),Z6907,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3703,(R Z7781 u104 104),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4076,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1070 u86 86),(R (R Z5214 u20 20) u84 84),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2189,Z6270,Z2189,Z2189⟩,⟨(R u63 Z3128 63),Z7114,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z375,Z4448,Z375,Z375⟩,⟨(R u90 Z1334 90),(R (R Z5390 u86 86) u106 106),(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨(R (R Z2396 u102 102) u106 106),Z6599,(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,⟨(R u127 (R u120 Z3295 120) 127),Z7287,(R u127 (R u120 Z3295 120) 127),(R u127 (R u120 Z3295 120) 127)⟩⟩,⟨⟨(R u108 Z606 108),(R (R Z4778 u20 20) u84 84),(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5752,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2622 113),Z6760,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3561,(R Z7542 u88 88),Z3561,Z3561⟩⟩,⟨⟨(R u79 Z749 79),Z5030,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u38 Z1928 38),(R Z6075 u104 104),(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u113 Z2946 113),Z6944,(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3756,Z7851,Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3843,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u79 Z789 79),(R Z5075 u86 86),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z1977,Z6135,Z1977,Z1977⟩,⟨Z3002,Z6995,Z3002,Z3002⟩⟩,⟨⟨(R u65 Z225 65),Z4184,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1153,(R (R (R Z5261 u20 20) u84 84) u106 106),Z1153,Z1153⟩,⟨Z2295,(R (R Z6375 u88 88) u104 104),Z2295,Z2295⟩,⟨Z3208,Z7189,Z3208,Z3208⟩⟩,⟨⟨(R u65 Z450 65),Z4536,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1394,Z5453,Z1394,Z1394⟩,⟨(R Z2504 u104 104),Z6658,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3397,(R Z7399 u88 88),Z3397,Z3397⟩⟩,⟨⟨(R u79 Z657 79),Z4855,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5859,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2707 49),Z6855,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3637,(R Z7653 u104 104),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3876,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z864,Z5140,Z864,Z864⟩,⟨(R (R Z2055 u36 36) u56 56),(R Z6178 u88 88),(R (R Z2055 u36 36) u56 56),(R (R Z2055 u36 36) u56 56)⟩,⟨(R u127 Z3061 127),Z7026,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R Z294 u86 86),(R (R Z4234 u20 20) u84 84),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1247,(R (R Z5299 u20 20) u84 84),Z1247,Z1247⟩,⟨Z2345,Z6446,Z2345,Z2345⟩,⟨(R u63 Z3239 63),Z7217,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u90 Z502 90),(R Z4672 u106 106),(R u90 Z502 90),(R u90 Z502 90)⟩,⟨(R Z1445 u84 84),Z5501,(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R u113 Z2536 113),Z6710,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3460,Z7464,Z3460,Z3460⟩⟩,⟨⟨(R u94 Z707 94),Z4917,(R u94 Z707 94),(R u94 Z707 94)⟩,⟨(R u100 Z1797 100),Z5962,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R (R Z2804 u86 86) u102 102),Z6883,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩,⟨Z3677,Z7744,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4003,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z964 u84 84),(R (R (R Z5196 u20 20) u84 84) u86 86),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2142,Z6226,Z2142,Z2142⟩,⟨(R u108 Z3109 108),Z7080,(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4306 u86 86),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u94 (R u90 Z1321 90) 94),(R Z5341 u86 86),(R u94 (R u90 Z1321 90) 94),(R u94 (R u90 Z1321 90) 94)⟩,⟨(R u38 Z2362 38),Z6556,(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨(R u127 Z3263 127),Z7261,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z567,Z4747,Z567,Z567⟩,⟨(R u94 (R u90 Z1532 90) 94),(R Z5725 u106 106),(R u94 (R u90 Z1532 90) 94),(R u94 (R u90 Z1532 90) 94)⟩,⟨(R u113 Z2570 113),Z6738,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3528,(R Z7510 u88 88),Z3528,Z3528⟩⟩,⟨⟨(R u15 Z731 15),(R Z4944 u86 86),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1871,Z6034,Z1871,Z1871⟩,⟨(R u120 (R Z2907 u88 88) 120),Z6913,(R u120 (R Z2907 u88 88) 120),(R u120 (R Z2907 u88 88) 120)⟩,⟨Z3710,(R Z7801 u104 104),Z3710,Z3710⟩⟩⟩,⟨⟨⟨Z146,Z4100,Z146,Z146⟩,⟨Z1075,(R (R Z5220 u20 20) u84 84),Z1075,Z1075⟩,⟨(R u108 Z2217 108),Z6290,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u127 Z3153 127),Z7131,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R Z400 u88 88),Z4464,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1345,(R (R Z5398 u86 86) u106 106),Z1345,Z1345⟩,⟨Z2401,Z6615,Z2401,Z2401⟩,⟨(R u127 (R u120 Z3299 120) 127),Z7292,(R u127 (R u120 Z3299 120) 127),(R u127 (R u120 Z3299 120) 127)⟩⟩,⟨⟨(R u108 Z610 108),(R Z4791 u86 86),(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5824,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2634 113),Z6785,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3579,(R (R Z7549 u88 88) u104 104),Z3579,Z3579⟩⟩,⟨⟨(R u79 Z757 79),Z5042,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u38 Z1932 38),Z6088,(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R u113 Z2955 113),(R Z6951 u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3854,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u79 Z793 79),(R (R Z5081 u86 86) u106 106),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2002,Z6146,Z2002,Z2002⟩,⟨(R Z3012 u106 106),Z7006,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4194 u20 20) u84 84),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1176 u88 88),(R (R Z5266 u20 20) u84 84),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2318,(R Z6390 u88 88),Z2318,Z2318⟩,⟨(R u94 Z3218 94),Z7198,(R u94 Z3218 94),(R u94 Z3218 94)⟩⟩,⟨⟨Z463,(R Z4624 u106 106),Z463,Z463⟩,⟨Z1413,Z5459,Z1413,Z1413⟩,⟨(R u49 Z2524 49),Z6670,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3418,(R Z7407 u88 88),Z3418,Z3418⟩⟩,⟨⟨Z671,(R Z4883 u106 106),Z671,Z671⟩,⟨(R u38 Z1729 38),Z5887,(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨(R u113 Z2732 113),Z6862,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3644,(R Z7660 u104 104),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3881,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z888 u20 20) u26 26),Z5147,(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨Z2105,Z6194,Z2105,Z2105⟩,⟨Z3071,Z7041,Z3071,Z3071⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),(R (R Z4250 u20 20) u84 84),(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨(R Z1260 u26 26),(R (R Z5305 u20 20) u84 84),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u38 Z2350 38),Z6478,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R u127 Z3248 127),(R Z7231 u104 104),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z519 15),Z4692,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R Z1469 u30 30),Z5587,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u49 Z2542 49),Z6716,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3467,(R Z7472 u104 104),Z3467,Z3467⟩⟩,⟨⟨(R u94 Z711 94),(R (R Z4925 u20 20) u84 84),(R u94 Z711 94),(R u94 Z711 94)⟩,⟨Z1817,(R Z5975 u88 88),Z1817,Z1817⟩,⟨(R u127 (R u120 Z2834 120) 127),Z6891,(R u127 (R u120 Z2834 120) 127),(R u127 (R u120 Z2834 120) 127)⟩,⟨Z3689,(R Z7752 u104 104),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4032,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z969,(R (R (R Z5202 u20 20) u84 84) u86 86),Z969,Z969⟩,⟨Z2146,Z6234,Z2146,Z2146⟩,⟨Z3115,(R (R Z7088 u88 88) u104 104),Z3115,Z3115⟩⟩,⟨⟨(R u79 Z346 79),(R Z4344 u106 106),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u94 (R u90 Z1325 90) 94),(R Z5352 u86 86),(R u94 (R u90 Z1325 90) 94),(R u94 (R u90 Z1325 90) 94)⟩,⟨(R u38 Z2366 38),Z6566,(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨(R u63 Z3268 63),Z7271,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R Z588 u44 44),(R Z4761 u106 106),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u94 (R u90 Z1539 90) 94),(R Z5733 u106 106),(R u94 (R u90 Z1539 90) 94),(R u94 (R u90 Z1539 90) 94)⟩,⟨(R u113 Z2574 113),Z6742,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3536,(R Z7525 u88 88),Z3536,Z3536⟩⟩,⟨⟨(R u15 Z737 15),Z4954,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1912,Z6050,Z1912,Z1912⟩,⟨(R u120 (R (R Z2911 u88 88) u104 104) 120),Z6917,(R u120 (R (R Z2911 u88 88) u104 104) 120),(R u120 (R (R Z2911 u88 88) u104 104) 120)⟩,⟨Z3721,Z7813,Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),(R (R Z4122 u20 20) u84 84),(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨Z1082,(R (R (R Z5240 u20 20) u84 84) u106 106),Z1082,Z1082⟩,⟨(R u108 Z2224 108),Z6310,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u127 Z3164 127),(R Z7145 u104 104),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),(R Z4488 u106 106),(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨Z1369,(R Z5414 u86 86),Z1369,Z1369⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6623,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3320,(R (R Z7313 u88 88) u104 104),Z3320,Z3320⟩⟩,⟨⟨(R u15 Z619 15),(R Z4798 u86 86),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R Z1629 u30 30),Z5833,(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R (R Z2668 u36 36) u56 56),(R Z6794 u88 88),(R (R Z2668 u36 36) u56 56),(R (R Z2668 u36 36) u56 56)⟩,⟨Z3591,(R Z7556 u88 88),Z3591,Z3591⟩⟩,⟨⟨(R u15 Z761 15),Z5047,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u38 Z1936 38),Z6098,(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨Z2965,(R Z6957 u88 88),Z2965,Z2965⟩,Z3765⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3794,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u15 Z766 15),(R (R Z5062 u20 20) u84 84),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u38 Z1941 38),Z6110,(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R Z2987 u26 26),(R Z6975 u104 104),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u100 Z180 100),Z4144,(R u100 Z180 100),(R u100 Z180 100)⟩,⟨Z1092,(R (R Z5247 u20 20) u84 84),Z1092,Z1092⟩,⟨(R u108 Z2275 108),Z6346,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z3182,(R Z7155 u104 104),Z3182,Z3182⟩⟩,⟨⟨(R u1 Z415 1),Z4512,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1381,Z5439,Z1381,Z1381⟩,⟨(R Z2475 u44 44),(R Z6631 u104 104),(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨Z3351,Z7356,Z3351,Z3351⟩⟩,⟨⟨(R u15 Z632 15),Z4811,(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R Z1657 u88 88),(R Z5843 u106 106),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u120 Z2678 120),(R Z6805 u88 88),(R u120 Z2678 120),(R u120 Z2678 120)⟩,⟨Z3616,Z7643,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3863,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z5091,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z2027 u104 104),Z6159,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u63 Z3037 63),Z7014,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u38 Z256 38),(R (R Z4208 u20 20) u84 84),(R u38 Z256 38),(R u38 Z256 38)⟩,⟨Z1184,(R (R Z5291 u20 20) u84 84),Z1184,Z1184⟩,⟨Z2328,Z6410,Z2328,Z2328⟩,⟨Z3224,(R Z7205 u88 88),Z3224,Z3224⟩⟩,⟨⟨(R Z484 u26 26),Z4644,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R u90 Z1424 90),Z5484,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u113 Z2529 113),Z6695,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3437,(R Z7427 u104 104),Z3437,Z3437⟩⟩,⟨⟨Z693,Z4897,Z693,Z693⟩,⟨Z1765,Z5931,Z1765,Z1765⟩,⟨(R u113 Z2744 113),Z6870,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3661,Z7677,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3980,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z935,Z5179,Z935,Z935⟩,⟨Z2122,(R Z6206 u104 104),Z2122,Z2122⟩,⟨(R Z3094 u44 44),Z7049,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u15 Z314 15),(R Z4271 u86 86),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1273,(R Z5314 u86 86),Z1273,Z1273⟩,⟨Z2355,Z6539,Z2355,Z2355⟩,⟨(R u127 Z3253 127),(R Z7250 u104 104),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z544 79),Z4716,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u94 Z1481 94),(R Z5634 u106 106),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u49 Z2547 49),Z6728,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3495,(R Z7502 u88 88),Z3495,Z3495⟩⟩,⟨⟨(R u94 Z716 94),(R (R Z4932 u20 20) u84 84),(R u94 Z716 94),(R u94 Z716 94)⟩,⟨(R u108 (R u100 Z1853 100) 108),Z6015,(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,⟨(R u127 Z2847 127),Z6902,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3697,Z7766,Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4054 u20 20) u84 84),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1046,(R (R Z5209 u20 20) u84 84),Z1046,Z1046⟩,⟨(R Z2158 u44 44),Z6258,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R u63 Z3125 63),Z7109,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z369,Z4428,Z369,Z369⟩,⟨(R u94 (R u90 Z1331 90) 94),(R Z5368 u86 86),(R u94 (R u90 Z1331 90) 94),(R u94 (R u90 Z1331 90) 94)⟩,⟨Z2384,Z6587,Z2384,Z2384⟩,⟨(R u127 (R u120 Z3292 120) 127),(R Z7277 u104 104),(R u127 (R u120 Z3292 120) 127),(R u127 (R u120 Z3292 120) 127)⟩⟩,⟨⟨(R u108 Z601 108),(R (R Z4773 u20 20) u84 84),(R u108 Z601 108),(R u108 Z601 108)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5739,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2607 49),Z6749,(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3553,(R (R Z7532 u88 88) u104 104),Z3553,Z3553⟩⟩,⟨⟨(R u79 Z745 79),Z4991,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u38 Z1925 38),Z6067,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u49 Z2932 49),(R Z6939 u104 104),(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3738,(R Z7828 u104 104),Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3823,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u79 Z786 79),(R (R Z5069 u20 20) u84 84),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u38 Z1945 38),Z6130,(R u38 Z1945 38),(R u38 Z1945 38)⟩,⟨Z2992,Z6992,Z2992,Z2992⟩⟩,⟨⟨(R u1 Z200 1),Z4172,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1129,(R (R Z5256 u20 20) u84 84),Z1129,Z1129⟩,⟨(R u108 (R u100 Z2286 100) 108),(R Z6363 u88 88),(R u108 (R u100 Z2286 100) 108),(R u108 (R u100 Z2286 100) 108)⟩,⟨(R Z3201 u30 30),Z7169,(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4528 u106 106),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1390,(R Z5447 u106 106),Z1390,Z1390⟩,⟨(R Z2479 u44 44),(R Z6647 u104 104),(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨Z3359,Z7387,Z3359,Z3359⟩⟩,⟨⟨(R u79 Z647 79),Z4841,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5855,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u120 (R u100 Z2690 100) 120),Z6842,(R u120 (R u100 Z2690 100) 120),(R u120 (R u100 Z2690 100) 120)⟩,⟨Z3620,Z7648,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3873,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u113 (R u65 Z853 65) 113),Z5098,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u38 Z2034 38),Z6167,(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨(R u127 Z3051 127),(R Z7019 u104 104),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u38 Z267 38),(R (R (R Z4228 u20 20) u84 84) u106 106),(R u38 Z267 38),(R u38 Z267 38)⟩,⟨(R (R Z1205 u20 20) u56 56),(R (R (R Z5296 u20 20) u84 84) u106 106),(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨Z2342,(R Z6423 u104 104),Z2342,Z2342⟩,⟨(R u63 Z3235 63),(R Z7212 u88 88),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z496,(R Z4658 u106 106),Z496,Z496⟩,⟨(R u90 Z1433 90),(R Z5490 u106 106),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u113 Z2533 113),Z6703,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3455,Z7449,Z3455,Z3455⟩⟩,⟨⟨(R Z697 u30 30),Z4906,(R Z697 u30 30),(R Z697 u30 30)⟩,⟨(R Z1788 u36 36),Z5955,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R Z2775 u56 56),Z6880,(R Z2775 u56 56),(R Z2775 u56 56)⟩,⟨Z3671,Z7740,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3988 u86 86),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z941 u20 20),Z5189,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R Z2134 u106 106),Z6218,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u108 Z3100 108),Z7062,(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4296 u86 86),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u90 Z1318 90),(R Z5323 u86 86),(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨(R u38 Z2359 38),Z6547,(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨(R u127 Z3259 127),Z7255,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4735 u86 86),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u94 (R u90 Z1527 90) 94),(R Z5656 u106 106),(R u94 (R u90 Z1527 90) 94),(R u94 (R u90 Z1527 90) 94)⟩,⟨(R u49 Z2551 49),Z6733,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3501,(R Z7506 u88 88),Z3501,Z3501⟩⟩,⟨⟨(R u15 Z727 15),(R Z4939 u86 86),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u100 Z1860 100),Z6027,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u120 Z2886 120),Z6908,(R u120 Z2886 120),(R u120 Z2886 120)⟩,⟨Z3704,Z7793,Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4080,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1071 u86 86),(R (R (R Z5215 u20 20) u84 84) u106 106),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2204,Z6278,Z2204,Z2204⟩,⟨(R u63 Z3140 63),Z7115,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z377,Z4452,Z377,Z377⟩,⟨(R u90 Z1338 90),(R Z5393 u86 86),(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨(R Z2398 u102 102),(R Z6603 u104 104),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u127 Z3296 127),Z7289,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u108 Z607 108),(R (R Z4780 u20 20) u84 84),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5817 u106 106),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2624 113),Z6762,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3572,(R Z7544 u88 88),Z3572,Z3572⟩⟩,⟨⟨(R u79 Z751 79),Z5032,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u38 Z1929 38),(R Z6076 u104 104),(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u113 Z2947 113),Z6945,(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3847,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u79 Z790 79),(R Z5076 u86 86),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z1978,Z6138,Z1978,Z1978⟩,⟨(R u90 Z3004 90),Z6997,(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R u65 Z226 65),Z4188,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1155,(R (R Z5262 u20 20) u84 84),Z1155,Z1155⟩,⟨Z2300,(R Z6378 u88 88),Z2300,Z2300⟩,⟨(R u94 Z3212 94),Z7190,(R u94 Z3212 94),(R u94 Z3212 94)⟩⟩,⟨⟨(R u65 Z452 65),Z4540,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1400,Z5456,Z1400,Z1400⟩,⟨(R u49 Z2509 49),Z6659,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3412,(R Z7401 u88 88),Z3412,Z3412⟩⟩,⟨⟨(R u79 Z658 79),Z4857,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5862,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2719 49),(R Z6856 u104 104),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3639,Z7654,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3878,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z885 u20 20) u26 26),(R Z5141 u106 106),(R (R Z885 u20 20) u26 26),(R (R Z885 u20 20) u26 26)⟩,⟨Z2083,(R Z6179 u88 88),Z2083,Z2083⟩,⟨(R u127 Z3062 127),Z7032,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R Z295 u102 102),(R (R Z4236 u20 20) u84 84),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1248,(R (R Z5301 u20 20) u84 84),Z1248,Z1248⟩,⟨Z2347,Z6454,Z2347,Z2347⟩,⟨(R u63 Z3241 63),Z7228,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R Z507 u106 106),Z4676,(R Z507 u106 106),(R Z507 u106 106)⟩,⟨Z1447,Z5504,Z1447,Z1447⟩,⟨(R u113 Z2537 113),Z6711,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3462,Z7466,Z3462,Z3462⟩⟩,⟨⟨Z708,(R (R (R Z4921 u20 20) u84 84) u86 86),Z708,Z708⟩,⟨(R u100 Z1798 100),Z5963,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨Z2806,Z6884,Z2806,Z2806⟩,⟨Z3680,Z7746,Z3680,Z3680⟩⟩⟩,⟨⟨⟨Z87,Z4004,Z87,Z87⟩,⟨(R Z965 u84 84),(R (R (R Z5197 u20 20) u84 84) u86 86),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z2143,Z6227,Z2143,Z2143⟩,⟨(R u108 Z3111 108),Z7081,(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4308 u86 86),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u90 Z1322 90),(R (R Z5345 u86 86) u106 106),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R u38 Z2363 38),Z6559,(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨Z3264,Z7263,Z3264,Z3264⟩⟩,⟨⟨Z576,(R (R Z4751 u20 20) u84 84),Z576,Z576⟩,⟨(R u94 (R u90 Z1533 90) 94),Z5726,(R u94 (R u90 Z1533 90) 94),(R u94 (R u90 Z1533 90) 94)⟩,⟨(R u113 Z2571 113),Z6739,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3530,(R Z7511 u88 88),Z3530,Z3530⟩⟩,⟨⟨(R u15 Z732 15),(R Z4948 u86 86),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u38 Z1873 38),Z6035,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u120 (R (R Z2908 u88 88) u104 104) 120),Z6914,(R u120 (R (R Z2908 u88 88) u104 104) 120),(R u120 (R (R Z2908 u88 88) u104 104) 120)⟩,⟨Z3716,(R Z7802 u104 104),Z3716,Z3716⟩⟩⟩,⟨⟨⟨Z152,Z4104,Z152,Z152⟩,⟨Z1077,(R (R Z5221 u20 20) u84 84),Z1077,Z1077⟩,⟨(R u108 Z2218 108),(R Z6294 u88 88),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u127 Z3154 127),Z7133,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R Z401 u104 104),Z4470,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1356,(R (R Z5402 u86 86) u106 106),Z1356,Z1356⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6616,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3300 127),(R Z7293 u88 88),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u108 Z611 108),(R (R Z4792 u86 86) u106 106),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1606,Z5826,Z1606,Z1606⟩,⟨(R u113 Z2635 113),Z6789,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3585,(R (R Z7550 u88 88) u104 104),Z3585,Z3585⟩⟩,⟨⟨Z758,Z5043,Z758,Z758⟩,⟨(R u38 Z1933 38),Z6091,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u113 Z2956 113),(R (R Z6952 u88 88) u104 104),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3858,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u79 Z794 79),(R Z5083 u86 86),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z2015,Z6147,Z2015,Z2015⟩,⟨Z3018,Z7008,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4196 u20 20) u84 84),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1177 u88 88),(R (R Z5267 u20 20) u84 84),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2319,(R Z6391 u88 88),Z2319,Z2319⟩,⟨Z3220,Z7199,Z3220,Z3220⟩⟩,⟨⟨Z472,Z4628,Z472,Z472⟩,⟨(R (R Z1415 u20 20) u26 26),Z5460,(R (R Z1415 u20 20) u26 26),(R (R Z1415 u20 20) u26 26)⟩,⟨(R u113 Z2525 113),Z6671,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3420,(R Z7408 u88 88),Z3420,Z3420⟩⟩,⟨⟨Z676,(R Z4884 u106 106),Z676,Z676⟩,⟨(R u38 Z1730 38),Z5891,(R u38 Z1730 38),(R u38 Z1730 38)⟩,⟨(R u113 Z2733 113),(R Z6863 u104 104),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3645,Z7665,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3882,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z889 u26 26),Z5166,(R Z889 u26 26),(R Z889 u26 26)⟩,⟨Z2107,Z6195,Z2107,Z2107⟩,⟨Z3075,Z7043,Z3075,Z3075⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),(R (R Z4252 u20 20) u84 84),(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨(R u90 Z1262 90),(R (R Z5306 u20 20) u84 84),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2351,Z6482,Z2351,Z2351⟩,⟨(R u127 Z3249 127),Z7234,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z530 15),Z4696,(R u15 Z530 15),(R u15 Z530 15)⟩,⟨(R Z1470 u30 30),(R Z5591 u106 106),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u49 Z2543 49),Z6719,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3488,(R Z7473 u104 104),Z3488,Z3488⟩⟩,⟨⟨Z712,(R (R Z4926 u20 20) u84 84),Z712,Z712⟩,⟨(R u108 (R u100 Z1846 100) 108),Z5991,(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,⟨(R u127 (R u120 Z2837 120) 127),(R Z6894 u104 104),(R u127 (R u120 Z2837 120) 127),(R u127 (R u120 Z2837 120) 127)⟩,⟨Z3690,(R Z7753 u104 104),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4034,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1023,(R (R (R Z5203 u20 20) u84 84) u86 86),Z1023,Z1023⟩,⟨Z2153,(R Z6238 u88 88),Z2153,Z2153⟩,⟨(R u108 Z3116 108),(R Z7089 u88 88),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨Z349,Z4352,Z349,Z349⟩,⟨(R u94 (R u90 Z1326 90) 94),(R (R Z5356 u86 86) u106 106),(R u94 (R u90 Z1326 90) 94),(R u94 (R u90 Z1326 90) 94)⟩,⟨Z2367,Z6567,Z2367,Z2367⟩,⟨(R u63 Z3270 63),(R Z7272 u104 104),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R Z590 u44 44),(R (R (R Z4768 u20 20) u84 84) u86 86),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u94 Z1542 94),(R Z5734 u106 106),(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨(R u113 Z2575 113),Z6744,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3545,(R Z7527 u88 88),Z3545,Z3545⟩⟩,⟨⟨(R u15 Z741 15),Z4955,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1918 u102 102),Z6054,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2912,(R Z6925 u104 104),Z2912,Z2912⟩,⟨Z3722,Z7814,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),(R (R Z4124 u20 20) u84 84),(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨Z1083,(R (R Z5241 u20 20) u84 84),Z1083,Z1083⟩,⟨Z2229,Z6311,Z2229,Z2229⟩,⟨(R u127 Z3165 127),Z7146,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),Z4496,(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨Z1371,(R Z5417 u86 86),Z1371,Z1371⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6624,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3324,(R Z7318 u88 88),Z3324,Z3324⟩⟩,⟨⟨(R u15 Z620 15),Z4800,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R Z1630 u30 30),Z5834,(R Z1630 u30 30),(R Z1630 u30 30)⟩,⟨(R (R (R Z2670 u20 20) u36 36) u56 56),(R Z6796 u88 88),(R (R (R Z2670 u20 20) u36 36) u56 56),(R (R (R Z2670 u20 20) u36 36) u56 56)⟩,⟨Z3595,(R Z7561 u88 88),Z3595,Z3595⟩⟩,⟨⟨(R u15 Z762 15),(R (R (R Z5057 u20 20) u84 84) u86 86),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u38 Z1937 38),Z6099,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨Z2968,(R Z6958 u88 88),Z2968,Z2968⟩,Z3767⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3799,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u15 Z767 15),(R (R Z5065 u20 20) u84 84),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u38 Z1942 38),(R Z6114 u88 88),(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R Z2989 u26 26),Z6978,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u100 Z182 100),Z4148,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨Z1095,(R (R Z5250 u20 20) u84 84),Z1095,Z1095⟩,⟨(R u108 (R u100 Z2276 100) 108),(R Z6350 u88 88),(R u108 (R u100 Z2276 100) 108),(R u108 (R u100 Z2276 100) 108)⟩,⟨Z3194,(R Z7157 u104 104),Z3194,Z3194⟩⟩,⟨⟨(R u1 Z420 1),Z4524,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1382,Z5442,Z1382,Z1382⟩,⟨(R Z2476 u44 44),(R Z6639 u104 104),(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨Z3352,Z7361,Z3352,Z3352⟩⟩,⟨⟨(R u15 Z634 15),Z4826,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1659,(R Z5846 u106 106),Z1659,Z1659⟩,⟨(R u120 (R u100 Z2679 100) 120),(R Z6822 u104 104),(R u120 (R u100 Z2679 100) 120),(R u120 (R u100 Z2679 100) 120)⟩,⟨Z3617,Z7644,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3864,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z5094,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z2028 u104 104),Z6162,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u127 Z3045 127),Z7015,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z261,(R (R Z4210 u20 20) u84 84),Z261,Z261⟩,⟨Z1185,(R (R (R Z5292 u20 20) u84 84) u106 106),Z1185,Z1185⟩,⟨Z2329,Z6411,Z2329,Z2329⟩,⟨(R u63 Z3232 63),(R Z7207 u88 88),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z486,Z4648,Z486,Z486⟩,⟨Z1426,Z5486,Z1426,Z1426⟩,⟨(R u113 Z2530 113),Z6696,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3451,Z7432,Z3451,Z3451⟩⟩,⟨⟨(R Z694 u30 30),Z4899,(R Z694 u30 30),(R Z694 u30 30)⟩,⟨Z1782,Z5939,Z1782,Z1782⟩,⟨(R u113 Z2745 113),Z6873,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3663,Z7683,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z3982 u20 20) u84 84),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z938 u20 20),Z5181,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z2130 u106 106),(R Z6207 u104 104),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R Z3095 u44 44),Z7051,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u15 Z317 15),(R Z4272 u86 86),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1280,(R Z5316 u86 86),Z1280,Z1280⟩,⟨(R u38 Z2356 38),Z6540,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R u127 Z3254 127),Z7251,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z545 79),Z4720,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u94 Z1482 94),(R Z5636 u106 106),(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R u49 Z2548 49),Z6729,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3496,(R Z7503 u88 88),Z3496,Z3496⟩⟩,⟨⟨(R u94 Z717 94),(R (R Z4933 u20 20) u84 84),(R u94 Z717 94),(R u94 Z717 94)⟩,⟨(R u100 Z1854 100),Z6019,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u127 Z2849 127),(R Z6903 u88 88),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3699,Z7767,Z3699,Z3699⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4056 u20 20) u84 84),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1063,(R (R Z5210 u20 20) u84 84),Z1063,Z1063⟩,⟨(R Z2159 u44 44),Z6262,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u63 Z3126 63),(R Z7111 u104 104),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z371,Z4440,Z371,Z371⟩,⟨(R u94 (R u90 Z1332 90) 94),(R Z5371 u86 86),(R u94 (R u90 Z1332 90) 94),(R u94 (R u90 Z1332 90) 94)⟩,⟨Z2390,Z6591,Z2390,Z2390⟩,⟨(R u127 Z3293 127),Z7279,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z602,(R (R Z4776 u20 20) u84 84),Z602,Z602⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5748,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2610 49),Z6756,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3555,(R Z7535 u88 88),Z3555,Z3555⟩⟩,⟨⟨(R u79 Z747 79),Z5008,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u38 Z1926 38),Z6071,(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨(R u113 Z2940 113),Z6942,(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3739,(R Z7831 u104 104),Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3830,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u79 Z787 79),(R (R Z5071 u20 20) u84 84),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u38 Z1948 38),Z6131,(R u38 Z1948 38),(R u38 Z1948 38)⟩,⟨(R u90 Z2995 90),Z6993,(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R u1 Z213 1),Z4174,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1130,(R (R Z5257 u20 20) u84 84),Z1130,Z1130⟩,⟨(R u108 (R u100 Z2288 100) 108),(R (R Z6373 u88 88) u104 104),(R u108 (R u100 Z2288 100) 108),(R u108 (R u100 Z2288 100) 108)⟩,⟨(R Z3202 u30 30),Z7171,(R Z3202 u30 30),(R Z3202 u30 30)⟩⟩,⟨⟨(R u65 Z441 65),Z4532,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1392,Z5450,Z1392,Z1392⟩,⟨(R u108 Z2492 108),(R Z6648 u104 104),(R u108 Z2492 108),(R u108 Z2492 108)⟩,⟨Z3392,Z7394,Z3392,Z3392⟩⟩,⟨⟨(R u79 Z648 79),(R Z4852 u106 106),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5856,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2700,Z6847,Z2700,Z2700⟩,⟨Z3632,Z7650,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3874,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z5100,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2039,Z6170,Z2039,Z2039⟩,⟨(R u127 Z3056 127),(R Z7020 u104 104),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z275,(R (R Z4230 u20 20) u84 84),Z275,Z275⟩,⟨(R (R Z1207 u20 20) u56 56),(R (R (R Z5297 u20 20) u84 84) u106 106),(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨Z2343,Z6434,Z2343,Z2343⟩,⟨(R u63 Z3237 63),(R Z7213 u88 88),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u90 Z497 90),(R Z4660 u106 106),(R u90 Z497 90),(R u90 Z497 90)⟩,⟨(R u90 Z1436 90),(R Z5492 u106 106),(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨(R u113 Z2534 113),Z6706,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3456,Z7451,Z3456,Z3456⟩⟩,⟨⟨Z704,Z4910,Z704,Z704⟩,⟨(R Z1789 u36 36),Z5957,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u120 Z2781 120),Z6881,(R u120 Z2781 120),(R u120 Z2781 120)⟩,⟨Z3672,(R Z7741 u104 104),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3992,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z960,(R (R (R Z5193 u20 20) u84 84) u86 86),Z960,Z960⟩,⟨Z2135,Z6219,Z2135,Z2135⟩,⟨(R u108 Z3105 108),Z7067,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4298 u86 86),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u94 (R u90 Z1319 90) 94),(R Z5326 u86 86),(R u94 (R u90 Z1319 90) 94),(R u94 (R u90 Z1319 90) 94)⟩,⟨Z2360,Z6554,Z2360,Z2360⟩,⟨(R u127 Z3260 127),Z7256,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z562,Z4740,Z562,Z562⟩,⟨(R u94 Z1529 94),Z5661,(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨(R u113 Z2568 113),(R Z6734 u88 88),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3505,(R Z7508 u88 88),Z3505,Z3505⟩⟩,⟨⟨(R u15 Z728 15),(R Z4940 u86 86),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u108 (R u100 Z1864 100) 108),Z6030,(R u108 (R u100 Z1864 100) 108),(R u108 (R u100 Z1864 100) 108)⟩,⟨(R u120 Z2896 120),Z6909,(R u120 Z2896 120),(R u120 Z2896 120)⟩,⟨Z3706,(R Z7797 u104 104),Z3706,Z3706⟩⟩⟩,⟨⟨⟨Z139,Z4092,Z139,Z139⟩,⟨(R Z1072 u86 86),(R (R Z5216 u20 20) u84 84),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R Z2212 u44 44),Z6282,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3151 127),Z7117,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z380,Z4454,Z380,Z380⟩,⟨Z1341,(R Z5395 u86 86),Z1341,Z1341⟩,⟨(R (R Z2399 u102 102) u106 106),(R Z6604 u104 104),(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨(R u127 Z3297 127),Z7290,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨Z608,(R (R Z4782 u20 20) u84 84),Z608,Z608⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5819 u106 106),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2632 113),Z6763,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3575,(R (R Z7546 u88 88) u104 104),Z3575,Z3575⟩⟩,⟨⟨(R u79 Z752 79),(R Z5036 u106 106),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u38 Z1930 38),Z6079,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u113 Z2952 113),(R Z6947 u88 88),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3848,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u79 Z791 79),(R Z5077 u86 86),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1989,Z6139,Z1989,Z1989⟩,⟨(R u90 Z3006 90),Z6999,(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R u65 Z227 65),(R (R (R Z4190 u20 20) u84 84) u86 86),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1167,(R (R Z5263 u20 20) u84 84),Z1167,Z1167⟩,⟨Z2312,(R Z6386 u88 88),Z2312,Z2312⟩,⟨Z3214,Z7192,Z3214,Z3214⟩⟩,⟨⟨Z455,Z4548,Z455,Z455⟩,⟨Z1401,(R Z5457 u106 106),Z1401,Z1401⟩,⟨(R u49 Z2511 49),Z6663,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3413,(R (R Z7404 u88 88) u104 104),Z3413,Z3413⟩⟩,⟨⟨(R u79 Z659 79),(R Z4876 u106 106),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5865,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2727 113),Z6857,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3641,Z7658,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3879,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z886 u20 20) u26 26),Z5142,(R (R Z886 u20 20) u26 26),(R (R Z886 u20 20) u26 26)⟩,⟨Z2084,Z6182,Z2084,Z2084⟩,⟨(R u127 Z3063 127),Z7036,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),(R (R Z4240 u20 20) u84 84),(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨(R Z1257 u26 26),(R (R Z5302 u20 20) u84 84),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨Z2348,(R Z6467 u104 104),Z2348,Z2348⟩,⟨(R u63 Z3242 63),Z7229,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z512,Z4680,Z512,Z512⟩,⟨Z1464,Z5505,Z1464,Z1464⟩,⟨(R u113 Z2540 113),Z6713,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3463,(R Z7470 u104 104),Z3463,Z3463⟩⟩,⟨⟨(R u94 Z709 94),(R (R Z4922 u20 20) u84 84),(R u94 Z709 94),(R u94 Z709 94)⟩,⟨(R u100 Z1799 100),Z5966,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u63 Z2824 63),Z6886,(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3682,Z7747,Z3682,Z3682⟩⟩⟩,⟨⟨⟨Z88,Z4008,Z88,Z88⟩,⟨(R Z966 u84 84),(R (R (R Z5200 u20 20) u84 84) u86 86),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2144,Z6230,Z2144,Z2144⟩,⟨(R u108 Z3113 108),(R Z7083 u88 88),(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R u79 Z343 79),Z4326,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u90 Z1323 90),(R Z5350 u86 86),(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨Z2364,Z6562,Z2364,Z2364⟩,⟨(R u63 Z3265 63),Z7266,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z579,Z4753,Z579,Z579⟩,⟨(R u94 Z1536 94),Z5728,(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u113 Z2572 113),Z6740,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3531,(R Z7523 u88 88),Z3531,Z3531⟩⟩,⟨⟨(R u15 Z734 15),(R Z4950 u86 86),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1897,Z6038,Z1897,Z1897⟩,⟨(R u120 (R (R Z2909 u88 88) u104 104) 120),Z6915,(R u120 (R (R Z2909 u88 88) u104 104) 120),(R u120 (R (R Z2909 u88 88) u104 104) 120)⟩,⟨Z3718,Z7804,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4106,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1079,(R (R Z5235 u20 20) u84 84),Z1079,Z1079⟩,⟨(R u108 Z2219 108),Z6298,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u127 Z3162 127),Z7136,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z4472,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1364,(R Z5404 u86 86),Z1364,Z1364⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6619,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3317,(R Z7308 u88 88),Z3317,Z3317⟩⟩,⟨⟨Z612,(R Z4795 u86 86),Z612,Z612⟩,⟨Z1623,Z5827,Z1623,Z1623⟩,⟨(R u113 Z2636 113),Z6791,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3587,(R (R Z7551 u88 88) u104 104),Z3587,Z3587⟩⟩,⟨⟨(R u15 Z759 15),Z5045,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u38 Z1934 38),Z6095,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u113 Z2958 113),(R Z6955 u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3859,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z810,(R Z5087 u86 86),Z810,Z810⟩,⟨Z2016,Z6154,Z2016,Z2016⟩,⟨(R u63 Z3023 63),(R Z7009 u104 104),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z4202 u20 20) u84 84),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z1179 u88 88),(R (R (R Z5285 u20 20) u84 84) u106 106),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2321,(R Z6394 u88 88),Z2321,Z2321⟩,⟨(R u94 Z3221 94),Z7200,(R u94 Z3221 94),(R u94 Z3221 94)⟩⟩,⟨⟨(R Z480 u26 26),Z4632,(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R (R Z1418 u20 20) u26 26),Z5462,(R (R Z1418 u20 20) u26 26),(R (R Z1418 u20 20) u26 26)⟩,⟨(R u113 Z2526 113),Z6690,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3432,(R Z7409 u88 88),Z3432,Z3432⟩⟩,⟨⟨Z682,(R Z4885 u106 106),Z682,Z682⟩,⟨(R Z1736 u36 36),Z5903,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2738 113),(R Z6865 u104 104),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3647,(R Z7669 u104 104),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3885,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z913 u84 84) u86 86),Z5168,(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨Z2108,Z6199,Z2108,Z2108⟩,⟨Z3084,Z7045,Z3084,Z3084⟩⟩,⟨⟨Z300,(R Z4254 u86 86),Z300,Z300⟩,⟨(R u90 Z1264 90),(R (R Z5308 u20 20) u84 84),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2352,Z6486,Z2352,Z2352⟩,⟨(R u127 Z3250 127),Z7236,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4704,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R Z1471 u30 30),(R Z5601 u106 106),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u49 Z2544 49),Z6722,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3489,Z7485,Z3489,Z3489⟩⟩,⟨⟨(R u94 Z713 94),(R (R Z4929 u20 20) u84 84),(R u94 Z713 94),(R u94 Z713 94)⟩,⟨(R u100 Z1847 100),Z5995,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u127 (R u120 Z2840 120) 127),Z6895,(R u127 (R u120 Z2840 120) 127),(R u127 (R u120 Z2840 120) 127)⟩,⟨Z3691,Z7758,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4036,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1025,(R (R (R Z5204 u20 20) u84 84) u86 86),Z1025,Z1025⟩,⟨Z2154,Z6242,Z2154,Z2154⟩,⟨(R u108 Z3117 108),(R Z7091 u88 88),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨Z353,Z4354,Z353,Z353⟩,⟨(R u94 (R u90 Z1327 90) 94),(R Z5365 u86 86),(R u94 (R u90 Z1327 90) 94),(R u94 (R u90 Z1327 90) 94)⟩,⟨(R u38 Z2368 38),Z6571,(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R u63 Z3271 63),(R Z7274 u104 104),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z593,(R (R Z4769 u20 20) u84 84),Z593,Z593⟩,⟨(R u94 (R u90 Z1545 90) 94),(R Z5736 u106 106),(R u94 (R u90 Z1545 90) 94),(R u94 (R u90 Z1545 90) 94)⟩,⟨(R u113 Z2577 113),Z6745,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3546,(R Z7528 u88 88),Z3546,Z3546⟩⟩,⟨⟨(R u79 Z742 79),Z4958,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1919 u102 102),Z6062,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u49 Z2920 49),(R Z6932 u88 88),(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3724,(R Z7819 u104 104),Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R (R Z167 u20 20) u36 36),(R Z4128 u86 86),(R (R Z167 u20 20) u36 36),(R (R Z167 u20 20) u36 36)⟩,⟨Z1086,(R (R Z5243 u20 20) u84 84),Z1086,Z1086⟩,⟨Z2241,(R Z6323 u104 104),Z2241,Z2241⟩,⟨(R u127 Z3166 127),Z7148,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z406,Z4498,Z406,Z406⟩,⟨Z1375,Z5431,Z1375,Z1375⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6626,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3325,Z7333,Z3325,Z3325⟩⟩,⟨⟨(R u15 Z621 15),Z4802,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1631,(R Z5838 u106 106),Z1631,Z1631⟩,⟨(R (R Z2671 u20 20) u36 36),(R (R Z6799 u88 88) u104 104),(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,⟨Z3596,(R Z7562 u88 88),Z3596,Z3596⟩⟩,⟨⟨(R u15 Z763 15),(R (R Z5058 u20 20) u84 84),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u38 Z1938 38),Z6102,(R u38 Z1938 38),(R u38 Z1938 38)⟩,⟨Z2976,Z6972,Z2976,Z2976⟩,Z3773⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28440 ok28440)
