import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1_H1_R1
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
private def s39987 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359035) (lf 8560172032700990390284) (lf 57349)) (node (lf 11342749829) (lf 1080980471888609364) (lf 9002956967253887303740) (lf 11342749829)) (node (lf 131405532717255) (lf 102266258800686) (lf 131405532717255) (lf 131405532717255)) (node (lf 7449960491) (lf 1098959680724262932) (lf 7449960491) (lf 7449960491))) (node (node (lf 10403029131) (lf 3178857) (lf 1044916484390387732) (lf 10403029131)) (node (lf 12684927117) (lf 119856431841296) (lf 12684927117) (lf 12684927117)) (node (lf 12544308438262509879364) (lf 131955623329876) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 68727597867093) (lf 93464864358442) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10182981044251920580612) (lf 13086818328) (lf 828753596270444582) (lf 10182981044251920580612)) (node (lf 66524279136297) (lf 1008906378532012056) (lf 66524279136297) (lf 66524279136297)) (node (lf 6241869853) (lf 8265096221399022469198) (lf 6241869853) (lf 6241869853)) (node (lf 16846315707) (lf 891817742196850748) (lf 16846315707) (lf 16846315707))) (node (node (lf 103914386137229) (lf 14631067738) (lf 115454224498736) (lf 103914386137229)) (node (lf 4899512325) (lf 7896134290838605381660) (lf 4899512325) (lf 4899512325)) (node (lf 1990891) (lf 76972189679628) (lf 1990891) (lf 1990891)) (node (lf 17249050873) (lf 127550328922192) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 1335435) (lf 3293509) (lf 6936714443421567451156) (lf 1335435)) (node (lf 127005875364007) (lf 1080987068958376032) (lf 8560280149878373056580) (lf 127005875364007)) (node (lf 62128917192783) (lf 9297996778346138517550) (lf 62128917192783) (lf 62128917192783)) (node (lf 1974501) (lf 882795693293994020) (lf 1974501) (lf 1974501))) (node (node (lf 9731940485) (lf 3252619) (lf 882795691481890852) (lf 9731940485)) (node (lf 855780147877691534) (lf 9150512881256066826256) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 134705007206549) (lf 8855274924974350483510) (lf 134705007206549) (lf 134705007206549)) (node (lf 1135043461982863572) (lf 122608834625584) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 14429642899) (lf 10940022812) (lf 990883183661285414) (lf 14429642899)) (node (lf 32439015923739) (lf 1080980466318344216) (lf 32439015923739) (lf 32439015923739)) (node (lf 139103053766869) (lf 9150666037728258162766) (lf 139103053766869) (lf 139103053766869)) (node (lf 16980599005) (lf 107764957970500) (lf 16980599005) (lf 16980599005))) (node (node (lf 778267) (lf 954863187500105782) (lf 945853783786258482) (lf 778267)) (node (lf 98531217821735768159698950) (lf 9298275991627431346204) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15638241445) (lf 1004413776973873164) (lf 15638241445) (lf 15638241445)) (node (lf 3293453) (lf 1099005865245966440) (lf 3293453) (lf 3293453)))) (node (node (node (lf 10000375941) (lf 3211601) (lf 882786895388868628) (lf 10000375941)) (node (lf 57728185999397) (lf 963849490866044944) (lf 8560280153176907939914) (lf 57728185999397)) (node (lf 63228026216531) (lf 102266795671606) (lf 63228026216531) (lf 63228026216531)) (node (lf 16040714415) (lf 1044925280483532836) (lf 16040714415) (lf 16040714415))) (node (node (lf 11745222791) (lf 3408255) (lf 7305793448880598712356) (lf 11745222791)) (node (lf 11289920813158002606098) (lf 9298239956233342550032) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 16711950551) (lf 9298113878533520130106) (lf 16711950551) (lf 16711950551)) (node (lf 16577650871) (lf 860290894866645042) (lf 16577650871) (lf 16577650871))) (node (node (lf 10537361555) (lf 1116999920441557020) (lf 1098971775352045610) (lf 10537361555)) (node (lf 9224227824150619963546) (lf 783712101901647900) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 778327) (lf 9150566962934502342742) (lf 778327) (lf 778327)) (node (lf 1056863) (lf 108864469598278) (lf 1056863) (lf 1056863))) (node (node (lf 1564815) (lf 1008908582051905594) (lf 9002893914660080746552) (lf 1564815)) (node (lf 6107553867) (lf 117659019165736) (lf 6107553867) (lf 6107553867)) (node (lf 16040911047) (lf 738671709124853780) (lf 16040911047) (lf 16040911047)) (node (lf 3391773) (lf 747674507178983436) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13355901063) (lf 3473755) (lf 846758099175309332) (lf 13355901063)) (node (lf 10994520702000933650442) (lf 7822176171160722800656) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 8929206034056162730178) (lf 14227767368) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 7852679251) (lf 91265841102886) (lf 7852679251) (lf 7852679251))) (node (node (lf 3422724115) (lf 954870333050617872) (lf 1098968476817162276) (lf 3422724115)) (node (lf 11437233557518980268054) (lf 927837185984806936) (lf 11437233557518980268054) (lf 11437233557518980268054)) (node (lf 138003542139083) (lf 1117009263874179144) (lf 138003542139083) (lf 138003542139083)) (node (lf 16712114409) (lf 1004410481391730744) (lf 16712114409) (lf 16712114409))) (node (node (lf 51131384569869) (lf 1008901984982138926) (lf 103359462211632) (lf 51131384569869)) (node (lf 4094107697) (lf 8855256896282189807644) (lf 4094107697) (lf 4094107697)) (node (lf 843877) (lf 105015306608690) (lf 843877) (lf 843877)) (node (lf 2023647) (lf 1004418179181199434) (lf 2023647) (lf 2023647))) (node (node (lf 15100813457) (lf 136352529055816) (lf 7453367414664683094076) (lf 15100813457)) (node (lf 6241787979) (lf 1080956277062434856) (lf 6241787979) (lf 6241787979)) (node (lf 108807456308923179341512744) (lf 1004410478975811604) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3227943) (lf 9002812825677532119052) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 155659) (lf 3277117) (lf 909804095912099852) (lf 155659)) (node (lf 30239724216359) (lf 981902379597906006) (lf 9002902928456405270596) (lf 30239724216359)) (node (lf 1071978770998051014) (lf 117659421818926) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 2056427) (lf 860280998322323492) (lf 2056427) (lf 2056427))) (node (node (lf 13624270987) (lf 3342697) (lf 9002956945263654748180) (lf 13624270987)) (node (lf 103365502861452) (lf 138548129792016) (lf 103365502861452) (lf 103365502861452)) (node (lf 14295916693) (lf 131955757547606) (lf 14295916693) (lf 14295916693)) (node (lf 13724918087124272316500) (lf 1044940128319766570) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 117108525670533) (lf 116561319460888) (lf 882796791798988838) (lf 117108525670533)) (node (lf 8120639513) (lf 117653516124184) (lf 8120639513) (lf 8120639513)) (node (lf 53332555767837) (lf 8043744299713359953998) (lf 53332555767837) (lf 53332555767837)) (node (lf 9298289549712696230074) (lf 122608163618876) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 6936696433977169445004) (lf 16107462768) (lf 990907372917112880) (lf 6936696433977169445004)) (node (lf 125357547602052) (lf 8043735265026314502172) (lf 125357547602052) (lf 125357547602052)) (node (lf 1990819) (lf 860288693293219852) (lf 1990819) (lf 1990819)) (node (lf 17249018081) (lf 134155384815696) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 7158066364012550996100) (lf 3260743) (lf 7748371182666264117268) (lf 7158066364012550996100)) (node (lf 8486285992611741450374) (lf 1135030264486920288) (lf 7748542346939895201862) (lf 8486285992611741450374)) (node (lf 7583965257) (lf 1116988373153153070) (lf 7583965257) (lf 7583965257)) (node (lf 1957999) (lf 1004411579561197604) (lf 1957999) (lf 1957999))) (node (node (lf 1171471) (lf 3506553) (lf 1098968476816900132) (lf 1171471)) (node (lf 8781505959233624260750) (lf 8855391997673941401616) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12617996332616565440534) (lf 1008906378532159542) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 2023543) (lf 12818448432) (lf 2023543) (lf 2023543))) (node (node (lf 963870385950048390) (lf 837759151358033948) (lf 846770192460939306) (lf 963870385950048390)) (node (lf 11585104750433446215706) (lf 1117015860944044056) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 123709890928797) (lf 8265105231896812109908) (lf 123709890928797) (lf 123709890928797)) (node (lf 141304224719069) (lf 945863680263340100) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1319067) (lf 1008913531129298998) (lf 7231970454783723536440) (lf 1319067)) (node (lf 963883583311200390) (lf 783718698971414568) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16443547845) (lf 945832893937762316) (lf 16443547845) (lf 16443547845)) (node (lf 3490065) (lf 6789068428839538032652) (lf 3490065) (lf 3490065)))) (node (node (node (lf 13221798021) (lf 3162451) (lf 1098959680723877908) (lf 13221798021)) (node (lf 128104447402149) (lf 1134986279256260624) (lf 1098993765584617552) (lf 128104447402149)) (node (lf 102158438020455122562727954) (lf 119858981978166) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 62129454063665) (lf 105014500917286) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1187857) (lf 107212047581200) (lf 8117450188125295378468) (lf 1187857)) (node (lf 133602945163411) (lf 1008892084880637976) (lf 133602945163411) (lf 133602945163411)) (node (lf 136354475983060) (lf 9298239979323086733370) (lf 136354475983060) (lf 136354475983060)) (node (lf 66528306077753) (lf 891817741525762098) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 12550627475) (lf 11275624488) (lf 846777889042399280) (lf 12550627475)) (node (lf 8389107771) (lf 9297942725255005323292) (lf 8389107771) (lf 8389107771)) (node (lf 1827031) (lf 9298167937122211463254) (lf 1827031) (lf 1827031)) (node (lf 974943) (lf 1004418178912763974) (lf 974943) (lf 974943))) (node (node (lf 2214830105) (lf 113260637044808) (lf 909828285167910968) (lf 2214830105)) (node (lf 58829979639883) (lf 136350717116456) (lf 58829979639883) (lf 58829979639883)) (node (lf 15503777959) (lf 1004393986301149204) (lf 15503777959) (lf 15503777959)) (node (lf 3359007) (lf 747674509326467084) (lf 3359007) (lf 3359007)))) (node (node (node (lf 92368641507460) (lf 3318163) (lf 882786896194338836) (lf 92368641507460)) (node (lf 12550791339) (lf 6715398548333900709904) (lf 12550791339) (lf 12550791339)) (node (lf 8929206034056095482002) (lf 16107044936) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577896691) (lf 990883183862710310) (lf 16577896691) (lf 16577896691))) (node (node (lf 10403094675) (lf 1008913528579162128) (lf 7231889380094826070054) (lf 10403094675)) (node (lf 135802102669491) (lf 1116988373152940056) (lf 135802102669491) (lf 135802102669491)) (node (lf 9224371956933029675210) (lf 1117010363385823304) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16712016057) (lf 909832140437930040) (lf 16712016057) (lf 16712016057))) (node (node (lf 85837127663780156267462668) (lf 12215148598) (lf 891820483057057840) (lf 85837127663780156267462668)) (node (lf 1441222253529661472) (lf 7600896313666168111132) (lf 1441222253529661472) (lf 1441222253529661472)) (node (lf 942183) (lf 115461539487826) (lf 942183) (lf 942183)) (node (lf 9445859000902036996286) (lf 1044946171204460618) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 352291) (lf 963883583041880142) (lf 8560172059089269456956) (lf 352291)) (node (lf 6241738765) (lf 8855364989270316662824) (lf 6241738765) (lf 6241738765)) (node (lf 136904835915945) (lf 1004413777510744084) (lf 136904835915945) (lf 136904835915945)) (node (lf 3244331) (lf 828739302619283468) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 1204357) (lf 3440961) (lf 9002920912068589207564) (lf 1204357)) (node (lf 88859811084653856798556166) (lf 1135024766928781398) (lf 9002920942854914785348) (lf 88859811084653856798556166)) (node (lf 8781650092016033906830) (lf 136351119769646) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16040943787) (lf 122606552743972) (lf 16040943787) (lf 16040943787))) (node (node (lf 7453250302387237781643) (lf 3457393) (lf 747687701318516772) (lf 7453250302387237781643)) (node (lf 61026184060971) (lf 963849490866438160) (lf 61026184060971) (lf 61026184060971)) (node (lf 134704470319253) (lf 136354072559706) (lf 134704470319253) (lf 134704470319253)) (node (lf 136905641320661) (lf 105015708942384) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 116558232961156) (lf 123156241842200) (lf 9002893904764476096550) (lf 116558232961156)) (node (lf 136351858475176) (lf 136347495497752) (lf 136351858475176) (lf 136351858475176)) (node (lf 8389369941) (lf 9298122896727891165262) (lf 8389369941) (lf 8389369941)) (node (lf 68727329235005) (lf 1044940129527726140) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 8117414155484147122316) (lf 16912769148) (lf 9002839868166017318962) (lf 8117414155484147122316)) (node (lf 47834058006599) (lf 9298113862040845713436) (lf 47834058006599) (lf 47834058006599)) (node (lf 7047258181) (lf 882810539720867852) (lf 7047258181) (lf 7047258181)) (node (lf 3187075) (lf 1044950569250971730) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4630618117) (lf 3162443) (lf 6936723450620822208532) (lf 4630618117)) (node (lf 26940786663461) (lf 1135043458626453624) (lf 9003056051943247773766) (lf 26940786663461)) (node (lf 7583965201) (lf 9150512897748741242926) (lf 7583965201) (lf 7583965201)) (node (lf 16175194347) (lf 90166329475108) (lf 16175194347) (lf 16175194347))) (node (node (lf 3154239495) (lf 3375485) (lf 7231952429390097743908) (lf 3154239495)) (node (lf 62125695688721) (lf 8265105194513416765456) (lf 62125695688721) (lf 62125695688721)) (node (lf 16577650899) (lf 9150512902146787754038) (lf 16577650899) (lf 16577650899)) (node (lf 16712130803) (lf 122609640030256) (lf 16712130803) (lf 16712130803))) (node (node (lf 10330428900450345598996) (lf 954870333855924252) (lf 828755795293700138) (lf 10330428900450345598996)) (node (lf 138001394393243) (lf 6862945485923151052828) (lf 138001394393243) (lf 138001394393243)) (node (lf 1008927827197329564) (lf 9150566961834990714964) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 16980549853) (lf 1004423676336767044) (lf 16980549853) (lf 16980549853))) (node (node (lf 1826977) (lf 1116999922186387510) (lf 8117414170323392626744) (lf 1826977)) (node (lf 44535120453701) (lf 8855220874082240544808) (lf 44535120453701) (lf 44535120453701)) (node (lf 7986815079) (lf 1004423672578670604) (lf 7986815079) (lf 7986815079)) (node (lf 3293461) (lf 9002677717688710758412) (lf 3293461) (lf 3293461)))) (node (node (node (lf 4765048839) (lf 3293523) (lf 828743700665794580) (lf 4765048839)) (node (lf 12416524453) (lf 7600761199080276983824) (lf 9003002015344788996178) (lf 12416524453)) (node (lf 118211795902611) (lf 138550679928886) (lf 118211795902611) (lf 118211795902611)) (node (lf 13577380161132323012656) (lf 860288695038050342) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 82209907429036952849072140) (lf 10939924496) (lf 8560181053094384680996) (lf 82209907429036952849072140)) (node (lf 1089971177395601554) (lf 819747494782369816) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1794139) (lf 1008919572671742024) (lf 1794139) (lf 1794139)) (node (lf 13872528070710259417144) (lf 97862910869554) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 14698373275) (lf 11678277678) (lf 101160438923312) (lf 14698373275)) (node (lf 12685107357) (lf 113260167282716) (lf 12685107357) (lf 12685107357)) (node (lf 12986944728738600452128) (lf 9150666044325327929434) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 2105583) (lf 1044943972181205062) (lf 2105583) (lf 2105583))) (node (node (lf 2214797329) (lf 117660831105096) (lf 945857082321141816) (lf 2214797329)) (node (lf 120410416439435) (lf 8264961092519480180776) (lf 120410416439435) (lf 120410416439435)) (node (lf 66527500754985) (lf 122605479002132) (lf 66527500754985) (lf 66527500754985)) (node (lf 3178789) (lf 909804095509233676) (lf 3178789) (lf 3178789)))) (node (node (node (lf 11275468934) (lf 3473761) (lf 9002893894868871446548) (lf 11275468934)) (node (lf 15772115115) (lf 8855220860888101011472) (lf 15772115115) (lf 15772115115)) (node (lf 51132995624981) (lf 117661569302606) (lf 51132995624981) (lf 51132995624981)) (node (lf 16577880275) (lf 1099000915765919782) (lf 16577880275) (lf 16577880275))) (node (node (lf 14161207443) (lf 1135014318145765392) (lf 882796790993518630) (lf 14161207443)) (node (lf 9076653869361651925142) (lf 13825064984) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9224371956382669815962) (lf 1117012562409111624) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8389615707) (lf 945860937456959544) (lf 8389615707) (lf 8389615707))) (node (node (lf 121506572230805) (lf 1335368) (lf 990899676335603760) (lf 121506572230805)) (node (lf 614467) (lf 927827290380369948) (lf 614467) (lf 614467)) (node (lf 1925349) (lf 666609717040283660) (lf 1925349) (lf 1925349)) (node (lf 8658067553) (lf 1099000918181838922) (lf 8658067553) (lf 8658067553))) (node (node (lf 1400995) (lf 1080977171206242382) (lf 909830484191166524) (lf 1400995)) (node (lf 6241689613) (lf 8265123222106065813544) (lf 6241689613) (lf 6241689613)) (node (lf 136905372803241) (lf 945860935041040404) (lf 136905372803241) (lf 136905372803241)) (node (lf 3162419) (lf 7231970430594467725324) (lf 3162419) (lf 3162419))))) (node (node (node (node (lf 1204359) (lf 3547567) (lf 1098955282677628940) (lf 1204359)) (node (lf 127005338443943) (lf 1080983770423492698) (lf 1098986069003206724) (lf 127005338443943)) (node (lf 5436465169) (lf 8855256906177794457646) (lf 5436465169) (lf 5436465169)) (node (lf 16980517099) (lf 1004403882979688484) (lf 16980517099) (lf 16980517099))) (node (node (lf 86321394720907) (lf 3178869) (lf 747687703466000420) (lf 86321394720907)) (node (lf 61026049810471) (lf 1116971880478736400) (lf 61026049810471) (lf 61026049810471)) (node (lf 16443416773) (lf 138553498501216) (lf 16443416773) (lf 16443416773)) (node (lf 136905641205973) (lf 107758515421232) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 3691192343) (lf 136350381572120) (lf 8560181054193896308774) (lf 3691192343)) (node (lf 16644513960) (lf 981897974504865816) (lf 16644513960) (lf 16644513960)) (node (lf 105181121531399715726983196) (lf 9298140911126400680014) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 14020088513050675216444) (lf 1004411581708681284) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 270351) (lf 100066497462326) (lf 882803388868755506) (lf 270351)) (node (lf 47833655336967) (lf 9298140883638609985564) (lf 47833655336967) (lf 47833655336967)) (node (lf 6778560549) (lf 891789698409218060) (lf 6778560549) (lf 6778560549)) (node (lf 3350935) (lf 1044956066809110620) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1155205) (lf 3408207) (lf 6936741465019331723284) (lf 1155205)) (node (lf 57727649128487) (lf 819734300642705424) (lf 1098989367538090058) (lf 57727649128487)) (node (lf 62128917192721) (lf 9150593962542034059310) (lf 62128917192721) (lf 62128917192721)) (node (lf 16040943823) (lf 1004418176631062564) (lf 16040943823) (lf 16040943823))) (node (node (lf 11745239183) (lf 3506557) (lf 7231970443788607258660) (lf 11745239183)) (node (lf 11216124826914795094032) (lf 8265123208911926280208) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 16577650839) (lf 963872580610621498) (lf 16577650839) (lf 16577650839)) (node (lf 16577880279) (lf 127556167467056) (lf 16577880279) (lf 16577880279))) (node (node (lf 1269787) (lf 1008913529384468508) (lf 9002893906963499352106) (lf 1269787)) (node (lf 138001260044443) (lf 8855193845887406506012) (lf 138001260044443) (lf 138001260044443)) (node (lf 1135030266232471708) (lf 9150666041026793046100) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 9445872513900345000124) (lf 1098986074036666436) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1826971) (lf 927843788759089210) (lf 882806687403638840) (lf 1826971)) (node (lf 1477224663142154308) (lf 102265856147496) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 16040927463) (lf 1098983321835044876) (lf 16040927463) (lf 16040927463)) (node (lf 3424537) (lf 7231862344203410636812) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1630343) (lf 3424599) (lf 9002839851673342902292) (lf 1630343)) (node (lf 1044936279962468516) (lf 8855139796094808195088) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 133605361377491) (lf 131953878499386) (lf 133605361377491) (lf 133605361377491)) (node (lf 17248952553) (lf 882796792805621798) (lf 17248952553) (lf 17248952553))) (node (node (lf 10805715085) (lf 107212047974416) (lf 9002920925262728740900) (lf 10805715085)) (node (lf 31339772796967) (lf 1080956277062172696) (lf 31339772796967) (lf 31339772796967)) (node (lf 104576584825608357357895706) (lf 963886874261880904) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16712130793) (lf 1098983324385181746) (lf 16712130793) (lf 16712130793))) (node (node (lf 33537319477269) (lf 107214061240366) (lf 1098979471933243440) (lf 33537319477269)) (node (lf 138551150198940) (lf 131951865233436) (lf 138551150198940) (lf 138551150198940)) (node (lf 17248821469) (lf 105012756471820) (lf 17248821469) (lf 17248821469)) (node (lf 2056431) (lf 111063492853834) (lf 2056431) (lf 2056431))) (node (node (lf 6509830161) (lf 123158389325896) (lf 8560235107285029503032) (lf 6509830161)) (node (lf 1053955576127045770) (lf 927833887450136616) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 62129453998121) (lf 860290892853379092) (lf 62129453998121) (lf 62129453998121)) (node (lf 3309861) (lf 1044912086343614476) (lf 3309861) (lf 3309861)))) (node (node (node (lf 5033271307) (lf 3162467) (lf 7748542319452104507412) (lf 5033271307)) (node (lf 1400997) (lf 9664266256) (lf 1400997) (lf 1400997)) (node (lf 64327672045637) (lf 136353267253326) (lf 64327672045637) (lf 64327672045637)) (node (lf 16309182643) (lf 882810541734133802) (lf 16309182643) (lf 16309182643))) (node (node (lf 7748434236364146507923) (lf 1597464) (lf 9002812839971183280166) (lf 7748434236364146507923)) (node (lf 3825655849) (lf 16107044888) (lf 3825655849) (lf 3825655849)) (node (lf 6241869909) (lf 1117024657037197384) (lf 6241869909) (lf 6241869909)) (node (lf 16980599019) (lf 1098983324787834936) (lf 16980599019) (lf 16980599019))) (node (node (lf 103914654638229) (lf 14228414548) (lf 1044943972181000240) (lf 103914654638229)) (node (lf 1663171) (lf 1080949679992668188) (lf 1663171) (lf 1663171)) (node (lf 1925351) (lf 1004392886252634124) (lf 1925351) (lf 1925351)) (node (lf 1056889) (lf 120959097602128) (lf 1056889) (lf 1056889))) (node (node (lf 1315106069458231330) (lf 963886881576763476) (lf 945859281344397372) (lf 1315106069458231330)) (node (lf 61028331806791) (lf 9150666016837537234984) (lf 61028331806791) (lf 61028331806791)) (node (lf 1117020816129425576) (lf 1004423673115541524) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3326259) (lf 7305793435686459179020) (lf 3326259) (lf 3326259)))))) (node (node (node (node (node (lf 286725) (lf 3391803) (lf 9002893890470824935436) (lf 286725)) (node (lf 15369314469) (lf 1117009266760155220) (lf 8560280145480326545468) (lf 15369314469)) (node (lf 113813078204559) (lf 11677532206) (lf 113813078204559) (lf 113813078204559)) (node (lf 8255266859) (lf 1099000914557960212) (lf 8255266859) (lf 8255266859))) (node (node (lf 11476770955) (lf 3211625) (lf 1098959680724140052) (lf 11476770955)) (node (lf 1548453) (lf 123154966773776) (lf 1548453) (lf 1548453)) (node (lf 14832804051) (lf 136353669906516) (lf 14832804051) (lf 14832804051)) (node (lf 112434676557187077582389332) (lf 945860936517435434) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 10182981046450943836164) (lf 113260637044760) (lf 8560118003799113007142) (lf 10182981046450943836164)) (node (lf 66524279136281) (lf 1116992771199516696) (lf 66524279136281) (lf 66524279136281)) (node (lf 68725718605853) (lf 8855392031758801862734) (lf 68725718605853) (lf 68725718605853)) (node (lf 16846250203) (lf 1004411581171810364) (lf 16846250203) (lf 16846250203))) (node (node (lf 121506572181645) (lf 14631329882) (lf 120952453726256) (lf 121506572181645)) (node (lf 97926681115941660810297348) (lf 8043708243428550230044) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1925315) (lf 122604942131212) (lf 1925315) (lf 1925315)) (node (lf 17249050865) (lf 127558314950736) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 1597579) (lf 3342661) (lf 7231862348601457147924) (lf 1597579)) (node (lf 127005338427527) (lf 1117015863829921888) (lf 9003002007648207601732) (lf 127005338427527)) (node (lf 53331750412305) (lf 954858784151896110) (lf 53331750412305) (lf 53331750412305)) (node (lf 2072817) (lf 1004410480049553444) (lf 2072817) (lf 2072817))) (node (node (lf 10537279629) (lf 3375481) (lf 909817289648767012) (lf 10537279629)) (node (lf 1071961176664260774) (lf 9298086833846011674640) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 134704470204565) (lf 9297996782744185028662) (lf 134704470204565) (lf 134704470204565)) (node (lf 1117027414004498644) (lf 111063492804656) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 12282159239) (lf 13087506460) (lf 1044926379995037734) (lf 12282159239)) (node (lf 67623924949035) (lf 981902372551442456) (lf 67623924949035) (lf 67623924949035)) (node (lf 121510733455517) (lf 9298239990318203011150) (lf 121510733455517) (lf 121510733455517)) (node (lf 16980598973) (lf 107758515519556) (lf 16980598973) (lf 16980598973))) (node (node (lf 188431) (lf 954870335600754742) (lf 1044932977064804402) (lf 188431)) (node (lf 127008023109831) (lf 95668786282536) (lf 127008023109831) (lf 127008023109831)) (node (lf 2007269) (lf 76972189941772) (lf 2007269) (lf 2007269)) (node (lf 3375377) (lf 1099005860212703327) (lf 3375377) (lf 3375377)))) (node (node (node (lf 13221601413) (lf 3244369) (lf 81369229557780) (lf 13221601413)) (node (lf 57728186064937) (lf 981863889643962384) (lf 9003002010946742485066) (lf 57728186064937)) (node (lf 102158438020456222141603906) (lf 12214403126) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 8855513644349823500462) (lf 1098983323445657636) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 13892706439) (lf 3506559) (lf 7453367401470543560740) (lf 13892706439)) (node (lf 11289920815357025861650) (lf 9298275985030361579536) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 16711950549) (lf 8043744288718243676218) (lf 16711950549) (lf 16711950549)) (node (lf 9150697582724241866934) (lf 882810542271004722) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10537361547) (lf 1134996726765027356) (lf 846774590507466800) (lf 10537361547)) (node (lf 9224227823600260169882) (lf 7822203199355556839452) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 778319) (lf 9298140915524447191126) (lf 778319) (lf 778319)) (node (lf 1007727) (lf 108858027147334) (lf 1007727) (lf 1007727))) (node (node (lf 1826959) (lf 1008913531397734458) (lf 891813886658396216) (lf 1826959)) (node (lf 7181295691) (lf 119858042454056) (lf 7181295691) (lf 7181295691)) (node (lf 16040911015) (lf 1004392886789505044) (lf 16040911015) (lf 16040911015)) (node (lf 3440925) (lf 7231871351402665394188) (lf 3440925) (lf 3440925)))) (node (node (node (lf 13356032135) (lf 3490139) (lf 8117414150532183326740) (lf 13356032135)) (node (lf 10994736881380318601250) (lf 8264898028930557345808) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 8043744303020015894674) (lf 14362001480) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 7852679219) (lf 122606687223846) (lf 7852679219) (lf 7852679219))) (node (node (lf 5570207763) (lf 963859940119330832) (lf 8117513238520078680100) (lf 5570207763)) (node (lf 11437512781245968695318) (lf 981880382318559256) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 121510733373595) (lf 1135023662652096584) (lf 121510733373595) (lf 121510733373595)) (node (lf 16712114361) (lf 891817741928415288) (lf 16712114361) (lf 16712114361))) (node (node (lf 85837127537679366701088780) (lf 1080971124630487086) (lf 990895278289027120) (lf 85837127537679366701088780)) (node (lf 1441184869865881632) (lf 9150404801462079504412) (lf 1441184869865881632) (lf 1441184869865881632)) (node (lf 876645) (lf 105015709261880) (lf 876645) (lf 876645)) (node (lf 2023615) (lf 990902975072010314) (lf 2023615) (lf 2023615))) (node (node (lf 123156108116112) (lf 138549404860488) (lf 882808886426894396) (lf 123156108116112)) (node (lf 5436432397) (lf 1116985074618269736) (lf 5436432397) (lf 5436432397)) (node (lf 108807751456828358694338600) (lf 891817739512496148) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3326247) (lf 6936804511016068513804) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3350935) (lf 7748542315054057996300) (lf 77978150488493595035746308)) (node (lf 30239724199943) (lf 1008923975214694486) (lf 909834882237677636) (lf 30239724199943)) (node (lf 999912930287337614) (lf 119858445107246) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 1925323) (lf 1004396186398179364) (lf 1925323) (lf 1925323))) (node (node (lf 11476885643) (lf 3285391) (lf 8560280123490093989908) (lf 11476885643)) (node (lf 1433647) (lf 8855256889685120040976) (lf 1433647) (lf 1433647)) (node (lf 134705007206611) (lf 136353804124246) (lf 134705007206611) (lf 134705007206611)) (node (lf 13724936101522781798484) (lf 1098983323848310826) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 85771907383428) (lf 117658683621400) (lf 7748515307749944885286) (lf 85771907383428)) (node (lf 66524279021593) (lf 119852807815192) (lf 66524279021593) (lf 66524279021593)) (node (lf 8389402717) (lf 8265105228598277226574) (lf 8389402717) (lf 8389402717)) (node (lf 2072701) (lf 945860937725395004) (lf 2072701) (lf 2072701))) (node (node (lf 8117288054694580748428) (lf 16107724912) (lf 1098993765584617520) (lf 8117288054694580748428)) (node (lf 1026937276495052932) (lf 8265096193911231774748) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 8929278100447367282850) (lf 1004403881369075724) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 17248952545) (lf 990907379560972370) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 1089541) (lf 3342663) (lf 8117306064141126238228) (lf 1089541)) (node (lf 8486322021408760414342) (lf 1117024662070427760) (lf 945864778902536262) (lf 8486322021408760414342)) (node (lf 5436416017) (lf 1135002771931070510) (lf 5436416017) (lf 5436416017)) (node (lf 7584211023) (lf 909817291058266148) (lf 7584211023) (lf 7584211023))) (node (node (lf 3154255887) (lf 3539321) (lf 801730898994544676) (lf 3154255887)) (node (lf 3288719401) (lf 9150539902853831098384) (lf 3288719401) (lf 3288719401)) (node (lf 12618104422856248672278) (lf 1116992771199664182) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 8121147479) (lf 6375997488) (lf 8121147479) (lf 8121147479))) (node (node (lf 31337759301653) (lf 89620667236380) (lf 93463857463338) (lf 31337759301653)) (node (lf 103916399648939) (lf 1117024657037197336) (lf 103916399648939) (lf 103916399648939)) (node (lf 139103322218653) (lf 8855401042256591503444) (lf 139103322218653) (lf 139103322218653)) (node (lf 17249050845) (lf 1004418178778546244) (lf 17249050845) (lf 17249050845))) (node (node (lf 1319063) (lf 1080963977066709046) (lf 7305757431078695960632) (lf 1319063)) (node (lf 1035941177349128326) (lf 7822203205952626606120) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16443547813) (lf 1004418175020449804) (lf 16443547813) (lf 16443547813)) (node (lf 3522833) (lf 6936642381429482881036) (lf 3522833) (lf 3522833)))) (node (node (node (lf 1105927) (lf 3195219) (lf 6936804515414115024916) (lf 1105927)) (node (lf 12416524455) (lf 6420169578360718196752) (lf 1044956066809086032) (lf 12416524455)) (node (lf 102158438020456222074355730) (lf 123157516910646) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 13577380161132323209296) (lf 122606686961702) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 26940249612301) (lf 878287698908119056) (lf 8560172045895129923620) (lf 26940249612301)) (node (lf 133603213598867) (lf 1134992876326060056) (lf 133603213598867) (lf 133603213598867)) (node (lf 16644751572) (lf 954876376337989704) (lf 16644751572) (lf 16644751572)) (node (lf 13872528070710259515496) (lf 1004411580500721714) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 14698111123) (lf 13087604776) (lf 882806686598234160) (lf 14698111123)) (node (lf 68723570860061) (lf 100066027552796) (lf 68723570860061) (lf 68723570860061)) (node (lf 1827023) (lf 9298239994716249522262) (lf 1827023) (lf 1827023)) (node (lf 14093889000144529899614) (lf 990900776048754758) (lf 14093889000144529899614) (lf 14093889000144529899614))) (node (node (lf 2214830097) (lf 113262784528456) (lf 8117477220718175928376) (lf 2214830097)) (node (lf 58829979607051) (lf 138549740404776) (lf 58829979607051) (lf 58829979607051)) (node (lf 9076870068535266164902) (lf 860280997248581652) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3440927) (lf 828739301008605196) (lf 3440927) (lf 3440927)))) (node (node (node (lf 9664774276) (lf 3375457) (lf 7748515297854340235284) (lf 9664774276)) (node (lf 11745452171) (lf 783705504831881232) (lf 11745452171) (lf 11745452171)) (node (lf 1744981) (lf 16643981384) (lf 1744981) (lf 1744981)) (node (lf 16846332147) (lf 1004423674323501094) (lf 16846332147) (lf 16846332147))) (node (node (lf 12013707411) (lf 1080953530431176720) (lf 801731996492890150) (lf 12013707411)) (node (lf 100617327796375) (lf 1135002771930857496) (lf 100617327796375) (lf 100617327796375)) (node (lf 8191345281055680184474) (lf 1135024762163740744) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 9445854497302812360888) (lf 1004413779926663224) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 85837127663781805736230924) (lf 13087719478) (lf 909834881834975280) (lf 85837127663781805736230924)) (node (lf 1441222253261226016) (lf 7822257242551085383708) (lf 1441222253261226016) (lf 1441222253261226016)) (node (lf 942187) (lf 127556167467103) (lf 942187) (lf 942187)) (node (lf 2105473) (lf 1044957722653294666) (lf 2105473) (lf 2105473))) (node (node (lf 417827) (lf 981897981551394894) (lf 9002893916859104002108) (lf 417827)) (node (lf 6241787973) (lf 8855392010868080934952) (lf 6241787973) (lf 6241787973)) (node (lf 136905372803301) (lf 105013293219860) (lf 136905372803301) (lf 136905372803301)) (node (lf 3359023) (lf 8117396131735627300876) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1335429) (lf 3473729) (lf 945832893065330700) (lf 1335429)) (node (lf 88859811120682653817520134) (lf 1008926174237950042) (lf 945863679390908484) (lf 88859811120682653817520134)) (node (lf 5436465225) (lf 138550143057966) (lf 5436465225) (lf 5436465225)) (node (lf 16846250187) (lf 860285396368900132) (lf 16846250187) (lf 16846250187))) (node (node (lf 1155085) (lf 3482023) (lf 6789149506826970382372) (lf 1155085)) (node (lf 26941189316623) (lf 981863889644355600) (lf 26941189316623) (lf 26941189316623)) (node (lf 14832804037) (lf 138553095848026) (lf 14832804037) (lf 14832804037)) (node (lf 139104664576213) (lf 122607894986800) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 954848892909928580) (lf 123158389325848) (lf 7453376409769309945894) (lf 954848892909928580)) (node (lf 16644513974) (lf 138546787188760) (lf 16644513974) (lf 16644513974)) (node (lf 6241820701) (lf 8265123242996786741326) (lf 6241820701) (lf 6241820701)) (node (lf 14020102025499227619420) (lf 1098983325056270396) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 8117414157133615890572) (lf 16913031292) (lf 7231970451485188653106) (lf 8117414157133615890572)) (node (lf 56630151028807) (lf 8043744272225569259548) (lf 56630151028807) (lf 56630151028807)) (node (lf 7047258149) (lf 882782499154460684) (lf 7047258149) (lf 7047258149)) (node (lf 3219847) (lf 1098993770618060882) (lf 3219847) (lf 3219847)))) (node (node (node (lf 2483200005) (lf 3244363) (lf 7231871355800711905300) (lf 2483200005)) (node (lf 31338833174565) (lf 702640708586242064) (lf 945866977925791818) (lf 31338833174565)) (node (lf 62128917192777) (lf 8855392014166615818286) (lf 62128917192777) (lf 62128917192777)) (node (lf 16175194343) (lf 122606553006116) (lf 16175194343) (lf 16175194343))) (node (node (lf 5301985295) (lf 3391869) (lf 7305739405685070168100) (lf 5301985295)) (node (lf 3288670225) (lf 8855401004873196158992) (lf 3288670225) (lf 3288670225)) (node (lf 14430134423) (lf 8265096208204882935862) (lf 14430134423) (lf 14430134423)) (node (lf 16712130791) (lf 120959097602096) (lf 16712130791) (lf 16712130791))) (node (node (lf 1261038683667218452) (lf 963877533110681628) (lf 846770193803214890) (lf 1261038683667218452)) (node (lf 102816351084699) (lf 756690504137375772) (lf 102816351084699) (lf 102816351084699)) (node (lf 9298167940976811344028) (lf 9298140914424935563348) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 16980549821) (lf 1044942878508122180) (lf 16980549821) (lf 16980549821))) (node (node (lf 1269911) (lf 1135007172595253302) (lf 8560136028093227171896) (lf 1269911)) (node (lf 57729259987013) (lf 9150368779262130241576) (lf 57729259987013) (lf 57729259987013)) (node (lf 7047274567) (lf 1044940126306500620) (lf 7047274567) (lf 7047274567)) (node (lf 3326229) (lf 738667307924226060) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1171591) (lf 3342675) (lf 7748461254658811691028) (lf 1171591)) (node (lf 128105521160357) (lf 7822122127965194256400) (lf 9003056058540317540434) (lf 128105521160357)) (node (lf 133605361361107) (lf 12482838586) (lf 133605361361107) (lf 133605361361107)) (node (lf 111225898279995991730552880) (lf 1004403883113906214) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 10035389090458612408334) (lf 13087408144) (lf 909817290051633188) (lf 10035389090458612408334)) (node (lf 1089973376418857106) (lf 92363808899096) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 51133398278219) (lf 1080977167783411784) (lf 51133398278219) (lf 51133398278219)) (node (lf 13872528070710125199416) (lf 945860937054306354) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 1286173) (lf 13087653934) (lf 945857082320945200) (lf 1286173)) (node (lf 16980091067) (lf 116558702215196) (lf 16980091067) (lf 16980091067)) (node (lf 12987084341976450695200) (lf 9150666047623862812768) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2105567) (lf 1098987173548294214) (lf 2105567) (lf 2105567))) (node (node (lf 270361) (lf 119857706909768) (lf 990893079265935416) (lf 270361)) (node (lf 129206509461643) (lf 8855256902879259574312) (lf 129206509461643) (lf 129206509461643)) (node (lf 57731273269289) (lf 860285395295158292) (lf 57731273269289) (lf 57731273269289)) (node (lf 3195173) (lf 76971183046668) (lf 3195173) (lf 3195173)))) (node (node (node (lf 11275468932) (lf 3490145) (lf 891794095449096212) (lf 11275468932)) (node (lf 102816082649227) (lf 9297942718657935556624) (lf 102816082649227) (lf 102816082649227)) (node (lf 64327135158341) (lf 119860592590926) (lf 64327135158341) (lf 64327135158341)) (node (lf 16577880243) (lf 105014769352746) (lf 16577880243) (lf 16577880243))) (node (node (lf 12013756563) (lf 95668450738200) (lf 91264834207782) (lf 12013756563)) (node (lf 9076653869361651826838) (lf 14227767320) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1810525) (lf 1080987063388209224) (lf 1810525) (lf 1810525)) (node (lf 8389615675) (lf 1004418177973239864) (lf 8389615675) (lf 8389615675))) (node (node (lf 121506572230797) (lf 1597512) (lf 1044942872669356080) (lf 121506572230797)) (node (lf 680003) (lf 954848888547246108) (lf 680003) (lf 680003)) (node (lf 1990885) (lf 1004384090159480844) (lf 1990885) (lf 1990885)) (node (lf 1056893) (lf 115461539381328) (lf 1056893) (lf 1056893))) (node (node (lf 1466531) (lf 1080977173353726030) (lf 8117477222917199183932) (lf 1466531)) (node (lf 1495245659191148556) (lf 8855446054063609479208) (lf 1495245659191148556) (lf 1495245659191148556)) (node (lf 1117024664621465828) (lf 945837291984273428) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3195187) (lf 846753701128798220) (lf 3195187) (lf 3195187))))) (node (node (node (node (lf 1335431) (lf 3178821) (lf 8560235083095773691916) (lf 1335431)) (node (lf 100616656707719) (lf 1117012567442522202) (lf 8117513256112264724548) (lf 100616656707719)) (node (lf 53331750412361) (lf 9297978763947629002798) (lf 53331750412361) (lf 53331750412361)) (node (lf 1974507) (lf 860290893927120932) (lf 1974507) (lf 1974507))) (node (node (lf 9731940491) (lf 3277173) (lf 8560036937906308562980) (lf 9731940491)) (node (lf 11142328842871013457934) (lf 7822347307946563190800) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 14295802005) (lf 136355548954736) (lf 14295802005) (lf 14295802005)) (node (lf 139104664461525) (lf 122608700391472) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 5838675991) (lf 136352529055768) (lf 909818389563260966) (lf 5838675991)) (node (lf 1531963) (lf 1008919572671741976) (lf 1531963) (lf 1531963)) (node (lf 123709890978005) (lf 8855446074954330406990) (lf 123709890978005) (lf 123709890978005)) (node (lf 14020102025498824769596) (lf 909834889686761540) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 778273) (lf 107214598111286) (lf 9002893911361545863218) (lf 778273)) (node (lf 98531217821735768226848834) (lf 8855446047466539712540) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1908965) (lf 1004411577950584844) (lf 1908965) (lf 1908965)) (node (lf 3482023) (lf 1044957723861254236) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1220741) (lf 3440975) (lf 9002776801278559600660) (lf 1220741)) (node (lf 57728185999399) (lf 79169669234704) (lf 8117513259410799607882) (lf 57728185999399)) (node (lf 101553901350691461298454544) (lf 9298167915131978907694) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 16040943791) (lf 990882084351082532) (lf 16040943791) (lf 16040943791))) (node (node (lf 13892722831) (lf 3539325) (lf 7453331372673524531236) (lf 13892722831)) (node (lf 1466419) (lf 8855419019271705673744) (lf 1466419) (lf 1466419)) (node (lf 9076798001593970114710) (lf 1008908577555415098) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577880247) (lf 134153237332016) (lf 16577880247) (lf 16577880247))) (node (node (lf 3959660571) (lf 1080953531236483100) (lf 891806190077001770) (lf 3959660571)) (node (lf 7010609527555859234970) (lf 9297915703657241051164) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1826911) (lf 9298239993616737894484) (lf 1826911) (lf 1826911)) (node (lf 1056891) (lf 1098986069003329604) (lf 1056891) (lf 1056891))) (node (node (lf 1237135) (lf 927848738104918074) (lf 7748515317645549535288) (lf 1237135)) (node (lf 1477237857751474246) (lf 11274879016) (lf 1477237857751474246) (lf 1477237857751474246)) (node (lf 16577798375) (lf 1098955282677751820) (lf 16577798375) (lf 16577798375)) (node (lf 3490073) (lf 7453223273088327909388) (lf 3490073) (lf 3490073)))) (node (node (node (lf 11208351879) (lf 3359067) (lf 7231970434992514236436) (lf 11208351879)) (node (lf 1400875) (lf 6420223621556246741008) (lf 1400875) (lf 1400875)) (node (lf 120410953375891) (lf 136351925076026) (lf 120410953375891) (lf 120410953375891)) (node (lf 140753663541480) (lf 1004410480183771174) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 87970662170764) (lf 927831143100301328) (lf 945846087204864036) (lf 87970662170764)) (node (lf 65424767508519) (lf 1116985074618007576) (lf 65424767508519) (lf 65424767508519)) (node (lf 121510733439179) (lf 981901273039798344) (lf 121510733439179) (lf 121510733439179)) (node (lf 16712130745) (lf 860290895269298232) (lf 16712130745) (lf 16712130745))) (node (node (lf 33537050976269) (lf 927848737299611694) (lf 882808885621522480) (lf 33537050976269)) (node (lf 1564859) (lf 136349911810076) (lf 1564859) (lf 1564859)) (node (lf 15101304993) (lf 105013293342740) (lf 15101304993) (lf 15101304993)) (node (lf 2056415) (lf 111057050402890) (lf 2056415) (lf 2056415))) (node (node (lf 794657) (lf 131952334995528) (lf 9002956965054864048184) (lf 794657)) (node (lf 1053962173196812426) (lf 954855485617012776) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 66527500509225) (lf 846758100181942292) (lf 66527500509225) (lf 66527500509225)) (node (lf 3326245) (lf 1098955282677366796) (lf 3326245) (lf 3326245)))) (node (node (node (lf 2885804043) (lf 3195235) (lf 9002920916466635718676) (lf 2885804043)) (node (lf 12684976269) (lf 113259361976336) (lf 12684976269) (lf 12684976269)) (node (lf 51132995510293) (lf 138552290541646) (lf 51132995510293) (lf 51132995510293)) (node (lf 9224480056519836713138) (lf 882798991828877354) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1220629) (lf 100066497314840) (lf 6936804525309719674918) (lf 1220629)) (node (lf 3825655833) (lf 16643981336) (lf 3825655833) (lf 3825655833)) (node (lf 68725718605909) (lf 1135039055815114824) (lf 68725718605909) (lf 68725718605909)) (node (lf 16980599003) (lf 1099000916973879352) (lf 16980599003) (lf 16980599003))) (node (node (lf 121506840682645) (lf 14228676692) (lf 111056043720752) (lf 121506840682645)) (node (lf 1728707) (lf 1116978477548503068) (lf 1728707) (lf 1728707)) (node (lf 1990887) (lf 1004393985764278284) (lf 1990887) (lf 1990887)) (node (lf 8657969249) (lf 120952655151184) (lf 8657969249) (lf 8657969249))) (node (node (lf 10773348921001831055364) (lf 981901280086278228) (lf 990895278289190972) (lf 10773348921001831055364)) (node (lf 100949364644900102929465414) (lf 9298239969427482083368) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1117024664621465768) (lf 1044940126843371540) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 3359031) (lf 7453367388276404027404) (lf 3359031) (lf 3359031)))))) (node (node (node (node (node (lf 548869) (lf 3506491) (lf 891789697402585100) (lf 548869)) (node (lf 1026913085091496068) (lf 1117009268907638868) (lf 7453376426261984362564) (lf 1026913085091496068)) (node (lf 131405532717199) (lf 113261375242286) (lf 131405532717199) (lf 131405532717199)) (node (lf 7181262891) (lf 860278799299035172) (lf 7181262891) (lf 7181262891))) (node (node (lf 13624254603) (lf 3260777) (lf 8117513229723985657876) (lf 13624254603)) (node (lf 1351821) (lf 131951059927056) (lf 1351821) (lf 1351821)) (node (lf 14295916741) (lf 138552693194836) (lf 14295916741) (lf 14295916741)) (node (lf 13724936103172250681444) (lf 990896932791222314) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 10182981046451145187332) (lf 113262784528408) (lf 846767994779959334) (lf 10182981046451145187332)) (node (lf 3825541145) (lf 113254932742168) (lf 3825541145) (lf 3825541145)) (node (lf 6510321749) (lf 9150539936938691559502) (lf 6510321749) (lf 6510321749)) (node (lf 16846250171) (lf 105015977574460) (lf 16846250171) (lf 16846250171))) (node (node (lf 121508719730837) (lf 15033720928) (lf 127550328799280) (lf 121508719730837)) (node (lf 125358554259650) (lf 8855364982673246896156) (lf 125358554259650) (lf 125358554259650)) (node (lf 1925283) (lf 860285394758287372) (lf 1925283) (lf 1925283)) (node (lf 17249050849) (lf 134153237332048) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 1335443) (lf 3162439) (lf 7453223277486374420500) (lf 1335443)) (node (lf 6715398561535624495238) (lf 1117015865977405536) (lf 9003056050843736145988) (lf 6715398561535624495238)) (node (lf 62127843434513) (lf 1008901980485648430) (lf 62127843434513) (lf 62127843434513)) (node (lf 2072805) (lf 891817740586237988) (lf 2072805) (lf 2072805))) (node (node (lf 10537246853) (lf 3424633) (lf 90165322580004) (lf 10537246853)) (node (lf 1071961176664260750) (lf 7896161305839299887120) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 9003002017000365523092) (lf 954863182198407222) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1135041812513980628) (lf 111057050353712) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 14429642887) (lf 819744752848519196) (lf 1098969576328790054) (lf 14429642887)) (node (lf 11584825526706189451290) (lf 1080981565829988376) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 139103053766813) (lf 9298276019115222040654) (lf 139103053766813) (lf 139103053766813)) (node (lf 139105067049149) (lf 122608700489796) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 778263) (lf 981891933365026870) (lf 1098976173398556722) (lf 778263)) (node (lf 118211393151111) (lf 6715398561528040243240) (lf 118211393151111) (lf 118211393151111)) (node (lf 1876165) (lf 122604942393356) (lf 1876165) (lf 1876165)) (node (lf 3408145) (lf 6051198665889813790732) (lf 3408145) (lf 3408145)))) (node (node (node (lf 11074183301) (lf 3293521) (lf 945837291111579668) (lf 11074183301)) (node (lf 101716168335525) (lf 1008885487810838544) (lf 990907372917112912) (lf 101716168335525)) (node (lf 102157552558725185994768402) (lf 113261912113206) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 1974385) (lf 1098968476817285156) (lf 1974385) (lf 1974385))) (node (node (lf 13892968591) (lf 3539327) (lf 882795692287361060) (lf 13892968591)) (node (lf 102816619585683) (lf 10469212184) (lf 102816619585683) (lf 102816619585683)) (node (lf 136354475983060) (lf 9150593969139103825978) (lf 136354475983060) (lf 136354475983060)) (node (lf 2039929) (lf 882803389875388466) (lf 2039929) (lf 2039929))) (node (node (lf 12550643867) (lf 1135014318951071772) (lf 97861903990832) (lf 12550643867)) (node (lf 1548349) (lf 8264925057125391384604) (lf 1548349) (lf 1548349)) (node (lf 1843423) (lf 8855446079352376918102) (lf 1843423) (lf 1843423)) (node (lf 1007711) (lf 122608834707526) (lf 1007711) (lf 1007711))) (node (node (lf 8191210140627507527822) (lf 1080966176089964602) (lf 7748524324844804292664) (lf 8191210140627507527822)) (node (lf 7181393995) (lf 123156577386536) (lf 7181393995) (lf 7181393995)) (node (lf 16577781959) (lf 860278798225293332) (lf 16577781959) (lf 16577781959)) (node (lf 3490077) (lf 7305658327697637818380) (lf 3490077) (lf 3490077)))) (node (node (node (lf 11342585991) (lf 3539291) (lf 8560136008302017871892) (lf 11342585991)) (node (lf 10994736874783047434250) (lf 8855193839290336739344) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 8929188018558074372242) (lf 14630469704) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 8255332403) (lf 945860936248999974) (lf 8255332403) (lf 8255332403))) (node (node (lf 5570453523) (lf 981891930814890000) (lf 8560235096289913225252) (lf 5570453523)) (node (lf 11437512781245968597014) (lf 1008901980485435416) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 138003542139035) (lf 981902372551442504) (lf 138003542139035) (lf 138003542139035)) (node (lf 17249018089) (lf 891813887665029176) (lf 17249018089) (lf 17249018089))) (node (node (lf 85837127663781805736280084) (lf 1116999921649516590) (lf 1044938474622779440) (lf 85837127663781805736280084)) (node (lf 1441222253529727024) (lf 9297978754052024352796) (lf 1441222253529727024) (lf 1441222253529727024)) (node (lf 942181) (lf 105015977697340) (lf 942181) (lf 942181)) (node (lf 1958111) (lf 1004423676739420234) (lf 1958111) (lf 1958111))) (node (node (lf 303139) (lf 138551552344136) (lf 7748515319844572790844) (lf 303139)) (node (lf 6241738821) (lf 1134999473396187176) (lf 6241738821) (lf 6241738821)) (node (lf 136905372803303) (lf 1004411578487455764) (lf 136905372803303) (lf 136905372803303)) (node (lf 3162411) (lf 7231952416195958210572) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 1106053) (lf 3375425) (lf 8117477196528920117260) (lf 1106053)) (node (lf 56628540203047) (lf 1008923977362178134) (lf 8117477227315245695044) (lf 56628540203047)) (node (lf 1071978770998050958) (lf 123156980039726) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 1925291) (lf 105014366699556) (lf 1925291) (lf 1925291))) (node (node (lf 13624369291) (lf 3375473) (lf 9003001981259928535060) (lf 13624369291)) (node (lf 26941189349415) (lf 927820693310603280) (lf 26941189349415) (lf 26941189349415)) (node (lf 121510330785941) (lf 123159932829786) (lf 121510330785941) (lf 121510330785941)) (node (lf 13724936103172250566740) (lf 105015306240048) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 954848892909928580) (lf 117660831105048) (lf 8117450189224807006246) (lf 954848892909928580)) (node (lf 136901614297257) (lf 123151745351704) (lf 136901614297257) (lf 136901614297257)) (node (lf 6510321693) (lf 8855401038958056620110) (lf 6510321693) (lf 6510321693)) (node (lf 68727732084797) (lf 990896933999181884) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 8117414157133615939732) (lf 16644333688) (lf 1098999263142838320) (lf 8117414157133615939732)) (node (lf 1026937276495052932) (lf 8855392004271011168284) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1876069) (lf 860290892316508172) (lf 1876069) (lf 1876069)) (node (lf 1157563659344281824) (lf 990907373118521426) (lf 1157563659344281824) (lf 1157563659344281824)))) (node (node (node (lf 1409392645) (lf 3424585) (lf 8560027921910960783380) (lf 1409392645)) (node (lf 8486322024707295297670) (lf 1135039058432458864) (lf 990900775847329862) (lf 8486322024707295297670)) (node (lf 7584096337) (lf 8265069182209072152622) (lf 7584096337) (lf 7584096337)) (node (lf 7584210991) (lf 1004413778584485924) (lf 7584210991) (lf 7584210991))) (node (node (lf 5301739535) (lf 3187075) (lf 9002812838871671652388) (lf 5301739535)) (node (lf 3288719377) (lf 9298113855443775946768) (lf 3288719377) (lf 3288719377)) (node (lf 12618104422856248573974) (lf 1135007169977581622) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 8121147447) (lf 115461539381296) (lf 8121147447) (lf 8121147447))) (node (node (lf 10330428900450345598996) (lf 107212853280796) (lf 6936777505910978658346) (lf 10330428900450345598996)) (node (lf 103916399648923) (lf 6420223628153316507676) (lf 103916399648923) (lf 103916399648923)) (node (lf 139103053717661) (lf 8265123246295321624660) (lf 139103053717661) (lf 139103053717661)) (node (lf 17249050813) (lf 990899682979577924) (lf 17249050813) (lf 17249050813))) (node (node (lf 1319055) (lf 1080971125167358006) (lf 7453331383668640809016) (lf 1319055)) (node (lf 1035945575395639430) (lf 7895990182247599030312) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15369543845) (lf 990896930777956364) (lf 15369543845) (lf 15369543845)) (node (lf 3178773) (lf 7231790286609372577804) (lf 3178773) (lf 3178773)))) (node (node (node (lf 2617368583) (lf 3227987) (lf 7231952420594004721684) (lf 2617368583)) (node (lf 128105521160359) (lf 85771570872336) (lf 1098999263142838352) (lf 128105521160359)) (node (lf 120410953392339) (lf 131953610063926) (lf 120410953392339) (lf 120410953392339)) (node (lf 13577380161132323209264) (lf 860285396503117862) (lf 13577380161132323209264) (lf 13577380161132323209264))) (node (node (lf 44533509398541) (lf 878294295977984016) (lf 9002893903664964468772) (lf 44533509398541)) (node (lf 837769598262853778) (lf 783718697226534936) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 16644833494) (lf 963883575726948424) (lf 16644833494) (lf 16644833494)) (node (lf 13872528070710259515448) (lf 1004413779524010034) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 12550627467) (lf 107213658587176) (lf 891813885987192880) (lf 12550627467)) (node (lf 8389107741) (lf 102265050841116) (lf 8389107741) (lf 8389107741)) (node (lf 1843297) (lf 8855446081551400173658) (lf 1843297) (lf 1843297)) (node (lf 2105595) (lf 1004423676470984774) (lf 2105595) (lf 2105595))) (node (node (lf 270365) (lf 116559171977288) (lf 8560199078488010473528) (lf 270365)) (node (lf 99740291233317385788735498) (lf 819747495990444072) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1908841) (lf 1004396185324437524) (lf 1908841) (lf 1908841)) (node (lf 3490079) (lf 846753699786522636) (lf 3490079) (lf 3490079)))) (node (node (node (lf 92368641507460) (lf 3408225) (lf 8117450179329202356244) (lf 92368641507460)) (node (lf 15772016811) (lf 7822203192758487072784) (lf 15772016811) (lf 15772016811)) (node (lf 51132995625029) (lf 16912449608) (lf 51132995625029) (lf 51132995625029)) (node (lf 16443662547) (lf 1044940128051331110) (lf 16443662547) (lf 16443662547))) (node (node (lf 14161191059) (lf 1080971122617221136) (lf 828753594659766310) (lf 14161191059)) (node (lf 7010591510958326464662) (lf 12214255640) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9224371956933029675162) (lf 1008926169741606984) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2056315) (lf 105015709139000) (lf 2056315) (lf 2056315))) (node (node (lf 86322065875085) (lf 12483584058) (lf 107757508788272) (lf 86322065875085)) (node (lf 565315) (lf 7896044218846057807900) (lf 565315) (lf 565315)) (node (lf 106994141370981130044981282) (lf 134153237332063) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8658067577) (lf 1098989372571549770) (lf 8658067577) (lf 8658067577))) (node (node (lf 1351843) (lf 1008919577168183374) (lf 891816085681651772) (lf 1351843)) (node (lf 5436383245) (lf 8265105207707556298792) (lf 5436383245) (lf 5436383245)) (node (lf 132506789388457) (lf 81370236452884) (lf 132506789388457) (lf 132506789388457)) (node (lf 3244337) (lf 8560117989505461846028) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 1597573) (lf 3506497) (lf 990868890010124300) (lf 1597573)) (node (lf 100617059377319) (lf 1008926176385433690) (lf 990899676335702084) (lf 100617059377319)) (node (lf 6510223439) (lf 6863008546213539004462) (lf 6510223439) (lf 6510223439)) (node (lf 16846250155) (lf 1004400584444756004) (lf 16846250155) (lf 16846250155))) (node (node (lf 1946296333) (lf 3506545) (lf 7231871364596804927524) (lf 1946296333)) (node (lf 61026184060967) (lf 1008885487811231760) (lf 61026184060967) (lf 61026184060967)) (node (lf 16443482325) (lf 131956428636256) (lf 16443482325) (lf 16443482325)) (node (lf 139104933028069) (lf 105015977410608) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 116558702747780) (lf 131952334995480) (lf 891803991053746214) (lf 116558702747780)) (node (lf 136351858475176) (lf 954876376337989656) (lf 136351858475176) (lf 136351858475176)) (node (lf 68725718556701) (lf 8855419053356566134862) (lf 68725718556701) (lf 68725718556701)) (node (lf 114852675792889672658288700) (lf 891820491177246788) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 270363) (lf 837769597188259894) (lf 9002857882564526833714) (lf 270363)) (node (lf 43435608825863) (lf 8855401011470265925660) (lf 43435608825863) (lf 43435608825863)) (node (lf 7852564549) (lf 1004410478438940684) (lf 7852564549) (lf 7852564549)) (node (lf 3285391) (lf 1098993765584724050) (lf 3285391) (lf 3285391)))) (node (node (node (lf 4630683653) (lf 3391821) (lf 7748380189865518874644) (lf 4630683653)) (node (lf 57727112241189) (lf 783705503086870544) (lf 990902974870585418) (lf 57727112241189)) (node (lf 53331750363153) (lf 9150566940944269787182) (lf 53331750363153) (lf 53331750363153)) (node (lf 16175194319) (lf 945860936114782244) (lf 16175194319) (lf 16175194319))) (node (node (lf 9731956875) (lf 3416479) (lf 828752496758816804) (lf 9731956875)) (node (lf 7583703081) (lf 9150548910053085855760) (lf 7583703081) (lf 7583703081)) (node (lf 16577650887) (lf 9150593966940080570422) (lf 16577650887) (lf 16577650887)) (node (lf 16712130775) (lf 120952655151152) (lf 16712130775) (lf 16712130775))) (node (node (lf 1261038684137005078) (lf 981874339434151964) (lf 7305793452179133595690) (lf 1261038684137005078)) (node (lf 138001260109995) (lf 7822176177757792567324) (lf 138001260109995) (lf 138001260109995)) (node (lf 1135030266232520860) (lf 8855446078252865290324) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 139104664395965) (lf 1044942872669577284) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 1269903) (lf 1135014320695902262) (lf 7305793459875714990136) (lf 1269903)) (node (lf 57729796874311) (lf 9297942731852075089960) (lf 57729796874311) (lf 57729796874311)) (node (lf 7047274535) (lf 1044912086343999500) (lf 7047274535) (lf 7047274535)) (node (lf 3375385) (lf 6789140486433576091660) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1237127) (lf 3490133) (lf 8117396136133673811988) (lf 1237127)) (node (lf 15637749925) (lf 7895909104260166680592) (lf 9003056064037875679324) (lf 15637749925)) (node (lf 120410819158163) (lf 116560715481146) (lf 120410819158163) (lf 120410819158163)) (node (lf 13577380161131920359472) (lf 860290894061338662) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 10035389090458612408332) (lf 878301992559493136) (lf 8117477209723059650596) (lf 10035389090458612408332)) (node (lf 8929061901273685835922) (lf 927833887449874456) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 67626072694859) (lf 1117005965339246664) (lf 67626072694859) (lf 67626072694859)) (node (lf 136905775554793) (lf 990896933328093234) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 15944730714125) (lf 878301994572759086) (lf 990893079265738800) (lf 15944730714125)) (node (lf 139100906021021) (lf 119857237147676) (lf 139100906021021) (lf 139100906021021)) (node (lf 106390194929471084095471648) (lf 9298240000213807661152) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 2105535) (lf 1098987168514957382) (lf 2105535) (lf 2105535))) (node (node (lf 6509830169) (lf 119859854393416) (lf 1044936275599687736) (lf 6509830169)) (node (lf 1053962173398212802) (lf 9150404808059149271080) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 66528037642313) (lf 1004400583371014164) (lf 66528037642313) (lf 66528037642313)) (node (lf 3227941) (lf 945832893065068556) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1138699) (lf 3514795) (lf 9002902902068126203924) (lf 1138699)) (node (lf 8633913991695749628042) (lf 100065222246416) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 46734814781461) (lf 123159127523406) (lf 46734814781461) (lf 46734814781461)) (node (lf 16846315731) (lf 860288695306485802) (lf 16846315731) (lf 16846315731))) (node (node (lf 14161240211) (lf 107214061027352) (lf 1044926379994775590) (lf 14161240211)) (node (lf 9076653868811560468630) (lf 14362001432) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510321755) (lf 1117015860944044104) (lf 6510321755) (lf 6510321755)) (node (lf 8255135803) (lf 990896933730746424) (lf 8255135803) (lf 8255135803))) (node (node (lf 121508719730843) (lf 13825761358) (lf 1098986069003108400) (lf 121508719730843)) (node (lf 1614019) (lf 963856087936204828) (lf 1614019) (lf 1614019)) (node (lf 1876163) (lf 860277698176778252) (lf 1876163) (lf 1876163)) (node (lf 8658034801) (lf 115455096930384) (lf 8658034801) (lf 8658034801))) (node (node (lf 1351717) (lf 1117005970372755534) (lf 8560199080687033729084) (lf 1351717)) (node (lf 1695823) (lf 9150593959243499175976) (lf 1695823) (lf 1695823)) (node (lf 9150666052579048063144) (lf 1004418175557320724) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3227955) (lf 8560136003903971360780) (lf 3227955) (lf 3227955))))) (node (node (node (node (lf 1597575) (lf 3195205) (lf 8560280119092047478796) (lf 1597575)) (node (lf 127005875314855) (lf 1135026965952036954) (lf 8560235113882099269700) (lf 127005875314855)) (node (lf 62127843434569) (lf 7822257252446690033710) (lf 62127843434569) (lf 62127843434569)) (node (lf 2072811) (lf 1004406082002976804) (lf 2072811) (lf 2072811))) (node (node (lf 10537246859) (lf 3309941) (lf 828752495148138532) (lf 10537246859)) (node (lf 131403384971431) (lf 7896134284241535614992) (lf 131403384971431) (lf 131403384971431)) (node (lf 16443416725) (lf 138554572243056) (lf 16443416725) (lf 16443416725)) (node (lf 9298276040563618513108) (lf 108864469516336) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 5838921751) (lf 138549404860440) (lf 8560199068592405823526) (lf 5838921751)) (node (lf 33539064487979) (lf 1080977167783411736) (lf 33539064487979) (lf 33539064487979)) (node (lf 139103322218715) (lf 9150593980134220103758) (lf 139103322218715) (lf 139103322218715)) (node (lf 16980599029) (lf 909834883244310596) (lf 16980599029) (lf 16980599029))) (node (node (lf 221207) (lf 927841589735833654) (lf 891810588123512882) (lf 221207)) (node (lf 98531217785703672605851654) (lf 9150593952646429409308) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16443580645) (lf 909832137485139980) (lf 16443580645) (lf 16443580645)) (node (lf 3195149) (lf 1098999268176199772) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1351813) (lf 3457359) (lf 828743699055116308) (lf 1351813)) (node (lf 31339370061861) (lf 927820693310210064) (lf 8560235117180634153034) (lf 31339370061861)) (node (lf 1728595) (lf 9298239972726016966702) (lf 1728595) (lf 1728595)) (node (lf 16040911055) (lf 1004423674189283364) (lf 16040911055) (lf 16040911055))) (node (node (lf 11745222795) (lf 3359103) (lf 846766895268331556) (lf 11745222795)) (node (lf 63225878470707) (lf 9150566924451595370512) (lf 63225878470707) (lf 63225878470707)) (node (lf 15101255893) (lf 8265096210403906191418) (lf 15101255893) (lf 15101255893)) (node (lf 16577781975) (lf 134155384815664) (lf 16577781975) (lf 16577781975))) (node (node (lf 6107144219) (lf 1080971123422527516) (lf 990885382684540970) (lf 6107144219)) (node (lf 9224227824150620029098) (lf 95667980976156) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 794719) (lf 8265123247394833252438) (lf 794719) (lf 794719)) (node (lf 1056887) (lf 1099000917779185732) (lf 1056887) (lf 1056887))) (node (node (lf 1564823) (lf 963877535123947578) (lf 8117450199120411656248) (lf 1564823)) (node (lf 1477237857751474244) (lf 113260972589096) (lf 1477237857751474244) (lf 1477237857751474244)) (node (lf 15638257863) (lf 1099000914021089292) (lf 15638257863) (lf 15638257863)) (node (lf 3522841) (lf 738667310071709708) (lf 3522841) (lf 3522841)))) (node (node (node (lf 13355835527) (lf 3391835) (lf 7305757411287486660628) (lf 13355835527)) (node (lf 32438747488267) (lf 92368640737296) (lf 32438747488267) (lf 32438747488267)) (node (lf 133605092909203) (lf 138550948364346) (lf 133605092909203) (lf 133605092909203)) (node (lf 1990771) (lf 1004411579695415334) (lf 1990771) (lf 1990771))) (node (node (lf 1204243) (lf 927848735286345744) (lf 990882084149657636) (lf 1204243)) (node (lf 30239992635415) (lf 1134999473395925016) (lf 30239992635415) (lf 30239992635415)) (node (lf 138003542139091) (lf 1008922871206674504) (lf 138003542139091) (lf 138003542139091)) (node (lf 141303956283625) (lf 882810542673657912) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 51129237020685) (lf 954870335063883822) (lf 891816085010481200) (lf 51129237020685)) (node (lf 1564855) (lf 138548935098396) (lf 1564855) (lf 1564855)) (node (lf 17248821409) (lf 105014367084580) (lf 17248821409) (lf 17248821409)) (node (lf 2056383) (lf 122609103142986) (lf 2056383) (lf 2056383))) (node (node (lf 10805813393) (lf 131954482479176) (lf 9003002001051137835064) (lf 10805813393)) (node (lf 8634058124478159274122) (lf 981877083783888936) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 108807751488355205487820872) (lf 882810540257738772) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3162407) (lf 7231925394598193938444) (lf 3162407) (lf 3162407)))) (node (node (node (lf 5033517067) (lf 3309923) (lf 945837291111841812) (lf 5033517067)) (node (lf 1548459) (lf 116557896908816) (lf 1548459) (lf 1548459)) (node (lf 64327672045589) (lf 117661971955796) (lf 64327672045589) (lf 64327672045589)) (node (lf 2007157) (lf 1004411579963850794) (lf 2007157) (lf 2007157))) (node (node (lf 46731190542357) (lf 107214597963800) (lf 7231952430489609371686) (lf 46731190542357)) (node (lf 8120639543) (lf 16912449560) (lf 8120639543) (lf 8120639543)) (node (lf 51133398294557) (lf 7896161339924160348238) (lf 51133398294557) (lf 51133398294557)) (node (lf 16980598971) (lf 882810542942093372) (lf 16980598971) (lf 16980598971))) (node (node (lf 121506840682637) (lf 14362632278) (lf 945866977925742640) (lf 121506840682637)) (node (lf 1613893) (lf 1134992876326420508) (lf 1613893) (lf 1613893)) (node (lf 1892547) (lf 860280996711710732) (lf 1892547) (lf 1892547)) (node (lf 1056881) (lf 122610311200848) (lf 1056881) (lf 1056881))) (node (node (lf 10773348921001831055364) (lf 1008922875703066708) (lf 1044938474622943292) (lf 10773348921001831055364)) (node (lf 100949364644900102929465358) (lf 9298275998224501112872) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1117024664621449384) (lf 1044916484390510612) (lf 1117024664621449384) (lf 1117024664621449384)) (node (lf 3424567) (lf 882782498147827724) (lf 3424567) (lf 3424567)))))) (node (node (node (node (node (lf 155655) (lf 3522875) (lf 9002902897670079692812) (lf 155655)) (node (lf 1368103) (lf 1135023667417153620) (lf 891820483728162884) (lf 1368103)) (node (lf 131405532684431) (lf 116559910174766) (lf 131405532684431) (lf 131405532684431)) (node (lf 1958123) (lf 1004393987374891044) (lf 1958123) (lf 1958123))) (node (node (lf 11476787339) (lf 3309929) (lf 8560235087493820203028) (lf 11476787339)) (node (lf 1548429) (lf 136349106503696) (lf 1548429) (lf 1548429)) (node (lf 16443416787) (lf 123159664394326) (lf 16443416787) (lf 16443416787)) (node (lf 13724936103172250681428) (lf 990885382885965866) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 117108525670547) (lf 116559171977240) (lf 7453367402570055188518) (lf 117108525670547)) (node (lf 8120639529) (lf 116553870278680) (lf 8120639529) (lf 8120639529)) (node (lf 68725987057749) (lf 9298113889528636407886) (lf 68725987057749) (lf 68725987057749)) (node (lf 16846119099) (lf 103360469008444) (lf 16846119099) (lf 16846119099))) (node (node (lf 121508719730829) (lf 15033983072) (lf 134148203872304) (lf 121508719730829)) (node (lf 116561454579844) (lf 9150512887853136592924) (lf 116561454579844) (lf 116561454579844)) (node (lf 1990851) (lf 1004400582834143244) (lf 1990851) (lf 1990851)) (node (lf 17249018097) (lf 134148203995216) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 1597587) (lf 3211591) (lf 738671708118220820) (lf 1597587)) (node (lf 8486322024707362447522) (lf 1135030262339436640) (lf 909835981749305414) (lf 8486322024707362447522)) (node (lf 6510223433) (lf 1080959575597318190) (lf 6510223433) (lf 6510223433)) (node (lf 138554573144292) (lf 891802892548751396) (lf 138554573144292) (lf 138554573144292))) (node (node (lf 702640716170477700) (lf 3449251) (lf 1044925280483147812) (lf 702640716170477700)) (node (lf 1071961176664227982) (lf 8265096187314162008080) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1761367) (lf 963870381587365942) (lf 1761367) (lf 1761367)) (node (lf 1135043461982748884) (lf 122609103093808) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 14429905047) (lf 878301993364799516) (lf 9002956955159259398182) (lf 14429905047)) (node (lf 11585104750433446281258) (lf 1080987063388209176) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 139103322218709) (lf 8043744303011894837332) (lf 139103322218709) (lf 139103322218709)) (node (lf 17249050869) (lf 945863686705791044) (lf 17249050869) (lf 17249050869))) (node (node (lf 10551960966120767406094) (lf 1008906383028650038) (lf 9003056040948131495986) (lf 10551960966120767406094)) (node (lf 1035945575865442498) (lf 6862972514117985091624) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 1876133) (lf 945860934504169484) (lf 1876133) (lf 1876133)) (node (lf 3457297) (lf 666609713886167052) (lf 3457297) (lf 3457297)))) (node (node (node (lf 13221666949) (lf 3342673) (lf 990873288056373268) (lf 13221666949)) (node (lf 11342766245) (lf 1116971880478343184) (lf 1044950569250865232) (lf 11342766245)) (node (lf 102158438002440724053245970) (lf 116560447045686) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 70926084153393) (lf 1099000915631702052) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 7600842263877932630150) (lf 89619861536784) (lf 7748515306650433257508) (lf 7600842263877932630150)) (node (lf 133603213631667) (lf 85766739034136) (lf 133603213631667) (lf 133603213631667)) (node (lf 15034138836) (lf 9298167921729048674362) (lf 15034138836) (lf 15034138836)) (node (lf 66528440393833) (lf 1004410480989077554) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 14698127515) (lf 783718705078321192) (lf 1098976173398310960) (lf 14698127515)) (node (lf 4094124061) (lf 8855220867485170778140) (lf 4094124061) (lf 4094124061)) (node (lf 1827035) (lf 9150593984532266614870) (lf 1827035) (lf 1827035)) (node (lf 974959) (lf 945864779774967878) (lf 974959) (lf 974959))) (node (node (lf 1318945) (lf 1135014320964337722) (lf 8560181064089500958776) (lf 1318945)) (node (lf 6107521035) (lf 131952670539816) (lf 6107521035) (lf 6107521035)) (node (lf 16577781927) (lf 747678908379611156) (lf 16577781927) (lf 16577781927)) (node (lf 3522845) (lf 7453232280287582666764) (lf 3522845) (lf 3522845)))) (node (node (node (lf 11342585989) (lf 3342685) (lf 9002857866071852417044) (lf 11342585989)) (node (lf 10994736881380117200906) (lf 95667175669776) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 8929206032956583854226) (lf 15033172040) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 7718199347) (lf 1004418176765280294) (lf 7718199347) (lf 7718199347))) (node (node (lf 10134659219) (lf 1008895936393117712) (lf 9003056033251550101540) (lf 10134659219)) (node (lf 101717107957927) (lf 1080959575597105176) (lf 101717107957927) (lf 101717107957927)) (node (lf 138003407855819) (lf 1008923970718318664) (lf 138003407855819) (lf 138003407855819)) (node (lf 17249018041) (lf 1004411580903374904) (lf 17249018041) (lf 17249018041))) (node (node (lf 85837127663781805736280076) (lf 1135014320159031342) (lf 1098981670956531760) (lf 85837127663781805736280076)) (node (lf 1441222253529727008) (lf 837755297430192156) (lf 1441222253529727008) (lf 1441222253529727008)) (node (lf 876647) (lf 107764958093380) (lf 876647) (lf 876647)) (node (lf 1958079) (lf 1044946177043005514) (lf 1958079) (lf 1958079))) (node (node (lf 319523) (lf 954876383787122766) (lf 8117450201319434911804) (lf 319523)) (node (lf 5033730061) (lf 8265069178910537269288) (lf 5033730061) (lf 5033730061)) (node (lf 132506789404841) (lf 909808494965243924) (lf 132506789404841) (lf 132506789404841)) (node (lf 3195179) (lf 7453313345080875483148) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 1138821) (lf 3408193) (lf 8560199054298754662412) (lf 1138821)) (node (lf 88859811120685952419553314) (lf 1080981571400237142) (lf 8560199085085080240196) (lf 88859811120685952419553314)) (node (lf 1071978770998018190) (lf 131953073193006) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16040943819) (lf 90166329212964) (lf 16040943819) (lf 16040943819))) (node (node (lf 13624500363) (lf 3441009) (lf 9003056024455457079316) (lf 13624500363)) (node (lf 26941189349391) (lf 954842291477479440) (lf 26941189349391) (lf 26941189349391)) (node (lf 117112149942421) (lf 131956025983066) (lf 117112149942421) (lf 117112149942421)) (node (lf 139104933028083) (lf 122607492284464) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 116558702747794) (lf 119859854393368) (lf 8560172046994641551398) (lf 116558702747794)) (node (lf 12416630952) (lf 131948912115736) (lf 12416630952) (lf 12416630952)) (node (lf 68725987057693) (lf 9150548944137946316878) (lf 68725987057693) (lf 68725987057693)) (node (lf 70926889558077) (lf 990895278490615868) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 8117414157133615939724) (lf 16644595832) (lf 828760193340211250) (lf 8117414157133615939724)) (node (lf 1630279) (lf 9150539909450900865052) (lf 1630279) (lf 1630279)) (node (lf 7852597349) (lf 1004406080392364044) (lf 7852597349) (lf 7852597349)) (node (lf 3162371) (lf 1044950575089516626) (lf 3162371) (lf 3162371)))) (node (node (node (lf 2483134469) (lf 3457353) (lf 9002749779680795328532) (lf 2483134469)) (node (lf 1384489) (lf 1135043456478969976) (lf 1098987168514834502) (lf 1384489)) (node (lf 6510223377) (lf 8855364992568851546158) (lf 6510223377) (lf 6510223377)) (node (lf 7449731119) (lf 105014366961700) (lf 7449731119) (lf 7449731119))) (node (node (lf 3154239499) (lf 3219847) (lf 6936804524210208047140) (lf 3154239499)) (node (lf 7583703087) (lf 8043744265628499492880) (lf 7583703087) (lf 7583703087)) (node (lf 14430134471) (lf 7896134305132256542774) (lf 14430134471) (lf 14430134471)) (node (lf 7986667575) (lf 115455096930352) (lf 7986667575) (lf 7986667575))) (node (node (lf 1261025489527685140) (lf 927848736091652124) (lf 6936804527508742930474) (lf 1261025489527685140)) (node (lf 138001394393267) (lf 92369446043676) (lf 138001394393267) (lf 138001394393267)) (node (lf 1135030266232520916) (lf 8855419056655101018196) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 141304224522429) (lf 990899676537126980) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 1564833) (lf 1116992774085738550) (lf 846777890384609336) (lf 1564833)) (node (lf 8486466157489704943750) (lf 8264925063722461151272) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1892455) (lf 990868890211549196) (lf 1892455) (lf 1892455)) (node (lf 3277077) (lf 666609716033650700) (lf 3277077) (lf 3277077)))) (node (node (node (lf 2617434119) (lf 3277139) (lf 7453313349478921994260) (lf 2617434119)) (node (lf 15637749927) (lf 702640711539064848) (lf 1099005860212703312) (lf 15637749927)) (node (lf 133605092925651) (lf 136351656640566) (lf 133605092925651) (lf 133605092925651)) (node (lf 13577312605488242360368) (lf 1004400584578973734) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 10035389090457605750796) (lf 878297594512916496) (lf 891802891542118436) (lf 10035389090457605750796)) (node (lf 1089973376620322978) (lf 11274616856) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 16644833492) (lf 981897974504865864) (lf 16644833492) (lf 16644833492)) (node (lf 13872496543863466164280) (lf 105015306485810) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 14698111115) (lf 1080956280485314600) (lf 909828284765110320) (lf 14698111115)) (node (lf 1423205656064114716) (lf 10469572636) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 12987084341976450695248) (lf 9298167939321234718810) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 2105591) (lf 1044943978019749958) (lf 2105591) (lf 2105591))) (node (node (lf 6509830173) (lf 117658683621448) (lf 9002920936257845018680) (lf 6509830173)) (node (lf 129207314800843) (lf 7600878305864728363048) (lf 129207314800843) (lf 129207314800843)) (node (lf 66527500755017) (lf 105013292957716) (lf 66527500755017) (lf 66527500755017)) (node (lf 3522847) (lf 882782497342357516) (lf 3522847) (lf 3522847)))) (node (node (node (lf 11275387012) (lf 3440993) (lf 8560172037099036901396) (lf 11275387012)) (node (lf 12550758539) (lf 8264925050528321617936) (lf 12550758539) (lf 12550758539)) (node (lf 64327672045651) (lf 116562057658446) (lf 64327672045651) (lf 64327672045651)) (node (lf 16443662515) (lf 1098983323579875366) (lf 16443662515) (lf 16443662515))) (node (node (lf 12013723795) (lf 1116999919636250640) (lf 846767993437683750) (lf 12013723795)) (node (lf 9076653869361651925158) (lf 589848) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9224371956933029609626) (lf 1080983764853276744) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 8389615731) (lf 101161445752888) (lf 8389615731) (lf 8389615731))) (node (node (lf 103914386186389) (lf 13087752250) (lf 945863679390810160) (lf 103914386186389)) (node (lf 581699) (lf 8855274910680699322396) (lf 581699) (lf 581699)) (node (lf 1892581) (lf 860268902083624972) (lf 1892581) (lf 1892581)) (node (lf 8658067569) (lf 1098989367538212938) (lf 8658067569) (lf 8658067569))) (node (node (lf 1368227) (lf 1008919579315667022) (lf 8560181066288524214332) (lf 1368227)) (node (lf 6241787917) (lf 8855401018067335692328) (lf 6241787917) (lf 6241787917)) (node (lf 136904835899561) (lf 122605479264276) (lf 136904835899561) (lf 136904835899561)) (node (lf 3326257) (lf 9002839847275296391180) (lf 3326257) (lf 3326257))))) (node (node (node (node (lf 1138823) (lf 3522881) (lf 1044912086343876620) (lf 1138823)) (node (lf 96218610196615) (lf 1080983768276009050) (lf 1044942872669454404) (lf 96218610196615)) (node (lf 7583965263) (lf 8264961095818015064110) (lf 7583965263) (lf 7583965263)) (node (lf 15772246187) (lf 860288694903832612) (lf 15772246187) (lf 15772246187))) (node (node (lf 9887580933094851559428) (lf 3539313) (lf 7453232293481722200100) (lf 9887580933094851559428)) (node (lf 25841409253391) (lf 1080943082922901520) (lf 25841409253391) (lf 25841409253391)) (node (lf 14832803989) (lf 136354475212896) (lf 14832803989) (lf 14832803989)) (node (lf 139104933028053) (lf 107764957872176) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1237015) (lf 131954482479128) (lf 8117459196424061763622) (lf 1237015)) (node (lf 136351858475176) (lf 963883575726948376) (lf 136351858475176) (lf 136351858475176)) (node (lf 8389369885) (lf 9150566958536455831630) (lf 8389369885) (lf 8389369885)) (node (lf 14020102025499227422780) (lf 891820484734795844) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 270359) (lf 878304194132918326) (lf 7453367409167124955186) (lf 270359)) (node (lf 56630687899719) (lf 8265123215508996046876) (lf 56630687899719) (lf 56630687899719)) (node (lf 7852564517) (lf 891817738975625228) (lf 7852564517) (lf 7852564517)) (node (lf 3326211) (lf 1044956072647655516) (lf 3326211) (lf 3326211)))) (node (node (node (lf 4630814725) (lf 3359055) (lf 9002758786880050085908) (lf 4630814725)) (node (lf 31339370061863) (lf 9663873040) (lf 1044946171204337738) (lf 31339370061863)) (node (lf 62127843385361) (lf 8855446057362144362542) (lf 62127843385361) (lf 62127843385361)) (node (lf 16175194287) (lf 945846088077295652) (lf 16175194287) (lf 16175194287))) (node (node (lf 9731956871) (lf 3441021) (lf 8560118002699601379364) (lf 9731956871)) (node (lf 7583703057) (lf 9298122862643030704144) (lf 7583703057) (lf 7583703057)) (node (lf 14430036119) (lf 9150666024534118629430) (lf 14430036119) (lf 14430036119)) (node (lf 16712130743) (lf 122610311200816) (lf 16712130743) (lf 16712130743))) (node (node (lf 1261038684137005076) (lf 1008895937198424092) (lf 882798990822244394) (lf 1261038684137005076)) (node (lf 138001260109979) (lf 8264898035527627112476) (lf 138001260109979) (lf 138001260109979)) (node (lf 1135028616763703452) (lf 9298167936022699835476) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 16980353213) (lf 1044957722250641476) (lf 16980353213) (lf 16980353213))) (node (node (lf 1564827) (lf 107214866546746) (lf 7453367412465659838520) (lf 1564827)) (node (lf 57729796874309) (lf 100066832859176) (lf 57729796874309) (lf 57729796874309)) (node (lf 6912794663) (lf 1044957718492545036) (lf 6912794663) (lf 6912794663)) (node (lf 3408153) (lf 6936714439023520940044) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1368199) (lf 3359063) (lf 8560117993903508357140) (lf 1368199)) (node (lf 15637881001) (lf 8264843985735028801552) (lf 15637881001) (lf 15637881001)) (node (lf 133604958691475) (lf 123157785346106) (lf 133604958691475) (lf 133604958691475)) (node (lf 16175194345) (lf 882810541465698342) (lf 16175194345) (lf 16175194345))) (node (node (lf 9731956877) (lf 89619861930000) (lf 8560199067492894195748) (lf 9731956877)) (node (lf 1499191) (lf 1008898681950502936) (lf 1499191) (lf 1499191)) (node (lf 104576584825608357357961242) (lf 1135020364117164104) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16712130805) (lf 1044940128856637490) (lf 16712130805) (lf 16712130805))) (node (node (lf 33537051025429) (lf 878304193596047406) (lf 1044936275599491120) (lf 33537051025429)) (node (lf 16980091037) (lf 123155772080156) (lf 16980091037) (lf 16980091037)) (node (lf 12987084341976450596896) (lf 9298276029010826690656) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 2056439) (lf 1099000917913403462) (lf 2056439) (lf 2056439))) (node (node (lf 270353) (lf 123156241842248) (lf 1098979471933440056) (lf 270353)) (node (lf 981897982089117834) (lf 837761894499958824) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 66528037642281) (lf 860288693830090772) (lf 66528037642281) (lf 66528037642281)) (node (lf 3260709) (lf 990868890009862156) (lf 3260709) (lf 3260709)))) (node (node (node (lf 2885787659) (lf 3539297) (lf 909808493958610964) (lf 2885787659)) (node (lf 11476967565) (lf 102264245534736) (lf 11476967565) (lf 11476967565)) (node (lf 64327135158293) (lf 131955220676686) (lf 64327135158293) (lf 64327135158293)) (node (lf 16846315699) (lf 860290894329774122) (lf 16846315699) (lf 16846315699))) (node (node (lf 14161436819) (lf 1335320) (lf 6936777503711955402790) (lf 14161436819)) (node (lf 1515577) (lf 15033171992) (lf 1515577) (lf 1515577)) (node (lf 68725987057755) (lf 1135030259721961544) (lf 68725987057755) (lf 68725987057755)) (node (lf 16980599027) (lf 1044940129259290680) (lf 16980599027) (lf 16980599027))) (node (node (lf 88521223348365) (lf 13826023502) (lf 108857020432432) (lf 88521223348365)) (node (lf 1630403) (lf 1008892084880998428) (lf 1630403) (lf 1630403)) (node (lf 1876131) (lf 738667311078342668) (lf 1876131) (lf 1876131)) (node (lf 8658034785) (lf 122609640030288) (lf 8658034785) (lf 8658034785))) (node (node (lf 1315073083908046852) (lf 1135020368882270286) (lf 9002920938456868274236) (lf 1315073083908046852)) (node (lf 44535523139655) (lf 9298167911833444024360) (lf 44535523139655) (lf 44535523139655)) (node (lf 1080992019110461608) (lf 990873288258060308) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3309875) (lf 9002857861673805905932) (lf 3309875) (lf 3309875))))) (node (node (node (node (lf 1204363) (lf 3260741) (lf 738671705970737172) (lf 1204363)) (node (lf 100617059360903) (lf 1080987066810892384) (lf 9002956971651933814852) (lf 100617059360903)) (node (lf 44535523123217) (lf 9150422825756193669166) (lf 44535523123217) (lf 44535523123217)) (node (lf 16980517093) (lf 882810541331480612) (lf 16980517093) (lf 16980517093))) (node (node (lf 86321394720901) (lf 3342709) (lf 846766893926055972) (lf 86321394720901)) (node (lf 131403384971407) (lf 8265069165716397735952) (lf 131403384971407) (lf 131403384971407)) (node (lf 121510330671253) (lf 138555109113976) (lf 121510330671253) (lf 121510330671253)) (node (lf 1135043461982863588) (lf 108858027065392) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 12282159251) (lf 878297595318222876) (lf 945847186716491814) (lf 12282159251)) (node (lf 67624059232299) (lf 981901273039798296) (lf 67624059232299) (lf 67624059232299)) (node (lf 123709890977949) (lf 9298167932724164952142) (lf 123709890977949) (lf 123709890977949)) (node (lf 139105067245789) (lf 1004413780731969604) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 221199) (lf 927848737836482614) (lf 9002902918560800620594) (lf 221199)) (node (lf 98531217821732469624815622) (lf 9298239962830412316700) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15638241477) (lf 909804096918732812) (lf 15638241477) (lf 15638241477)) (node (lf 3244301) (lf 1098999263142862940) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1613957) (lf 3490127) (lf 846758097833033748) (lf 1613957)) (node (lf 57727649128485) (lf 954842291477086224) (lf 9002956974950468698186) (lf 57727649128485)) (node (lf 50033618231379) (lf 9298276001523035996206) (lf 50033618231379) (lf 50033618231379)) (node (lf 16040911023) (lf 1044940127917113380) (lf 16040911023) (lf 16040911023))) (node (node (lf 13892706443) (lf 3383707) (lf 8560136017098110894116) (lf 13892706443)) (node (lf 11289668611578869858322) (lf 8855446040869469945872) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 16711868629) (lf 9150539925943575281722) (lf 16711868629) (lf 16711868629)) (node (lf 16577781943) (lf 860288695843356722) (lf 16577781943) (lf 16577781943))) (node (node (lf 6107389979) (lf 1116982328255512604) (lf 1044928579018293290) (lf 6107389979)) (node (lf 9224227824150620029082) (lf 6862972507520915324956) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 778331) (lf 8855419057754612645974) (lf 778331) (lf 778331)) (node (lf 1056879) (lf 1004413780866187334) (lf 1056879) (lf 1056879))) (node (node (lf 1826967) (lf 981891933633462330) (lf 8560172056890246201400) (lf 1826967)) (node (lf 1663051) (lf 116559507521576) (lf 1663051) (lf 1663051)) (node (lf 15638257831) (lf 860277698713649172) (lf 15638257831) (lf 15638257831)) (node (lf 3375389) (lf 8117306059743079727116) (lf 3375389) (lf 3375389)))) (node (node (node (lf 11208417415) (lf 3440987) (lf 7453331363877431509012) (lf 11208417415)) (node (lf 58827831894059) (lf 756683907067609104) (lf 58827831894059) (lf 58827831894059)) (node (lf 133605361344659) (lf 13825065032) (lf 133605361344659) (lf 133605361344659)) (node (lf 7986913395) (lf 1004413778718703654) (lf 7986913395) (lf 7986913395))) (node (node (lf 1543675923) (lf 954852740864573456) (lf 1044925280483409956) (lf 1543675923)) (node (lf 65424633258023) (lf 11677319192) (lf 65424633258023) (lf 65424633258023)) (node (lf 121510733439131) (lf 1080980466318344264) (lf 121510733439131) (lf 121510733439131)) (node (lf 17249018101) (lf 882806688410271800) (lf 17249018101) (lf 17249018101))) (node (node (lf 51131384569877) (lf 963877534318641198) (lf 909830483788398640) (lf 51131384569877)) (node (lf 1564847) (lf 819740898920677404) (lf 1564847) (lf 1564847)) (node (lf 1153045214564941984) (lf 105014769737770) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 2023663) (lf 945866978798223434) (lf 2023663) (lf 2023663))) (node (node (lf 15100813469) (lf 136350381572168) (lf 7305793462074738245692) (lf 15100813469)) (node (lf 5436432453) (lf 1008898681950765096) (lf 5436432453) (lf 5436432453)) (node (lf 108807751488355205487820840) (lf 882786897200971796) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3211559) (lf 801717704855011340) (lf 3211559) (lf 3211559)))) (node (node (node (lf 9597722763) (lf 3342691) (lf 990873288056635412) (lf 9597722763)) (node (lf 1400973) (lf 117657408552976) (lf 1400973) (lf 1400973)) (node (lf 64327135043605) (lf 123159530176596) (lf 64327135043605) (lf 64327135043605)) (node (lf 68727597867123) (lf 105014769614890) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 10182728842672787832836) (lf 10939334680) (lf 7305739406784581795878) (lf 10182728842672787832836)) (node (lf 31339772715033) (lf 100060390408216) (lf 31339772715033) (lf 31339772715033)) (node (lf 8389369947) (lf 8043735292514105196622) (lf 8389369947) (lf 8389369947)) (node (lf 16846315739) (lf 882808887433527356) (lf 16846315739) (lf 16846315739))) (node (node (lf 121508719763613) (lf 14362894422) (lf 990902974870536240) (lf 121508719763613)) (node (lf 5704851525) (lf 7822347314543632957468) (lf 5704851525) (lf 5704851525)) (node (lf 1892515) (lf 105012756086796) (lf 1892515) (lf 1892515)) (node (lf 1056865) (lf 127556167467088) (lf 1056865) (lf 1056865))) (node (node (lf 1315106069256880132) (lf 1008922877850550356) (lf 1098981670956695612) (lf 1315106069256880132)) (node (lf 100949364644900102929432590) (lf 100067235512366) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1925227) (lf 1098983322371915796) (lf 1925227) (lf 1925227)) (node (lf 3506487) (lf 8117450174931155845132) (lf 3506487) (lf 3506487)))))))
set_option maxRecDepth 524288 in
private def p39987 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xb4e0f982d284eb07c413a43af86ee0eba1d5c37707550e9e1bb83a687530ddc1d443d986f20f621edc37907b5119e1bd846689e3151c27844ed8a8e13b2275c54709d513be2a384ee8abf15142af536786ee4d9a9a1c37b26854e1e2d592f8a63307b498c52cd83e64b32960c35d25814e1602184a28717011c1c553838c6e196a980c0e105824c04081538182624dfe43787b9914e1ee29bec0ed02254dee15080c1017201a226fc4df03894de601a8382a61f040c9878382a6ef011c08547fd914e1ff29bac05b03894dce134833aa6e305140c451118d120e0c410889c960703845815035a06a44429b7c49700e54db63d8889c8b8f171c2df86eaa6d7186430f858aa6d3053c087536780c617241d75365818202f4014438386da0e0a9b1c53d0efe154a935c14d24d54cee99d8ad305f62f3299dc3052675442e37d85250e7111961bd8464a06b4d8c81a847f22154d8e23b847320654d861af80b911454d7e0e683470276059290dc4772435487623f847724394d760a7935b816a07129acc59b0bf11f1e40c87c6a697076c9a55357827e1bd421f84d6a6ab1bf419e502ba056431c81184712191155e29e8556a6a716fc2fc53518c6618c42c5534f90de229645388a48a1314f40e785090aa52b46183830905fa2b429a6d08d244611d49284b0386da00d4080930f0705119633c846495b72c0c56d5127828602740c45111a06e449c23a9110a403419c900847523d5462e8ba904908ea462a232c0f708c94d2e29e877f0aa64b5c1b44bd586f2185c2c5433f86b60cfa581c30505f62f5256dcb0305f22b6a9a4c0ed08cd4d1e2a4854509914d1602b822aa687151c2a48460a683171c2e18768997f09a419e42c183d60b025c7cb8f068e32fa99fc37b01da1192871c6fd067d40ae871902908da40aa871c47b08ea438a99ec37b08c94cee17c8afea67300ec037533785e6048c037533586ee16f41d55007a00e40441fb9018a667482490883f724314cc60f785bf044d0d061ad8340a65f0d6c37e8340a65b05140c7532b83ba028c06d42a786be0a9a994c5910bc54c9e0f4807704c14c9615193238c7e18ec2c5532187de0fb41f1920c989f4c8417d8309189d4c8657d82fd15d94c7e022810aa63b0d6c335866f06854c6e1ad866b0cde0cf2410c86910414c662d6804904094c5e2d5869e8f6321a43d8430b86161a2298ac5a30e661a7a989c73526231254350530f90461ece40587b2a4f7172493d440d8a8a02ec206530d8c5a1e6a985c62d056202ac14d53098172036a983c77306cd4c1629e877b08721552981c7e50fa14c063f887aca5ff4b9c3c08768a5fb0ddc2a58549075d4bee03e82648fe322b43f852f983da011410252f78b161a3c31352f581ee11a2979c37700ba03141d752f185ce49ea977c02925060b2417852ed810a0f5a975c549250a00a40a081c48fd722fc3f552e990da1f0645a87c0a52f4a5c41b52e78df21bdc2c5422983de08a2972c08507b149ee0f7927aa5c7184c1ec83d500424b8637f858aa5bf04f426c529b8a96031494d52dd810a0f6a96dc6ff08a613b296cc53d03b64b542aa92d7902a21ce43a8872a5ab076c1b552d386b61c143188768a5a3151c1ad87070ed10e260238388a59f1a5c39c52cd8cf203dc16841938cd2162c35986a2832306440d48192a59711fc070810283fb164c0fe439f8b6e01441cf52c990ae22fc3da52c78f22206a962c23f03f54b0e0a9810283ff07940ff47958f2a226c34552c18d82049c1784831906222b43e852bf8cb2195c3b452bd8cee1c1c16952bb88ee038c08152b98b2e07fa95bc1030f5f1f5c44587aea56b1b5436e8768a5671c2c30e86850cba162a958c11b0d564abe09a86d1255b1eec43a88a8914718dc153411582321ab417286d10ff622fc451410f8df613b2039c1150022043a038c073001a01c2955c6d925531b943b452a7810a182c1ec854b081e1d443ac86570e72189a951c37925454a9694f810aa547185c04783d8a543162c321866b0ed14a7e07480e703894a763f888ad11314a6e320840ca5330d7c32082a6854b0d7c15247e38a9610323ccc7990fc54a5e45f888c904b22b441847918f222092001c003000216d4108438b86ea0e2a3f2c8ad0fc9213e3ca884e800b0014000839d8b660e72441c5e30f271e4c44148278f26209a426c37509360e1a419c3750b5a0e223f9c833114221323efc7df115e1fca94ac8af0fbd0e2e2d4838a89470dd42cf83888717128c1c542a186be0a82949c7df115e1f9a948c49b251f0dd41c547dd915a1f72946c37507111fa645087e8a51716d42f1528981da1224089528790e21e9e44987a6a50b04840928028a507048c08f8028a5031bec0a384eca4ff02ac15680d2a4fb166c32d527b80c608aa93cc801117e22c23cdc8710f362244328527781d60b42353c06500ce00a2350c6a70ae61a8293ac1ab0366063a939d273237a0f9c8e5527387d20fc48db5271835a06d40c7526f85ce0c4a0fdc1e503f549b60f7857b058e08b2935c7550e9a09bc1a052698eaa1d340a2833ea4bb49744b182ad11d9499e07580290b0e0b4a932d261153e498e679842f152d2a7e213842b08262a7a930c42924bf10b420b8cd0a4bb0abc15b88cea4b7016c02f81c4871b010c1c652598082044a92bc1db06cd) (ReplayFast.packedGroup 6 0xadc63c862b2815505e31682af2815505605c941384d20a92a06d40d193550469668342a81b327ca018b5b06b250345438095056e0a1c7e9540d83c2157ca068c790176503e14380daa81b07841ad876f0a8a17641a2898f131a18aca03940b19220abc0a8851b182202e403380db038a132c04d9284a8174f74a04d3bb0ca1501e3b78517027a1bc41e0871727c2136245dc7170f8f1f1c45d5403a8062a1ca02c42b18d5500e0f082872697036c05d8c79082631aa2ecc5d926954fa62138c6aa6974d2c9f48c9703b6327c3b88bc9068a142c2aa93c510da226c9d28c5b28031bcc38b53fb827e13629a5d34b27d24fec64b53ff85560acc6088a8727fb02e499553fb885e105454393f998f24fde05d932aa6974fa464b8c9f16b60d64287834527d2325c5e493a526954fd602b8228a7e7142c9c9d3930aa94fa69f485d98c4617629f4cbc927e6077c2ec878b0abe061c9d493e927614fce9f48bc906b24e949d853f1870e0dfc8b653b1a7622f229f7c5bf04514fb62d28384a7d7046c09a53e98bb21e2c635842b08262a1c63c939d8c6a02ec32d927d273a103a9f3c14709dd4f9631583fca7c711dc90953cf8b920eb2327c6f109b117665e48c9b056a0d149f18c6b0bb2193c44bc897102e4f3c9eb53e3a7be326a9f0c80b11714f7e2148c6aa7632bec18c830522a11ef69d886508e7f03f40b246558f7a2192327c6550e7e193a9eec1cd27ad4f369e693db902a21cc2ab53d9839e14349e253d78efa0da29eac0bb01b54f4e3d48814a7a302e415253ad8a564eb29e7c1d315f54f363bf8368a79700f410253c9a5d2059a9e3c0b927414f163bf836927874b5c2aa53c18c46326a9dfc59d0bf14ef68b883ed1fad4eee40b8896a77307842af53b7807a4d5a9dac1c90a4e14746418c9101fa04f409b81650f6f1f043db53b3834604ba9d8c8950aad4ebe3dd8814a75b077c2af53ab87820e4491353a985660aac543930918214e9e40c80d3182202a40568269054a190463c489590e622529d2c2b505660aac64d8a8718224e8e05c8269274318dc152539f8c820a929cec5bd0bf14e6e2cf8384a733213c40f53978de2135a9cac3e721894e4e38b9391913621b29c7c89b0e2d4e3640a937390e64d8a9aec6f10e2d1f3641087cca6af16841025337828e3242992c05300aa07122fac59b0be9069e0d3887ca5f7034432887ab8f56225a97bc635081d01a600b8068a5df165488852e3815a034a96fc6350cb54b3e850859521514b2e2878552a58b11cc82052b98c6e0a8a959c0f70cf20b4a953c00d0032044a93fc59b254d499e31292b2997f0d749774adb8b464bda568c35d266d23161af9324822b0c0c08a48c383e6499a460c35b26e522fe2a3935c917b14fc9ab48b586be32fa459cad115b522be30292fa915b14fc96f439d86de0e72453c033257122862cb81fe83fb07940fe489386f24b8a43ac035259521a63c092ce90c7164c96242bf83d60afa0fbc1e503ed098e0f4826284cf07a4133426583d209921e6c371079920660eb927e8aab14f42aa439b86de0e6a109c1e70425083e0f3820e8423079c10841f983ca07e2130c1e904c10b0e0f582c2888f0dcc22343a186de0e82221c3730885112e1b9844a888b0dcc22244d98a7e13621fec54307f91f2e40c87ca902f206440b48079032201a3dec8190f791eae40c87aa834f21d40d3485590ea21523e2c8750f8920fe43a883e901721d443147a990ea1ea23ddc8750f75002e405800a8fdf202c3f747db90161f6a3fcc80b0ff1211643488448f4321a43d0485190d22142448c893112120f6449883c905f224c4174859914e2162416c8a71059226e45a88b290bb22d442e4835916a20d2401c8b5100521ee45f887a8f2f22fc3cb485b917e216a42bc8bf10ad20de45f8836900322fc40047fb917e1fea445c88b1135202644588089087228442147ed91421fb23cfc8a10f3d2106457884090f322b443c478f915a1e3a424c8ad10911d2e462874a90ff23043a5487d91861d2a43dc8bd0e9515b643d856c90f321e42b647cf90fe15b23e6c87d0ad9069e3e681a68f971f3c0d347c98f96069a3cbc7c9034d002e3cb800a8f1f1e3c005538b808e127c94744d78a7e135a255c541095512a62a084a8895b150425643fb8a860fea1ffc54307fd11261b984488aa714f42a9454f8a7a153a2a8c53d0aa14da62a39368a6c7076c9b1535586b64d52087c547021d4d160f7934497ab07c45ea50e386b6438a9a4c37b26914bc62e492f0a60b076498252d58efe4b52976c37925d94bd633c92f4a5bb0de496e52bd83e64af2972c37925c90e7e1b7839e87130dd41c452db8a8e4b6a451c35f11454e26021928ca523167c94852818a4a4a02426c04710990a8e1af82a285530d7c154420583da0812208c54b08210e361bc838c89d3151c274438786ea0e1a1c2c37507090f761bc83dc87af0de41eb43d586f20f5293bc1f324ed102e2a5840a8813152c204440f8a96103a177c35d05dd0bce1ae82f285eb0d7417a446186f611821a1c35b06850cf61ad833c86770d6c19d422b83de08aa113c1ef044d08b60f7822c859b07cc16642d183e60b42234c37b08d1118e1bd8462844b07bc11243ad86ee0eb225dc54909750bb61ae82ec85e30d7417842d583e60b52167c1f3059d)) (q (ReplayFast.packedGroup 6 0x327c069834d012a3fcaa25cb5b01a645841a68347193e316ca258c1104d24cbc0da8151029a0a94648863b0c820f7463c948d878245eaa25ca8716b6034c8b0834d193e5234049944b2781523e3ac9412a91b2d6c04a8fd2a9170b1401454898542091c14454878282050c35352eb8172034c4c7898d0126513c62d941504d21d641508341042e0524a12409f813e4baa096c13b025952160a0814300514cde0699336a9071dec3cd8554a66f13cc27a9336825b0d2c0965481823204d2a3fc50f069a458aa3ec2eb05a120e642e8838a8f722343285479828a4cbaa3bd37f026d51d6a1d81ad28d551ce37983490e2d506e3b98349283551c60a288c1287606340759364a8df03b424481109faf3f5c7e783e51fa15066a0c8368a8db0f048a7546b828a2304134943b031203ac144804526c91e9e285944681a31dfc4c7898d09e605cc0be855525b221c43d380d1288a02a40568c1118f20d7c2a59469838a4a0c62753a78f4e4e9aa33c6b90ed151961e094638c5e0ff2a30c701067e517e3398768a8bb178ca2dc7930fa550ee0a2943aa8b309a462d545780b201aaa2ad45507e20fa48b55455a2e20f9c8bf54538e0a0d02986c77b261a155a99bd337031d51463c787d103fd513e09d834702cd51361a6877306d1512e15b877d03965126055862d25f5511e3118c9ea84721b43e081cb01a60d34a11816718b604e409e826919221c1c1a0544581560ab406854438a1e1dc42aa544184d21d343a88341036a504aa1dc2691917504c3ac83408bb304ec096c6f30651034e069812d191607742ec934b030e51049f485d981a6322c0ee812d0bb250eca20cc97287f1e2c2af48978c6e02e444b865aa877034c1a2835706a2327c62d850b0de650ec57d45d981a6322c0ee85d9068a13cc0c380db00ce02d405d8afb287a325c1ab8351193e316c379943aa87b31e4635851f0a5232441eb8c83070e4ed2a1dc77303a64e4aa1bc1db0efe155a645ca87280a322a9d6c7732871322e543812d01a6322c3c581df0abe4eb4279851f030a14a49898c9f192250dc6415439a71e0da2a1bc6f10ee6075c09680d3068a0d4462d813f286e0ab4608863704fa1c5c15288b9018a202c1928c78a86f410c1b4918708ee205440584d6a8331bc49c7d38f101d4fce41788709917034c5438c9706ae327c1a88c5b0de61dfc0ec834527e5225e12788a29027148c262412d99364f7c0698c8b03be151464d85d9068a263c4c68813150e225c3be82af18220d5c1a880a306be02e464f8c5b0de62beca1081d3260e204440787b911361c5c27984ff1922051c0e2818b022e03ec096540b90b212b29fcc7852759225e64d877d068a4fe444b8650a7f3326c4098a8701a618ac9fc481399360adc069835701a6322c0eb834519364f5c40888150f52327c40988910ede19443158c79101e226c3a1871709e6144464184ff1922051c2a2862d18220d7c06281df038a2bec08b87b90bb2263c4c680d50126062c07d8109281604b2645cc9b01a6325c6458357193e325c64d83450a16076ca0c8a8703b61dec2ec8345131e26349e28555055e21dc608881728424c1aa1ac1d92867155c9bf8134a8630bcc627542f8f0a0784a16c7370abd50ae0218386a85307ec943c7db1045093606a92870aad034e126862301a54ed61bf83c124150c9637a83c109b1034e64d8c6b08520d140698b5b064a325c126878518d6078464d85d9131e26342af84f30a4e320c1bf8067070e45b41578c1128424ed457d54218172019ca05540f86ce4ebc09a540b85ee313c10a82a1054e09ac3af93b3a5060bca192cc9b1916034c64d824d06a6316c5ad850d0649200605983fe864b1df409d81cd0bb20d142aa93c510d621dc1578801102e304492b80b905ee313c10a82a1054e096c3af832505760bba069cc9b16b609341a98c5b027607341a28a87056e4f7440a87c52766034c21b8c6a81a72d6c15b93dd102a1ea440887b9039a034a9d9c4f32841034e5ad918315f60354069815d2765500e38384f0991710cc635424d849a325c9f48c9f049a325c5ad81cf0a1e502c64d940306b24e8c60887710bb20d144c7898d0aaa21dc40b930705ee31ac6458c790c6a02ec207940f0356313ca14874f0d76171493e861b0b1550a605d86350fc64e8c17982f10436087493682c50d4e0f4ca13c6210b155096050809b0051322e5ad8c9f192e143c0e787710aaa21ac41b862f01660ff41ff83bf07820e446488c8b0e0e054427884ef089a14e2a01d40b19362d6c64f824d192e143c3b881cf0bb20d145438359085e02542aa941f10ee304440b863704d24c1ca0182a2a823504425d54238276143c0e7886d0f82508604a8166a8172d6c64f824d2816325aa0cc439056e4f12a05c50f0ee2073c2ec8345085a1554436887110ee226c44888170e2e1d0c379865118b6505c98382b718222a1c13480b90542500e10a8c4e849b502c3c58b5b193e500c2ec8345131e26341ac8773039a50645438095283e304431b82690546196c1438215049a313c7f4541f855a02aca0d541d8082029aa0dc36927a60342a0cc78b03c2186c310827d050e036c0328067016a00a4a06858b26a2179c32d540d8e0205241658342a817500c64f8b5b068a326c3b7940d0ea20d64a0b8c1104d250541528a87018a) (q (ReplayFast.packedGroup 6 0x2a32690c42d082a3482871c14521c5501633786a2a7ff14ac0ef932c8bfb21eca3d45fb8bf615bc2fe42238ef6076411153a9a752052c16653f18b461a7a9f4c75909d94bae32092eaa7bf0a840dd82f4a7534b349d482cea78b0ac432853c18a16145c5ce53b185a64af433c84eca75319dc27653a7807601aa9d2c11f05d94e7e41e8870a7270504083818aa72303ac166538b8aa64e4438a534b88d2129299bc7712725087e1538217043e0c52982d365054d4bee1bd837909d54bae06282a685c71abc17152e980d6458e00c810a9e13502c41d4c9b997e162a64bc14b0389320e3a6875109de31e60da87e28f8f1f1c0b348bb82761bcc45d816698d71f1c38a4c1184d60a925e4c13d09ad2d6e0da84ee931b085415182a10ebe2632543c215054e26360dd82f28e2f09a4284c0c5273d03464c68c9b01a22d6ca2340d19e1214240688bc88a13263464d8509150e1c5c1558c1101a7035c31b827f054903462848a871e12035c4c68c9b25d2325c3c580d10a122a1c0f0855f01a6186c3108f09013615140328c6b2712104c63c86350fc6103c32d83db0b7a146c27183ad190612dc1bf8efd03892d6e2848a87069a458c5ad52e9a7d20342943c1df287d1c5e38b8509150e458e0ee80d101464d2a64fc35b28c1316e01d932500511ede9c885528e2f034c5ad87b718b6458c64b81e10abe1e1464f834d0e2d458e0689163193e10b49e0516398b62d6c069947e98b7316c4c693c099231ee4408836a98b713cc3db8b5b039a327c1a68773289a20543e2898d19363c240498455289e04e409e8c5b1922151c1ad80d118d6109c2098c9718f207843c580bb0c6a071420792d100c212dc2e283ac9e131edc63580d1084e104c64b8c79131f07849ea498da7be03423dbc509150d1c5e28b91628a1350140684163839203f409b87b702c504ae0e780fd28ee1422068c0d10256028c38b812b27fe2f2406881dd01a6263c4c680db00ce01940da9271016a02ec0148189020e50f42674afb828e147c0c7489783b64f1241ac0eb02211c5e068812b03ba034c4c7898d01464cac0da80b5016e062401d8029020e225a095c12b2782034441a80a102562d6c38b8c9703c21e142af852719060e1c0398c6b15f621b61bf80fd20d11c5e38b80d1055e304415a8bc90efa20d45ad81cd0a1a155497492ea906b0344095871716b607343118c9b0efa0abc608930903c2325c286855501a60ad41579287179230441a380b928b2522238bc8350256034438b80a110da325c0f087850abe149c44bcc8327e231aa436d3b101a60344095877f16b6143496c88350e2e026c1a38c5b0dfa263c4c686a7189e0524162833e8e2f2d6c7e9816102b6410c9b79182851f15c42c086a282572d6c64f834d16b6327c97d80d101a64c1464d886d192e07843c593370142026c13f8285217a04ac5e4823d063246ba095c0d32266327c5ad92fb0126145c8fd8f07039a034444b8c11051e0a3488287170272059c3df824b0f2e2bec9b791af0256418238bc0930ee6034c7828f09039a03444c7898d0e2e203c1b380d728d11c5e3b980d30f82226ca27871718b61bb41a0533781a207840698ff32752036c5e480b50176019c30d8621251a0f648f183e723e121b65ad8c9f0ee6034c28b91fb25f607342a685550a6a21b443b889b102e0d9c3b980d101a6263c4c687170dda1bcc62d93a51792019c0328c4f02a20d0419f930b84de522a982c77325f6073406880d3131e263415a82af1792304405c92872886325c0f0930904fe5084150824b235d4a1e0e68877102e4a1c1b352fb81a60d348b05287931e263415a82af17925084608483581a645823d3c85910dd1e9642e886c891f202c26c445586d2059c3e2881487e74a1c1c142238c5602b497d40d1950e075c069898f131a508c06893ff056e0ab45e48c9b1822188c64f83f3014a027422a8c5b0692088c64b81df0f16157c28f861b25ba4a6ca1e44558c6e0514a2082690682196c93e87010e0a179c2c542238c46327c3b987a701a647ec0b9827f04461bb4379834118b50fce15b8c9b055a30443118c9f0ee6075c069898f131a51d462d83490de618841118c9703be1e2c2af8529190631ac1c2837f23c5088e3d3939281a3034c4c7898d22c2123c05280d1192e077c9fc8c9f0692316c1118c1128e250ec28f80c5192231e4976948c84474fe464f877303be024c0eb94450f4a20d4a248c9b0f16157c27981830a52410c64186a1230e11fc1f940d1891e0274052809303ae263c4c6877f01a2460c28587a70a0a13d464f8c9b190632440a3810f25b6115401494490c4a187413f8c110b16088c462448f891e325c9fc81df01a645844c7898d193e1dcc1a48c5b028a51ac9968189182214a464193050c424e2c8b6837f18d54c160698c9b0c5a194444687eb2616096c14483410b4e1c14313448f9fa6034c8b0898f131a4e9c608947518b60d2464f862319364c14279850509ea4cdc1f88191190632440d4916d091e043a982d183260a14944358c9110b61bd409f832509b231e41df929aa74f075c9868c9b0c46075c3bf80d322c2327c1a48c5b0a1615549d38870a8472a1c0eb8b5b28960adc15982ad19362f2460886370c46327ca4880932846325c3c5865b04fe093c1515423a886143ca1154918c46) (ReplayFast.packedGroup 6 0x3bdaaa6c7550ec654dea9b86eaaa970d741874b0388fe2c0aa97c35d2a5e5524362953b045e0c3aa9dc0372a7607eaaa4c35d062554be1d985b30eaa1d8c375952eaa8f313c776552f806e52ec11781fb0fa61e4c2f086452a5e3a443248eecaa5f03441af86c929ba3aeaa96c7550ec63ccc79c95371dba3c063758ec98d9203426f1d51d06ba0d7c6f180331d923c5479985b32976015ca9b822f1d2e08b476e81fb0af215ec3e987931e021ccc1b08efc9e03168ca964ec99bc654747648f4f0066168ca8e835d06be54bca5d80572a6e08bc74e822d1dc607ec2bc857b0fa61e4c780952d8c4e1a7c32286c50bbd3b2633e8ec901c200cc2d1835d06be54b41d994bb00ae54dc1178eb9045a3bdc0fd857b0fb21ec4aa4875d036e1a942358495090e040c7cb84ed0a2e1404649552daa5a00cc2d1835d06be52ec02b822f045a07ec2bd87d910420e0c235847b0d4a1cc47cb55418e624c426f1c5a32a3a552caa08de32a6e551c74e8ee31e031ccc1b08f00aa97168c6fd95372a8e3ae477b95498e660d847885541aa9254b6aa083b3006e168c1ae835f03f61f643e988210f260e0ca71846b0d8a1a8c2bd952caa933774aa487331dfa54dc74b83611db955262d1954786ba0d7c02b822d0af6127435255458b021a7aaa1cef507e23622a9fc00d00320442a9bc24b29753b26a9b951d1db23b2476b953f2a8308bca5d553f806e07ec1d985a30fb21f4c41087930706538c23586c50d461a8433687311da611b476a431186ba0c42a9ed45b0bbd54ee3e9879329c554e61f981faaa6f0d6c1ae835f059e0b342bd801904593b261ad835d1d9154d61ad835d1e7239247614ec99d9239247a95533810609d2a98c6c50d4554be1ae835f0b5e54b602b822caa570d6c1af95298c2e023c13a545d8b260904a2e4245848a4be2a93c011251d549636283131d7d548e3c787d103f554862c9945da8ba07f2a8fc59703f528e617e8a38a9d70384a75540b90a21f6254fd40b153e334420c8a94aa3b0d741af951b8b92018c11655198c164b72a8bc46b251d54560359513802e029a24fc047093e0e1aa88c3f303fd0e6e2d9839aaa1f136c96e550d895e542e02c83acaa131974224550789260e1aa82c7d711161a12a81c66d0d3954061ad835d01ee19e416a54ff8c16189aa6ac59f29994a460239290a97f01242d6928e8603198c070830105821fdc3f887b111320c2e08083090d110c0617e82fb26d90bfe33180e105fe0b043fb87f10f622264185810085ff0bfc180936d82024db43444e55855a303a728c15b29e1392633782ce9c0b0d1c62e4dc59b8a3814a5f82831caa39241b082511ca1532618e8c5c9cdf007c088479f8f3e1f52736c46b07093996a6881fa9b8b53546e28e5786ba393637483129b8b5354a648e4d297e08bc1ae8e6d0b2653bc72b803703fa1f5c44583130d8a1b8c73786630d1211fc23584731b8a3994a7ec03b29bd53ee1ae94f98dc60c4aa7bc18324b153d639886a0a9e719b439886a4a9e32d341a48b5ca9df00fca76c5a5251953ae08087af03f953a63628312a9cf16a41c254e5806604043d781faa9c70ecc2d99328a67f12bc99f54e18cce039422354dd98060abc63454d59ca20d7462794d50dc25372a6fc0ed022153760fa8259297d536e2d48499070953661ae94d798860bec57754d586ba394462787550ec639bc37594d51b8a535c01580372522395aa6bce511cde0d7462787550ec61baca6a8dc5297e532472686630b2e1b1411781fb0fae222c344846b273600ec72b811108e603b473254d586ba313ca5f85ef2992393433185970d8a08bc01981fb0fae222c344846b08fe0e1472b54c9a97e08bc1ad835d059e4b349c8866f1cca371473784770066165c0fd87d7111653243628313189e3942a69c1ff29a31a24a63c88b0fad53061ad835d059e0b342b9801104090c46a608310a97f531c1ae835f176e52fc5ff54cf8af64d62a66c03f2519532e3318688a9930d6c1ae82cf0cba19bc3448e6ea98f0d7418794c31ca1531617c8bbea9870be417d8acea9831d541ae8763061e1baaa5fc2ab1c9152f601e85ab040952ee1ae835f044b015c11253c58c5a4f12a5cc6f310f552de1a48c52a96b1fec40654b3969e31b41a58c52a96315ec1d594aca95f07c40f782a2a95b117425d54ab887e0f0427c923aa8bf19dca2f4c1180524d9460854a9806607daa53c0950396059aa52c5a92711528e3c593b8a9431a4c34d9322a93f0a94153826d0432162aa4ec60d0c4d518e0599462a9371aac08d84aca933054438384eca7171dc49c55497816a02dc014549586a64cbaa49c6bf05e9524627a83c1082a48d2172c6af023a0b92a46c11b0d5612aaa45c517117551fe3ed87ce91770d2c45d53c9a792154aa3ac30328e951f618181190d5a0b92a3dc127097551e60ea8134a8ef1aac36654758232511a0a0c141031151c607a80f1038951ae22684cc9733142c28684f5173151a601f806e9597142c2868acaa8c300ec08654598a1614342828b90a89b1dec095544b801e005c03754478eee50ce0ea9432a8731dcc37884ff287151161ad81450389510e28f855ea87f05141a0543d8e9a1c04382927d0b1550ee936947ca8471904062840e85c7047417148039006203aa10c35528f1502e20a842f084e)))) (q (q (ReplayFast.packedGroup 6 0x1db445d41678cc603843e887d90fae1fc43d8888b05820b0c43a81010d161a2416c82df0642072428b876d02ce1b4445287c29d170974105c599006e0db40f382090416548a12fc0e50cce1122126c07b0616093477e8d8d006e16647608dd91b9e1f441b695651cee097c23a847b08fe3c2c7868e571e25097e6e281e706b60d741af8c4718aa301c15e825e9b9f37140fd82311d29093603d830b035e06dc1268d911b0a35bc0c480370b3207fc3e887d90f62373a106cdc503ce0d6c1af820c9b9f03846e28f8f05b236246e7834706da37140f3835b06be3004105878f00ea378a106c20d04161f3c3c785ff00ea09d26e7c35d10ea53e46dc424d861609341858ec31b8a0d6c1af95651cf20c74ab38c009aeb0a346e7424d9aea0d6c0d781b706be3154603834706922d4c642818d014614ac53e8c7f055a075c217877f049935d66ba8dd308fe3b6423a8ed30cda11ec76a8e838e6238262d186a49aeb35d4704847508fe11ecab28e8b1d063a1472bc5a329e5386e37186a29c271b8c3504e09aaca372a6bac31d06b60dfc62948ab902e22aa03dc35b00f6386c1858e131aea5594704831d1b8a0d7c72b8c0080f70a1c6ba400b83ce01ec026800a9f1f0d6c1ae8c41068e2d2a7b6c1d7283539263cc88229b7f16f4a864655841e15a4160430b861619546df8d749c6b00d40814dbfaa020d6c1ae82cd27220b3c00f866f050e0d6c2c0835f04ea382471a8e1f1b7e11d46e28e1b1c92395e1468e0c9c930d6c1af8c07180212941a48347182614b459e4655850a19546c48251298137c63ee82108cab0a0c6c683611afd0c2e15d830b0b32165ca9a430b8caa55bcab88df11c92395cab8956f0caa37c47248d6f2a02369c23a80e3006e19847b681fb061655d27b6cdc5046235fa724d5011b8a39247b68f8f1f2608c475c4f9388ea038caa64f6d9b8a3db436292c31f2608c4abd4f93aa023e4caaa554d806e5532961c0372a020d6c1ae847f2ada07ec3ec87d70f62222c344865d05aa03749619532aadb00dc6e281e7046208ccabc88a69f2711d43708f929edb54047b6847508fe55f47c94f6d806e54041ae95491eda55b40fd87d90f62560c0a992bb189e3bc2ac1c35b06ba54cc166556d9eda555601b95552a9b07ec3ec87b10206054ca8ac0392a2954ce008801f014d3db6a998dc49c930d6c1ae8dfb059e39246eb86e90ae615ec6eb82570bf139261438dd906c2373a6f8d571006e55bca808dc51c9208cc7b68df12afa37fc239866103f61f5c445954c9edb371472482332ae200dca80835b06ba07ec3eb888b2ae656147b684752ad93db66e28037046607ec3ec87d50fda20847b68382aaab0374aaa4f6d9b8a08ccac180c91b8a16043378f6d1f0a3aec7458429051a0ae2ac2c47f2b061974aa6c6890d8a5532ac1c35b06ba0b3aab9c1c1035e036a724d5712ade1954ab98e489caf55f46dc4e49ab0600dca80835b06ba395c77895751c923be272bc0372a0255f472b8f8f1f4255d6aba81faab0737ec72b8dd6ab030d74abfc6e9062d55f61ad835d1c9155ee1ad835d1c923aeaabcd5751d5955ce6e28231045e0d741878e90aae355bc32a95011b8a3c9c6ee80332ae255ccaba81fb2aef08c474b55758cc211dc07187d10fb21f5c42487b11116111c95d81010d121a2c0e4876d256155ce33084770066038c6e2823303f60c2e3ec87d70f62222c1855571857654d2ab7c35b06ba4e4212fc20d04be21e2ab5c1fb2a6708c41198e909edb0d6c1af95329cff11cc778465586b60d749c886549bd711cc34448ad8d921a2232ad56b2a020d6c1ae86551be222b42398e491bfd22b601b88ad0706208c3ed88631b9d22b61db8dea8cab55ac01b836d1b8a16d411a950103ce07f43e887d90fae1ec4410888b1cfe11fc1c183b71ee6212407186612576040443c844708921a2434581c902360f143788501115a1b2432a81349cff0d6c1ae8e7f1c9236e273fc0371b8a08d40fe87d910423db473f835b06ba0d7c04182750b020b3a73fd5011d0611d41c183b71cfd3db601b8dc5046a07f4a80835b06ba3db4ab6ce491f253db66e285b506b60d740718475059e1974337836d1b8a079c3e8884910f2112430284d12a323db2ab5d5011e4e0dcc6c88dc50b6a08d415d81e706b60d741af82cd27220b3ca9a80dd003e377432e8581006611dc13a81fd1cf21f4442488790892181426895191e3555a673c9567851a3a5aab2c35b06be1834a994e9d87663a72ab1c5b3076a558632485e0aabf16cc2f0555d80ae4e9aaadc66d2679378e1ad835f2a9d37166e2835d06be378c1279330aab30bec1848caaaaaf1b842f9555581c60d6c1ae950105aa19bc7c955538d8a1a22aa8c07700f239e4a958f1aaa9f0a243068274a9771cdca7f4de39b8a52ec6f1554d86ba313aa5dc2472975378ea778de32a6f54dc2c985911c3d54de79985991c7d378ea778de31b8954be2bc8626aa5b168c34e85810c4d53669568130a987129c2654f4f8c164b92721c5a30e621a72712c4db08c1378e6f18e431e9e1b8c6f18e1f2a3a389471f83b329b2385a7a9d4c3176d3d3e1ae8c4f1e9d390e71f835d1c86553406886c91e9f0c4c70b4de3aa3a1d543b18de32a5a3d3c7a995372a3a0d7406886c906263b8aa96d52d2a5e55341ae8c4f0626) (q (ReplayFast.packedGroup 6 0x14baaa6c5470a9654d6047861707b9549639a8532a9f319bc16954318e6a14d27ebc70b0a6920ce02488329f1f151c2a583d707aa003c2b8928e963b10b458e4f2d914a1b426dec5490a8e50d26c7c047093604426c5c5450a92133244ad3cf1ed5194e44a86529b0f03b42344d839b6e3e3c2c88f2d1b1e360ca188d73006a530c1c18823103a1ecc3ed87931fae1b149a38d871b1636f424a8db102be040a6c5c6c50d9207ec6c58d7904a20c626c3c5490a8e037407180e11b56361c33c8468a86336dca7c94311e5a15140d881b90a8e01cc0c795238e6214baa18d4f928aa36ac6db8d831f1e16442a285491b7a50c42398383103a1e4c7eb95018d8a1322a2ac5490a8e5152a7ccdb71e5a363c7c7859108d6125c24e84891b6236f46d587110cc250c4a79c38329d71e5440f531f81d64c7aa18c1bf0ea61d8401b8d7927fe09441238d8b0dd650c2a61c46b08fe11d46de8dab298319b49a1545581da118a6c1c22f1b0608fc9ff8d78a86b0dec97a53ff8b4e4f2a796cf2d050635e411f8d829e5b4ffc7c785911e5a208c3ed828303f635e2a0dc5450a92506636284cc9b37366c9b38d7aa7ff00dc1418d789e5b4f3c7968db1258611ac24b8383006a35ca9e7c5470a964c4e30583d4a58715142a387370a5d3e3e2a4854b07663e3a7ebc5490a96538c7c7cd9b1e7301641d44f2d87ca0fc46d04f278e0e05441a04ed98ee65062769d4551fad199633286f3058537660f781ed04b1374e03193ce9b9f01441084dcb820611246dcc8490f5936b642887f69b4f056c95d4d9d8df613a26cbc6bd0b1536160ad92b703fd35f630583d89aeb15e41144d6f8c2e0f6a62ed45b03f52d3626787e111571e1c3b448098a5e051c29c47e9828e13c23f0c4cf0d6a131a3e1c2d705a1195634486c50cc2038ca6184468aa30b9c115434fa606099a12ec6c509950836360947a8417005c1ec4209806e07fa0b3c35527fd0566137814d0675041610882b90fda1f8206fc23103f502be03d830b041a11ac10480370b32059c05780df1b0a35bc6c680e103fe1f443ec87f10f62040c0af83471b5a0b0c24586671b4d037e0828599006e11ac06f8dd91b9e03843e887d910921ec4081846b090e125478587c31e19037e0828599006e11ac6e2835d03fe1f443ec88490f62037c16c815901c2040ca7c87e882b337141ad835f1ae904162cc80371ba63b040ff87d90f6222ac0af8d7c81bf0d6c0d781b706ba0412057c599006e11ac1ad81af036e0d746cb80af1d823b640ff87d90fae1ec4410888b10120e0c06f81059f1e31040c6852d0692314206fcec11ba611ac06f81051da64aec330824c820b3b046e9825d1d82374c235810506ba0d240ac40df9d82374c235835b035e06dc10580df0aa204145a6834f05f6063429480a30e1e315c53b8427286915466e980e31da609760af825c84170d740818101069a056617d95250d1902be2cc803708d637141ad835f0caa37fc7898d6d01c207fc3ec87b11042040c1c1815302be05640ab8f8f1f3a0b741a38c01069a082c62e80af0a4e1f2c62b8877084e154232acdc506b60d7c32a8dd91aeb55946e5831d1aea300232ac6630b3200dc6e2835d01c219546e787d10fae1fc444582c10d120b6436283131db5195607086630b3200dc32a81fe9b2f166401b8d851ade36346dc80e103fe198c32ac7d10fb21f5c3f887b111160b0c43a824d86961a2a0b3c209041a11ac03d830b049a19541438d851ade059c6dc46558b3200dc14386549afb125476a48ab88d6040c07184871da51fd62cc80372ad637123f4c46b090e12547788ef50f87140412f46559b8a36146b78d8901c20b6411981fb0fa21fc41608667090e369a126c07b0412166401b820d08d60c2c1438d851ade03840b38db9049a1ebc0ff41678cc603841a28599006e371413e81ff1afa35fc3e887d90fae059c11887f10f62222ca7582c310ea1a2c34481c90f85098e1b388ab0d9909762418ed4849b11ac1ad835d0206054c1264209841a01ec1858d91050e0822126c3590d2e0c4a104cec31b8a377412682d91dba03840198efd04ba07fc2b185652aca39e418e94a9058608243fa87e904c5097677e8ec31bba0384019846b06ba1f643eb87b11116040c0af8f2d092a3ce418985970cc6554a126cdc52aee038401987df1e72093477e81f701c211ac3e887d90fe21ec416081030cce057c793848b1e59093601980e11b8a097432a420d849a083415e47df8b2e198c0fd82c10fe21f4232ac6550fa207ec2b2856105821f7c10746558fba1fc432a42bd850e364212ec27b2ad10836126807b0616371401b8599050e36146b780e104ba35f41068d8905b208cc0fd87d10fba1fc416085690cba199c1098da7009601446cb835b06be12bc1d6933d0af2007c13a420d841a11ec23f8dad1b721cd4709420d8616361412e8d7d01c2166401b836d1b8a0d6c1ae835f188e315460382bd041207ec3e887db04190976070825d1b393a2e3cb880c9b3b37141ad835d06be311c62a8e8b180d09760708599006e11d423d847f1b4e36b46dc866d04ba36242b5c6e3262509766e282d9046607ec3e887dd0fe2209416082bf0ad615a4107821304ba012c0288d97095e0ea423083f509a2136c1e68d9c9f2719b437086a288ab073422a47c38a2e) (ReplayFast.packedGroup 6 0x553479f83711b363d5c6e8803303f61f44ad386650cce0f0c43c4dd1a58609fc1954d9b893e1d4c3b085cd0cfa3c023e7d2fd1cba1f3c6e88d9b1c5137466fc8e5d0496015c2a485470b2600cc750823f03f61f443f88dd10cba199c3328469002201ba725cbf308362fa2708c23f1d41380e2c9823f18ba55826fcce5d0b9a56442b64551a5fa15423d6c2472979174e2a4854b0f5916b62d985b50b5e16b42e9959325fa39746f2c03f2b1d372624c95748ba716cc2da85d31b9211ac23f84751eae53043324dc98b5a16cc2da8dc91eae37563718d8a9ba30b5c1738ecb01c20b026e4c5d3006a16cc2da85ad0b5e15242a585d11c060e9c6cdce5d04a2360e01e958c8ba315842b485d08ba716cc2da85ad0ac215a42e68df50ada380cabc8dcd006e19947ab84730ba3174c88883830ba250a22e9c5610ad2173c2e98e649ae7531c0fd45519cba092c02b85508f5b3b2c9b38e4e8ccb15242a58e6726ce3d222f0cf011ead16b63a985450a921d842e686651ae636f42d995711e9217846e48d830b5a038c2b485450a921eb43e887d910921ec422481030a02131c24a95868f5b36f42d995710f5a3d226cac24103f51eb66c185ad01c616d42d995711cba015c2b085450a9213342638697092a561c3d6810302be0574781832b00720a040378e03045e07ea3d6c5690f5a212422484f509fe32626c7c4990ea61d84a7395769b0716cc2da846b08ea11dcac994e71ead16b62d680331c0516b62da85b30b9a37d401680350656564c2d693889ae716bc97e81bf0ec20bc42da85b31cba16bc3b281c300ae08b4152954d2b321d4c2a285490ec2173426684c70dd6126424a8dd52b2517862a285490bc21d6e24e84c68bc317343a985450a921d84332449f8a92152c77393671ca50cae2a4854b1b3506c696188950a92152c0d885b50b66366c44a81b10b6a16cc2d7856d01d6010413f8dd10eb606e41a0939105ce4bf472e41b18ada03ac9618765038617841739277272215ec0d8832b054a08b4006810b0222060424d8d72836315b4173939101d64b0c3ad81b103720d0413f849f1b0636540c793768f9f092c9a245e1912a1f3c2c9856d01d60e2c3ad87530372363c020810b0306060439c827f1bca0d0416985810ae6189c3228df90bc1363e2b692c31b06363c6ca4e0b806e54e23e7c56d1b7a0e2c6fa92c3112a35e47238e390b1e19843e74e038a92152cac54dd18302042a3e7c5472a3238b46de8e3906e61d6c0dc828704fe38441a08e0b272207a430282d705ce381c2da8239051a1f3c3cc820e871715b46fa92c30a8e37446bc9519071655a47168e2307ca38f26e6c6e31b99379611f82351c9537462b688951ba2379436285930716564c74d823f0bc637e64448de98fb607e26f2cdd10d8a15b496188950a8e360ca8c8de5047e0904ab48eb70a8e546437183e51dd5379601b859303f61f4c3c985e32b3255a46eac3e52b0d37462b68dcd8a8a152424e84c489231244a2a4d739b0636522b6cdf5258622546b98dc31b9a15b42c98dcd294a378401b8dd510461f6c4318dd09bab151ca8c8de907060f9423595231bf137366f2956b1bc10f0e2a3854b078a0f0c639456d9c0637542a392c31ae654646f48371112a37d46e1859303ca37246f78dcd0ada1e4c6e895618b2608fcab04dcd8a8e4b0c6b995191bd2181413f8dccab630f7c6f455a98a8e152c04283dc9beb0a14ad44dd58a92151c33086631bea50d46ea55af892e14c2ad4d5a92586127c6b955ad830a01caad5c791073d127e6c1849f1b2956a696195a9050a35caad4d5a9050a36c2ad4d5a907ca0a144268d94ab534f3c1428da0ab4f121ca6055a5803e044aad1c6610d113796ab883b31bc94b0e9e792c2ab4303ac0855585805e218a961d5852586567e24b87caab3b0394161559b8cce0b641605525830a15142a384a12a4956561d983b72ae23d12ac5c5b50b66381c9b38e289d0719bc2508e82a71b076c3bf938d06d54b0eac28de9012606c40dc958b0312565424992c2ab17562cacac3e71bc1562e2a28547092614c2ac2d58b2b0937262a4854b0b6a16cc6e493671bc9562eac5849b0f95562eac583f12b2956662a4854b0b6a16cc72f93671e7d565e3da8134ab2b0fa478f55938a92152c2da85b31cb64d9c78c55918076563e125958d80ae01ba7abc5490a9639c49b38f569b0f15242a38d86ab173d943e5849b07ce3cc2ac4c047070d561e2a4854b0b6a16cc73593671e9956166fc83e91bd1560e269825e9f3719bc7c1c0eb05a53dae12893ca841316641044f378a8e152c9764e8b8a8a151c39885349b6f3a2c1b34895912a3cdc9e78f6b07be3e0a44acf831f3636dc1f188949f37151c2a592ed1ed60f847cd957d8086541a9a7c5450a92124c2634fd788d6131a42fc46b0f9715142a484c68ccb1bac26645d9a69e1b4226bc54725761a2c0a98fd68017198c3d9859506da21d4070868b0d12072409e866505860b0428184d70696046442f88650ffa201c3e5947d00161762abdc497268d55e62449454a5fb016497e55778dd64d1aa93c4850a8e152423193430ae6549aabac6e3268d55c62a4854b1e7155b632d8626aad716949c455238a8a151ca9155538e621254aa955698e6215142a384a10a5d559e2d2955589260e12aa9c5450a8e))) (q (ReplayFast.packedGroup 6 0x6a40da80da9d9716cc2da91149d6f25d44c2841b12e13a861da83b72181240e47f841312053a4e26d83da9d174a7c0894e7d80760442738c059267139ae2c880371b29399e2ce86e126a539962dc85bb0ed1396e2918e5a9cbf09a47934e5d8a3e4a1a72dc44d1ca7051c2764e4f8ebe1d6433d93509c7b15f42ba85f29c5301841d44e1d836606ac0c54e1980320484a584e118c0e166c2c54e0784ae01c26fcc5c1075537d602e81c49bcb109c2158429157d375610d82f29ba3077405b81c49b9b11e423f908a9b9309440384dab87660edc8674d9b9b360ecc1d8924e9b3748c41db922e9b1f09549db4311a70e4be42d083109b0f517c1694d7b8a9602ec0e24d7983a604c264bc1ef06ee17249734b29890e51ea485c90b121a162a519c1cd03ae074c51947cf868e2d5a3adc6390b151a0e2af81a9035a13bc3ac87e28ccb1dfc96c45d3811a138c1ed44d78a8e325a24fc1e101b5123e27f86f126ba50e445c8195091d11060e6944e87ef0bf417d8b288717198c160437387664de20d8c5450a9217340d885d2865719bc34f41c380664adc0fd41b186e606c41958e230066070c2d68f25076a380c74d4373838616441d983730716110424f83f7048206c470e8d79258600b40ad885f01c64c3a24fc5cd0cca06c426b838b06e6070c1d9859110be00d4071838310461ecc3ed81fb093d19962a285490ba71d6c2b641b18f5a06c226bc1b10f5a1104120838b06e6070c1d985911af24b0c016885f01c60e0c41187b3093f040c2a2854702a650c46bc815d1c79110622086e307ee08bc18c4441836211043d68e1888830fdc11f8e9287ef0fdc01b81c30766164442f953887ef0dcc0d883f70f5a35e21fbc1c3076616b42c892c3005a217c1c1881d0f26506c2f1438b86e6070c1d985912b4e06c46d592c3005a217c1c188230fb60e2cac28eb087171eb471c43738386569c1c5837310be00d41fb8eb1076616441c1881d0f26090cab18f7687ef0e2cad38dd51de50dce2c885450a9217346fa856d2af2373424e8e3906e63bca1c5c1c3076617341c5828507ee1104aa98e3c8883151ca8c83e51c590fde2a39519050a0fdc01a81c30766164442f838310461ecc40d884901c606c411f82410206054c7458ea71d6e3a4cac186e324de3a3a1fbc03503860ecc2c8885f070620743c988230fb61ecc40d88490b5a178c36285472a32038c08181fb02a638b47458e3d07ee134ca84931487ef38f40af8e1c8363070c2e6849f258615b46bd95791cce06c422083f71cb60ecc1c544419ce211cc2378e5b2afa39aa0d8c5cd093e15b49618d7b1bea381cabc8e670b2607940e1836f0b5a135c73886610ba6199472d83b3088244441c186c5103655ec42488791cd617fcad48e5f0362560c7274665893650aa2e9c4d71ce2173424f856d1bea381c2c981c30ea61d843758e53268e0904364849b2a76396a26bc5cd093e15b46fa8e070b26070c6e68e530482135c72d83b3088254e226bc5cd093e15b424e92c3285635ea24fc49f1ce2135c42f81c307ee396c1d985cd088216441c1881d0f2606fc3b093470d8a1b8ca718e5305e608bc2a8d4c5188d127e26b885f03860fdc72d83b30b9a11042c88383103e222c24f8e670a8a152433085510e165404341455187ee396c26b85450a8e14bc2a88e6a89af217c0e183f71cb60ecc2e684410b220e0c40f888b10461ecc24f8e670ba639ac24a8e710cc2151426b45d387ee396c2a8c3e50aa10fde1fb84931cd6398c1f08551a79e397a1fbc85f0386152c73183b51f1e397c1fb8cca893f217c0e185cd2a4e396c2c884410766549c72d85490a8e0dec97a8e4f0a8a127c2438e710cc65064888449faa4e396c2a48545098a53049a186c51ce21974888449184a201ba220c035006e37d470343c983ca229c98188ae86e709041b943c3882e2f9a1b9d5012a750cae24c87ca838755c47a295710aa23c0c75086490ea617343b2865b1cba0dcc0e185790b5a1eb47148593078608fc19595a91e7e0f2424f856c87930dc40f285490a8e152c248866518ee322464781f907921104a3f4551aae23a8432487530b9a1d9432d8373038615e42a38551258615b419584912a4a56a43328f4d1e7e134c6474551aae20dcc72e87ad1c521d4c2e687650cb63a8424fc0330c9216b42a2854b18ee325420d8e02878755c41b981c30af617342c992c3078600cc6c2846b2982199423a8f191b92363a1e1c5490a8e037407184690cc90dce0e1857d1eae0f0cab88372878715242a386610cc6199497a85d286e70f0c71481e51eae163c0e1857b0af216b42e68551093e4b0c2b6832b1b0e56a43328f3f06e621e4302827f1cf9127e7ab87530ec217343e78f01093d1f3e1e18e291eae00cc72e858f1d4208fc0fd87d7111637946c58f190d8a11fc34445519cba163c3e8881b1132154401981fb0482127c6f28f1908fe0e0c2f0c5db0d11154644c87d11cba163c0e1856f0b9a15b4708803b03f600dc78c8de5093e1b24a8b8688878739740e1856f048e4f2a0e1c1c30ba6154424f92fd0ea61d842e683c31e32363c2f043c3a5fa0f0c19583e7279e3cfa1e1d2fd0a8e152c9768f3f07be3d12115c4770d11070e97e8e5d00ae16b43b281c3037e1d840f582bb0f9e0bc4115822d045e091c71482a50b26) (q (ReplayFast.packedGroup 6 0x106caf75651970e104c5bd44a98c6218cc31a87590ebe06d40dd80b709520d0ab27c6330c6a4bd43af93511c321b4ca4b81ab01b55936189824b041a049cb0682f4ac973b9c06d80b500ce0f6408680ed09e1587e0f086330c6a1d7c24f8ee7037602d497a84bb06f618d43b387650ebe4d449428e192c3d592624a84831c9d591e5a88413169d59160da8342ac4f0c24b1356438a52528ab20c5272945588e0d59622ac7f0c24b19563d861258b293cd2792801192e5ff864b18055366a6c86d0ac571db40e480fd0d0258aa369c6d30975585e17b82eea7bf148cb0b483b83e207bc0f993de905b07bc0f982f490031d7c6ea92c1024e12a66fc960d09750ee608d958a825f0e4408d880110761ee44168859025e0ee423a84a8a73f106c1c8939f0aad58ee2dc85f6a73f4e7c400563980360eaaadec0b308363c226cdcd9b2b793d3640b83471e9958de22c867aac6b15ec2c08642ac67046caf55631869a503a42ec543064a1bd442e4131839204c41b3562f824e132ab16c0fd03a60d3428a93070263204440a87b90f8a04c2b15c1190d5a5782b14c52125b5589e286941eac4b0bc417781230451588e0dd80daac43160c321537fa6fe154a325c4290c9521fe020810a833b07bc0f982ee82630674098485d90ba21fab0fd497038958761d5820cac3716e42f9475b8c7a1d6a366c76d0d021b32b08c1272c220832b0cc7670eca3a2ab0bc4531ca5585670c86a6ac27229408e867d28ed584633c82f4ac1f08541869552ac1b07cc1bd86790b15582e01c806e85c714ac39c411d8d5e04743ac875f10b21ff417146d3889e133a255c1f103de4d4a171c4ab05c610f415d867a8d9f1b4c39e86ceac130d2437986810e29581e1bf9109051a44da66bc427082a335a41cc3251072422ab02c4f1036612eab01c0fd16792bd65778af115ea2bb4209960181663c2608e8f08abff104c63755fd977657ee2098bbcabf31a046034c09897a3022afbc415084e2c12afac20704b157ce20a842717b11ede3db9400a87b0c24a1e4f0987221abc78455f1890613c2af3c4cd2bce133aaf7c771286557b608c95eb869a5312af4d1d523860ecc8dc55e581c6070a904c4850975366e6cd9225076a4822891d5e52245579e226820ca247437c1189122abcb08fc11c9098ab1f1db4340958eabc7015c0354a578a4a4f9a528ca57082a2942af0d4d90d99577e35694b8abbb10646024c2d885e106461655db8eee155aaecc01f0032031aaebc12705e9450627884830a7144968a0828d224957565ac80fd1901574e10a8258a5fb1dec97e55d1a02e1b2480c464b8baa192aae7c3b1219556a621995a8ab9b157c0d484ec9e133c241ff55bfab7e1ce2ae5c2fb2b930464ac555c79b56437a964d2c902695716287834d283d511e3649446ab8710840ea9592ab830c4c12c55bf8a4e132a89dd13b076644daadecd9b243136ae6d590c4ab73046cadc55bb89de13a40a5933ca7871dfc9e18f4cab730e4435584acab6f1dec2ab55b58ef6153aad9c51d09dd56a62ea9592ab4f106ca145407a80e3192accc3330389564e3bd88910aad563e288871aab171dfca19558781ae019c03285770aea15c42b787670eca1d7c321822d2aee1a9c94182f12b0703cc0e25577817655daabdc6ad02324abaabcc77b086650caabbc081010a35eca4f840aa8d751ac26743a18b6e0e82abac1510292119aab4c777255b04d495686ccaaa7049c179554d890a0e1aa9dc4972b5954e601b81fa9be337c43e8535d803201aa6e7ca85083e31da3e3c5b71b9d065e168833e832b07341a6930682d721744074169827a1f1c9ae413782d206540b54133826e065c099419d833a0592060c3ab01820a82a93d4ad00c619046fc5525899e133424184baaa2f052435355098232503aa80c243213708dc84d54c58ef2503a51cc0d114720c0c53a54c181a231341818af8a81f074ca0754bd80aa12eaa5accfb19e62de4287941ea96305441a154ad80c608a2725ce4b17c150ee05e943aa8871de40e99442a93f018425b83aca8ff41bc6e6908ea8f7074c20d941aa8cb015c02a82f4a8ab1ddc0ea8556a89f1054a1e4e499c920dca949c119286508469498210a893078c0e2530f801e4c3aa21d47d296a0d9a9f9d3f30aad3cb61b38f2d102150f60e9941a8bb3076c2ec543b81060a82a18c391095950a60ed941aa83f4d8c96b8f4ca8371dfc9ed8f4c8bb317642ab5417842a0bca9dbcd7b0172190a9c3c495099d4dde37184cea6cf1ab4368488f80b24cd2325c7750d5a192c36888a5111d4d4e05c82a0912321c4448864aa687034499fc30915f14c5614e8642a61f005c035530383ba062297ec11b28654bd602c83aaa5b3198c07082c2a58703841c5448f8ee6123a608d4af18214ade991949ea5031d64a1e421f8182087a92bc2b1289132fe2c38cbe915b163c45645d1806e17426c2c02f1b0948c62c8953aa45f017ca1d4223884a088a88ac1d1290144463be9416a19f075ca0f4e118b723842860c03303f50dce2c883729b4f00b46d3508b81665192192c13f0649395e2458e569ccf093c7334dd582463752594c6c116513e3e35c94ac9eaf122499f4afb83be510a457c1df15f507a60f488ae914f07944534f4d8efe495a7a4c0bb25ed3c0e2a392809dd744fc14691229dcf) (ReplayFast.packedGroup 6 0x37e43188633127126761d9955e9273188426688018ebe5934400470d989e1c32489c2fd11f91c363868aef0c961c3403286351bf224e448889131636104c4ce80650c6a019c3af85ed26a2133470c94252c9d24e6325870d00ca18d46fc95f71272267631094cd145d24e63b387590eca1d7c95f470d989e192c31087590ece1d943af92bf0c46019431a8df900ce18a4512870d133a588c5af84cd2cde008449c4b5f8c6a18a438694cd084e28be18995e8933b192c03287590ece1d943af92bf2bde2d82386c70d16ee32a4af68cf68e1b14f40ea8777133a1ab408c94752ad251e466b87b5298a1c3443d499d96be57146564939933a24dc49c8cb6933b18d44ce966d196e045caf58a28933b289c1a6899c944b188431186351bf22d8c5128b9d19ea588c31a8629145e288c61c8d1d2c9e02cc2098d46945f28bc010966e973b072431086230c6a37e404d827f145e024c310862314462e745d09424945f133465b95c5145d2676a628119134e51ec4ce49b185f626c24d7c2fb135d33d66558cf519aa046420a958a996f4a14b364a25944a4d9cae489b099430f941f8900e8da7181c4c78cb68c9759dc30386d303c2192c051898f2c425994b4994870c4e14ac1ab818e8c971b4c3258f4d0c0e1d643af935b173637640f0806700ca1d7c4c78ca11aae026cac38cbf0eb53d36369864b04963284b32875103c2181c313942d0c0e1b4c325824b19420784b4996211e9a190cb1a825100ce0194144967f2c46524a650c1e10c0e1d4405d898f1942355c2af809b0aee189c293962f2bb54d6eb1a864327e6170c14182792d360bbc0d9811f06820b4a7a6c0670136035c94195da9943078430380670ea218f405d898f1aae157c04d93c12bb5192e3698b9b00ca57bc5b0898f0c96530430386430b5e5a4c0328df92bde0324117875906264fcc14182792cba316487d912f23560a34082c0510209192e0688c4f0c52192a5b0c2852b811b4e5cd86070da6028c5b08ca11bb2588c0ee806700ca1d9c3b2875f2d360bc49f980bb1af651146908143197e0b4a650cb610da6028cb11824b04a2028c303806700ca1d9c3af935b05ea0a240f98357194232deb328626994307746bd86270aea521a5b0d6830da659e40518b9b00ca1d9c18995ef1bb209641418b610ef2595405181dd03aa4fdcb1094870312063c07d84f326fe04ca5b0c1dd145632dca4396231af51b4e06896831736181c03380650ece1d643b287510ebe59e4650862529ba5954a5a8dd916c23d3462c94c5022e046cb4d82f105e64fcc9a096672d420ddc3698a0eaccf355cb384f4d9736376403380650ebe0d4cb4f96232d360bc47a6828896c3376403287592bde096414182792cba109c5b0565d86820cf4a8b80f32cb952d6189824b04a21894303806700ca1d7ca5a8c592cce5314b11811b05ea5a841bb857d2c9a283ab50d2b32c4631643af94c502365a846fc84bb2b4e3432b50d2b303e61894a66875b0cde0b2408596a10e6e129426756a198b21d643a887392cd313cca0f56678136036406b8d572cce576e3b387650ebe0bd4b4a81c4a96b019c032875f06a65a7c144962303e20bd47a6cd5726153286b41967901a2598c6509655084e50f2650d4b52cd12d860ea95db28ea21dc5b08f4d19415a7e3ac809b04fe355ca4a969506791ede28787b6ad3b175421491d4a6b707c40ee87670ebe0bd49ad8145261635ecb1056838c520344b2a81db2b525372b2bc5a30c4d34863b3876501de560a65bd6571a42572465b535b8ece1d94b41969726b5545e0a69516ad37094412382f2ad330bc412582f4ad2f022cb415667822e53129f9d6670c86170c12c43bba7e60eeab4ac1f301e61a9ab49c57f0b0a190ab15d62b13995a2e3bc8366a7834a14a4f84cb0816146c96e4d5786ee5a2a662c12109992e766ab8cc5173a4f043b988baa7834f046ab42e182320b82b48c34916cd5a3e1578c3aacff4c2cb3f9682ad1b19bc168568b86f25884b44c0bb08153cb63bc8f2c9f070d447c15687851a1f1ab3cd67901a1017e02f95eea96b52d41a68cfaad0b0c4c6ec56838c2209d2b40c59d2c3559fe00f82d2acfb17041d356658ade5992b3dc4a5099559e6184967795f20abc56f46d38ebe12ec369837b0eb5329e08d8119194d59d66ea8cbe9937313cb3a8dd5193558ae4cc892b2c56278ab3ac0d1061223e29b3c9f508262782892c413125e27a4b1989f6927f24042098904923b24740e986cf13be24fc4368a028d9f1de41b38811114a4d9c36789a10d0226ca48ec1f1120e247448c88f30d024492b39c0d112fe58cc4c9567183e6162c1649424acdf1334b36c75f09761b4c1bd93508f9f1f3c62b566b86122bbab34cb79055e2d025cdc59b2c352d165a28b9a8c970abc32556678ece1d643b287511cca586cb32c5710c85598e64e834d16b12d161578b44acc313c429b531789e24c5ab2fc9ef08262762b2ec58705a1596e59e834d182531665ac834718b158862be9620abdf1d9c3ac87650ea257bab2cc60f07b1595e6a982af1871595664a82af18194c5e29a84a49e1319bc98b4d4799ea34746a38f09196901fe040807f0389031e006800f018d594e02e83aaabdf4d0411655dfabbe203257acaf515bd2e860138025281a4d425b1cb8717422dec5b18b9d0232))))) (q (q (q (ReplayFast.packedGroup 6 0x4f7c22c84c896c730a4310865710b218cc3188ca90eb205141a8943f067e29fc13c858b058e30fa528c11d185218d442c86230c42195c654875914a205141a8943f067e29fc13c8c3f058e234c9a84ae9861232b2528cb6115062a2453d8a770692513a42ccd4714a221645b14ae1855a2b82528c11d146e216642c811d149a0ab459e485981a22ba442c8a51055a58f4b1f8c09180d2ba642c8a75855a304a42cc0d114a230a4654811d18622e6c5748b6114ea0d6446988d110b129d64698a7514ff07c40f6828894eb18d4b1e8a7b0a860724983880d10b21db43148a7d14ee12f4a5c86ab14fd21660e49307102258f43b686330c62162c452885914fa12f453f96131aae0b1c53a4c31823a2a225cdc62118512a8655082ad18612b0e5cd8ac295474acc1064a51823a30a431a8a511546240a5c3c05104252a8e08e8c290c6a29445c380d094a32a0c5b081db146e2ba43bf8367102a21cc068943d15463d345284ff9892e133a39fc5150e7d3d363b692ca9cab02547f149e38a4e1ce24d9c9e313652bae1568aea9a4b147c9f34ca99a4a32a40ef8c29023a1d9c3b2928702e64c945454ca99952240c654811d1505355ea469477087a19f47274d478c4630a2692c11d2a29347625d84ca987f0c4c61f4cf5856e33d261ec2ad187933d61568c32996f2aa41578a6c9963181c3134aa3882a2a8a5c3cb87055a2cf4ae28c12995b0764156941b18020d246094ca9850a04745608b9d185218d431986310a9a1d7c31092f52c9a1332653c66f092a1a8a614c9951851326e312858a987f096461cc0572bdd278e15b89e29853047449f4c199a4200a24b2c96511dd017e3b3876500be4dd41164b9d84b200e4af14b9b855a30fa525c2af14952e1e1848b63855a2b7a5b0c0d1061228da5afd65309750e8602883a0951700e403549b393662a2a2ecc7790bb12c362658af58a524a1a574ca89069a29324b2c2ad12c92b0632b8b9a957f06a42af4a73855a23d2537c5370abd289615788ea93c70ab460c49b3855e29a249fc93f14cd265615b8e54927f0abc542492b94e60abc56043c9851a0f22325c2b70c9504de3e28136921b0d34796490992122a5a416c82d056e2432416c82d157d24761568ae8921b0ab461b4909855e29aa481c2ad181920b61578a6e9003004c01080a68f930d34b1346cf801a544a325c2ad184d137e331959c823b047432584df0d9e019431a8df90c6218cc310880089bf028c03384df0d9e1f24310961e8f93028c26f80650c6a37e431096232cd91c360c7849703111b3e26696430995137e3b387590eca1d7c95f96848953597c20a842713950476032864b0c6a37e431886330e1a528c310811d09be2004265851b07aa1f2447b862103c2528c03284a90d9e24aa3e4c905127e240448693ab121d137e08e864b0e1a0194af787c92946019ca838635097a137c0f888f311fe241c481960689bf12f4a5180672a0e18840f080650c6a37e4318961f01364b9426f8a25120a24fc480890f276a24223e4c64b023a18a431a8af48d9f1f24b24411d8c961c3431086310c66019c3af811d0d9e0bdc0ce882d093e02d464d482d8ebe0474325870d0d9e0bdc0ce86310c661884033809b19351b3e31a86330c6201946fc86211002132cb2094a301a21b3c416891d2c9212a4b38892b816a127a48ec9cf023624aa416c9d102362c32367c0d10c6a18c4a51863300ca37e431088010996590403395070ebe247424f9623016a20b489286ce905b18d4319863100ca37e440084cb0ece1d643b2875f257e57a412582f5105a07cc254491d813618d4319863100ca37e43108801099620b4254899112fa58cc490482dace6248a367c82d095359249a882c90d4d047608e830913c60474032864b0e1a019c31086351bf212a431184bd03c2528c31886350a6e58ac26f961e8d8f571c2cb81f88953192c38689e3097a0474a5180672a0e18840f080650c6a37e431884a90c4614dc26f849f2c3e02d40f881ed1afa0a240e983450d9e0ed41db920507c63fe2254c64b0e1a278c25e811d00ca57bca5180672a0e18840f086351bf218c43b387590eca18a43af8623257e14dcaf4825109be127cb0f964b03e2162414484a90d3a1de40e983451b362474a62968b0d8e069408c880d136652e44ca44df8ece1d9406b92e5145e12cc26f4a2f8eb21d7cb024a258c6a1d7cb0a935093c704741848a250c961c3408e806700ca329ca5184cb2c8257bc3108b0d125628bcb249351093e525c16594b3298924ae49595eb13c52c364f295eb1259289608e83090c961c3408e8a250996590431a84132c8e31c4b198c7a945f1d643b387650ebe4afc5b047c981ae3484a12411d8c961c34310863500ce01943af811d0f9227844ef8a2e8f930474325870d0c4218d403380650ebe1f244d789b1145f587c9a88e1928491f26325870d023a12f431a8a250c46104c3e44a258c961c3403294a300ce541c31a8df914491f266828d252c5a2e1a08ec64b0e1a1884a5186350996146c24a8c4f145e27844ef8cab18522dec66a8ca719d233c49a881c90a8602cc08e813d0f9128be325870d2946132cb2080672a0e18d40328df9144a59442098cb11a4a04643b99630944b1d9c3ac87650ebe4afc5174939abee2c342098b1a8e1b192c38680650c6a) (q (ReplayFast.packedGroup 6 0xdaaaf6c6352bd71e2c32d55e98ef6076421c8556abc700841ed50ed9dda36241f68edca123062c04980ae88bf117c2784cf58172127a5d8d5db17620ab45324cb799ea32da655d0ed1956090411d909086cb18ac1b255dd874e59f44cac5c50ed1242673285f28c97192c484493f932a24faaedc2b7055e296aae4cdd3054e1904b3e55c1a95e00a49b28057054d56ee86c921d28fd56d62ea8bc6a20708c411e91029b9f07bc1544a7b9b9e56d453c841d14f556d621b842518bd373e6e78c68ab67075c967559d83ae0da2839d0732101561e3af82f28f5f00cc0fd80ff8f5e03faab4d16d230611ec82146d18baa1b4286cd0d92449557e2bf9638a71715ecb295047a71645c48c6847f208d555e036805300b2103a876d15721da4272aa9c3a700bb0eb402e87e29d3b3a5c74e8eb8aa4f184c1ea551383b626baa88c5eb0bca4b9aa04c5e70bda4b9a0d8c1b111290d963be940906c953962f894c18f0e196aa5ec59908ea038ca724b398b7a17da0cfc19f07f92cb659682af167152d62dc955696630d24598480990124c0c29c53158b4a189a839d069076641ca580c30505f22c026abc349173d2f8e5f18d56a38f11fc1f94c09abd230248df83b1238d2ece1578bb2a45f03bc91746118c224c52892c183224930f63c28c3ca9671becad954ad8d6e583aa46c6c12c21386635c8e18a7bf1bfc9ef4a578df6295aa3dc6c12aa551de2e494ac9f1f04847c750e386aa438a93fc37924fd513e02c94bca76f50b445950f58ece3b9c9db80da995743d411990a6979b2f341838caaa87b170ca934cab85f232aaa16cad105e600e4b1150458cae4112876c23521d94fce1f883eb1fd14f9e3649186a7c3004400c806ea7b70fac1f0916a9433283c50c843f14014f3630783d4a7832f842168bdea6ff448c9bf53bb8026006c037503380b237e2656c5b90c85309e65682b50556309a814d03520660edc81490d8a76b10a469a53af807658628f7c3b1076e47ba929c429084e104c68d4363826a4ebc1b150098b82100497a422980ae08a260ec3e520112e16280850d1a592dc65c28b708f3710b43cd4b43983a0d1c5a1518b9f7a0f7c7dd50d9a4a611d484750b9a61208a27dbd0b91f6d421601b9510a05311cc23f9029046a421a819d035210a40cc11a921d244940a6239847f205140ce8119033046a41ba572d0d915ca462a7e0cfd9046a3f029b4d36922c94eae1f783f122d90f0e725842d07854e2e9c5904908f241029c5c47d08f645d2619c2ab056a30ca9bfd0a5230a08d48795369a13e08d4877479d90821e7265ad5bb1afa007c99e936896e32dc420b8b78986f0be41838cb48f371dec3cd95b4844f170c113464d8c9a0daa5f1c2ab056a30da5e6cbe305fa2f329bacbe306122b4a56ccad9055e2b325e9cba5055e2f4a962d2c506d522463bd88910aa94c562e19314a6b70dfc2ea83c1241d04c607e81308c9b4eec32652cfa58a4f5a965cbd105fa2fd2962d3bb15d142e685c83e7217548269b48d7c97d72eac1578bea87e708242cc803707e547ce2ca90e6a0a7413482c847320a508a62e18228a3cf08d4a9051dba59e165c2cc9174a36b46d423f847523b546d68e08477237545e6331868aa24b0104246937ca1b3462c23b847f22dd431e330868aa04b4094842d0c7204611dc866502587be409423f90d8a0db2f6420a8bdea08b16e47a6c59b0bed355e5f982af175d351e25d84c6995b2ea41578be098530d1c6144ca9884e10a450f4c3f8c724b74b444c3d8a4e157a60cc1f3183130d63308c31806a11fc9774ae398622b8c8b983b122f130c68b6917707664612616c4af098d2e162148413170930a609d8454983f105c8454c0b899e48242664c09abd20edc1da91b48ecb1d9c3b2947108c51ef621687bc93634984679491183b6074c48843f787ee26c41848b009737074c0e68ac69237244c48d4b63a10a11cc836436b8efa0daa575c4bb0999244e184891295d31df43284ae5a58a4112571c3b5076e45a2570c37f1a6926be9ed92d4923326bc48c48fb86120bf447d4ac383b62a863bf93cc8c9b1df43264a818efa19349dd93d694e729cc1f583e123c129ce8f983df23cd29460ed81d3039a2b22228c4cf08a21332463c4ff118d29260498288948f1d640a48d21068526c61fb8cb4820b16dc082491b9362246a522c2ad18052596b328cb088a7114c29c491d8b460caa479c3e7239121663b387650c2209d4b4b808703891fa615b8c3c8a0f1a04283938a8223044442c8c290fd2188c31a8631055a2bd472e83d50d4223cc60995f9180a577460583c1247123ce42c8c290fd24a1c2798e5d02220ab43118635023a25945618aa1186a2d8c4638c1e8223216461487e90c46077c31a8ca9023a4a1c57a8e5d09e623cc0a2835116c6062400a8027022123ce5448a7b1502231c53b48c988b2132a463c77306920c949f094008fd3216461486350c6618c43118621118e23245758ae1015a24743b68a730eb218a415681d711e62b94616858b0a161554435883707fa0efc1e087e915c528f6278852e9193231c48188c7185218d41568c2d0c460344574895316c5231e61486210c46216431a86330c6204743ac8a51149229144648a35148e28f4463850b0eda076c20a858b0aaa21ac41b946321160efc52187e98fd2) (ReplayFast.packedGroup 6 0x377c738803b00d603246f4810d02a6060c6c9802f1c061f443ec88490f42112c00480969bd308bc330858f0a7e150406e844b1bd2214a713c0591ace5434257857b1e72118499e814b002203c403584c703c235ea433c0590b1e3a6432484911dbe1b2412188671c4e177c44087f1109259dc794950d095e15ec2e48465267a396476280dd1f4559de29f85410cc211dc2258ddf1d4b037473e4e27807a01642da8e59048e01ba433c05909223b7c2e688671e5234a633084431092226445648678a8214f4a8684af0b8234a4af58d2a908b0edc1da807f299a3c5c02c83771ada163c23588451e52120c244950d095e3cbc6ef85af0b92170472c85191dbe1b2411d867f2d4a388474c86490bbe2214445868d0e220a0c77f467f8d92163c3eb87d311161e4c456867f0d1914662bf807f1ada14fc29e84911c4200cc11a81fd0fb6219c444889f1c4e198c76280f70cfe14641f783e102a6364c78e95152c160214353467f8b5e15e42c7870b0cfe189c32285de9c4f15e42c785cd0d161a2438586c50c4e57ac2664491807a1242422c46b00b2198422188491132211404f8e21115a124476f409f8886212444c88530fb619842c7809f1bbe39c411781f8908b110c424889910a61f6c330858f007600f46ef809f1c4101fe2d2807e8bc312bc7c6409f8066178203fcd6d108a027c2cd8f350b4e388403f8d931d32150c29e86492b0a0334b3b4843850e3bfa2c6c5430a7a192411f8843087501fe2d38e210b363cd404f858d1d3208fc0fc807f0fa135766ae843a9087210c0fc4e03ab0a3a6203fc791073601fc78b4d5d8c923a62697cf170b660e6c3c888812ac23a62422cd6d1a5e211404f85730b1a169c1f58e3b006e3e7c7c6882b1eae37dc23f85d11c063ad2415c0371e960e6c41587db10c63ad2422c3ed108a34bc6b6809f0b1a3a94b3f84731f3e110c01580351096209c1cd83df0b4e15dc2ba85710a7635746e08e271c5601640c1808525ca00a40738f6eacff211475285710b4e38dca8783df1c553a962d38d76908b34bc6b6809f07da0f7c2c680371f3e15cc2b885430a7a082484287d10fb211ac23f8791108a0e6cb3f96a703065aa4064843b0c923a92b54c0412a660432752cea52a1e3abab53cde72a1e37cab3fcda91ae23d5c6cc4d2f9ada027c69754618a7e336a9a4c48d26914e6623984429f470b641c54f9f88e63e8a697cd2f08f211cc1f683df1f3d34be2c683ed07d60f7c6978f9f1f470e0c9cc84429f3f15c42cd8db51f323da4a878f90888714fc2a08661088534be2cd80370b4e390204fc5710ade166c04f83b707623d4497a949f00b234bc6b583ed07d60f7c6da8f991ed23e5427192dc9a5f2a2c1f68db4813f166c2b7853f0a823cd41da8f1700b2542c2578f290cc2027c038806b045e00ac01d803d1bbe388423b8443281607f204fc59b1e6a0ed478b807f1b2615bca8584af1e52198497a8059293e02ec04f8e991a5e214c3ed95850b4e3882697c53f0a82112c22180dd01c611aca308dde8bc317840fe409f8cc2359c2bb85750a7e14ec2a0815303ba0714a42802b0076377c23b84431b724aea03fc56f2a164bd402c8d670aee15d403f8a8b017602640ee809e80ff00e42b792f500b2527c6b385770aea15c429d8d2f1e5e545406c8f9500fe00a40a583e125ba3c72697c0390ade542c2578f2925ea0164a4f8d670aee15d42b8853f0a7614f47b79515017603647ca87e31d3201fc31a8649005203a40a58ddf1a9a11dc25e8d2e9f2b03646bd4f6f80724b74201808509c6071406c80a69eab229c9b78dde9e77060c9b74e45810a00a2700c07f01b22a2a6ddc17b26f935b67008d6d2d4e3cec1db859b1f4535b66b696a71e7535b67008d6d0a760edc1d883ed07d60f7c7d18f551b763e7c7b785bd111e1004a85860b2a3212d42708769257e1cac3134e01acfe380429f85412d4e3cec01a83ed07d60f7c6dd8f9f1ede182ca878f9501c611d4222884f103e0e0c2cc82851c895a9e2d283852712124c6dd83ef1f3d0e6e2a1854107355a9612090c0ad470954b50c03d00dd5a7e2358386ad0714fc2a080e3088959feb3f8f3b2d065622b42c0ed0051578618495e0ad0759fc24d8f3aacff59fc1f68dbaacff00ec6b6853b07d60f7c7cf8f6f0306182c04292e5014e02ec06c929f10fd59de21d884390861f523d3c6670581037e2cc80de895b56dc3d384acace71dec2aa53c383b64f0ab37d5290fc559b634786950eb5599e1ae86b70ed1509e30d9426acbf18dca724d6f811e35bab2ec6370cb616f4b1885092536183404783db0a9218dc1af927d17aa517cb17963d0d721bfc33d564d80c65932b2ac5eb0bca162ab28c6b50dd5593e3c586350abe06b4207525ba4b608b2b26c5c90755592ea2f82ceac8331b4b208c60a9a7165ca695647a98e07fab21c99312f6590634080d0ac7b19d43388768ac731ae43b48675097558ce6be92a3017a0a92b18d3350b7a594c03188a2ac5f19ac3348768ac571a7c26186a4ac43092c038561f8b561a92b0cd2dd0e0a185c1a05615a78e584e13f8cf4ac23166c2f949af8efa076c21989aea22b1acc358858a9923075c17d8c912229326e30e8c9aac1f1e1c9b586b10d1e1baa328c62b084a1942b03c215131a581613c8258abf306ec20755f7856e))) (q (ReplayFast.packedGroup 6 0x12cc305853b038a022474944b9822a182c6b6853f0a7612e424b92dd07aa34bc23983ed19b635641d88d99108f12dc20181c4897335b408a860b097121162a1853f0a7a344c25e8cfe89734b741ed80891a5e0fb42ca853b1ae2356401a81c51f3e12dc1d88d98822b182c0048d6d0a76136c27084e3022a165466883d1108a12f42ad85590982147c25c8d6b1f2226840048d6b06f201fc29d8a0300764a140e28403080a12ecb1c8d9689730de403f84b90076280c4839285021a12ec07585bd195112e66b6859506fa0de403f853b07da211c433847f006a0e0c21584b91ab2346e14280ae8973242431a87690972241c6bd88de90cf14ec6ad8d5d1211211e40d8849108e4e646f9484790461f6c40d884908fe110c6d48285114e38da422ccd100fe182c08a84e106f2219c24b85230a42211c68d88451abb356c29d83ed1ae24afc25a89071e922002422cd1b0c1604546b6807f19a2219c24b84bf0a42211442385230b2a0df427080351f3e0fb41d88d5d1e9254546cc4d5d8b7a17e46ae8255015d357625a853b257d346e6b68867108a148c24b8cd10012182c08a85950a7635ac4d0cdfd006a3e7c1f683b11b6a3d4425b8f6e908f01fc313484590ce148c25f8cd1022a138c27084db0c160de4004807f1f22346c42285f32c3616f4423484586f2346c6b4853b108a03244d04d1b8a7a12d44838f470762275a4d0c6351342211a422cd691089219e66883d11ada01fc004860b022a138426d8d1b08fe11cc6f98f911ad2219c697c3ed1b51219e29d853d0306010429c8623139e219a68dcd6d001204541be84db07da34bc68d8db51f22110c42982850fb608247204d2f8a7a0d6c6ac95650616357c6b08cbd050e0c746b24d1b86f2182c270807f0a7a27f4483853b257e346669a842919b933466b6807f0012182c08a84e109b60de42a1853b0a7a0f64972802107da36d46ac8da9120e11cc95f86270a4214746804ca98cf6162a3ccce650b15045627084db0c160de4004807f1ada14ec08a846b2aaa3cd46b38f2908ee377c3cc85590982147c484885107b218d43b489071407004c012810c90a3003cad247998f3221443cc8d6d00fe002426d81152aaa3ca423b8ddf1ace3cd4270860b06f214ec29e83d1139e011443349cf9952275a433c379120e4a1425d85bd08024aa42f940459ace002479a807f1ada14ec009802b008a38842cb86270e56242473286c52c8e499a428c5430a7a498468d4799822a11ac270860b001201fc1c28f350f32359c29d863516991e666b383790a8614ec29e89ed120e4afa08ac4e10c160de4004807f0a8614ec29e81150f32124c79a8d6710a227b46688907257e494a428c4e1022a1e64290860b00fe189c03f83790c16002427084e3022a1e642498f350a7a219c4eb89071ace148c25f853b0c6a214442380c9134312dc2019448920f16ec35c858a90cf138408a87990a42182c03f842b0c4e214627081150f32124c6b380091e6a182c1bc807f108b19644224847abf25492422c6350a7614f473287690d7212d42c58f4911cd1e66004807f0a8614ec29e8d01099e1ad41c28cdd1e6a359c21486e50ed218d469a411589c2136c305800900fe35b429d84bd0ab213041c28f351ace3ca44848e65088617e4429822f0f32359c79a83790a761d0495f8e990d721b0425a858b17aa268478b8a03120e39ecb4381149083345c3408d18905733b4414c42b15711e76257848309b63a4c2c08460813f00fca2b4009813e002233fc75b0812103c04280c300511636304860b09d110ee305858a813f01fca6640098012027c6b6858f07be19fc1f683eb08760a14042879d0fde11fc2c783df0cfe0a14042879d0c160de4414950f2d4e38dc75780410306029c064858c905315047c68df71c760104076882b00b212bc4e780288fdf0a143f790851c751fbe142860b2a1e421471b479d8b1e150c29e84731f3e110c0158037006a212c71d8e0f1b8221040c18649108a029a21dc3df0cfe182c2c785430a7a36bc3ce8da908e63e7c221802b1096209c4208d81073619246cc843b00b20324035479d89b63a4c007801f011202346ac853b09065184231847f096635c46dd81c48cff19fc1f68d9e8cff0fac2c78093050a38ac01b8f9f07e60f3623f83cc8c0b1a2c28cc85111390f366cf8f631ebe44946f3407d8a8614fc03e86050799091631a840c813f002404f8245050a364a122c2451bbe00b42a1853d04f20a0c74c8e7b1dfe1924066807702b610ec3ce8096848b01fc2a1853d008a0a0c77f82791d3239ec32480cd0876211c3f78205045e0ae414683611cb2091476f409f9c42002403f8d6d013e3ca41bd88291bbe219c3e8879107363c5c02c950d095e389c2e485c108d6120c72c8f2f046a146433f8ede90cf00cc2c781fb047e3a62414c4891c4e34ba04fcd6d0a7e150433088671bbe027c78b839b1052213c221844b08d63a92433c6610b1e150c29e84770066110c429884b10921f6c420889903f61a2411785d700e22116064843a813f01646b686610a7e150401d806b108a112c06e809e908b03242a1853d109621046ae409f80760164035837701ca3b140f98029292e042c04c81dd01b5002603f8d6d0a7e15041db83b5299a3c5c02c884510ce38847138f290cc2027c23784771e5e) (q (ReplayFast.packedGroup 6 0x147428d87ef19fa34bc3cc840c8fdf210c6b686810fdd210e2a185411a1e33a43cc842b081a2ad23f7cd6d0a8615046758d1108561e642068d5a8e0714fc2a08ce50a8214fc2a18d09085210ac69f8245155d1a0e1c6853f0a821a0c6728429085634fca518aae8d0701243818c830d051c0e54e838d871a12f403f83850e064fe43f748318a3a2afca5947ef809235b43f783cd87d611cc1f683df07991fbe0248d6d1e3a0f8c1f08d930fde3cba381c07f097a0e141c684c1009200246b685430e0620c43a885590f16011c2f985bd081210a41bf8d230a223cba420c4090fc612bc1d181b508b613c2418c70300fe12f41c2838d098201240048d6d0a8614fc1bf8f351e3a0f8c1f08d931e5e2b0441885370306377c23b8f29095e10244204831897a0e1457d87ef850a09fc7108e7b00fa20c47aa47039ada130425e96408abb28bc204438d898212f4004838d0ab9116e37f87030b150e361c684c1097a012400487490a86066c6cb851d0a3e116c4218b151a0e1fbc5bf48438a86012425e84c1071a00246cb845b0a3e14743a4819b08561e642068a3f155a294c3f7c30912191e6603f867f8c6a32c222dcd05085210ac69c824515550e3600484bd09821574024807f070a002403f8543085210ac3f78d0d0cfe157c9dc81ad1552045631a87e28093002403f811511c6116c25e84c1071a01246cb87990abb157467047998a8614ec214842b0f321fbe54d94a31a051e661bc8dbb079e19fc2af93b9035206bc46f8aa90f32179c97084ec8cff1d443c58aa90be602ec654455d90ce2c1a024c11511c6116c25e84c1071a01fc1c28379001235b42a1853f0a763704024855d0d0219fc5858b05162623fc1e787850df6241c2af8ac1035e1da233fc3091b3d01266b6811500fe238c22d84bd070a37041c68379085210ac1bf8f2f1bbe11bc1f78f29009212bc076860b2a320a1c020927f25ca116405d964f11d619fa2aec4bd070a13042a1853f19e233541e7855d0abe1e2c3c286268abb150c2608cd50a7e33c41e789df0a7606bc2ae81df0f322dec3f78de888b70454004845b1f322a4422d800900fe2acc08a800908b60fbc7cc47ef88e611e47c6445b91c6045403f8d6d0a7614f422d83eb07de012404293851ace54646be87ef095e12c42739423257e0a1c93f8e99017620b23f7cf2908de110c4248899050a388442185e18b2e11bc38890c68093364c94693ed0056012423584851aee36a42cb8443281607fa22dc11500fe35b422d9291251a37dc1c2804908d6121471d8f8d0886214c3ed88a688b704546b68f2f07da36bc6f98d6d0b2a0454471807f1f1a178422d8f4b00820ec46fb847f0fdd37ce239844310a61f6c1428e3b006e228222dc60b25ca54641bc853d095e116c22c94230cfe09fc0f789611b6b3a1c734828d1d690e36004807f1f320fac1f78f35071a36d2686cf9915230fac79a48e39a1a14fc29e854111c634f41e78a0b022a0de4004807f1aba2a442c585bd1f320fac1f78f3515674e246da4a918af6542a471c0090a822a444718cd9098633a44338b0891c70024686811515220de403f87490a7e066c2a08429085637cc2af93b90352077c6978ab3155e238c52092db14aa130cb2783cf0b162ad42de83091f32367c0af8f2c9be714fc2a0878b0f0a34fc1e786269523343408a807f1ada11ac1c28dc107a311ac29f854109961e242af93b903be37cc6728a9116ea0f4404a85131b5e50746fb4df38a8210ac1bf8a551bd3144c797425d88d60972686c115153b150c2a08ccd0a8214f42a18d0b085210ac68694a31539379e2a0853d0a86342c3c493b9199a10ac54e479986f2139c22c87989b8311fc23e8f2e9b7717ec2fc85bd2c9d367e3a4819b034a1d04a6c4d97897a14fc6988b1f10cf0c244334d819ea20ec479a48ab8176103a023cf9908f211f479a8dfd008e4a3a259c5951f3d045608a85430a7e15042598d5d115634246728429085634fc7a48aae9abb150c2a0853d1a16339c214842b1a8a3d2455848ab89c6136c259811500fe35b42a1853b0a82146c2ad851d070a22ac6ae8cfd199a3444214837f0d0234346b38f291a1e11dc2f88ddf264a4ce26aec1150966136c28d807f070a22ac6b684e10ab214741e78d5d0c6a189a6b8ccd9085234aa6aec53b0a82103c0e080bb0ed21b646978d5b085633ac3408ce89ab72adc3408ab49a5f33642158aa4915700246b685411f223d4479a847307623362259c11506f2150c2a0853d096613846978d5b1a16339c2008d5d115635ae2148d449157150429e8a0b00fe14ec26691151155357600487551ab9356e2708115001215646ad84011abb542c29d85bd0b8a35ac3b44d5b8a760e9caee85bd1ad534be2bc83cf074d12ce08a853f0a8233942158aaf0c16150429f85431a12100c29e8d3d25ba127a08ac379001201fc29f853b0a7a182c08a84b31a5e0f541ed800f004202249468f351ace241c6ad840f108e156c67684290856353455c81dd257e1c8429a4d5b8a7e14ec29e87510eb218d448484c119da35662148d4c9a5f045467fc60b19a132a62de840e896704543058ca90966334604683da995314f408a855b134314fc64648678e92066c0d28741255d12e63af8401097512ce08a860b07aa12e425784b303821d9c20744b38972) (ReplayFast.packedGroup 6 0x1b8496f84291a7d011e29f8245017619fc023838d09820124678438d8a7e14f441540478a7a14fc33f804719da19fc12280470a7e14f41c64047949e09140d6855f09e61b1433f80c3017606ec004867d0e921d0402385cd0d9622a442a89d309020ec47338a8b1c0e51ec6cc8ee51d3e033451c44818cfa120421e806b097601fc00986690d7a10ea023c2450cfe4b7c0234a4f848a06b42af86c5038211ac004853b080e58bc721467f848a06b423580090cfe13042af8a3b8a3a1a8233fc2450cfe1cfc258867f048a1cfc35a8757038214ec004962f036a11ac72184ec8e7f02ec0e081bb0a761da439f8377074614f43818a9308b51cfe25d84e7081119fe12280bb037600243af840709760dec336873f098219fa39fc75f048a06ec20384bb001219b41bd8405017606d4235867f29662a4c34e467f8c6a14f45498a52848b1cfc1228799147619fc2058a4f081d2a5623584ce8cff0024122867f095e12d454a84010e62268254ac6fb001214ec3b48731036e13b233fc73f048a1e64004867f079e28ec3708a4f0b4655b2527c3cf06f2002429e8635139e2b6a51dc46b0e7e133a33fc7e3152619fa39fc4c108d6002451d86a08a2b1454635873e94772a64004846b048a539c2608afb0cfa1d240cd81a50e8214743f7855f277206a408784af081e593c54a8a3b08622de45548b0e9477293c51d8aa981fa578254cc00908d60914a7384c1155a2aa428e855f277206a408784af081e593c54a8cf908622a62554c4c115512ab626087ef155311ac341c6a1001109163cc82450d061f8c20586390c6a0ddc29f89d3152610a450b858a93a714fc632468386f2091423580090a7e539c3418467095e0094207875b0b3a1fcc6324683801211ac122879929ce14fc34189d308751e6631e83a3081d1a0e3cc8a95081e0e8c3414a95801218d420096810fe736041db83b51e2d1a0e20783a50fe61e6434183b71e522a542ad81e11e5e01ac238803b1bbd2a56122846b152a0022341c40f096a0914004853b1552359c79a86830ed12aa620784b50fe611ac1228799001214ec55487690d063e4423a846d1bfa3e6401d855b108e4a7c0b8810c8d07184c1bc859d0d052aa60d78a959c86157a3f9c46b099e1e6629f853d0fe5091629f853d0f3209143f9c4c11919091629f800918ca14ec1228a950fe658ba54ac53f0c6a10a46a847f38cda19bc32e853f0a8237146b48d6101ca112ca7d88531ac61fe4acd42458a7e0024632866f0b0211ac26787f325ba263c12247f38a7e1fcc17b8303258231223f9c0090cfa1d240cd81a50e824ab23ccc53f0fc618d4632846b001215cca5a87f30ae60e143cc47f3801219b4337865d076e2a5478e8ec50fe60f8c6c94a958ae639b23f9c53f0a8209fcab58f1d1e5239ec072844b0fe601f221dc3790b4610ea549c5a300112a4622d87690fc61ae41e7858a9487052c01448df836a100c2784829a71e0d9a341d5e30b1509162158a42809310ac55e40478a8614fc0238429199e02ec2188a92808f150c29f8d1519de02ec2158aba8013012402385430a7e14f40048d1319da09143f1838d817620a2122c53d0012011c29f85431a2633b431a8d5880ff1024205875f008b06ec25d400991be01240238009008a18d41bd807f0a7a09146ae89cf071909160238009048a11ac61640458a8214f43f18409017612bc558842b19cd002634188df008e012403f853d152215741bb80090fc621040da8a270df613c2004c8df0092011c3418a910aba0e941bb824508d6002403f853d0eb218d4278814f029601144eb8cf300520e143cc84312c76019c54a4045885201243ac84f10296053c46f86350c72011c3418a910aba0e941bb89a1048a11ac03f8d6d0a7a287c014838515c2011479484771bbd2a462a0853d1a92339c37d84f1036a10a43f186351a89294e3ad89d711ce10dc50f4a2f8a8214f464349df8812102c3ac8b5a934313a4275875918f124362de84ba91bf011c433c5430a7a31d2421c1512805091602380490a86150429e884310ce09146858d011a3e11342908d9c848b09144338047009201fc29e88e3097e237a471c9fd19ba27fc42086352769237e03f8049008e219c421853d099e51ac46f87e3081206d41bb84eb1082148451348df90ce011ca3584cf0092002403f853b0ea21d643b3863509d22424249879890cf011c4184843808e14fc29e8683191920c629e89a08d07011c2a1853d18ea01fc0248047048a14f434187e3081202ec1bb88410e07275c21588e68d0701fc385867e871b11643ad42458a8214f402380490a86342c67382450fc602ec2158ab0848b150429e85431a1618d46b540478092150c2a0838d0d06130c38183cd008e33f466c84291a5e091469543cd8fde150c2a08ceb1a2210a42158d4b048a2ada023c6830f121c0c57d84c3071a0124004807f1ada150c2a083cd035206ac0d6855b09de13ac02387570eb2119437487e305e22c5c5c08caf05f658b21e6c38d0092150c2a083cd16122c5c214842b164a091452043cd8d061e242af8049071a1c0c57d83cd0a8615045ba8b81085210ac5ca824514a90f3603f868309861c0c1c28d6d0f122bec02480fd26de0f346ef4703871a012438147ef8f0a20c23cccf6907be3cd2341c38d0092150c2a086830e06)))) (q (q (ReplayFast.packedGroup 6 0x37740ad82ad012d032e70f800306b60d7c0658e792a52183413f8f1b04ea364403c8d911d2e0d6c1af8c011b8a08c401781f7019a0846064930e819b1f643d08347012d032e1a2835b06be096c144809306163b0c026c31d1801000e74b8efd000609f46e2876703820a1c1418d911c3e1e64aa8802f0422014478a87e3111d000e74b8efd04fa1d0473c8dc5040e359c799823900060a1c1418d911c3e0964aa8802f2b0a0bdc10887d10fb21f54027804d0fca1e843f6932701960ae404b8647039a04ec6db40cb819a3c82001cefd057a3a5c6e28f3304723bf413e87411cf2032c78d81e90fce1f9414192950fa2387c0018862819755440498e971b8a3ccc11c85b51dfa359c1ad81c1035e0d741af952b1cf21d045d38ba50506387ca9b802f10c61f443e987e50f26099430080db1762296caed86230196177c5da82fd0ef2577cb454799aa56024c70f802f2aa237140e081af06be3a5c3a082310422014478a87991dba3c8406d8257019a296a108ce791b8a1d0411882108f3354ac3a0835d06be3c843cc83611dfa0af40668a6905f628d23ccc1c1035e1e6412b8e9701b63b741b082871df91e6602c81c1035e582c06d47498ece07043f147458b362ce23a0cdc5051a39e239fc6e1277d1c0e94f8e7c8d9718bcb0046998d321b2cab58f308d97152c34c85470d964bb47b246cb87be3df234ccdb1279e3d941f18f7c8d07165c6b990c68cff10b4b39456781c611dc224c6610891158e2d294fe8ac301dc108c5670ac6158410882648acf07ec33487d10ace1f9413246699be207ea2aed477018a593229dd5e925ae57da27ec14703be147c0c644fb89f622f21c6c4fd1791098e34c86910b1509761af863f0ed106960ee80a3031d066e9a8865a808f073c9e440098a821d040d2819b0a7e150c3a480090cfa011c131825d1a1221142608b191a2e0e345548b82871b150c12e80470a7e098c2a08d09098212f41c680088a2b16f41d3425d84c6157412e84bd0cfd09762ae866904c6002412e838da7f21a8212ec55d04c6011c004853b0d061e1437d87ef0abe4ee41bc81a909da19b403994e70b461ccc65a8d7d0c1612c401080850b1614541c6825d0c662dc42898df702b636ba341c55d0cd2098c00485a32a5a1a743c5866b0cda573233fc047153919a613180470982379a2aec263008e00242a185410a36539c2ae84c10dc2333479c87f28abb098c28e851b0d0514560238543199610ac54d4499829e290a240c0391c89098e023886684bb3c3c77f847b1bb501262579498808f002402386df0092168c393869e8093011c24087850f12002433e866f04ba012425e86a080931d2429f819b0e8215046a18d410932012413144998a7e15041a2834d06922e4c9348cc2890314f412e853f008e1d3c3a880090cda150469e804519da16043aa853b085610a455c8d4d01761e1c3c187e31ade0f6c046931d108e077429a8481099d097628a80470e9a1d44004866d08aa0974a4c8e5309321b7c2674515808e1d343a880090cda115412e94991ca612643c487850d4112662b980090d2612043c594fe89030024349853d09320d643e78eff07d63c3a12ec009092a097222ac40911be1f8a202c09508a9097602380090dbe15642674045808a103a023c0090a7a011c12e8481080a15742b985150cfe125447145158012101412e80470a7e14f428a8009080a1254004855d080a0974023853d0cd218d468c46698cd219bc29d853d2c5e4b441ae8dc52a56357c6b08cbd19660c7416c8d650ad6358a2aec4050902097402380090a7a1b2c2ae849513fa2a4c3ad8841079e162c35e873f0f3115761bd837906ee1572365c40504ba011c33fc0090a7e14f428ac4951a59101612e8831090210144d084af13bd1016240825d0a2a06d4202873f0eae12c4276451589020974004853d0f32145433586fb0cfe07c40f789cf0e06289c9e38961265624dc28b8db48cff10ec00445158a760024240867f0f320974023853d087614544fe467f8cda13b40d981b7097258ba28ac4810a76113427681b3036e12e43b484b5081d1206517825d8012097424a8481008e15046b88481008e150428a8aa51e92091496f45158a82011c24080c91a5d120612e8009092a011c28a853f098234c458f80090cfa1d240cd81a50e82120228ac4c104ba28ec004425d808e002433e8749033606943a093b904ba12f42608515147e120455545158abe06b412e8799098212f40d781a9008e002433e87490a7e14ec0cd81a50e82145497d842b139a10c466f85a30c6a2a4228acb1f090234c212ec047001219f43a4853f033606943a0854104ba2c8c69384c30902350212ed3b9008e0974004867d0e92066c0d287410a822a9452084c3156a120618492ac84bb157c0d480472772077c12e85411a5e0254215800903361d042a08487021e5264675948b197109762a08a5508562dd2024c53f0a820c2459140478092011c12e43d18cd619b472943cd82a20686383833e8093011c517804700922bec0d08047001211aca73853b09961b5c37087f32a1615bc2bd863d0d4a0e3637d851d0ed206bc2af41a1801211aca73867d0e8a06840cd87410a822dd458480fd071a0f34675851d07a10e361a68514848b16f4a854049808e14fc2a08d4119ca14fc02385410012) (q (ReplayFast.packedGroup 6 0x22cc5fa8ad717ce2f443bc81d30a8602cc31786ad023204d4a0787b5068a1e5c43d954f02721bb40cb4b05931e2f8c5fa8ad70612074c9fb8623160a2cdc5fb8bed069a0c64a62947b02322f42672cba319c30164037803d199a0ebca3b8319152133662108bd899ab48645fcd08308ea492208ec98f0f0a157c08e851d2a312ece5d98bf8999f176c1dd4b8989ea14342828b88999b0ebc664c5bd26b1330e18c942c976b143c0e7933697031e043758697098d2c76a258d7c9637171435a950a95232c6ca808b1c8d5f512c1ec44ad80b251a21d7d57100b20ddc1d78787185e196c93e85bd111e542c05d8abb0c16582ca2593bb01b606bc54883da875f1d141d780bb00b24ce4ab8806f2c16512c01f80db035e12b437186e70db61abc25f83ad0af217043f1876907b62ac4273c4e709491abe25686e3075e0164b05898f00de00f401f8c27267251dc26384af19920ebc02c960b131e131c1d182f727ee29445f1806f2776512ca3b8b2d061e2a8c35795c517691abe17b803d184e1abc163954f068a109ca0d46af86ee326a256c3af27ee0164b05898f14a22f8c037803d007e309ca3b8ccd095a12fc66144ad95b2309ca3b8059071e0eb45c085c5023650b45e986af178e10cc2564cc3a8ee309c02c806f007e00f466683af2c16263c5f184c728f6330a666d12316f62c6c58e83b72135332689190291865330e6138ad917a62f1c4a7c11905f655e21d7c05928ee55c444783af1e720eac6fc84c10af601bcb05803d19861b9ca168be3129e4dfc6648ad899874f842608be3129e4dfc56c8cc3285a3326ae58bd299872b6417b958b02322f4cb33830f15460b4c19a832f051132f65e28bc7159e51345974c2f8c6a40ca4a7cbe3184e106c2198c2f0556392a4a3c94f055e251a5fdcbc7055e2e8a5dacbb5055e2fea65cc6070c121da2181c119060651e265aca5d055a2e8a657c56f2a5d0c9e3798326972b32bc5ca4cb38b4619b43524b95972a2a12657c2b5056e2972521c475148532a61ac828885d70bacacc4c97abaa2be2641cb8d1a6a571469d4c798b9207bc1bb86250b16325c33d4c6ba90a07740e280db01324a0a624c6070c1a4f425b7cc4916de0d346644c49868e355a60ad2eb2cb23052616c5712a89296652c82ad168d305695182a297df313417d8af887a702fc1e94bc98d1e1a542c54bad992a10bc5424ba7860a2fe25cac2b3178d2e4e97592a297070d34a784b8197de0abc5d647358e6a587a1d7c5c50d6a0eba5bfc787033529b615582b314d92dee5bd90950472432a5bdc23f0462443a5bacb75047e08c488e4b75a1ae08e484b426d8b0209b2538c2b505560acc5384b5b817602d41ec4b3da3aa0f7c8e64b258cc60b0a591d1d507da3fb258fcfb507da42d258ecb1b212608e485b4b1b847e440a58cc23922012c5e31b8110962b1d3c3af865a87a70f4c3f14b13847a2c2e2cc8e0a96131cc4b2b4b0582364b24a4d4ae1a59a451255fc0b9054d2af6035803d04b12aee05d8114956f59b434a92fe956b10c49e24aa38d82575a136c26d1189122e2458aa295670f6c5568d749563184c27083da955f17ac88a4aad9ade14241eb4aab8af615cc2f94aa980ae093c0374aa58cc2534a551c66d09b6119a067d3d3019d1b4635586d0953b0d1c9ee4a9b85f60abc96241698a0605a254cc635074a103a549caa3258117662b885810d49045e3bf8117085a50ca08bc2b5055e076c29d877f0a9a045c08c8a9908662a4c06885d50bb21d1cad44a93897e2a4c5df4a999776300c53c8c4301721b0410a969925320a84153826920662a8a549c1d3097e31fc6038557295a21bc62387b905f6520208ec40d25365a2431e80592a16130408e960a94d30adc53e4a5b84ee02ba0d8c1b12c5d21862a49466907b11ac039904689b315cc31343fd856e1094967419987821bd409f832509b221840cc883d07f9295609386c125820bd410a831894a71984071936c949f093c56082a69487038c6c285651b95035601d9684819f033c0cc80d4935f0ad44d747a58f4a2c9c20b8b1a8f4b105458e45558d76274a26cc5550f4a13623b7c76f2801089e11393310cb529062b7857b0d4928ee94b908a8ca70ac4316877b2bd210e43294a3589ba1182517d1b520a5277e8ba8fdb07da461a4e9c31905e5273e4b980d112ee56e44bf47a781ca1e9a4e6c59303f126864d0939521a526861f183ed218525863af822905e523ce30583da91c747a48f183b523bd219e2f485ef0b15218e3ab833e90ab0fb41f38f58908f0c4c422cc4f108320c47f28fe907be3f9a418c83123720f8c8db483187da23ca415c57f0aee17ca3f9c5990b2646fa3f3c59123e51e7e01781ff0f3e025a247c3c1091d0c9e1a49279064d1e662c285770c4d1d062c185750c4d191e2bc85710be518060f88dce857b0d7408f9583019b1adc17840cba90a0622001c003068a3a5c0d781b706be032c13c82851cf21d046c880cd1d8655bc6ee82118312056c59e40cd9b220d146e2835b035e06dc1ae835f063a305416c8edd04a20c446ee818902b62cfa065c0031d2e0d6c1af80cb0e82183413f82751b22387c0178dc5046207dc3ec87a1019a08440a98265803e003c08542119c3e00bc1af835b0e8254a478d80790422025a066c35f06b61d04a948f1b00f2) (ReplayFast.packedGroup 6 0x153e5158295140a008c00a87410f0a2ecc9fc93b91436250405388ef09f20254218901489ab0de41bd94aa86071e1429393b8852b034414a862306ee0dec672820d139e261c14a83791c7a01fc67588c10eee1ff418194550a9e13d448743038eee14f43fe837906f621bc43587b912020c0c48788fd122e24142ea862b248e48dc26a887a86071ff41bc8303134a26b4674899e92032404a3a899a99d7007400a806a99d310b4a2a886b106e52441e093e5092a48dc0d1944724711f362c883730b661f32672c4cd139f0a5461e801d002a0784035495f885e2362460c8a913962772454c41b086627ca208c37706f210423fec52116091b461bb837b0d56257a14ac99311f203443b68587004e0ddc1bd830903a61b444c3853d2b8a33ac491886f10ee21cc67287b90ffa205c4c1930725aa1bc41a2834912de0514454897f041a0b444b588c10d5a51f44a9829510f922a608d94788da30344184876d0b0e15d434f84bd12e625fcb1f892319d21ed43dd88571152273c3688bb5131533a61ba837b0a52129425e80fb19d225fa675d36309ee57144c18ce5124533a608d8d7891fb161c2ba85830afa0ddc1bd86ab0d5a242c10688fc99cf18bc9cf4ce58a46051a5c6c37706f61aac3568b8c833f20fc40584170782067c32749b586ee0dec4cf820d13d1257e35689b492ab0ddc1bd8955041a257a493c37706f61aac356892699c3282410689a487fb18ac1fe49cb86ee0de42109689139528a63bf87731451104605d8410999f2ed43134ccd87ce47da664c8430a692a960178aa485d718b415782ea837306e43b44cc392d608344bf4cbd8b3254e2655c5950cc61e9c3fc889f1bd531e635b82ee970f051419d4b838a8214fc225407983ca00bc03c945090132e0c4044561805e15822dbc5b7170d26d64da820d14212fd65488caa97db13d441c4bd58e161d025dac37706f2268a5d9c51d160927561bc837b136e210c4ea4ba782a614d25c6c9a9041a2832595c3c113cd249e493820d12652c161bc837b1b392ace3798bb4833313d40cc4a558a3e051a529c34b28012856320837706f2031420849f98a0a13e450a49a38c6a10220a3c14725f5200e28884f9143915764d1820d13f10c9e33a846085d710b4a41411780b2582a059c0b30666045c61794af00b20ddc1758bb30aba59342e493a12826512c193827904fe4d6431094270c4609f4a6680712c2a2aec9958ee70ff62acc3a6845909da0c6427988031706294c11f823d198647f2529d0af04860d8485f48039012200c64c48099c0a53c2401d41f0e8b0c1c06843278166045c61782eb0ff602cc08b8bb30aba4e8412d927b066630bca57944b28261724b2682eb00b20ddc3b5874d0f0601c4b058abb1dce509c5598a5508b213b415d84f317960c9c5dc45078692141a1ddc80303290cce6e992eb1e710bae038878701725974ae441178e8a02cc02c8b0500e259341758dd305ee01642ae960b131e2e341dd932b178a2b3c5e38cbd022d0baea1e855d2c9a374c93d80b306be0bac3f192c100b20ddcab88509032e582c4c7806f007e00ec9f0944b0b9212bc199941505a615cca7f4333a58207bc40484cf06660b1c19a8bd516561da2199c2d32c522aca175cdd324f64b04b26805906ee55c405981ef0aba50f428481972c16263c037803f00764f842e4835f03520ccc17594f905a6361c2c085730c4e20242678a5309492e3602c96a0956f4bac6fc82a685d70bac95946178e56185a529c72b0f190eee15a83ba8c2f1c843b443bb9766157403880592c16036c1bb957101662eccb2685c9287a49ec0cb8dd300e20164b05806f007600fc25783bb097e5054362898f00564f840f7835f03ba185c960880929f22adc121823d21961f9c81690e721ca11fc1828a52956f28bc5d38d3490131e0455b96508c2f02cc5d9964d0a1250f42ae80710fc6185c93d81971ba60164b05806f007600fc25783bb097e50540ee898f05ee4bc43718c7906b2202464a8b8d205608fcadd4ba7945e2e3669d95c517192cae34d872b09490eee5d98dd324f602cc52a8bb324f60b9cb26807100b2582c4c7806f007e0e3c5f68b2b19f2354c0ea8ba70efe2fd466183ba97eb33e411f90b1076e42d25f6cbb324f60b9cb26807100b2582c4c7806f007e2fd45f68307198608fc58fcb1f2161330e7f683ed237d2fd66798b270bb60c14591cb23237d2fb63bc838f03b6333c6344bd3a0ae46fc23a91d8976702cc02c8b05a5d637e415380b900e102ce059807094870ab45d447fb9992196a2abc35126e10c5e18b8188875f065c1794317828a553a059c05900de00fca25960b075e51dc0598f39063251ec45982939afa2102059c0b3075e33846669477052630bc31193f70cb61d3c3fd8317084e2f94ae28b32862f51dc1d78293185e333432d874f0ff61daca25861b15760f6c26880592c164f540e380b30a9a155c43b881706ce51dc3fd80592c1601bc01e803f007600ac661831720a242d47f491b902b613342578a4323a11fee17b93b6852733845fd41978b8a1b04a8540b380b201bc01e93bb27c2512cb058ccd075e51dc1c7837719ca33845828f3907560c642b7857b28f622cc059829315b22ecc0cb8bd285271e2c0cd41978232074c09a87b50ff620dca3e8293052a2ef4afe83fe8167))) (q (ReplayFast.packedGroup 6 0x4dc1ba837906f6060c4c1843f22de45f41f38fd486d30a542c385750d450d2e14a85870aea1a8c3a086fd11de0dec1bc8843023a04dc14a802706ea00541bb8ae506a60da41068a0909f21e6c1a58a0c86d323bc0138015134a13e43cd89a906971e1439c81678a5604320b2c37706f626f41068996827f1d5c39c411d8eee1d0403f8bb3023a26fc09b807f0a9e0dd41bc82af12ae285471e89b726b626ea08ec11d284209fc0b3411d855e0adc5d98137052a161c2ba837506f20dec0b2811d11ca233c50a88dd0782105c90592330d4611cc91c411d826e0a540f0811d01b602e409f4325a44240041f4920e82cb0d4c13f93550046005405381e1023a0ad409b82950b0e009c09f935305a208544a5413f855e009c1ba8015123e256c20b8959021a21b447a407f80fe04de14a897a826351cc9b988b880ff01fc1c6854f02ca261a03fc54f00fe04dc1c681311246295419285110d021db437986ab0d5a04fa192c5110eda582445b88a512261b32098c34b064a0ddc1bd820d071a14442a786810eda1bcc09b85870aea0a5403f869d07f22954499854106d221ec314837506ee0de4204892f02624cca1fcc37706f6083414a84c486970c941c6854f026e249c52a8165171904fe460813f07f20d2c32743f98aea160c1e08ccf13690c961bb837b041a0e342a7807f0e822ed4192898286d31db41fc43258a221a043b6836913d20c9442d83f9916258221b4c5110de613ec1a5c85b11621c4a194c98b0c5625da0b2c6f303b6141a0a3c4f3028e200a09bc38d06961bcc03f8153052a059429b82910b0e15d434e854f0046005409b89fb06520da41fc80a70882528c3e28a0111721dba1fcc3790e8240345da8b2a86d302543a094a311c10ca61c6834b0a9e1db414a89ff039e1eda09bc76d06ea0de41bd868124864944911871507ce11d409b88b882cb0594379838c8523145c2898a0682cb1ddc03f854f052a0de41bd832902ca1d5c3af84f109d213cc148834706d23b9a194c37906f61d342ac84e882cb1ddc1bc837b02ca4bec2788759052213cc1a3807f0a9e0a54194836981260da41c6876d08821f1445c87150ede1a04500438d80fe264a1b4c093082258543bc81cd088222ec3e286d113ee259c2a1862f10f90ca614a837706f6588c68e429182a6161c2ba829500fe1a742a7802306ea00541bb8379014e1d045da829111c223c446e8681200e4ccc1f383ed24710a4603f8741176a0254279813b0b0e15d414a807f0d3a153c1a394a70f8a22e41488a070eda294a148c37906ea0ddc1bd958f13ee1064803901308e63ff20b2c7770352157c011801502a605940538377036e151c2c38575052a01fc34e837509ca1da43a092bf2c86366c4ef8b1711b20acc4a6416586ee0dec0d984bb036e06d43bb854700fe153c2ba85830c4e528c24f84f309ca024c3b486290ef20734220948b0f8a1b44508854110f901fe03f8bb30eed04c61bf892c80ff260c3bb8785052a008c00a837706f24fe403f855f277206b4053840b026224c449788cb09f20f0420c923482630a54280813111c2279c04a8419202904c61a385010a9e161c2ba85830afa0594098890b09aa2412098c779061204c203fc38d00fe13cc3bb93f913061bd429f854f052a0ddc1bc837b052228543bc8623127a27cc0b283c1064a283c50c880b0d5648a491983f910f90a4603f82910c46258a148c07f09e61ddc9fc89830a9e0a4449e8927176a24bc317877910b90a461c6807f09e6260c2a781cd068e10145da8165052227a441c841313a10a463bc813f0dea14fc35588bd10ca202c40b880710fa0da4148832882cb0d1c0e6854f0ef204fc1bb837b041a246c1b388150f8a202c0b2832501fa2412202c3470ef204fc1bb8379080a5a244f9883908262772202c8ed24ba10121c6c07f052a188c500407f89e6260c2a7829506ee0de43ba807f0aba0e34314862b0812279a2aec54f052a0ddc1bd855c871b1bd429f837706f221ec42e888d13ce2854b44895d156a238203fc54f0eea13cc3bb93f913061bd429f837706f20dec1c689270f8221f442e880b125e22f403f89328f830ddc1bc86290c56102449747bf9ffa21bc809438d8a9e19142798983027e1bd414a8587039a0d1c3df87371c860e34402881506524f5cb45825b056e0ad492e82f705fa23344c688d4871b0d1c37a837506f60e323dfc37706f25a241a381cd09e6260c2a788fd012611043df87c110b6203c19288bd2d160bf44da48fd8eee07841a3854f0eea13cc4c186f50a8a0a542c3837506f61cdc72188fd27ba20541c6c7c510164d7c1c680fb08ee480247ec37906ee5a2432284f30b0615f4157962301b643d40e080b90c2e256c354862b10b9157635586ad0ab923be315862d136a28544aa4415882a2fb2460c37706f61aac3568ce08a9f153c3bbc295099d153e14a8a050eee153a3fec47f2016060c83c454f8a9e2ed44fa8295140a161c013857506ea00541bb837906f61ff450d8bb314aa1a749999367242611dc08690688ffb153c5da89f506ea0de41e093672415153e14a8a050b0e008c1ba801506f628ac2a78bd514624fe44a087fd11de029c218809520263ff4721886f88e640623fecbd514622ecc50d8a2b052a28141ba837706f25a244fa84170782482c3bbc37f13c1) (q (ReplayFast.packedGroup 6 0x1df40eb9145225643cc19081a786460b7416f81a68e2b07bc0f892b8884b193c4a88681084a1c5447344258c9e25443408439084a27b238cc937068e270238ac42111b51c4e55184ca8e0b1df4648460183e607c419d833d036a1d6430046f58b1215dcb1546f393220d244b646d183be349428f874d0abd1b3637984ff07824fea1fec1d707f91ab61a4959c8d03031432086008c9f07c40f78951054252bc0d687512572157c32785270f31193e4a881ef03e24ae4a578751054206b42af864f0a3a1e62327c951095607bc0f892b9295e1d4415081ad0c9e157c400853703da07c439b82888c9f4fe43cc416983da07c4144809302d118be21693c28b0f07cc0f8835326a9160e37d87388afb07cc0f88351170d15d621693d88abb028c53f454f83de43ba148c1510521020600a80bb06ba049c36096991af65a5404080da8a77077c294818a8a571c6c39d871887ff0e4441b885707fe1d1ca184511858a0d0a283c6412cb113ee2df824f268913562578dd2898b00d42ca82fe89531b5c36f8768888333dc5bb850319d910fe2cc8591214d03fe453803301fd10de35985ca88231e1c374865a86f70dec9ed917f07be45c21bdd17b23060f948b64377802a1c04382965486eb18d4a6043299fe647ec0ae9060852307cc0f887070685044e4008a7e814f29c45d84027990a0d345a94023824e1b04a92401d8b36189a00ac8f9014e261c4b98ceb00461304148801d002a29544bb811312fd007601184c312f50056013802309860054086892319d60a444b9801d06ea25dc20e886c814f23e42a68329003a1dec053837706f650cc949811b19850f1e33094d12a710d2e2ca838286530d2c00e832913b10d2e00e8433086e0d2c47443299396257a14ac1d90a75059621c9256803b262c00e801500d60a54194824b26c20ddc7a48023078e13040b28973082625da0b2c97302ca25ac4a989770d9625fa1e3c4a9078e261a202c1dd0e190a5614a8328878f23e40b280a70efe4a4c4b5438d8c5e56f21bcc5050cc905960118165061a0ca21a7c77f2a2505960b28329803a00540374165852a245c1bb837b041a33ac507811b03a6029c011837706f20dec09a89dd0f6a215c0b28a2109860a444f983912862471439e8a19281e210c52a8bb316dd0596053837706f20594ac54295804617c4053837506ee30244b94165ad1222a209bc62d14762ba2053c0a711f104be3c385f10dd5029e67582f705f6029c00e801500de0d3c14a8259025e0594194813712d50ca60e98023003a15f41bb837b045a083435b8b8114520ddc4b9898b130e25fc4a98f4919ce25da0b2c12f069e0bdc00a801d00de029c675802305f60a5412c85870aea15f43c484c302ca08b435b898b0dd6188c3524165826e58544d6412f869e0bdc00a801d00de029c675802305f60a5412c81d302ca130414884c30c8a25cc4b5897f12ee0ca44bd8215083a04bc4a94295848e0a520b2c34f002a00740378ceb05ee008c0e982fb014e0ddc1bd825912e625ac4c3896f0696083435b82151702254c4c982af02c90da601b94d2869f005400e806f05ee0bec053824f05290d2e1bb8379083a10ccb4489ee852b008c2c3802705a631e44b541678d6e5a6a0b2c349154104de0118587004e085409b41478eb21ce209bc2d318f1029e17d896b014e234c148897706ee0dec106897312fe0dec1bc884302270e444c1837706f20f042099226814f0324675407f8d6e0bca011c07f06f20dec0898165176a008c26888431376104c4ea4023826e044c0b285870aea0a541b4869d028e1ddc0118bb50a9e0de41bd8537014e059c1f6834f247e0d2c808434f86f20dec23987fc82cf0dd41bc92110d0227dc20989e4814f0da414a8137022605942c385750d3a051c3bb80230a6e2ed403f854f06ea0ddc1bc837b07be0f8c1c6868120064ccc142818313d6028c13f902515ca41c41e383c511ba44e4159834f2951008e0118375002a0de4990816729464a1c1ef80a71ffd0fe61f6847320210d2e23a818320f5059e1ba837906f6483491d8473248505960b28137052a161c2ba834b0d46059a1a5c37506f20dec90584732465059e1bc923882cb04dc03f854f052a161c2ba837506f20dec3bb816509a2210c5d9869d138e1a041a5921882cb1ddc0898bb5026e153c14a85870aea0da434e838d0d020594011801502ce528c94380a682cf0dd41bd8537030633520b2c37502ce05921c6ca1d078227da1b4c62302250d2e1bf89d48227044c4c5429186f20ddcb44416787ce48620b2c37506f61efa0a3c2910a22051c4a2411da4e63faa089c13700fe0a542c38575023a044c3a08165160a26fc27c86a307f105962798113023a04dc03f854f06ea0dec3988ae502ce0d2c295838d1386059417e938c86970a5401380150219059e14a8027002a0dec781810c82270474089834b0e821cc43a0834b05ae0dec1bc8843026e0a542c3837515ca059c298927721c5059e14a8027002a059a1a5c37b06f2210c09b82950b0e15d41a5869d10060fe21a5c137052a161c2ba86a30dfa0dec1bc884307f227e43c283530e71044e1bd83791086047409b85750b060d2c1b486270dfa0d4c08987390f0a27e41fcc37506f646348c4847322e1044e1ba813706f62b941bc8843052a009c00a8113071b) (ReplayFast.packedGroup 6 0x2342055c165143e011c1a280ab0332225a0b2c9890c46059446880a91242072c4c88047068a0d6414882ad1302140c76c41658b0a234405482ad008e0d5c2a68e5d02c916162c28021008e0d5c1ec835111d627c44e28a2d01561ab440a880b0da21b3450b4901836e06bc848406180c237d20cac0c3005105ae052809d0f7904f609e939702d6065247ec25325f104062cb8241115a531c0fc40018002001c080433186620d620cfc4ff0c56067a47dca932c9a51ea47cc75f0ea21baa47ac5f106e906461ab819091e317044ca4015802a2dfa477c01518d523b600a8bc891d3005498248e5802a2aba136c01504d9035600a80d490cf00544334263802a098a240c0150901238600a8c9a88b7005422d48dd802a241a24cc0150931032e00a80ca833700540cd48d9802a570246ac0152909234e00a9408919f0054a8848cd802a583a465c0152229231600a93b291830054b3648bd802a595245cc015284d22de00a8c189153005498548a7802a545a452c015290d223600a96708eb700543ad487d802a592243bc0151c9d21be00a8e1090d30054a504865802a304242ec015292d216e00a92b690af0054991483b802a4a0241bc01518b5205e00a9424900f00549b54805802a4d42401c0151189200600a92fe8ffb005456d4193802a064a3f3c01525cd1f1600a92a08f83005494147bd802a4a12353c0150d4d00a600a80288b1700542c546759dce024226ec67509ba11a23dbc0470b0e0d5c49447b58cc6534a1b1c1d306c51dde3ac865a837306dc0dc47758aee15fc2fc448f8ee604c20e7c1cf091d1ab63b986ac834f069c4a341b19b8a06c23b7c5931b29037e01b80de884716242114323889e0c8a16dc58905b514460a485108e9719d451a474781862a623a0c5990fcd1cf62c996a488bf075cafb414b8296117a1e9c63907a500260048dec8e770024755471b80123c8a38cc0091f011c560048f7a8deb002473046f380123b42355c0091ddd1a060048e808c9f002471846018012368a2fec0091eb515f60048f748aeb00247c3455d80123d0a2a7c015051602a49b2400b8a7e002a247c7710f6d119e92989b0884b30fc45544238d7659d2191c57b2c390c8631595c2863f3a846d542eb8612531216dc6bb197d0a662898b8480bf170c02f429785f6510a0b2c047068a059451389ed091e284a0b2c0470b120094009928715ea1bd40c2838708ce2b944bc40ab81520ab451280a8808f02ac2ae8046827702ec3f140ab8afa011c05593f90152261446889890646076c53f809302c9044e47d8918808f2484089813b008e07840558025002630f4086842511ee03f44bc413b815607cc0f893550275069e15580a882770d1c4b6404783e607c40559355008e1c6409d834705d504ee0f981f101564d5402387190efe076c29e857d0276108c05481ef125224ec216831d063e18b415790eb0bfa0b6c962413b808e108c0f981f101564d5405481ef0e3214f40ed877f0afa04ec494892512760c7c31682af085a56dc435887710f6205c354961725a904ee0f981f101564d5402387190afa1dfc0ed80a9068e271431682af0f79011e05580470276069c49286230152088c4d541a7827607cc0f880ab26aa069c49481f303e202ac9aa80a90afa2714111c2af0ae9069e0d3854f01520abc2be8988834f108c09d81db044602a414b82990a7a02ac19081a70c460c8e3bd89888277011c21181f303e202ac9aa80a903de270449b89a70276088c2be8a1f222207343be862d055e00248778297034d011e21181f303e202ac9aa80a903da011c4e089370afa287c31682af0efa2a7440b8a4903e607bc5518a0b0a8207c40559355138230a427985130a0227f450986fb10d2288c355874b0646088a023c0470846180419082228c0307cc0f880ab26aa0bac49440478156188c32786010efe29fc04980468c03076c30080a88c9f02ac31180a903b61434300c93b0c5a0abc21692ce8afb188c0554423884602ac05481f10afa24dc1a391290c460abc50f457d884602ac53f8623012602a42be834712760abc21686008afb1dfc05481f122520abc49d813b0a1a011a211c1f303e202ac9aa892913820bae0e781f303e202ac9aa80a90c46271428682ea82d3108c2878168884724d427b893682d3140c50940ab932205a42be86f314fe05a43cc80a30afa024c054896d11a202ac15681d71eda50e421789811cba26120b4c77314fe024c2118921039a05a44c08291291625b2212c0a903de07c481f9039051a40c2211c34d12410b760f981ef061a31e2111c0a903e607bc0f8912d22860a3487b41d980123c1a0ccc0210b0a0f6427a850d0a16285c49d8a57145902a64a880a9033212ac21282dd08461c54475419992a2066425588d0833302a40ec89510446066415b8aa112a202a41118199056e18060f981f105bf451418e912a83331dfc34082dd0e2a0b7c1a28349068e28b449d8a7f295e3d3c3148a570332285a16fd4af0ebe20ec4d5942905f62452111c9510152088c0f981ef03e252bc95c82a10eb259144e242dd8d0207bc0f892b913e1088e0ec82b715421a041a28601137229fc04982228153193c4a8868113da1c5450f862b0a8607cc0f781f1095652bc15088e7084a1d7c3ac80a9036a20ec1a189a7138207cc0f781f1056e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5a247ec02d02ba4aea478c58f251523be2ca937882db05b40e248eb894253da44fc89f11d6422423c906a91d711b42379070913f2d8c8464897a8ee546c18692c0912b022c0e2487987b20f5c30984ec85ff165c01994cb05fe227c3ed90c090eb036406b81e7038921c63af85c500c304ec1d5400b8016018242fc00b11e112a600584a8906f002cb25482f801632e230bc00b0c2d208e00588ee9037002c955425d80160972405c00b1c011c0e0058702857b002c15e480180163dba3e5c00b2c711f160058d868f67002c48447a9801658f23c7c00b2c5d1db600595dc8ed3002c92d47618016599a3a9c00b1d151a660058dd08ce3002c73245dd80162d322d6c00b28bd15b600594448a97002ca384549801620da2a3c00b193d1516005932489ef002c9a044c5801620021e5c00b25690f1600592be877b002c969439780161f121c8c00b25490e0e005929e86db002c3b441c580160712126cbd917522f7c5eb841517b9079e005816d2549073e0058061075506fe2bd867105ea5a649fa400b80160e441f681be8017073c79b89270722002cad881be839f06fc1c885470a964c4c1ef8da080174f3c1c8800b037e073c1ef8f70839f13dc1cb400b837e0e440e783df279e002c47e41cf87220db42a285490cc25064618400b872216541b6803508fe0e0c40f888b10461ecc40d87f1072e17340f385450a92151c331892901c2131443a82c318621a2c12681c90eda002c95881cf1a790e5e1c888950b2216b41b68035037e0fb41ef885f070620743c993cf1b420a141e295611d4d079e1b68391006a06fc40586990a8a151c1cb81e7112a16441f6838307be530c235847f0a5e3cdc3988f7083cf079c1b683bc872f079c1b6881d0f26362c3628397112a0ef61e2825507790f160df839107be151c2a593131c590e5e1cb8390877b06fc2a2854b20d90e5e2d6932883cf079c1b6c54b0a923ce40df83910762151c1ef93131e7d079e2a5854710161a649898391037e2c2c235847f07be548c7b841bf83ce0e440df95951129079e493854b0a9206fc79c839106da202c34c85450a8e3d146f784f7006a3e242ca847f0f96120c7bb866101c6133436294d30d1238cc44c803d04aa2124554944b02d21124731839703ce21e41eb83c51eb906fe6c589170d8a202c34c87530a8a15243b083bd0dd6131c235849709060f2c6f7839106fa06fc3b080350ada30c43308ef3112e4cec58982f31b0623aa2b6c39106fa06fc3b08efb112e4cec58982f31b06391a1e5c391045e09545858e391b8630d472343bd85ee1b141c8880b0d3215142a484c70dd211ac24b88950ada16b42c88035070620743c985dd0a8a15246318c6725fa2bba1ccc057049e4fba1c8c39110164d3c34c439187320e442a58c5f0a8e0f046324399a79e3c7a1c8d5711e320e4444a83b51e490e4640586990a8a152426384971bc2120c79580e308d6133436295711e32246c48b8f3d0f52151c2a589071b1e0ef4711839707220e640f28597006631cc344889910f21e3c2ff80750796242a1dec9171e7a3b8441795711e320ef4492482f8ea61d847808894877b152c2a48c71083617341de882f10e250da496c57b0ae617da055c6610155249e405959f0d31225e2a485471d7a249c3318661112d24a62ca8b02915b198c16c92c3253a22b248bc5450a92245c26346a38af61a8a493ce9b25de3af2492c5450a92152c63a8391190d248e5dd82b314f1247e18684cc92370db41b78f18923339242db49179016125434c491584a24ffa352c4950d49235e006916289ef202c27b86988a1f125c73e44f7892a235a00dc01b0a1e13dc5aa49138076042a487c5bf0bed242e1ee8f1e920f15142a486e9099924162cb917891d7198433188eb1c7123f62a485471d9a50d47b048eb9b7a385244bc8971d1d239eb488b7c91b700cc8f348d78dc24d1a468c6e90631225ea1a8eb09033062cab584a490174f3c40588191eba55ac1f78da090333c7c1f58f5c90170f941f483e11e4a55ac6d247b7803632623d4c6610cc63cac6de8ec68ef31acc35888b889cf138427346d18c42066c366c5e711711ab628e93b886cb105c1b24069801e01a22c3c50b278516160e987792af515de15682b3175d13fe55e80708333168447e416981c611d422340ab8b3200dc23994f280db142c27f8c8c80372d5c2818c8c802702ac117801b002601b2055c8d1015626443118989008e0d5c2c28920815706644688949015610ac4b840ab802615dc94680ab02d218d4a72916d12e203441bf89790eda011c1a280a90b0e433c4c2809515ea24820b4c169086226220b4c1691311161e21786cc8b0b1df40238345015210c404a90ce86c72a8c18942b182320d8a0e5c733008d04f6281813c82cb13041d640ab8156059420c842b1391059646d80ab0826235a055c0a911a20594055416981520596158862d008e0d14ad940ab808e0d1405481650b0a02ac46886ad138224dc14885870396284c51386f1055a05a49d646ad8d5a011c1a280a9055a4f62356c047068a02a449487b70522250c0b482ad112d02ae18d8585008e0d6431180aa8b0b06640b28047068a161456188e68b0b011c356858506ae289a366c50b112d1ab6023834501521dccace88150f5220622c2c047068a2b0a0ccc0a9055a) (q (ReplayFast.packedGroup 6 0x19406c80d729ca1d9c550454d804e27b2277c313061e17c43108771008e153417b88f529ca55cc773962300ce00543bb863304a2019414492a3117e267c2778b9905962db6404941e8597011c137833f05961a9a50fd015246a0f9c90a48bf808e07740c7870d117e14ba3b8c287061e287c3b84b6980ce1a9c3de854b09751dc63b8831296cf3d2458284af0cf622e23b8c2f7061e0d1447a87712852153475b477184fa5394773877711ea019c3c383450da21dc41ac940d068626f496693cd2cd252623b8c54d03ba4cac42e8e19098e59a49c9413199ae1dc409895c503b62db459f8b6719ce2da25d8c08b04e927d69a689f52436227a4efd5731dce277a5d7cb4f069a31b25a6d1410a69282e5a6932114152ea6a2593bb08b60f6a45fc8bf029523369c18c390cb5201e10a93608c3f187c3c188070fce21820e5c5f10f06196c31988f903962332082c28d020913de18480d0844f081c6e281ef0f0e089c3bb8b15160613dc375866f2c4927be4f7836c974734841664b8da8b632f250eca1d03e60d0a5c3ce910462385a540d0b1046243f24a2c32f059d023604683d6928725144a18a808793458489991f1220a42f48ff83c920c11f1619787c4970b452c1d8914c96ff4f842a44117a7aa045c7a44b6f899a1b046054b639b8a13da588c26329cd0c1e182830716212d3690a93211ffd2cde1ef90a293f30b1c18747c987ce457a048c1b301221f0219bcb2f159e03444fc87c917890b5619b80f305a92cd61ae87c10052071407982f4829700a46be814a965735f455a89c903892ad624c8cd08e13138438449a193422ad47dc4b1387be403a582c3a31e910ac658382b119492c0e3c38b15002a168c3754ad795ae0bec5e84b0187de0f841f58ffa95ff50ac0574aeb88261b2a574c50d0a0a2cd256ecbf10a022cda34ec78f0d3910565dc8bbd178a2e8c20a8bc295b70fc41f68f78957b00d47d246bd8d7a172a55ac9a123152abe9f991d307da3faa175c11b05d52aa631b8228954322dc014854b10ed2a767e5915107da452a54ccfc11f652a4e39b8ed286ef232c1bb4a81a14a43cc119915094ff0d6c0e2475380821d4a011c023099929ce2b7857b0d3929c62a2960a94d71f044e94a65a66a0e9c00684bf251d298e1a78bde8b5316a4946496b801625ac0e24a57932659443b648dba582313a1dad09f21de45948ae903f0b6a0ed446d4a558cde0052529d55916220bf457f4a4da2c2456c1ef915e94933d2455d82450c162372220cb99088128ee5a7850d18cd28de68f9463187528d649283ed07be3f42518c035203d28b62cb81c294530bc4514874f0ebe49f250cc0d9143128ae2d688bc94531afc1784a278dd20332512d21927c641a2511c45b10c1277e2d689de94431afc17a4a1f8be20c4a4f5c78f13d528762c5940d10b9114e22985349437182440d4a1981ae0e0c3534a17ac062b7a4f8c9f30685035606a80af0a950ef61ad836d077a27c226fc4df1b5a538250ac7010685284e2668a11a8f6313a507d1b90d924862506c8d7274d282e1ef900c9413171c37586b70459281e38394b0863f0c7cae395cf21a128163c793f09393005c4e447778e9a1dda500c1dd03151cbe3ab832f05e91c96392872e93ff1afc1b64997802e265a4fec5390a6a120c42149fb8c6e0a2c054835f0f0e232c1b649f996762b745fe962717ed27de23d889e93eb227c23f934c93e718244f8c7010b15265e006899693df218435e858a89631f8425284b1099927b6642858718fd27ae3d484a493d30d7c42f92f293cf116cb1b49e58a964cf2397c72f06d927860bf855b03c5277e3d480f893bb277423d847d238127768de847f23b9276623c905493ab217c1d546bf8d7e1aec2c549d18c260db24e7cc6d18d2501c62f49cb8c1a162a4e4c01f0251271e2168a82938b1c8c396836c93871b6c373836c93834b0426649bf895e0e9a4dec6a710ba02424ddc3b72351238e47191ef23fa0ecc8f649b9808e229c1a049b7a27644fa4dac45115d526c646586ea935b57447f449aba35246b41ef91ae9353172c3f349a7811a35f24d2c6b70dd5267e29a853908b657c24bdca7312f6478a4cdc2071b8a07143e08768932f006446c4995897e374a4c9c7570e9a1baa4c6c17d02e607124c5c0070205261e02c964d156d260e3ac80470072036403288a7116e0cfa4bdca7312f526061af829d0b7e25da4bfc2cb0b1525ee8fd83e523e125de2f98973919613124b7c7270f1d25b62a2806a92d712dc1d44967ac6a21ba4b1c3df2175257e05a895d81d600a24adca7d146e03f4526493788b624da4acc7bd0975255e0db81af0315106e58082f9083631124aac94d00aa01aa4a9c5970cd125461578a80929b01fc17985bb0be5252e85990ff046245324a3c5972181251685a9151046244024a1c237047a42624a0ca6b0556297a49ec5ad05a124ee9298932926f184c1ee4935a35e39448284339867209d21bbc35b06ee0db2499d25f18d124c606d8ee701f22172497c149005124a61f283eb08f248e2493c59b29fd24967e7916d07c645aa48dd03315c5245e08f80f8829f007c0a792bd09e1242e2de949e921322acaab427384e6242452f8bdf11563362484c433083a298c4558be684e72f845f98a65083622ac5f4414d84e6053464549078cc2) (ReplayFast.packedGroup 6 0x4c4c4d548f589e6125c98184fa8ee3034c22c825905061ddc13c89b9049a1884a66833d189e13346ec89ed27ee4c7c25284f309f620248d744fb989e2db463387cf137646ca19ec4cf049b188c069824d0be21e1c22c8285119a0962148caf705f6312a126c0d308b217c46ec8779025e1de447a87872c461b443488b3e81a7188c14880d3049a195c19e4377808e1dc41a0433d86ee22cc19e44e581e6071219ec33d049a0a4413f828706ee028c22c84e51e9e4e1443e8f2713fa08948e591bd07be474a272c65927390cf6148824d050a4cc41bb845912860cf427d8bcc867b11641268291050a4cc44a182870cb20ddc05194d50ff60cf47a48f4f10fa0fac1ef89fd23950ec68d491af076246aa1bbc24d05224e1430d8287008e0ddc06c85eb0f0e195c47285e50146045c7a784e512f60d841bd43778522093430d85eb0f0e195c143804706ee0a4406c824d050e4e140518459022e3d3c43ec80913550a465408291116513ee2138c368523093414880470c36195c32c8a812ae6535431084fb26c211642f2887d06ee206c55d845b1b1e1d1c20a4a81849a535432c861b08b22a049ce86af10812a0612694d508b221f442042339b8a08cc11b8e0c92972e1c6e2494992860cf41d8894a85230a444598459049a186c31086570cb20a4427d828329aa21f455d8747129255cc5408358929325241bb4a1f9416287a540c5e50c42186c27d936106a2252447283c508b610523a3c747128521f62f295730c42186c58e8f4917522c6c1e24747934208f451a4291849a535432c845905224e7458e884085230934a6a86590cae188430d84590e8e0ddc010829107b621023a3c24d0c3653541ac845926562d6c420433d9502452a126c24d020a1d1a112cb9915b9041605193a308b219140648225050e0a1413f8777008e0cf45fa834101e6205c02c956b15d622cc0828c0910f92bae0238b150f0e1bac98d8b0290fb2ccc1a68be48e8f093457593ff116611649d1822517ea188430d8787129226c43a3887c96331e1c3754aeba9de512c5b3487d808e1ddc773819b0cde0cfa3a3c27d0c421e1c22c8b150eee3b9c32d86eb06864c745d082d0849b0934051887d08b219140648621050e0a1413f93c7044a2fd44048105179a4b2ca6688e3084e02cc8b04105a25e43ec8a48105016646aa126c87d11664ffc22c874706b20a24a77824d26c249ec7a492a3108109363a3835927fe0934007954e8e8f1d1c9fe82248e8f07749ea93ff08b24d845fa8bc52896553c1a295f328510936a77822510fa116458a806f099a01643a3944f18122baca35824c95d72c645d987cf15d6452c1f5938c95d72cc45754bb3a1f6452411c91b29633475458c915096f7452c5bac3ed1f952d9e30d845910820f647a480b315392d068ab83b7229528f655791bc90fb1e1c22c861b0c4228f4051809b050e011c4d880470f0e196c0cd86352cb21a44404887c967f382465984c70af64bd425d4a3d8f0e11649c18b150eee1bac9ff8a3d06b2512caa74a3d9dce55ccb11861b0d324cac99c8b5b1402125472b8a3c88b3188c18ac31508b20c3c726814a9677125c265414b8f160784a5180a10136028caf587770c6a0a1c023806501ae22dc0a54b3185560d341a38c2095d70aac59f834916912876575831e91cf239c471831f12362874575d37f047e08c45bd83b1223128765988b3a93f34dfc5ba83df16f5239e5998b4111ce0aac9b448bb8a26145c69b43159c9a0c52277c149102d0c5618a845904fe0a1c3bb89b908b20a1c27780a30f9e53bc18a80470c36028404d809314a222ec471805901b2035c61786a729ca196c26687550f7a071426b8ab50a6a25ea18ad57f062922ee67b8cbb16ee1dcca45479f8ee6073445d43158eee116413f93c7050e011c310809b014613bc18a8787002a196c31a96590f3e1f3c43e84bf29de59f4342487d8a7250ac4bd479f93f20cf2342c8e3184a2f7c1558a4c88b31164b0a849f1dce02d472695eb0eee18cc342804711720c3c12882890596553a342c459093e3b9c30d862104fa0c3c03382572bd61ddc3198a1d0d0a0d620a5c6210da221f40a585368d0b188422c849f0c360c3c12b877700ce09f477395eb0c66287461794a32ace0a0c2b58345131e1e2c17b80c902a62bec18986c5098208bc32286cb1236366c18f859703f21f5c3ea888b0fda0ae457586d10cba1a24342877316ce0dfc2098ffd226e01dc3cf4b67988a54245784aeb92d225d4575897c8d9731b46298c5f118e319222cc6cb008e0c3c3108459133e1d6440289b91dce0b2a22cc6cb09de11643e7830f062617c4a778c6729ca30bc4714aa195ee326462b81d306920eea365c45904fa0c3c125835906261b6c47a86cb29ca1d6461796231dce5042365c4ef18ce4d8436549ed9e9212d43bb8b6688b30c3c125936109de07749ea831308b212fc63386cb98ea104c365499f861e5394189445986261b6c18784ef098e53943198c2f2c463b9c25d845929fa280222cc52f08b2261445c4829859a386416744e5933e13940dc43bb8ee620a2096ccf716ee0eec096497f914e2ec2365cc75189630343658c86825b2ddc0968cba917f116c33d44ef8c4613ba3b8c27112fe0cfa277c31309de18843b88047061e1b8c45f44e589ca14d245fc0a10136))) (q (ReplayFast.packedGroup 6 0x19412a81130126028c04d828701ae011c45c86a70cba037406a83b1000601ec0578599006e07ec24b87d1099614dc42484a709a2112c7568ef106c23c2a1d8c1330cae0054b0a83990bce095c032811301360a1c02386a704fe22e4a0680670846035c05194ef0c42186ca5181e10f16313c1d883c513de2924595887c8763313c0238ab108b6103444786cb10120ec2089c01500ce53bc30d849f09f62d6c2c281131081161600a898f093e594cb11957329461e2c45c885d0f962cec4ef42d5802a1e2c0f988b90b5a0c2c049957282670054b0a83990cae188430d85cd03c21e2c9ce87750bf216ec16a85850146028404d92e5050a0a1c06b812308b200543c587fb29de22cc4d58baf01a2252409945858c4217e400a96150732588ca49801508b2186c3c5939d0d5e53bc19ec8b310810b5631085f90b76533c00a9615073253bc0f0833d0126028404d830b078a161416a8a708b0b17e42dd877514d50cf631085f90b760054b0a83992c46274ca6793e105a1089e3a3884082672edc2c28ace8247519459a40d399320d345ab40158246034c11386b7002a04cca32960b01a6089c35b8787002a04cc32d962315520bd2091c0d302660cf4091960b2c451a1657b830517890fee1828aee867b089c0698015144d097e12f8dad0f4d0936178819d0f81089e00a813301a60c644e042259602282a098c47113ee487a00ac0d306ba186c00a8635049a1e1c098865a802b093400a80d306ba186c098822504fe4f1c04d81f301421f0431086bf0266089c179401581a60d7430d824d002a04c63c381f30cae28aa00ac2250142028c12680d32b420b9c17b8f4f050e09fc9e38133050a18840f9861b0d7e188c00a857b0cf20b1c337888d00b2513c9c484c7094a13cc19e937f02622024342433d97760cde40488e2849b034c1ae8225013607cc05087c10c42186c35f813306320bcc0f980d901ae015c12681c4844b186c0f980d306ba089431a83370f0e16b445e865a866f04cc1128f49095a02ccb1193f70c42034c0f9861b0d7e188c18c82f328ee4e8c19b874515390896069833d07f6186c0f982250c421afc52a8b1887f718840f9861b0d7e0d7432b86590b5a588c45c85bf05e50cde4048336844b0fec099862127960a2495180d303e6186c35f833d2c460bcc378862329de593411246f183e6034c1ae8ee72c464cac98186990076257a2f6c1dd1dce4c0ca258b7e89bf42d458591b8882b08fc8ea42258046579c4208ed3134208f41128a1e87f704cca258d7d067a034ca7783450c460fec4208745066d0fee1a885ec867b188406981f30c361afc1ae833d07f622f433b83c487f70fec069833d05ce4d84310878703e604cc06993cb28960a24aa78335058e20143b043fb8266512c6be94ef0506034c19e82e726c218840f98ee7002a1ddc33c82c709e210541dfd37f13f228d219ec3190267034c19e8133077e011c1fd86210142026c3e0861b0d7e5a621fdc04707f5114633c957525650fee310861b0d7e026c050830d24de036406b806516690efe14381328647588c58a96988267019c032833d04a2092c069830d100e133455181f302660a24454954f2a52007c55d832305a504ce19e824b01a60c342668aa303e60944311880702662aec9fb8b0509be0d9e16388b882670cf412b80d3061a1334311824b154607cc2288777068a2474267846b0d8253bc033806504a2188430d82f7100e08bc19188b9100a066c3db85cb0ed613cc1c783bf02a60d449958e5b05a62d6c06e89a1283e0fec49c81d306ce204440787b9113604cc516852b18ce104c68f43fb8e0e2a843788c8c877f13cc5288b4d077e507c6338367102a20fc1fd841318e90fee51b83bb0e860fec63a47b783e6188445c88050b9612bc2528f832b411c1e6a78d1f187620e46634323899a0c8c267433d81a6186c310833d0142026c1438423008e22e435f821d11890cf60698067100e0cf46ec84fb043a22e421180b5048e188430d86bf00ca188cb118a29265649b433784df025e2aec2f6c8fb099913ee310861b100e0cf46ec86bf2c460bca19ec6210c360e64b1182ed05e607cc35f4293833a2312126c0f3102d034e31180d3067a0a4c12684cf099a4e14050809b012617b42f3861b050e0a1402388b90f7a237422784bb00ca036406b86a7111e2aeca8c8ab525b6135c24b80ae8527034c19e824f26c2095403285e7049a116430d86570cb2588cab9829315763d249fb83ad096a0db426f883b0e0e578a26fd52919510a4ea7786590cae179c97a84cd0f961b44010811305250fbe5578a3d07de3f92228c8a5114e0d6219ec33d278e09fc06980b9049a11646ec826b0c42216c13e8067189e533431b88d927461ddc77393fd099e13342288e1915762ab4276849711ea24d47f4433d81a611646ec824d067a026c1428259040e546c06c80d71b8a2c545b484cc867b093458a9623099a0cf4a8d89bb09750cf622c824d01a61884a66833d189e3b9c3bb8259050609e44dc89bb09be4c4434f92db034a1edc27d91d28f6f2e643db49bb849a133422c8c4f0c425334257946b1e921dc6989884089bf034c22c825905061ddc13c89b9049a1884a66833d189e13342538ee708d61dc441489bb23ae463c8d7913123a20c7426f49bb989e23d40d284ed1012) (q (ReplayFast.packedGroup 6 0x1a5cb2b460f8c1e27424a1c943208d224eb2c8892949302cc4559423184e08a450e49af893e29245ad485b8ec226bc42d4a81a71a319a2a4c35d0a9129569c68c7e9493183c30989c29287136c572477b89b6118a34cc46b161517de5e384171779106e37183e9985a595a110d23907ce4062095cffd07d2482a089c76114aa02cc0958d8f00e21b2ca6a95731dce588cb4486991082044c0d3c59b0bee16fc4a689431ea5044eb11957307f617ec37086e50b3641142fb881b0b7e25345f7841b083a130426193b911361d2c08985508257295409582f70e8a069c98c803f00de563402a8a9100fe3d4a0d3c0712ae63b9cb11869902560fec3a282f70ec229540d380b327fe0c7c11e877b20e63d4c5678bfb00fe0d8462493fd0442238c597827d01fa4f445df826311f11dee52a812b01660fec9ff831f047a01c4b4495fa8487090c11e90de825753bc420876114aa02cc03893e12ae63b9cb11869915020c6418786e302561304261849f017223d46138d9b20e611dc23f8a49242504ae18c86e30ec2295405980712ae63b9cb11869915022a6c1dc84bf025628045dd8a1f1b3641cc574847d18fd04ae279812a8bdb07742ab412b978a2f1c5df8acf0ef604ac2f68b2e95371d8452a80b327fe01c454089a1047e250234cd3e10d3201c2540d6891276127c05c8c2714e310a42098c768bdb55cc0d381dd0bda036c1a280b9283e2f8a536c2ab181d0ee65e08bc507722b3a535c59318b9298680283e7244d250690b8941246d10868b69043214a461c8a2847f05fd106e20d842094ab53bc1914699a6721a6448949af98fe32044d78bbe87f70fec5dd4549ab22152417a4a49837e4cf242dd3e110b6318251ecf392a1618f409d4a378bb2595a51ad16d214a461c8e390428e8b1d1427b8ace945b527414444c5898a2714023454980761524ad0442197de226c2108ad6945703b44894a278d2a131220ac415216921662058409284606b40dd885894173b9c9f4840e93ff49cc7f249fd8c4a26c2473c03711cd27e62868b7c93ef10a42098be893db441c88683e91f85277ea05890693a7369c6dc8906938351fc6e6847b24a926ee3c089b09373337c5838c2308b232924d5c7810e71259e1ae89fe92bf47ec80a815b20fd22a64548bc6929745cc7ec83ed2309251660a88c692830f9c80b41f78412239c0fb489391260db23cfc79f056a2cb249cc3771f920f9c88d49359f660fb4852492595620db247dc05717ea2f1a3d2d44b2b1a0a4a1e1c7a5060a0f0a47acc3317d523a60188abc91cf00bc0198fac91b3337c15a8bda91a301642484145828a2ec2466d04308fa461a42dd04710b62b9245dc8bb2a51231e6b783cd2a5123163ac867b0eb522f699e8ae491770f34a9a48a9855e2e9417d8acc91372b5417d8bce90fb130429c454983ba152242dd50d10be12bc26e483ba29640f423a9152834f12ac0d3483996d60d245c8480f835e062211ac23522e5202e3ad840e900f215c15348038dfa553a3dbd3e10f825634ac388d8860f0c1c9ba479f965a0aac5a34775a44a11f49104235a1e208d4850476b8d7e0a4a26cc58109b11d8600a80708e8f1d1c3b090c907d23ee23b0c3e507ce3efa3a3cfbb21860fc486a4743905e098a383d14f1f960f9c8a546f18356062233ac0b50ce904de20b813688b3074c22c40cb808e032a365c25711a11ab628688ba8cef195c4b341bf8cf206fa318d4af11d109b62b8826c8bd712ac42d45858956200a119c2331295155633b8944829b02f40a644fb8f0a1ab2255c4ab00250dc61038b6280f30dc403c43f987be0fe209bc2af026d11663168a9a877f005c40543b583e622a21d8c4872a050e6681e914b213a471c8ac4377a212441c1f18fc2867b188400a8013117220142e54337a8b222ec5c54323946a0c56492917b07ce3f4a16ac029059305241bb413394da04ca0a5d1ff23c611fc830413394c20ab45d54123a372414423f91d6822f2e148a84113846e40d2082c2b31281005631180150226045c0a580150226045c14382850146024caf58635206653bc31994a309e658549fa812308b204145fa88e71012238c5f2879f17ad048e00a961503c2044caf5863327ea18843c58117050e011c0cd86310c6a4b9406b828501360284051903329de2c54a518ad102460b1c9b783190d8a0cdc5dd937f13f220241da4117802a044caf58635206653bc318878b093e2d6c08b813308b2233412c82831082535c571822786c2238a099c015093e02d4310878b064607cc0cd82c90d4d045e00a81132bd618c424f8b5b00a618d481994ef0c4218cc3bb8b152c2a07843c586452172045c9dd806f033600ac01e822708b204ca113c6c52c463b9c06482f5058e5834337885909e226841df822715c6366c2cb81fb0faa1f4c3f68793057257f47758ecb0bbd089e5ee8bd717ca231c5ec4117802a078408995eb093e014c85c96230c421e2c9dd819b022e155418a4117802a0784af590b90c62127c5ad962329de2c54179833c82270054a7781130bd61b642f284c30be2528c9dd93e1022e024c051828524b214dc057845b0789045e08985f1002a078408b944b1afa1ba4b0a85e527ea1b6432b94ef05aa0bbc24f80532d4604ce42082271ea5044e00a94ef0cae5854a5181e1073204cc11785e704ae) (ReplayFast.packedGroup 6 0x23d604481c4811b4cbc793808c9153125c29c489b81a20c2457b469b8d261a6c2c54839814a02741494105820a20e2138c2710b1520e65218a5e900f041c43247b78c6e18c217cc2f91ea5017602e8514874f59341d347a5961646a23cfc6710b150bce35f82f2874f51ec1d38e290b8a0bca154c641018a0aa2361d4530b151a361b6885f0d851a1e35f82ee8acb1a342b2868685f30c1417c8aec87df0fbc55791b88de310c44e3455198ae0d2464c4467a33a46641d991a288a352dc636413798ca300c634813718bd10862208a808467338c1a68b72844b20e41a68347198104ae1128a1f046604aa1fdc55912c214da1dcc82f00390a6614c8b8a86331264046413d96ae323409e8c9883ab07549c0867e861f0fb45894273a3261e9c8f24237a3c2478c1f18ff0846b1c9c38e896684670fc460e41a783661bc208bc17f02ea0712037c06f050a01bcb05805900e200e408b876712120d741af8015034e309c0b1823313ee22a477641a780de582c02c80710072045c3b3890906ba0054754816304663a4499d8bc7083a226a0b1d54b022f01bcb05805500e200e443a811682a3109c64a411780de55ac08b41398f1255f42af411784e601bc03880d92c16151406b8015022e13042618139125a1ba437089e51b1e01bc01c958d2c16015403f807101b21e242af81730986016400a8151034e058c5248bef206a10a411b83fa82c728bc4a5415195ca282c2a8894918c104e6037828500de01c406c960b0a8a045c13987890abe05cc27984c30272015402c804b01ae005401c958d0126054403f8bf502c62b8c18f8c0911f6292411489f706fe41cc90b91090066164c76582af0cd1058e99d8ad31666058c5ed415184e601c4037811705ee0364b0585450f12157c0b984f3098604e400a809302a20c644e089af0f3d08a620588ab0c72174a0a8c27300e201bc08b86db0dc60364b05854509860164571806f2c160c3ca32845115ca318208bc06f00e2035c01c958d2776045c0a88015125a166c4034151822e01c40378015007256340a8827726f608a20a8c11700de09ccb05805500b200e4ac68151143a08d403f8f53181108d6037960b00b201c408b815105ee00e4ac68a1d002a108411a83b8884301bcb05805900e209cc08b81510146005425f823520e60c644e0879f01fa23d218cc07100de00e4ac685f6846b494c213942317c50546038806f002a00e4ac687a4822f01bc03880d92c161514139828500e201bc362960b00aa016400a80392b1a4f840a8892d0dd21b8403f82d1046a045c210842917dd08d699d839882a30054571815100fe2fd499d93c114c5054657180a3002a0bdc3718a35278208d400a809307d64e346798b7708ce1df42128c2902a232ea183c20d099509ce139956b00dd09ce139807100de00542fd960b00b200e4ac68319060e22cc60487a5984e17de13f9352860f01bcb058071002a17ec02c803928964eec3db8c270e8a3022139c07100de00542fd960b00aa016406c80c900725634183957d10660c645fa82730abe1d3c3a887a5121222cc2fb915084e7302c5b7875f116609cc8a8430780e201bc00a85fb01b2582c2a2805915c60c1c18c914b22a20fac1ef9155229e182c2e94807900e08a2501c0470302280a524c2f700fe1542505cae5177d27fe1ae84e5274927d625395aa93a30c2c27249c195b20ad41558ae6935f058c47a44e581de13924b0c45b06d9227e31985ca826327d444f847d026121b638e83710ff90fee567886d165d069e1fd81a692972efc15a8c8091b31d8c3aa86ea90b70cb40ba8358845308a45fd411da4e604744ff83e51fcd1eae11f8b0a8eeb20bc4e846af869e319a342d68d0cde03cc0778a7f059d175e06886851776175c63446858bb656d2328c60f07b512b697187ab0ca10f0e84f8b0b22b501bea7793ff00dd08a615a8a6c834f28bc46c41138f021baa037c06f0ec2044c03884ad163901be3b0806f0166044c0388b1d284629245fd406f8786069c01e935707f601bc02c8ae2834f1a1411483c305ee01c4b118761034d1a1611490a5078601c47e98113230a09049d5860b23062d6c24f80db03ba4dbc5e28b2f2086056c56143c3a7fe08a48a886cb00e2044c3058b5b01b6077424f82291fa64eac8c19151061e0b5c18c86c522da1b8c9b79187208611fc52a8483097e46041dc8cab26fe0b9c8a24229a9de1d8408982290d0a363c357860b003a0f0c256807087870f0c6be931309f601a2357c3ef153a249c39b8289254612b45484685822601c4342898f093e02d46be46858d5e1a1405980712c4608a43b08775284622ac5f18961085a2fba3bac6af0ec20f0a357c68504521d849ff8b1f1646192411f8bc68d0b01c411481130ec22dec4a593ff0c161abc5ad8241093e4f0421386848d5f3ecc1f690a08a9351fc4e08774895b166c8228b39115508a60898229095a00fca6683872a0e12140378071289615c402986af14160f6a114c1130ec20c6418786db0dce0d7430780710d5e26bc11480b32846309c2138be2845301c4089830f06ba0c6436d86e70c1e1abcb118ee72776512c9f0854907b626bc365876127fe216c455942315c608a454c93c090b70c643718943061e0d7437382f72012270c273885a95332a641f68234952302cca1180a693a3)))) (q (q (ReplayFast.packedGroup 6 0x15ec45e89b886f302cc125872c811f012458d82f7011e2c7481990090b824fdc51e86e32a1a527c25f837900b2402451e90330ece02cc03384f189e2051c143812a89e31cdc2788531008e126258ec06f1726023c0248b1b0f021b1417b822f04a21b8c58e8b8d9b8a000c75c8e0d1d762e344784b93811e012458d878105ee02cc12886e3163a2e460e0875d2ae64cac0498287015e4dbc4d54b1d8c3a18945cb89c506da1bf437d887101462d1a438c12b1ade0a22047c059011e40cc80486410c962e4a047c43900b21874312808f1d522e5c8c18a8b1639023e17b80b30c96092c97586ae80930124047806f17220784aa488712066402451e8b9b81020c4a5ccc7371bc62e5a5c8c059261e2df6545888d86462c7c28e88f2811f01bc5c8804900b21874312808f0ebe40242e08a3d0626049cb4c80ab911a0c8a047cb9100ce092c128804900b21874312870b1732024c143809b01b2035c02386a701aa023c3988b7d1d76000c70680ab1d592e6630e86252ae62c7c5cbc737008e2df25c8c04900b22e448048b9395160c8a5c8c4391d522e1a575c22f04a22baa024c61d0c4a02cc125804917161cb45c4d54910e31e1402c8871050e1c8c4c789d490e31874312804716fa2dca396c78500262e143258b7d16ce0a9a024c0b304962e2c5c48049050e1c8c39695730626065c1b6404980ce092c12880590c3a189402380490126026c40b80d901ae03540478b7d1ff202ba047c0d701b201640478871021f2cd4189408faa322ad40874049808e1874312957305122df409584cd1686023c02488f2971302cc1258b89171702cc81992eb02212e265c28b878026016426784cd00d612d4257803b0c2e129450fc727143d2e161af864a93d30a9c60a812b0e421cac4f789e896ff12dc2664b7d8e421cac4f7885f2a152dce3c293b890ff0a1404980af061621fc0768b2c96df0abc603492b8182546a3f4c7e912551616189861d0c4a0d7435f8235152d030628485852c9a15bc06049639616258a5b6c4bd26952dae4b3831296cf06b42af46998126000c057807b0d3249625b1c15f02c23eba16ac0472a52023c16a4b4d8e3a1c9c3d94b47868e0d3a5a1cb932a51224662c88910f9d2ace6368c67169e2acc6294a6384f23c9a289c51314c5153e2a782a0967f11545838534887310e493149a98c3a011c31284cd13ee54944d44b3b9f5e0f9c83b4b39a5460a2254bc61713512a4e00f88f294d30a1c5494a5f97360eec67d82af185528fe59082b7147d05ee0bd91ea8f933f343e4915a8adb15b413a436598be31a460182af06c9295617b864b159e29521e1d09f22b6459c1e191c708d601cc81f418f831e4cb45d849258ab2249251dca3b05660ad454b45c38dc6132ca0285c2900f0424403458794d232020b8c171254d08ce66e8cdf085a338c66e82330b0d1a3611a868c9477297c15b8be08d5f1abc317cc69056e29e21a7cc6918ce28ec31740a198b2028440b84990a9614c4098834f055e2d0a1a3cc53068e2d3a27cc8ab026d0a665c484f905312cceb478d54966350a463f45858a1259342c2938b05412cb647087e70cf52cae4d487210cf623843ad84368f8305643e04b238a5a064258fcb1d277a460a58ed3ab1f9e0fac7e94b13985a28841894b07836a06b40c44b05840e3712580ccaf04592bae58590a4811302246be4ae986b62022573ccfb069a2de21fecc5f14f20ff46344ac395860db20cac0bf0329016e02d840e95bb011c0d2810911a92b663ad83a295af103c05f88f2828f1d440a3434f869e1f3a09fc74f027d2b56904931287470e8c35e4ad386e223822e1c5a315460834336950311c218742e1823494ab300c6348a5514f12b466348a99087329e421c8c6687f30fb41ef83f88ccb199453f4a3982f628e48e38fb682f733347fb417182f605c40e24acf98d210c453c44f18e42185c29884b909e11abe49d86ae959b003c7374ac386e2190a55dd313157635f255ec5bb0c2d2aee45788508d1b27bc34649b999be26e42188a8e955f32bca7f88949553165ca8281fe9543483c1f1900087f30fe48054a9b9f0a11cc7b945f58ce217d252ac1d714a92a665778c0318d211646214a91808e1894540c7e70e710a5653e8c81052a29fe6258c0d15ee116464a49a9808e18944d447c18f820bd24d4c7390eb226a2536c7410b2e164c9124a6398fe14345a9429997120a62289c5050a262d5a52ac62d25892926910901d07ce490227cc4f90a262e5a521d245249a11cc90a445f80da3262067c7570ebe27ba04aca7d19022d4c22f80950862033a51ccfab07ce417a41bc2cf2c6a20da50fc6930e3a217c4704a1d81c63612505c0311f7927de3ab875f0ec627ba1bccc6918c2319c216837893cb23cc298812a8de31bc45d649dd9afa04aa4ecc0d106122bc24e3c1170a71270686c921d210e11cc837489588b613c2099c37f02651b0e8dc847323a1151e06882fd188d09c62a382710d85073e00581c5039e02fc0144087810e2252361c5470d8526be83090bd23c652f48fc496189820ea2061c515075a005c06188f30fc5252e80984751f5d252626389d5097525161d184c6925b12bcb3e4909acd6034221ac08f12890fde4ee904d13b24162176ca3907ee10d4529409185de0bb435f81bb0c16024247dc1bb0121) (q (ReplayFast.packedGroup 6 0x2a4a171c31f14da366c2b2829f0a9215a433185df0852119a0c4c641008e1a62067c0ab0092058c12580a10ea2008418989a903c2033c57140ab8092058c032806701421d9c3af861d0c4a17048199009069e5434a4f93f701561b8c26084bf09e102ae0b180650b820d3c804824b17160c4c0558aa2819f1d7c4dc81108143012431280cf0db61b8c0b182510496019c03280a10a6225842e5818927f20b8cab940a1819e058c02480670496094437186db0c4a02842e58189038255cc99582e3812602bc0b2c165004a244a050c0cf02c60944371804900422e440b1824b157e019403382510dc61b6c30e862505ee270c5cb89c5098a1bf437d80a1097e28f45a181bdaa320a22050c047098e251425b92532a4e21c413f80a301b2035c43a896b01420f22067c04902c6092c03281bd03c20b8c5b98c3d0e6e1cc42658047019e1af4ab988e11f1e205a171c049171206f6024816300ca092c26784cd037a1af445e81f306c506f60249549099a12dc25784b5099e058c03280670c3a18945cb89c5008e287c2528add012b0c4cad096988093004c01081631b9208bc0248095037a1b1437184c1069e2b8c49f831f14da366c312870b05c50d3e2e0950a837b025402481630026008431281bd069e2b8c08888690b850d3e3128021009202540de875102c6092c0098ae30222215c38181630eb21d4412589e314d106f60b1824b261e01645c58b7c812b01240b1824b045e00846e480130c4a1c2c17b8de5012a1b1418686e3037a2b8c18f8a6d127e0c566cd82e390ae197414fd50503f106f63af80130c4a01642e0903300d654343208011165a0b341a9814709e624fc33240958ebe08bc98780130c4a1c2c26784cd08d60254571831f0222215c434865d089e3e3c6cd8a6d289e00a401581fb0f2a1f5a04ac05920122e2c54583148093058c12580211b92004c30e862505ee06f402488cb0dc61304261809503120d7c0018e9d06fe32da04ad30f00b20ccca858a8b00d615ec17180110076064499e8131196e0252024c1bd0f0a058c1258dc900261cb40248584819f1e1430e8625152e1d5c06795be80931e1498780130c3a189402c8a8b05c6378c14f834f0e3a012214fcb67156d06f60b1824b00423724009861d0c4a37940de88cb0dc60a7c0c480031efe0ecc7a0429f8c4a187400988cb0f023794987805915160a7c171834f138a0de649f8ea8869f200c39c42e38c3a18945cc429f8c4a1874009835f13d106f60b1824b261e004c30e84cf099a0a7c35e88e10d72113c7c784bb289e00a40de803b0c2e1a6c252429f9b924c3c0098059170e2a2c3aa872d1bc501264b7868c80430a7c0108781009218940b1824b00ce019417181e1069e1d7c3b386e306f209fc143809b01ae4d4c02386a7116e13ec2a58b2b026d0de6171829f131e33d427d8136869f008414f82e302c6092c128822f0d8a012431284370db61b8c0c48b8d09924fe443f957285c70a7c0b18021061a092c02482f706f20b8c14380a30136035c4c18b4685c710b40108163061a0b8c4998a9885c70a7c17b802102c60944186862505c601241258379085a019403393f70d320d141a7442d85ee0a7c0b1824b26a602e4134932b168d0de6312861d05c6232c21b897311da55cc051887e85c702a44ed89d711fe26642168458853f008400987810092058c6e4822f04960de414f864b0fde1d64371888d050e0b8ca8a488d8c964c3c44647ef8c4a187446586c503121b8c5c6429f86f200840b1830d0496372498786250c3a004c465878100920d7c60a818927f21fbc37184c10986545414f870384fa1cdc5b382a0853f18fc3ac86250e720a242ad829f04d21d945d18b2c86f3058c1178dc900421b14024843906f2192c357d16d230a45dc91890a486f30124a1182f70d5d062621b84c4821f1c0c0c44021809200843af816304962bac01c8287008e0de404d80d901ae0194087437984fe54544fa864b27f20de22e1c5c306250de621c837895d7058c125825100421d443af804915d6019c18989a903c2263c4dc96932c46036c2af9699016a217439b82c52a9d26a626784cd024e08345518b2913520d4c9594aeb804201249878aeb163a192c4464b1d80920084575930f0a0e2c742ad812a963b01240108aeb0c4a004c42b8163049630f4534ca6909952bae00981630496189421c84cd06f2044442b8a69a91a0c4a4fac03902c62a2c12580190a9d26e605c84ab0496019c0329353062609ac59a46998eb218f434c4859832a1204205469985120b54205885905920652010c0490c3a1894010878502c608bc128824b137207849fc8b73187a1cdc39084cb008e1af44f788e12ae63e3c34c49b982c6092c01087850092004c2c2872d8c3a18943918b6a8043012426784cd02c6092c35e872d00ca22ac45e8021008e13246be8a68917b238435c8f8f089e205cb1184ba8e5b1334267861d002610e4470869b06f21ae42278b850c2e513c9d384a4899302a415789da86f3058c1258251045e45b48799177214a2bac65e846b0fa227d426441658c4a4a24ad08b2c811f004ca99848080930164024808f06f217040b24379811e012402c837912c214c64c7813b09f654621bcc08f0092016430e862506f2588437189610982130c037806b25d6542c18680110076) (ReplayFast.packedGroup 6 0x42eb118ee72ae60c4c088872f0a220d0c0f982e910ba0db424f878c81cf00840308359012a09f414383450316019c050824b004e0bdc073830d02164b340b284c3062a12920b2d4dd15ca0ac2085cee7140e0d0c3ac84f881cf25c41ac96231dce55cc17b83130e5e14441a1885d05d2127c3c6836d0222579c210409583160184143962300ca019c1258027004202549958351030a02d4461810b026e1b9c36d93b901cd04de38983128217041c3cc86a681cf537c6a34095831601841438ee704fa019c013802106b2042cad08343003e281c3ac88ab07ae54ec09540618316018404a80a3160e4caa04ac061004e025447180470316019412880211012229c09b827f01ce0cea09bc18b008e0084013809511c62024453806100ca019c050824b04a208bc144826f0d4e04dc1da833f0eae1f0209bc31f0466238c6cd81f90fa21fc4404831b01ba2c94473962315d21f5c44582f706261b1437386db026e4b3419a84bb06da18a409e846b094a130ca69856509e6294406986ef0cbe1c3c29e855310f621aa09ec6d3098d04de471880901f20f3419f8467087a1bb409e93b9098613043a54061804e094404a831f046608bc6cd81f90fa21fc4023818b00ce0284010806101464cac45293f70512101405a885d106a537caa780dd11760c6c5928467052a0594aff406191c6011c0338809021601ccad080610636229c19f80dd06261d6459284c3115603a649d8466812b011c0c580670142094404a80a326564fdc05a885d160e553c07583cd026d0256128822f00422ebc1e180a129b90186186835d008e019c128810b00e65684030801f01d20254431954e862b13cc0cad41f18cd062e050802701fe028452a40ff927e2b8a05ec17902de1512050c24b014209f49a982a100a64e9c0d681b5050e0d14975828b04a208cc1178027004202f41a8818b032a0c34171806b059a00ac07f8ae3063e366c0fd87d10fae1f7444583150b0e29ec17ad07308fe481c3e39108832b092c171812d062502f612580a104fa4d4c15081b505461d640108359068602f418682e309b20b4205ec0a1049609f49a982a100a64e9c05e828725d60a2c1288233045e009c17a831f1b36239c0fd83130fa20b5c60a87dd14f6065449c894106fe174410742f58496028413e9353068a03fe97583fc8143092c050803904fe153c9a982e28143092c9758251004e0084144826b04d202849fe82f501fe238c1fe40ff861a094417182cd02a608cc11782f708a22b8c18f8d9b03f21f443eb87f111160c5473e858701fe13f426084d908d229ec1bf8a2481ff1144932855120e6119c3bf80e125864a4c07f43158d8a11ac26194cb24ca119a17ac24b05c60c4c096927524e20a9c3af969909b20b4a096c0230a52136426582d31545028612d824b25d612ac17b80a1157e588c05c849f0d4e1d7c40488e3025a1dfc4da830d05e90286506824b25d6094440488e325460282171c01126b908dea2784ca846729b43a090cd0b1e432a0cac7dd06ee06543e3920481cf024c06c80d7102e02bc272409581ce041c04a41958fca1f740f491350f8e43a20bdc2a3054e09fc5834163832a103a050ca39046d01260bd823708e60fe48fc40278042009c3039657004e0124010903327ee1704a86834f05ee028426084bf0465028681993f702c61704a4f950d069e40243ac875f01420b8c06c8b9a85c7263c7739317099d02869fb816300ce0252030c09b1431012602c8a8b004e40cc3209009127e0c8a013c0210092009c02c802101420b8c260950b0ade018209ec315027a10cc64e95c516b10c562108baf0882297a171c0a1004e016401082f7195e54341d583ad097e4fdc119c0730a7204c4641823308521532050c027004202841718315195e4bd218ac1e11736058a171c021004e028425b84af096a0b8c26742f598ce310c49d929315dd0b8e0b1806700b232bc1d593f702760c4c3c6809506ba0db425284e70a690a5653681f90fa21fc45928fdd07c6465a0b2c473076e406c1f1923c804f0164035803b02c6092c01082f7195e54341d583ad25d6009c371830d098212fc5688de5052a24fc572402780b2008465783ad096a058c12583ab25d6527ca8684d900d600ec0088a8b261e12449f884a702ca12f449f8ae506260d7417a82d3163e15642ad892506da155c3e2802682cb08bc49f81651bca461c821916d214a46044ef8cbc82cb10e451a40ef86b60b32067c499112902ae135854e814332bca854061995e53fc030404980b232bc26c8a37075a12fc9f84027804e32dc3e440218e16189401080491ed6058c11780ab019e1b14371831f1b3629b405084c109864fe427d807303f20a7c3eb87d30ad21974330888b0f2611842b289c10bbe10a4839847f242502863858163045e033c36280210156189402480a11ed60c7c3718d9b14da062418680650ece1d643a8875f02ca494c0778467050e1cdc1a992cd2722588c25289488313198c14f40ef9b361d9c3ac87510ebe011c18a963503f20a7c3eb86631116119c2b292cd05a211ac077894882cb058c18686e30d8a0194033824b045e18947b587510ebe4fdc05d863d081605940c48287013603642128047028e22dc26d8b2a83130c7c53686250e16239c0fd87d70fa6222c3c981890e6e0d4c17182cd2752))) (q (ReplayFast.packedGroup 6 0x1d7400180af0cf6219c1e795af05310f4e037806501b2009403381c50c1e2ad2181c75f116e231216ec0bb00de061c2f785e9019e019400a8ee72ae60b7400f802506061d6c1e984bf08ae062c3a8875f0ca258a455743d3804a1d6c00f80bb01b6077477384c71f1e1174804889513c90c0e03781872ae60b74012801f02760c0c2c0881b0dfe0f6a181d5730276219c309881a85bb02ec06d81c7030e01bc12b824f2c4601fc97585ef0bd2033c12a85cd05921a9c1e980bb01b607740e395730b9a00543fe86270aa218a413282dd02a2535ca6e839885bb005453f877f2b262be46268bef25250b262208047068a02a43168950845320ac323859b2c2223744864187a9aa005432380cf00de093c12a82570b36584456086270b7616f4455893b14263bb48dc89c50c2e170c8e9813987ca4722094c60d04fa2a4431340cf80de093c16480cf131e04a42f485ef0f121b64ab99353002a20bc26283b88253033c164806f04aa005432380150512166ca178626819f026c06b809300de093c164935303c2019412a8015019e1a9c0f98589008e20ac16e84c30f1204e426086d914064cf49dc8245025202bc0c381c504521ebcb498724819f009406b809303c201bc032825500ce0054ab5859b01aa028c067861d0f0a0c0c5b98b090e4201cc37784e50ce21ecc4658b2c819f166c0f08015003a32bca7f8647019e1e2439742c984fe01bc0f8808304aa55cc0f09309131e007c0f880150b3609f433b954f059216ec3e08cae8593183413e81f113e60b223e0c61716e5020e033885d0d4e020c24f47b58b3625da3d7c3590a6e210c9518a06846f08dc0354133805e07ea02dd51b00b608b2082c13302091e9631180268bdb0c942d985b50bda445a3cac059274d1c4e38984ce83b7076c0e98af68e9717541924741802a009a169c2d325660044a7684a482a310a40a8472f898629ba396c015025902862d28026812b0254050471389aa1292387c00d29d91c0e00a893a8df716d410946ef81260a1457f46ed88f241fa369c1b52d2e59ba361c5711015185642f83ac8113022442042999b8a1d740db84ed05323bd476a8f8b1f3a13c616c8caa864b2924650832486731cc4278408b811606e430a83388d7b2dbc64046bba0a246e423a91d08c870dfc82044c58c861312351ce7f1df11a762b786a28d33011c3f389aa8b0b0d9425d42b38b0a0aca349d50b147a15fc240468d8b2a53aa332cc13055e3272159cb5d0a1a326214ac29516ae140464642ab85660aaa21fc43f2142164c8b9465f842a4baa077c0ef127917b64f683e507e23f1a2e8c0070385172e9c68a8288bf168c34e430f861e250220ac82f158501b6036845e8487172c12184148b974614852824122a113d61b8822c8593007c1648274866b0cd485791b3047e4522036c06d09ea324a2e1d2e516710cee33d833c82b30cec0ac892e8b0b142c28b8b5685670acc65a42ab94ba0aac5334583860e0342229c53508a622fa2aad1a907e23f8a2a9c8cb1631154630e8972861f0c3c550454997720d245e5453381c611c40e145318e6228da162cacb159104de16281368a27313c08e45118d261c743938ad289f313d42858d3289e3187439589fc83cf06dc0f343bb84760eea047c6cf011d0236951808c89931e144f143a38c7a0e8a23ec0a30bd909b6255826c88d307cc4ae446183e2272a220c013002a262221ec013002a276a06ac02501a90b2e1658340887307bc4c0442d80ce26f2212c35d104510862de8a648837236452b440b83de266a0f3c1a903cd0dbe1b787cc8813011c470416187fa05840af8fa882872b340a1870c820f0424083802881d303a44af43fda09646c40ae8fe285e323ec17843f9a39246e41f38fe887af0f244e488f281e70b4416780f3265d0f363c2851d0b050f2667f88f511e50f0e10a82a087771b2447843898af61aecb1243778d86475a16fc2df22c10c5618a80d0862f449c18b43658e9e27da1b1c89b085e2d821a7d0dd249a4054552924486873c9c67f9494866b1e948574329941e485a193c4f302550c561848ade860f0c2456242f58baa492a174c40908161d445b342b18b4a0e24591429589ea14345aa418b8fc6102c31e83ac812b025423e846f20f905966648358827b23348c14137a4d600a2096d4ef004d042e085802d00663ef2085d027005e3eba074cb630651039e9f6802681430254922847720fd0256841924908e24932030c21710c9009e365802180de008420d818b00ce02841288233049608bc013802105ee018414395731dce0254073835127ee2804085831f11ce07ec3e887f101d20c3437388371b360c7c7738a0103ba054cb118233025a147c26084d90f3224c42618460825b24ec839846714fe4b0c070877f25261eba074c313004604b429d80e882170d1417b836481d304dc07b830681cf02540c58061050e588cab9827d068a019c05082510466092c117802700420bdc1ac80e715c60c7c6cd88e703f61f5c445810b0d8a0c3436d80e9259a155425d89c3027a11ac26184a514a213cc34485650dde0eea074c6c504660c7c47381fb0fa21f746cd8ee7140e0d0c3ac88ab02ca11ac26187b501d105963ac88ab15c6588c0b281e109820c9c498892112f223dcb16899082cb144c49d8533227a4484598828d05e9) (q (ReplayFast.packedGroup 6 0x133c9fc95028e8753ec3a1477f8082043417180250e5d1d0eafa8dc48e5f036406b87530e4b2c141e946ff855600545fd46ef992a005454146dd95161b5602b83d28727168c1c98b4c82db0b8c54584cf24b2015402981df02d91ad63c593828d5f0ccca11468ba35e47f436491fe8cef16543454669802a313c3a28967042a58d2325c18d0c4d18aea4788b4845719841154619ac0e586c5434613951e10bc66e460f9ba6508c02d40c38186162656b931282f709f40bd452d8cb2166c00a8013078a19c447285f88a4b11fc47742498492243a0cbc19705dd13de535956088bb09fc06041e788ba3f848a381e723220a1c1b0919488bb53bc22e44a3849e01ba246c6b7022511866e992c1125511768cd83ed2349079e3968dc900e2381c856824b234e079c8a390f911121f6c06f9585233655ac7f041e783ce43e41bcc24b00dd079e8a3823f0b2616d48d295612ac60edc8cf809f233505de46b8053001a079c0bb854486af0edca6b42f3947a01aa158c01517dd0a7e1a68b2e84bb27bc30a419386da12a41478192846b016427f41a5893a39f20b5c6b7107249d403f40ff89ee2bca079c04702d6069a010c1a500de188c079809d004203fc0c8c285173903fe0d293f90c4601bc0c880f3013a008430e862506ae011c07f800d007613fc591818d099d03fe9878021008e01ac029805900ae09643b58279291203fc32594d722a106969fc862300de03cc04e802106ae011c05188a5034a4c0c19c8ff8832324ec9fb86f0831b1e0443689ba82134fe4267409d88ae188c1ab804727f2189430e809d0e621c9c38e80250de203cc3d281092c222b043d985bb04ba08d40dc81af06b63714776818d1f363aa476782d9136504263478866813b009407987a5013903ce15893ec813b027405293f90c460d5c312845701e60644084829f0d3217ca14fc5e9099d03ce22b809d040202949fc862306ae1bc430e8625008e14b429287210e5603cc2dc85e90ce2259caa340f3a7361cac39086f10c3a189411780470e1617cc47086c50cba131c179829f13dd027607983570c4a115c2f48699008e1874465870b0c4608bc9fc86f109461e9404e86c510ce197417986170f02442c12a829f853e24fc22e429f845e1bc414f864108ba4c4c1b08840853f47fc85e91e30b2a0a7a179c35f06f103ce1ab93f90c461bc425187a52c2216ec5558ac1013a1874312804701e614b429287210e56185c4b3800308823bb49a48a9b0a8d03ce311835709461e9422b8ac1155658442dd8461127e16fc9fc86f10c3a1894023927505e603ca230c62506ae0d7c2f5861724e103ce3d28c4f22a102761ab84a30f4a4fe431186f1013a09fca1084612c222b0455585bb0b7e0a8c14980f3127e0b7c8a290f322a2120616c8c4088c30d5c31284570bd21a642968173030605f4377896c88bb42948c391db053d115e0128070888306dc40742b1aad60ac21ffc2e31cf90f4e12c806e879f0e9c10643c7845e01ba1c9c7830b3a1c7430c865712de1e7a1c6d2cd29324ea2190c641253635bc1524303840e37140f78a268603090c35740ad815a4b8c1ff87a285bb4e3467942c980ca01ba14cc48d29bd088e0ce82ef0cde162a0c3c8e711d100960378067030e17bc946802483f32fbcac9829083ab165c14f40d59fde47041f391ce804b061c37081f9030e01bc12b824f01aa588c03f8025019e005449d822329ae310c6308c6715de31a48eb91b9023211fc23c81d48447009406780151276061c0378257049e0354b11807f111e09541178223192a31d414891d722a2470c88090b51fd20abc1ca8393005e254a111c025019e005449d806f030e095c12780d52c4601fc2e6822305323114576832118990a6600a829915e2253c63b4223830e009406a9623019e005449d806f03b6095c127807f0b9a0b2463b8bef04450b26ac986290c5a18ac55f8c04844700940678015127601bc12a80d504ae093c0c3822303f255ccb11888f0bde17a411791d72386440485a8fe9072a0e4c0178597051219a437284c708c20a2c33b87ca8533076cb11807f068a569c2e6801517de18acac941f9830e01bc12b824f01aa588c03f8025019e12fc0fc80a912ea26144b48971071a25f20fcc06f04ae095412780cf030e009406a82c92ae617bc2f4822f002a24ec0fc93530cee154450d801c83f311ac362801508c24a8c32e84d904fa1c2c34c8497090607e4085829915522682164d5730bd21b5436e87430447173448882c881ab061c3708025111e01bc0c380cf04aa095c06a41f9a3b6461c852916d078e460206ac2870136011c06c80d7012601bc362806500ce08bc35380d50602005449d82230706139416e918715ca07e485243018d6a256216ecfd7053207e485a90c5204e42ac2ca803506010a668eb836123fd07e62cb81f90fae222c34494cb0cc24682111cea91dda0d847824025830e1b8416e8093030e01bc0328255004a088c3b38749015e22ac2408a03097e0912111c06f00ce033c0c382dd004a17a406c957700ca00a405d932b008e0d1405489850882088c490402585ba036404980bb13a201bc12a80bb00ca0b7406c801f012603540c380670bde009418188ab048a1ef425f8b1b02764cac0c386e500de019405d80d9003e009412a809301aa1b14067825707a6) (ReplayFast.packedGroup 6 0xc4c253944f024e00a416b9699005606e40d48a9f167e04520d4c1cf0352478c8f883e71fe5073e59d9068837309f430d80150026170c5a183a306cd06a611981a91f7a40648098ffd13be07ea0d4c2330352438486289d321b506a60fd8d850fa2001c07187dd223e1bec9234199a9de0944125804901862c5417b84f30c4611ac00a805d15c610fc373878b0f2a0164241831300d62a2c5bf9699033209f42e5842b1fa6458482190a5143a46020ccc01505124ae44f0885b038a031c201832282fb29d4544417598020ab453b41739516545402980551319030e3aa80c2820f4f3419140f38092196a061c7670cb502fe46584cc80bb196c31a891a809302fc024805d2ace095400a85f10b36195c32c80130c361b4406180152a29030e0498287033202bc2d6848302fa05cc2949127014a030c66280f88187004c014800b04ee133205fc5e70092024c02e956704aa00540cc80af0026195c2f884cb0c3e133c2ad80bf050e166c32c861b0da223742d683fb02e603cc05280f9039e1f2a05fc04901260174ab38255002a066405786570cb2004c3d486d081170b8c287404980ba012424b801507fd012612a85e70b36195c32c80150026041c05f81750f1e16b40248289037a06a435c89e68093017412a95670be219640838657017e05d43c785ad01a21ea42c080c3002a004c2cd85e7045e0a24045827100924c3c13a4049934207dc3ea87ed002a191414582b90092381c4204049934207dc3e887f105fa0d841848273009226bc2158962811705d402e9567002a004c32c86570b36095405f85810be206d452782890372022a0bac01500261b3205fc0150026196436885f100ba166c00a80132ace160405f85d302ea06e635f884682eb041c05f805d0e6e05d419883c4817f017439b8657020e19642d685f10b3609f400a80130bce559c05f81b90d720834a4f8e072d322112106c7a9041a381c42241b98bce005400989f10be20d64265853b099902fe2cd827d0b5a02fa061c10700ba559c2f885e70b36195c32c801500260c8c30585d30b1616b40dc827d017f1cdc4f880bf01860d6428f8812838f132c28d84cc817f16b43c787a90d7221844f3952715620114007801f017e527c0e781170ab6114a0dcc659020e195c00a80130bce166c02e95670646182c2c582550b5a0a246b78a23035310d446392a3042a183a083c05d2ace17c400a8e0706ba313c876405d80ba0054987405d835217c42f3859b0cae196400a80130c361b4412a81b9038e4f7c1ed805d020e003494683110912133446e944e820f0eac08383112ad6121470e85850999017632b8659002a004c4d187490fc6017425783a50f1e06d40d68107103106e60d485f1099e095432c801500261b4432b81b92ad6507419d41b984aa196400a80130da2186c32b81a90be2179ca6a81b9067727ac0578adb000506e632b80150026166c2c586592522133446e81b907b604aa188c90113d5071e0d485f1099d06a62f886590abe4a1c0d481ab035a06bc0e384cb0676179c2cd86570cb20054009861b0da209c412a89ef0f96116c0de87e3266a58c400b86cf2a9d06f66b781bc838f005400985f10cb2157c0d783110eae0cec1d686a90352071c94385e70b36195c2e6861b04e21afc4048c4f1e5a03421d6c39309910cee32c855f035e06a49438657002a004c31186d104fa16b450a8358862319642af81af0bce166c32b8015002620bc2c5831129aa27aa188c59b002a004c2f386590abe06bc32b836d11a60ef425e928725220d6440488d704ca0eb4b27893712f506e622d81b925b5018e2d180630b920eb425a83ab2a3a07bc36f882f0b1619ac33788610c82225a162c49d26ee01cc9fc8e1284ef1ef42c24237892e21420f3c74f0eae1d7c0c941998306033e24b953329ed0106049884d00820a1403d404180820d7418981990eaa06bc26180730306157a020c28703322134001833b046e0d7402087f50fae222ca3781e7189e236426180cf2a7e01aa0f3c35f1d223be43518edb1de21af42f084971de9066679d8093109a0c2c0018237078e066403d803703ce3aec7468eb308f2547c3eb888b120a0a1c3888e9483cf0a1c11b81e706760d7c49f80a31e1a1d543ae873915d1079e3aa82370eba1ce419d835f03ce09dc59980a30a2e2d1213bc84d00060fac1af833b0eaa08dc3ae873903ce0d74285850d01460b145b28b4908b22e7a0f3c82d0a161fa20ccc28104ee024c426830b067608dc1ae87430332079c17b88d9189d079e3aa875d0e720d6c0f38ebb1d1a39cc74a87112991079e3ae87550e720c440f38711004e3be2188cedb04a20c420f3c35f0cc906663a1827701262134185833b046e37143ae835b0eaa0d7c0cc82810e72079c7488ef91db639d475f8711051a0c7461041e784ee37141ad835d03ce3aec7468e731d2a0b6418e87111945079e13b8dc503ce0b643b1828d06c239da0f3c35f03ce3b0438886648ec70d741af8c1b0a16305a3a1c277012621341858dc506b60d7c7428ed51d660a34140804d1e190cee00a82371b8a081c3ae876300821d0cab793a700b251bc19d474388ae179c2f88015002608dc3ae87630082024cab588b9061619ec244937d099e44949434237850a01bc3a180250e861b8424e94fb0b3a1d8c020877f046e))))) (q (q (q (ReplayFast.packedGroup 6 0x37c3ec87b1046237ec1b38031040e0d6c1af847f0dfe096413e87a51d120d641468153131615821b3cdb300820a0614080ae86cb11fc456410d85c604321a1c041015d0cfe257851486771c7c3948370860f168c40284a885e312bcaad42d5804a01aa155cb9511460aaa169c4af09061dec00f879c8553129c333816884d71a341a541a98dda41a2044c12d29de18742cd808904fe06a406d8a9c835309ac21c8c1510810226044802505120274a8a4089813a09e40d482851066009c04480db05a50226154808905410b4e8a4870706860d1a167c177274d0b2e0208a1882ef01040bb42a78b22267214fc1ef0a210a7628284f884e3167c210426f80820efa0c3c37d030d028631080a08107005404141f186562c4a0d8c625165906860128954833b0674178418f807221620c4c04704e1058638082ca82b703cc3fd414f8b2e06220a5c4310832334a0a0c2030c4d04fe00a80830511036e06d801529b903e640b80d70579036e5228a78816f18d4043c015153d020e0439613016e0094043860d01060a7498a833a810753bc043806f00ce019405b80b9054e0de410a827d10ca09a413f96231dce0864012808301b61c0c4c3880911c62aca06dc0870106508c307950d09b20b3c07c88a900e612fc4048c4f01b502de04381b1016d04de25a8332816f02e430681f10c4a09fc1358ee700de009435385eb017e1cb408984cf099a58a41908e18810f02dc306801d0c1a06c4041827f016e09e40439315004e01bc12c806700ca4dbc09b9623027e1c0c0a084d52a36374c96083b52a5209d40a78534828322ac3af88f92a4904fe2ac898f1412593409f94dd12120e6209fc0d118124cfc20e89d8826f06c405b860d010e4c54013827904fa020c13f806f26de019412c813f0ab2263c50481372c9a03445d79073181226b40ad8306827f02dc04380830a7218340d8808304fe02dc13c827d010e4c54013806f03e209649b78137101209bc353962300ca019c4bf848301f20ed458041378d1647f48f1814b217a458406887ab0d7a12fc6e988e2824b0a7c5e540db8aaa46c2043c06f04f209fc012812507a6019cb118ee704fa020c0d8860d010e244c13295a104ea0cfc3ab874d132609349dc80da810f019c13f8065027e02dc13c8025024a0f4cb11957304fa06c430681f1195e1364a77822d028207849dc80870e9e09d409b824c828312c42679699076a0b4a09fc1b1024a02dc13c827d04fe00941e9962303e2282465794ef045a033409b95290255049605b860d0142189a05bc27d016e09fc0d8860d03e2009403794ef12fe019c0328027067604fc08981252a52034408e89090e964cfa092c13f03e21bf4137833f245e1ce401483b50f0a036ea8d89b4819705841fe8feb02b6415205bc0b703e21834312872b0e42259c39b827f004a559c037806700ca009c19d833906e2044416a8322816f09fcab986250c1a07c406585270926009c05f8617016e586c19d806f00ca57ba05fc365017d032e312860d03e2032c1b288cb0995032e395872104fe183430b93ed0196263c65684150675032e9f6802703e2133c05bc0250671020e010827d010602e41af81dd03e209fc135806f0d4e0e0c0a04083810618340a2827f04fa1012041c125004a09fc13c81dd036218340f88387016e09f40c785590c4e32bc050833b00de0c5c4c78ee72ae6015c3b4808301da28241e784ca816f09fc0ee860d098e02dc1b380cb016a036a065c1f1024a2354037827f03ba183413e86a704ea032c07581a0824b1834007803b08fa09d205bc1dd002e02dc092856c86cf09f413f81dd0c1a14bc0c741b18c1a168c31380250b4618340f8872706ce162c34d88ed070a081c0d8861104fe263c26743858b4607c430683670d360e14012833a86cf1c9c38e802506e253bc19dc279004e0f4a198c75b02750c4605c85ea85fb09942344277aad6009a139c57b0ade386a124d05b076e41920fbc1f721be164486241f78b26166490b41e98f0a185c2af41a98b4209220ccd4ef20e206640f49082833353bc838801506fa066483a805903ee2a2c7d84199833240bc83881a9211e1914824820d806e164c11f81fd28b626720f4c1e907da0f7c1f58fb120f64234143827f2a32419c793851d09fa20220f4c1e907da0f7c3788fb120f60a1c13f80a32a32419c793834683d30edc0d4908e83334124037825120b20a0c0cc41b9848e01ba0d4c1a900de53548389049049e40dc06f87d10fba1f941178025002637fc024820d1f6209fc81d828d0f8e07a483a907b201216f430581b8841b535483881f787da420a0e7c403131a20020dcc59b0f6a189a0d4cd8f205d06661b09066821718d42ee40c7818e145c2858b76818f27e467b40c38b362b042f98abd195d008ea7782510092030c23580150026125c24a817300461b1426194c10c6618d461788b9153e366c18f865d0216534a011c01500922c542418199162e196c3c584cd289e01ac015831304962a8c01184b705ae030c0b98495092e53bc128862308d608bc0d492b90512278442d81c5018e100c0b281530466268418781fd0fa21f7406885cf0372268449c81cf0ba2084a0dcc42b084e2a0a0d4c27d04fe1e2c3c3875129de09441258049162a1ddc311846b045e005400984970906125426682e3261e) (q (ReplayFast.packedGroup 6 0x2e410a8abf01560ff63af806500ce2cd21fdc0b901060a141419488852f081c57980d1052e311a1ebc0830a110e4e399804707250f3e53e8c8115e61c146234307932e01aa001c003060d079e00181e68217000c085416d800605b20f4c00303d10e4e001839282e7000c0b940c38006030a05ec0030179064e001819284bb000c12e43cb800614b21e4c0030f690f1600186148787000c20a43bf80061d4a1dec00309890ee6001845e876b000c2a843ad80060f221d5c00307ad0e8e00185f4821f000c0874171800605c21ccc003138d0e5e00183b88723000c32843878006139208bc003022d0e0e001889286db000c3ba436b800627121b3c00316d10d7e00189ee86bb000c502435b80062752005c00300150d36001885e8687000c2544341800620ba188c0030c2d0c2e0018f94860b000c3c742e780061db2172c0031af50b8600184d68577000c33842b58006152a155c00307950a6e0018396851b000c1c8428180060e0a12dc00306d9071600181c484a7332c20c8a8e849306ec5af423985ca1ffc3dd93ea8463215c9e8421192061bba0e9c1df010d073e18789a1039b31742ef41c18006206a043c087127506de165806e80c3003c00f80608157003c05541af802a1904308802504b105060a082888347186c3108637095609a4a0992b9036a08642c583bd0ce627c20cfc00309561de42f887870c6e1bac3c788b90432581495c418b8006270a0b0c6950d1e0c42049c0b90956024a0a6ca8b051102ae00f80aa80c30184318413585ae4b3207cc0eb11d5034ea77905b01a6418c1f5906081a7034c810828529de03e2069d4ef20b604d40698003004a05ca09ad03f20ca04d43249060826b4194a77905b207e083482e80d3000640fca779065047e416c01b906104920f7c27b905f0b5e182c7a7949f039d04967a7850901b5046614580da81f3416c069cfab07da4182057c13502320c1409282f70612034417d81af0d6e37544048345008e229c0b080f90566034c00a9663023202bcb2d862d06c21e6a07cc0250d6e011c0f0878901f21bac261961f027d04d657e834d158902be00a8809068a011c05c82690c56510415282a10a121d64057863b068205240a682d12d1a04642b982f7136219a208cc0152cc620241a28119069a2b1409a965b0172397c134862b05422d5428482bb040e2d440cf814d0ffe0b840d7414d817209a4150821500dd04d61a68ac503a60054b3182af0c5a4b142148bae82330054b318809068a2d7408c81cd03820dac4088815101a1ee4439883f0fd606dc0a6965b0c5a062c793825b0536068c09a418b800607840238c93183e31ec05d898f00de229c2a296190102062a0a6c0b91cbe09a4315814d0542324c556850905ce51b463d41c1802a598c40482b50cca049405c82690785046600a966310120d140238119056a199409280b9012709a415282a1042e1d6404984ef068104665ae81cd002a598c1b588110f722bf40d78119026b04d457e41b781a60acc33f41af96960d3462841538cc211dc32a40ef90de23e2049c04704d205341a08289029208040498028815f000c3a8875f0771024e10b854e80f746148a88ec9230d01a68c285b322ed0136364819880831f5c445822a80071d9c037875501e6000c6e28207008204b412c40039066000a020d4d5000701040348e9106ba535c0208003009a0edc75440698082000c48a838701260d0a020c0690126010468d406980d209e4057806901062454034835b06be09f4987954e80d301a400180ef00f60fb471740ef81de0d741898dc5009a16d400180df0fa61e4c07782390b221b142ef8645004d03be0a98069009a371411c85cd040e096473a8d891c2e02cc14680ee82a701a417b80ae81df15840288ee2815f01342e6872480d301a400a835d015e2fbc157835d06be2b7c17d8bfe815f245473a82831b8a0a341ad835f1db602bcab780ee815f3b6c6c481af036e0d7c1088dd680d308c4026891506b606bc0db82830c4601a440484410e1a0ffa034c5cd1b8a07040d7835d1cee3b6c14680691d821a1478988d91d9101a66e2835d06be054a026c00306b60d7c03482ab015e3ae40268db307ce3d9ca9482890b4e3dac1b08ef6809b02bc75c82ab1b8a0d6c1af809305020c2c7448ed7051a0132057c2ab1b8a0d6c1ae83670732024c0208281061602bc7398e8d04a60c742408e9087330d9c0018387873235fa155c0691b8a0d741af8e951e220aac049804105020c2c0578e771d82094c14681531db50aae03480031b1a0fb478242818126010452d415385b22ffa077c04d1d7d01a6140838702a60a0c0578093004a000c1f38dc506ba0d7c2cd82ab01de01a44d982d92a8652ec7744069804a000c3b381c1009202cc0348855081e35f2155c385004d03be057800307da215476780250b363714103876703821d541ae80ef003e23cc1c6873729fe01241554281870e0e8c1408d7e8747000c1ccc3ed1d51094e1299580870f054c02083671afe0e1400183f107ce3acc7518737124d0e160248456821b00ec24b810c86cf0f1c1af836700921bfa1b3c02504630d7c49f41538006054c1b383f12a763e5a0a9cdc51d720a0c71f823106ce081c1ad835f02a63e8437f8259070a1e941ac4385812615ac4ab41539b8a000c75c82831c7e) (ReplayFast.packedGroup 6 0x19bc182867d01e2003c362822f0c8a0084b268c39019a06ac0d38557068a09f40188283033a00ac004817581b60c8a004c62912360c7c187817d0b2614ac0e788b10ee616c4004817483a30e1400a801305ee2c0a078c2f700420e1408d801500261de40cf8b19093a03c4b0f8201159a2904a9f8423045a13fa08dc74505ee0e14310861b05f21adc58c801500261ddc58189fb0cde0e22056c11b03a202b2169c8cf038102b620f80ac85871194a3d92cc855703f4577429981fa2d3a0b8c05300aa05c213cc6412065097605482af142d093602480150469084612d845b07210836322842b084e043c3c586ee8413148c22a88df03c6138c0e241ff8066251c3ec87b10fa2212434185670a064aea0ecc78b01e506be15b8a4a834b0054009880482b7096402b84f480130024a5c412f80121e5a084c10914624282084c0370066410207cc469049903c6aae825881db01549d340e5932626aa06fc1090d41010e309842708562a9a018c635002a4c3cb2c400f8062003c00a86e103221d82018c6e3001f0054009861b0c42232c007812f0ec1003e00a82870c4609fcab587870dd2003c3bb837500ba3d3ca8a8a4d287e1142007c01502e6005400986210f0e066c32e83751e9e530431982872ad60a14362864512f6003c05b80310086493486e924b006e0834a69922d137e290a021c92907ca48e41b490d28063485490c90c5242e1c4411f81d4801f0054943951480130024021800f0b3a16f437085f300921cfa004c0ed006203c40078009008615f43718487095e132a021c0430ab90026021855d01ca003c02c864f2c160b1412580090e761bd40ad940b01bd03c635580e500721c6401880ed0086003c2ae864f00b203e4004873d0fa221240ad857d090e12bc1788f3901e203d4185806a81f30394037800f093a4e9c501877f01320b2a076c28501c901f603e873301da011c437407d8f3232bc03e40ed87261c74155407d90de1674b0881af0b15010e00785a3008615f40ff871b00fa0ecc07c871880fb01f43c8888101ca00e400780430afa121c0ff871b071e14fc29e80f90e3216cc1e393290d8a540c0768cdd19b613ec9fc951481db003c243866d01ca540c72187330e2a011c1f2847b0bfa00240428d7d01da1d6c0b140f9801e121c7c9407d83fe1c6c007807d04220762021c0e501f2010c2d4800e81f303e438d416d8e7e16743708105809217ca07cc10508da11d407c82091096209c0b640f98012039400786f301f21c52082c53f0a820414b41844501ba00240d2800e820b212c413810502db084403e80e5001e1c643708e67004a371c24e816c820b0414425882700fa003c0ecc6f51cce1c620adc4752d0503960ad857d04ba0a641a481d9001e002474186f3094200c429f854101ca199c22588530ff21f6ca7a800f0dc21b8c38c86ab058639ac18e868104f2193a12ec25d0afa056e018837d02b600c4007860105a60f9c2fe42d38c163a4c00f848a84bb1804018800f08ea5a0c427881f0b460a6439883e70bfa53fc305801500260b4c38c83730aba4c3c8048059156209741a18559270d0b4e39884950cb2195c37083b8853300c41be815a8413199c0728b8283ff536c0074105876604141b941af8c120aaa03ec5430a820e82018d4ef0e35003e2ba800f0b4a4fb4946883308d600ac327859703fe1f444248443090a15f2007c07d0aea0a64300871b0b2a0f9c2fe800f0e32056c018857d0886198442488990d121b140d78456806301f4012860b05f6056a007c29900fa180438d857507ce17f4018800f0d5608242ae815b1a520b4c2be434b8b2a0d2c977881d0ad2220a1d4c6270db21b941a0439b8c120704323400f80fa003c0adc6010e2a0fc438d400f804e186c39d829900fa15d4300871b07ce00c42fe800f09c2136c2be84430966214c3ed815b0e3201241e5415b876656142ae88d10c9d003e00a80130a7e14f46b783d507b6142431a800f003e058c208815b0f1634b455c8ced004615da14cc07d0aea1c6c14c84790e290a6614c8600869354ec004429988e611fc1a4806f001215f40338298869315f41f385fd0c160bee9878e9284130ecc1a58105a58e0e6a03ec73b050a041413f853d05f655ac340864f0e3608243e8882500fa17f43058f4f2a321424416956b004e0a1c1e680a7003a064217dc2fb004a1c6217dc2850c9e0a1c0ec827f0d02028c29e823f139a1f44412807d0bfa546479387cf09f62022108c3b307350416108878b0e7655ac38d827f0d0200542ba82850c36193c01b88a10fa2209403e85fd1e9e0214a8c86350a1257b472e80f307965074273810484231cecab5871b04fe1a0432285750a7a0a14327803711421f44412807d0bfa3d3c2848210852f31541a48c84844b1d94aec846283bb1b24a9e876e835f0124061400b80160ea20b0c28b0125043e58b80f28127024c03740ff8172085455f943b07f902a617d8af28127301c05481af01720a5c1bc8219068a024c00a810f18b208940128161068e03fcb4e8b8e821f02e40ee80a3114a043a17dc2fb188d06be60383fb043206bc05c8015015200941bc816101060a9451b88f882c300940b081130d6223821ffc08327a10fee60380b9052f020c15041af8152301c26783fb07fe0c4c14b80b9157e06bc15043ff83c2))) (q (ReplayFast.packedGroup 6 0x1f7c8c394db00db0b648b68cbd0fa21f743f885b70f4e45dc6df9180809709548c285cd05ee081c12c91450096461c1b2883322d9012e2e682f7040e0964025806d228a0b6411794db092a45b448c9177032e311a025c5ab00da091c879825122a20954117803d08d6536c8b68475230219b439a953122da46142c8914505b203842da804b1102178c57180592a1a12bc03585c11c4a3ce420684c6809745142da87dd0fe216dc37d820f057e45dc025828b06360b7c257952905e501b68a2824721e609548c2825122a203ec036807b29b655a203dc25122a209548c2824721e6451403685ab23060b640f6807b027a31e46238c510986142c625413da1e645448a282d901c230b434f86870cba19b462882c12302536c3fb825f22da1ec42818e3480f743cc8a8914505b201eca6d916d006a04f424391810cce097c2809300827b1a742a3828f03ce088a03dcc790d2e311a036c0fb230e04f4456401b84a2454400d82510382454200dc255048e09448c1807b02e619bc8c181cb2c3e130c1419183003605ac1c6806c803745840af880916ba298c00d41cb80421ccc34b91610586057c8c0847116a501ee03d8f0900421ccc8b0815f0b05070612a8251038201ec2d58ca683830954419916d04a2091c0e0918108ea07b40b985ab0cde1254352871f0686230448d8c6082e709548c2883322da00d42c8824721e61b14128822f007a461c47c836508fe53948a2834b15c6016458d806b0dd6044c55f878903b605cc8c181c1230208ac44c889d10921ec42b392bb09a22e9a0e0c483058505ce0b98c99193a4c3460941738e220a0c8b0411b8e3a046a069c10d0112008451980d3045e1cdc023872b0e421cc43858c4f29ae072c5f7861d0672173415d83c910ce559c9b786290cba05cc29383cd0ab613041d581c1079e2b941718462838305e40ea842920d21b3c59d40d38c4a18740868737008e1cac390896701a61afc6ea886f0b16087427f40d38e6e011c35f810d0c461c843958967004228cc11787310e1619740e085270de2034c4dd9607022201ea069c46b0c5213cc2e6956726de120c33d82c71122034c8fc91e323fe00d43418d8f2179070639b80470d7e375408686230112008411787310e164fb40e0848d03ab01cc0ea817906c2034a0eac07303f2075453e895b0c8507560fc86c503a907e60398c61159e00ac82141d58856461c8b696a32a2a075449a41c1818618644848b61127e10ac03d41058b3604120b9d4d717de0a4421981f8821b02243988025034e009400a80890e6e011c30e8625067204341888909189e581c08880d1267e17542149184821b1afc62740898e6e05cc041810d0112011c19c86250c3a188c39884f30e16559c0e08527092e120c05f84cd0622129c314826b01b60b743cd8c6684d7011c11886410cba021c17d41c1804204340398107005631820b9d567021a022439b80470672189430e86230e561c8439881730a4e0f34265835f038245448a58a9d07be54648a741c19476036c0c886410ee105ceab380890e6e011c19c86250c3a188c08687310e161bc405f8ff923ae45448dc8311020e048c06d8857006a197413540898e561c8415d859b020a043439b81c10cae0222086c72b0e4204340b9859b053105ce312861d0e6e011c39587210e621c2cab38c09069a527ca86950b25ea1024253835f0cba12e420381730a4e4fe42ad93af020e28bc17d830b237e47048dd858f01c61814223430b876e2cf217dca2f020e475c8dc91d10cee14644834173aace3024390872b069a4bd439b80470c4a1874a85835f293e543425c87310c4604343859567099e05cc142884085f34bd4604417388d6054406891d723aa46e48e890b50bb60e04341410d8e6e011c19c81730b9a0be43148657004a00840868a33020e325c0bc864c85f31c840e04173aace148439b80251b1e05cc0de884085a7195c16942f184ca0b2a175c6a701ae0e1a0a0c0150281039634b80e4856f1ff447c407d80fa2aac34784d8855b0ab41578b20855b024c51f42aba13a452c41d8b0a82f3256c15b8c9682df05bc0bc81c482930524404429d8af215c4082429985760412131ccb1073508fe4d186350b1106d63bb84e909da06d497b89a683a346048c390a503fe410a0e6cc6518be07345a741cf98ee2d6464781cd8782140491a40af802a322457c80af05d5067604792dd00de06740328498834f1d1424682f8833b13b42758759010a22ac43c417da93254a436984ea820b04142fc412f865e1c22092c23f0b26073208cc1190571046e393825a820f4144a77904d020e415c1db83ed07be40f47d4904f04fe0492055c0ab1829041ea779051209a00941f583ed20aa05cc7d440f1825e565a015c29905562b1a004c00901e200ac26640f185ee046c00a8385032200243c595ed15ea2bec08780f327da041a015c01500120e141b1802100560bdc62792c1123a01ea015c11b001200541c28c4f05ee581c18a82ad16c100260e8801500260bdc1c287870ae616044d8866f0af6098c078800f004200242798e1d07a24a1c514829d0521002600a801303a216042bd82f7070a1e1c2b989b116220dd43378305023600243438259049a535c14182271235002600a801303a216042bd82f7070a1e1c2b989b116221ac41ba811b2cbe) (q (ReplayFast.packedGroup 6 0xb8409086ae80bf118402f85070549017e02f85790b02102c361831880bf00a41ec8ab51156245c02f405b80de0204047872d00b5040e06c81f305d5037613d88c680b7036403280d7004a0324042822f03ea00e46ec825900520bac165820701ba0ad409d956b00b646e435d91d1231e041c3f990c10fa22124a7087d90f621fc401994bd02061e9c0e4823880b7041c3f990c10faa1fb408c8c090852374c2e4964d08020ae4960828b00b5046608387f321821f543f681190c9246fc5e98b0a827708bc000956b16820aaa040d5152ad60204012816b167a46fa07ec24b26a6036a040c5cd2ad603f4a8a81f500de03640b580651812096451e964d02764a6c04095ee81fb5454ab5806f03ea055c0af80fd02d60f7c8a5416b802a09da07ec1f500de55ac0ab815f01b2019406b80150b9a19241ef83e1087a205c1408277002a2de458791bd020e0a1c08680fd15ce0cd20afc015045e00040af84df237211ac1f2877f23a6048c0868a3682bf092c2fb80da82af00540ab82772391055e06c806f00ca035c00a956b02ae07bc125914f236e19243d58b0f16f2205c07e8281020d055e03780150b9a07d413b825882270c0c0894155a9fe04aa0a9c087000104f60f181c481e31e244d240eb824a1d1a06fca7d18fe194c64040b1866e0d3a017c0b1006e00bc7fe40cf8d66179444f40b19416431203dc8ab0e0501b60c394ef005b239c7dc802d2045013e35b829280970054013810c808301bc0328490807f16cca9040358082251a003c7f10fba0b6411d838b000e1bea00dc5bd02090006025801b078e1b2c037918504a242942c98035007e0004371804f2302550485290432306579458f815f02d5013e025801b078e1b2c0378251214a00d401f8001090e013a000d16d230a410c8c3800115c62c2a027c03500360f1c36591850096410c0378251214a00fc8b68b0b15c654340008273230d00fe01a916d0036012c821846b08fe461c37184cb00360f1c0378251214a012c82180330d96461401a916d03fa1f443c8847523020de487984a7095e45dc571839e806b00fcb4f803f2a9a006c1e3804b208601bc12890a529b6461c4a387d711161f4442486cb230a164c8c081d102a6124c8c1401b8036535400d94db230e00d485285970096410c8a8803f230a1cf436487d7111608acaa69180806b20cc00dd1510096410c8b6806d009e461400d9145006a461c1b281b921e500d68a8804b2086006c036916d009e16ac01e82050f5a00d200dd16d0096410c036801b009d012e01d806f00f600948c280cf230e012c244849b230245b406f9151009e1b240dc90f309e202c206fc72d00f5012e03d872d009601ec012804f2b1245b2025c03b00de01ec01280cf230e4614a5f806f04a24544364916d037243cc01d804b29be45142789180819f005416285a9093a37648b6804f0b5601cc0f3802127fa4fdc06f85d914821b7c14d407b807601ec03540b18096451203dd53f00d2126c1678b1e80d3125c0b8404f86fa01ec1e98057009e01a40c0827f01460532034c04f06fa01ec0378dd9007628ac058806906f6182c0ce4069892e1cbc067404f86fa01ec1e98243230a429401b9151163e013c571806926de125c85280090a624f9ca9040b186fa01ec02783d280f7090c09e9042809f374c25a85c9293e59340f7805900764e9c05d8083125603e4212823704de2c7a025d16d0036410c075850f23060fc41428fd28037006c0374035809643ca000c37922da11fc01a8595078e000403d804f11a24292027c1fd0fae222ca65822b009d01ee00094e8809f2b848c04001a1e616d42e683c722da11fc01a82d700f642940fe813d0fa21f6417b87dd0f62084c1078007009e02c40008103039203c40aa81571fa605ae143916080f70f1c879916d08fe0b5c48c917711a201642e6947b075e13fc08f86932c4501b6365806d00de08bc2f4825500f501b6036813500de45b48c0847501f608bc024825503a2030c8c14135870a01f2036cd8f078e42948b686cb22a236fc8bb8cbd00f61f442df87dd21e601b42db8135228901ee8b690a522a205b48c38cbd0fa221240b59177038246043ee8025094601bc17190f300f616dc33c87c2838332f43eb888b0b3208ac362810482d709146df84a7120e460209ec13d214a45b465e87d7111605ac8c380fb03821b140e1846b2ad211d48c0866d1c85070e362916d197a1f44424859916162b8ca86950b2302129c07195e5088a05a4280865d2306125472141c1a14a45b465e87d7111646140b591870fa61e4c3e888490b320c04a86950b2302129c0718475088a05a40e185690a02177c8c181978c8a05ce24a853082d746148a8916d214a1664364822b060254348c0413da30a4544852916d197a1f5c4458599006a16bc09e91870d92077423f85650c8a1c2c657413d827a17241e9413da30a42948b68cbd0fb2208418091770d8a0dcc235869c80f742948a282f701f645b4117804b197a43cc3ec824f1042461403d85c9060245dc36286c906e6461c2359569067629ca03dd185214a45b465e87d30f261f4442482f7027a0c048bb86c9054e461c322807a827b54346e982a9230101ee8c290a522da32f43ec882101f645dc1b9846b0a6255a2025d14505b2081c17b80e1045e012c12c90a50066) (ReplayFast.packedGroup 6 0x24fa006c457001a17bc03c83a904ae034a03cc45700ea0004127802529aa04ac055893e801b01d422b8001049e0954a6a80250b36030c0aa812b0c1602ac04e800d036a2b0400d836b0b120a242e180e9145605f203ac0250de100b6279930f13b9009e0018ae2801b06bc52c4003805a000c013800c805b000c3108f6b001b0734604400380ea00a4009831f001a302411e80790c3601bc0348259005a02140018d9b027608cc04081fb041a0c3c90b90170fa241cc47983f11092134492585671d26491a001c05700de188c3108c090052000c1d89311025602fc47940038c36188c3bb80130686000c1ba819f2bde1a44337866d1afa28a4095800903665982042c029261d020660480290026366c09d8ec880f300a49878075005201a4016831f001a302411e806f04b2020411981fb0fae222c3e887f11b360b8c04294232c0e35f453d812b061e0c9c83980d30d923b2426c822b05a2119c17f80e1029e4b64235837f240e482c9098ffd267a01e42608395091e31d2042c029127d020603780750052004c2d181730256055430583d9053e1c74393864b284604440c9400d863e01d4014837902e21b6c373930f001a4e9c040400d82e200a498782e30dce1b6c1bc831f00ea00344898081805a009c36286450c42033c1ba8383061e04942da85b31d963f141f19112801b014c02a800d02e21b14014930f05c61b9c36d8379063e01d401386450c42033c3db806900da0dd41c1812b061e045c092831703a63b2a03ac075050a1b540b8800f004d01d60148a8a80cf035c06c8817056a0202014c06f00ca2b8c01481711bb2019c0dd80d701b2028c40b82b513fe02140dc831e80cf2b8c0148171038100a60378015005222ac31e8639004e376415b4029802a2b8c0378741181229c401480b526560994839809b093e3b9c00f80751bb2019c04181c30cea182c98980f7021a1894a4a81812762192c34b809104ba325a07bc60b002a2b8c5388083136e2944037822f29fe595c0a085a71b360d141ac86c70636199415987d10fca099c1308603055e4cdc64a4029802a01bc3a08a711bb21b140328067045e00a40e28d7d039207440e7811f0d6e0674b4c80f903960c7c0fb80f7020641cc6cd8035061e484c918922a83a3189430e80ed0c9610da0e7c01515c61d04604806f00ca32bc11683d3039b0a0c11341cb82361b7c1b68a36839301bc3a08c09038a00545718a711bb2019c3af87510eb2599430388f912ca0db41e1876b004201cc5f7825d20e507166ec81c3802a0ffc624863f056d058600a81610d7906ee0dd80151812127c4c780b51afa04ac18781731d92366a0e0cc4f181106ee6048ae3099a06ec0dc8a108377020c26684cf2c463b9c0378dd902b626d425d842d089a313cb0381110b11056e3a787570ebe1b041ff815a82e3009c0e09423095601bc1bc8015162e2c5435a889f11464ae4171930f02e2133c26681bb0492183401c9525089a0f7409541c180de0de40888027162a07642668313291a0cf209ec43116c1039626784d50412129206fc581058e09d2065cabf060d027e0238a808127008404f87810e460d34a8584c10125027e3c08723069a12fca854093a7da1f8403987810e461cdc04986eb06d6042c26385cd0c8212bc09880df180d024e1d3955f013e1e0420d8271067e1b642cd890b0a2a16f499a82d306820ef42c584bf0982594c3f38f4d051619eca9f80d310521a640988355065a024c09e409f874e070497a903300b215ec2e2836b01ca0f349fc8c4f03864e9c04f8a8b05c6032c5b683f716a5070e1d3903325ea17141b580e503822dca0b7c16f11ad039600d83a70382133c0728a9f099a12bc311802115aa36740688295039a0bd40e741c18112034c45940e5821a0704266851501c90706086964d074e005425f84b7095e313c114893b07a60a14a778ad507f106d62dd8104833b5a6c037418d9f4e3f6c23f8fce830f24fc00040a7814e00020c0c625137505de378800082e300a410b863082db1b24870416b88de07fa073c62301cd057e2558230829710ac0a540bd8afe02f2081c10300dd00b60c3802c82b33d3c55d4143828609920abc04702b103b631283b4817b15bc56c40698292004c426803b28de28349d380ed261e0164034953f02ee02f424e81570c36188409d80090b0a133445788f30239055e0378149141a00849d3805702ee01a4426815704b2080c0aa415780de283401093a7017a05dc2cd825514590526037884d04a20de49d3801700a601a4167803b28de235c05e80270512186c4518275293223cc095413b8c3618841c2855282431df40eb84ac817f06d42c69656808b18d400a8013017e01142664119870a18d400a801305c601c412c824d0402058a07fc3050875037646b803b05f90216a8a808180de016c17b80251bb202141788080810b0bdc0128dd901b2019406b8387102d020604d827f00de016c17b80251bb200e4032802903ea096406c80d708c2020410e82db057a245cab5828711c205244718908810307d4037805b05ee009412c80811bb2019411685790ade005417b8caf031a313a040c06f00b60bdc0128dd903ea096406c80d7002a03fc10c827f054a18ec15b8c4e80bf00e4042808f004a035c03280d90206376412c80290596017c6b792a301ba)))) (q (q (ReplayFast.packedGroup 6 0x41be8015108204ac4d0830f0106043465e84d90fa61e4c03a85a304421b24a718a612c9a13544c793f702c901d66ec837d02be0cc4b26807480070df403780410406000c00a83ef1fd220c408694fe80070df403782030082588c00081b9004a0054041935301b60dfc00183af189e02a458d84c3097e2e04a7f8a3c80c7086c0314097802a354c1848b2681271904a0a408584561464224400b85ce002c07a84dc80ef1b641cb4063857a205a02dc84d002301dc000805b007e00440598049127d00fe000800f237200fc03b806300de003c311801104b230bca8d8dd329ca4b0448e832901a101de00791b9002201dc000406380220004031800f237201de060827d0109018e02d8186802300443b08062802300440008063009201d2031c0110002003403a4011801e00448dc8001007f0a0c0424011801e00448dc8001050e0212008c00f00de00fc86291b9005e481c00880272ba6294a008c001047a0a2c008403fa18a00048dc823d005e0a2c90386c5007e01bc008c01103f61f443ee87c7049e4422008c597002100fe9039217004e00fa02dc00101264314037822f00b6009406c9217005e003c8dc825900c600a490380db0b660854a9086c514a5018e049802500de003c12c80a5014201dc03188f880ef024c012806f001e096405280a12a361adc2e481131ba6016c06c802f218a08bc90b81fd0fb21e8409f8ffd03c206b40d580c904fa44dc03b8097097e1ab41cc9214814b09e41ff40a1801e46e400080152cf1027e3c6825a80b701bc04990c5013e028c04e82f700b5027e012809300023b9cb11813f26120b9406d80272c9a011204ec0a3004a01946ec8066812700040078283237202161b091e28023004490c4055827a4d0a011c0230561014e02594fe808b003c14183d28087168c3138cb10c120d0a01dc11b2cad00ae00b90808047535c2198290804300ec146401d8eb21004105835a802f437c927924702d6492a007c017001e04b4015806f00921ad431b84cf0626087c10a880702f64ae200bc12d004200ac0078313014201bc12580170ea206948198045291a2c3200bc12d002a0524007802100de03cc0ec801d099e027406d400f80de04b40248777004200ac05080150026003cb2f818b0dc6005c6fc94ef004e036c00080b703be39749438af50982094c1128ae510ee00ec0c2814308d10086096806f009257b431a802b002a0084142828704fe003c052801305c613340a683a502c500860968017002a4e9c037812d009218d420895ed005600540098053117253bc0108b07022a133c9ef8251037900860218055024e04b400a801300a622e4037865f014218d42088049162a57b40158021099e4f7c2278023094a0cacb4c4023805604b4037817f00460eb40ba4055825a01bc02180492bda247a029c06f008604b402495ed010a247a021c12d0c6a267a00bc017005600840968015002601bc02482510496014c02a805911461c3c021830d0142186c0f886bf14420cf406f8679291a0a240b781172cf5010e3878053025a01bc12588a300b2015400b801504a200ac02481490142186c1898787019e010c04982892a9e05140c480b700ea0002049c06f049601640968017002a004c18980cf0ef21e1c050805500a6045c09580310421010e09688a3005601bc02495ed03be35f418b8117064a17b40218ed2808b021c0878000805704b4015803b002a4ba2015c02b025a188c03782f7008a024c087878b00da0276096806f0046188c050801500260124a77824b099a009c5bf84af03e21292049c12d00de0124b2f94e506ea12fc06d967d29de009a022c02b025a01bc000804529ca130c05b4045825a00ac00a930f2a2a04b4a77806f00921ddc30d80a1002a0c8c58f88f31afa3a4c28d81c70c6a011425b820880db01245d780db0d6a031c0ca405d84324baa021c12d001e1b14322806d01d500ae0968015005602749f6806f0092010c3c595ed0d6a043c02e8092813b04b4037804927da0054b2f94e506ea024c81980268127036c1298000805704b4037804927da188c049965f29ca003c1ba8e13005624b4b3e887d026100ae01380db005600040c683ed2081024e09693ed0c46028400a801300de01240498a950f16066c087883d15ca232429b4043825a188c00a82f700861532049c0e70d4102460f281eb215502162bd821d017902060b5901280fb01641e240798df21bdc433899280eb009c06d401d8f16054a00dc0490019006637881868023012403e400d8b36004403c806f05aa005c006807d04ae093c12a807501a61e1400c8739028e1bf4065954e803300343c2806f04ae0b5406980190b36093c0d0802500d201f4a6a827d0e46153c14c84c3127e411c1e74011804a01bc034800d00fa095c127859b29aa004400d875f0ea216e4b0d8cb10c0e034c04f809302520d4c2af84c10986166c00981ab035a253415082cd077a06c41748463127e250c1e7401b80de095c127825500ea166ca6a8085053a030c0da801b010200740d581ad06d6253420785c30a250216037800d004a004c3c485e90db203b41cb4081801a0a740da81e9003901d603a859b001a4fe403cc263003901d613f8285004a01e2006c025001a0a1413f807500f31b3c143814c80eb01d40378001049e0094010801d04da) (q (ReplayFast.packedGroup 6 0xf4c84e90a721523b24ab5806306ae428200ac00f0046005403794a50592035c06c80a300060084012809d1bb2428440b82b500be2cda011c285002900760dc806f00ca588c00183af0046313a00ad4db004200540b98b1e801b47f4a7791e9003a53bc8f491fd001a0fac1ef8005240647d404795190a3e1bc200ec3ed1fe90036010916480132fe4239847f20f9001e0028007001e3fa2003c00d00120bdc7f480371f7a405c4d68006801300241be85a3003a05cc0aa401d801200dc7de859906fa00bc0069017001e3fa412081fb0fa21e442d18003002600c439887270e3a187480a812b00de00747e483710c9603fc0888000803b405c004837d005a0fd400e9005004e01441ce401d803a014a018c06f051600c4802822f001200dc7de859906fa00bc0368000806308bc02d86c5001200dc7de859906fa00bc018800103f60ccc25f84af055a1efc371804680b700041458009006e3ef42cc837d005e016c8028067045e01b60fd87d10fba1f1c7e4804b00120df4127802680cf00241be804b0bf6009a02dc0b3001200dc7de859906fa00bc018822f03f61f444248021026e0ccc25384b7095e404c007941700b6096402b93a7297a3eba02dd01300120df409a8aab20321efc48394e11f5e49dc7ef403780de363c004837d04a200da018c031001e0c247f44031801e00c409a800906fa016c01bc0370091016e7f48031026a405c7de824100120df4017859103f61f4c3c994e3200a011c02d8faf1fd23ef40048135202e09042c8837d005e07ec3e9879329c640143e8884900020f4c26a8dd32026129c07195e502d211142b48501024a065c80a405b80b2000c9d3404780123fa409a90171f7a09043e9879329c6401402c800900020f4c01084d5274e252a018c0310037006c22b4031801e405c00490190b2a0df47f480071f7a00f40dc8fc9006e0eec44388851042222c2928faf28de00c201bc1b9004e0164000802109fd001e00490190b2a0df401b876f048248c43e887d70fa64014445879300621354a8684af1f9215bc2bd85af000e3d5c2ef8fdf1f5e1914232847f09061594385815480634064004837d20261efcad1400980123ff401888331f7900c680c805b1f5e3ff49f683c71ffa124c242808120290026a6d8ffc800b0e14a77804700120054322800f004e00c404383f50c6a019c08c806f000a5304af382ec8063003c00a806f032201bc3c580f3001253bc013803100960c8a033c009047d0016117804b2296455c8a682a7110222243c887db000a07f4123909c8093012c0004047a9de0024000804b070a009a004c015001e0024b26888f0469002602380150c4201bc02486352982374c311800f00ce4b0419581910011019e023806f00921ddc31a94c12bda53bc007951b018a1174190810b0b92527c26a80150c6a313c10483ee8013003c311801500b24e9c037804709aa1724a4f94ef009257b431a87772982042c98780e5094a23cc29a80091081014e12d84b500f9011e0378049002a016400784fe808b593412c403f80a60114037824700ce0bdc013803f2c4601fca6b403f808a169c037803d03da019c17b8047004e00fc8b5860b119601ac6ea94d6807f011c0298fcf07c600fa029c285008b011c362802700ce45cc8b485b3008a410417b83d300ae4e9c03382f707a6015c0378dd9004e011c8b986c5087e45a42d983c70bc622243ed80452082428401f805302663f3a029c1b701b2035c00f8099077e063c0294067808e003c8a540538986021a023c0270095011607d810928ba428201ad07f249a437492280298b2e00d2011c02900450086025800308520082014c98f12c10086010962300de011409f80410372012c012883300520ebc101801517de00541f78053108101160018021004a0054025804529de00a4b26898f02a1008614280150006012c2148af9004a00840f78045008d008605180d900da02ec0108015078e000c0258429178e0194033815100ea130c61e80d1097a02ba03ac003009610a4051801502c250acaea837f204501b60258003082610a400a8c76809701b4041806d013e011c06d8075000602e49fe801527a20304284875f0ea2024c9dc81e1093e559c0378b7101fa009404d83670386012c0e38347139d027e03680db0172027c143849e813f01b406d83d70127021c0014075800602e4a0a809304d24d4c04381e1093e291c02b881680db18bc49180db0c6e0124311800f2c0e067c529806d14f201d43c595ed06ba58cc0c8809f014214a4a77811c8143114452983591caa2d3a04fc00f2c824fb406a407581b6003c0cf80490c46581c529806d013e01d4633406d81b6068ca20835100d9027e53c842f18cd01d652984512851000e0018039a9de0042001c37d0006026c08180a3059201bc01c8025001e020c142828707a602740ab8461217a009c1a34003801e01bc00183c7004a0df41e98075013e0094013806f1bb2588c00080830c162d6c24f80db2ba6070c9e88a530ebe54941f7409f804a000c1e9964d27ee263c1e3806f00ea40246e9813f06fa0054041860b02b60dac05084612cae136436280dd013e1c4a050d64d27ee263c6e9813f00020df400a80830c16056c1ff836b08c2595c06d84d901ba0dfc04f84d5094a02c204fc539025e12fc04f4075827e) (ReplayFast.packedGroup 5 0xc26187890012157c0ef807329de003c0d580cd00321304091801b004500a6039805100ca06a40cc40098006156c261801909821e2403580088017001403b4009aace0014024800915e6014401b8c6f015a31f2004c0110012002c00d8026803300140b98003003204d400784c10dbe157c0d580cd29b600a4011d4d71e72009a00cc003000a0064aa080230053003c2af81df29b600741f74019800a0064011c78507d1006600788db026a00141f494ef0e3a0b9c013890880070014001804b000a0064a77802b0046001401481051582030c2df805d0546018413f89dc805353bc00280530056008c0078029004e593410c84d5026e09e4060929b293e18346b7803b00ce01e42708068805700140154023800a00ac0028003006a1b643728023000a0e5a01ac00f0052012c002805329de009c008899506fe0142011c005001e189430e80030046006c02d802880671904af7402b8046000a014c02104b1008e0028040802f008400b802b00e201d40264017812a008403d801721ba438486d90df0b1e08ac071889d010a1ec426884d311fa434ca8c8006802f008403d80230486005a011c3c70b26008403d8095006a008c01981fd0fae222c01485650e2247e4143800707e200e203dc095020e0664840907d204e19840804079804203440388079009a4202038c07121bd01e606883c700eb0084015859300461b248e8816b23a5008e0109249249a14cc0ae8023000d0136026810680e305b485a402d8296105c016402f990210a4218802e804b10ac21480248007000c0bb406d8006029a02ac00300a901ae001808a8033000c00c4013802601e2034c00301c9019e001806880cb000c0bc406380060f3a02fc01301dd016e009864a80b3000c567405380061bc2028c0030b0d013e009880a808f000c506404180062e5201fc013118100f6001893e806f000c53e4031800629e2017c003151d00b60018a8c804b000c54240138006004a011c0030db90086001807104aa00f403580591066009c0108dc9004624241428a9c8047000c0388255007a01ac02c8833004e00840008dc9261e06e4027803f29ae0a145ba4021807a000c035805900e209540258833004d00760019514802b125400285308007003ca778023003a00941e98021002a2b8cb26898f0176374c0018b7b027e588c58f8429084e04341cc84bf012d005601280210006008c00e8b7b07a604fcb118015163e0c8c305810d16b6127c1cc890911f2265403d401d8046000c010883300822dec020883300de008cb118025003a009ca6b81671211008e142806f01ae036400a800300420094007809d1bb2))) (q (ReplayFast.packedGroup 4 0xfc08d400d801e034a005c0050745002600780888003000c005800507d200340058009000e001400880012cf2197c627401180120014008803d000100460048007000a003c062864125d61c5c94d9423054a1abc2b184d504fa12f41bb8297235d0036002800b000e004432080c50bf60f1c152941304fa175c2a4800c80230014004806c8017000c00887890016008400783d2802313043c48011000e001400785c709b2002c02f80f10c1d004600280428013002400280248013001402c4007800e0014538802d18d1001e00d94ef00de001c0078009008a009a004c005009631a4018812118bd001e141828500020024003800f106600441f3883106c247c2004c0030506169c004800529fe35f40469313079a007ca7c4009804253bc0048003001e00a400c84972b5a4dbc0c184cb000e236c0ac8830803353bc008800901a2006400780230ade166c038802b02460be41f94023a9de00a40088009003202440018005001e00ac01191d7231e02240838123097a198ca7f8cb1018632bc313955323aa17fc1b791c280530024014802b801e313c48483a7004e04140da85bf05dd00a6008800f23a60fc40038f4f0271008e002800f09964b0446d812300a2018a004c019000600140078789098600242af81ab03be0334a77802900c6) (q (ReplayFast.packedGroup 2 0xfbc2c1800501d1001e037802127f2011c00d8785001e00242af81ad035653bc003862500160f4c02b84d5081e013c0199423037d002e117801b094a005c098801e80131cdc390801500120034009800b003100160028054803f0014017401985ee069a009c00f00de00443c08013001a1ce2008c6d7000e) (ReplayFast.packedGroup 0 0xc000878527f2003ca778009003a011c00387330022)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39987 : (runProg 6 (evenMask 217) (s39987,get4 s39987 0) p39987).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1_H1_R1.H4 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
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
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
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
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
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
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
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
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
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
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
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
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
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
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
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
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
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
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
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
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5895 := (m.poolC false [20] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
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
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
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
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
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
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h26 h32 h38 h68 h76 h86 h88 h90 h96 h100 h102 h104 h108 h118
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have good : Claims4 f s39987 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3589,Z6998,(R u1 Z3 1)⟩,⟨(R u86 Z902 86),Z4664,Z7722,(R u86 Z902 86)⟩,⟨Z2015,(R (R Z5419 u26 26) u90 90),Z2015,Z2015⟩,⟨(R u49 Z2713 49),Z6167,(R u49 Z2713 49),(R u49 Z2713 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3793,(R Z7155 u104 104),(R u65 Z225 65)⟩,⟨(R u86 Z1119 86),(R (R Z4821 u26 26) u90 90),(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨(R Z2157 u44 44),(R (R Z5569 u26 26) u90 90),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z2977,(R Z6323 u104 104),Z2977,Z2977⟩⟩,⟨⟨(R Z483 u26 26),(R (R Z4084 u76 76) u100 100),(R Z7336 u104 104),(R Z483 u26 26)⟩,⟨Z1403,(R Z4987 u76 76),Z1403,Z1403⟩,⟨(R u38 Z2357 38),Z5819,(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R u127 Z3163 127),Z6498,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z714,(R (R Z4402 u26 26) u90 90),(R (R Z7546 u88 88) u104 104),Z714⟩,⟨(R u38 Z1725 38),Z5166,(R u38 Z1725 38),(R u38 Z1725 38)⟩,⟨(R u113 Z2534 113),(R Z6047 u88 88),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3291 127),(R Z6643 u104 104),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3639,Z7042,(R u65 Z29 65)⟩,⟨Z961,Z4712,Z7763,Z961⟩,⟨Z2038,Z5453,Z2038,Z2038⟩,⟨(R u118 (R u86 Z2792 86) 118),Z6195,(R u118 (R u86 Z2792 86) 118),(R u118 (R u86 Z2792 86) 118)⟩⟩,⟨⟨(R u86 Z285 86),Z3854,(R Z7205 u88 88),(R u86 Z285 86)⟩,⟨(R Z1176 u88 88),Z4881,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2181,Z5595,Z2181,Z2181⟩,⟨(R Z3014 u90 90),(R Z6368 u88 88),(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4134 u26 26) u90 90),(R Z7379 u104 104),(R u79 Z551 79)⟩,⟨Z1464,(R Z5039 u76 76),Z1464,Z1464⟩,⟨Z2380,Z5835,Z2380,Z2380⟩,⟨(R u118 Z3211 118),(R Z6542 u104 104),(R u118 Z3211 118),(R u118 Z3211 118)⟩⟩,⟨⟨(R u15 Z734 15),Z4442,(R Z7612 u104 104),(R u15 Z734 15)⟩,⟨Z1791,Z5192,Z1791,Z1791⟩,⟨(R u113 Z2571 113),Z6072,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3378,Z6706,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3690,(R Z7085 u88 88),(R u65 Z66 65)⟩,⟨Z985,(R Z4745 u76 76),Z7812,Z985⟩,⟨Z2095,(R (R Z5509 u26 26) u90 90),Z2095,Z2095⟩,⟨(R u127 Z2852 127),Z6223,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u79 Z343 79),Z3882,Z7248,(R u79 Z343 79)⟩,⟨(R Z1259 u26 26),Z4902,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u108 Z2274 108),Z5692,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u127 Z3063 127),Z6406,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4184,(R Z7473 u104 104),(R u79 Z645 79)⟩,⟨Z1497,(R Z5092 u100 100),Z1497,Z1497⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5855,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3235 63),(R Z6574 u104 104),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z754 79),Z4498,Z7651,(R u79 Z754 79)⟩,⟨(R u38 Z1873 38),(R (R Z5229 u26 26) u90 90),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u113 Z2632 113),Z6103,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3452,(R Z6918 u88 88),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3738,(R Z7121 u104 104),(R u65 Z129 65)⟩,⟨(R Z1044 u22 22),Z4777,(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2130,(R (R (R Z5544 u26 26) u90 90) u100 100),Z2130,Z2130⟩,⟨(R u49 Z2920 49),(R Z6267 u104 104),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u1 Z414 1),Z4024,(R Z7277 u104 104),(R u1 Z414 1)⟩,⟨(R Z1362 u31 31),(R Z4958 u76 76),(R Z1362 u31 31),(R Z1362 u31 31)⟩,⟨Z2329,(R Z5772 u100 100),Z2329,Z2329⟩,⟨(R u108 Z3111 108),Z6456,(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨Z691,Z4354,(R (R Z7515 u88 88) u104 104),Z691⟩,⟨(R u32 Z1617 32),Z5124,(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨(R u49 Z2509 49),Z5903,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3258 127),Z6608,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z793 79),(R Z4584 u100 100),Z7689,(R u79 Z793 79)⟩,⟨(R u38 Z1926 38),(R Z5274 u100 100),(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨Z2670,Z6132,Z2670,Z2670⟩,⟨Z3501,Z6970,Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3602,(R Z7009 u104 104),(R u1 Z12 1)⟩,⟨Z922,Z4676,Z7740,Z922⟩,⟨(R Z2024 u104 104),(R (R Z5425 u26 26) u90 90),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u118 (R u113 Z2731 113) 118),Z6174,(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩⟩,⟨⟨(R u65 Z233 65),Z3800,Z7162,(R u65 Z233 65)⟩,⟨(R (R u86 Z1123 86) u88 88),(R (R Z4825 u26 26) u90 90),(R (R u86 Z1123 86) u88 88),(R (R u86 Z1123 86) u88 88)⟩,⟨(R u108 Z2166 108),(R (R Z5574 u26 26) u90 90),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R Z2989 u26 26),Z6338,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨Z503,(R Z4096 u76 76),(R Z7355 u104 104),Z503⟩,⟨(R u32 Z1413 32),(R (R Z5015 u76 76) u100 100),(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨Z2361,Z5823,Z2361,Z2361⟩,⟨Z3175,(R Z6508 u104 104),Z3175,Z3175⟩⟩,⟨⟨Z718,(R (R Z4410 u26 26) u90 90),(R Z7553 u88 88),Z718⟩,⟨(R (R Z1761 u100 100) u102 102),Z5173,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u113 Z2538 113),Z6054,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3296 127),(R Z6652 u104 104),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3647,Z7047,(R u65 Z34 65)⟩,⟨Z966,Z4720,Z7770,Z966⟩,⟨(R u38 Z2042 38),(R Z5471 u100 100),(R u38 Z2042 38),(R u38 Z2042 38)⟩,⟨Z2806,Z6200,Z2806,Z2806⟩⟩,⟨⟨Z300,Z3863,(R Z7214 u88 88),Z300⟩,⟨Z1181,Z4886,Z1181,Z1181⟩,⟨(R Z2211 u44 44),(R Z5613 u100 100),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z3018,(R (R Z6374 u88 88) u104 104),Z3018,Z3018⟩⟩,⟨⟨(R Z562 u76 76),Z4142,(R Z7400 u88 88),(R Z562 u76 76)⟩,⟨(R Z1471 u31 31),(R Z5052 u76 76),(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨Z2387,Z5839,Z2387,Z2387⟩,⟨Z3215,Z6547,Z3215,Z3215⟩⟩,⟨⟨(R u79 Z742 79),Z4456,Z7633,(R u79 Z742 79)⟩,⟨(R Z1813 u100 100),(R Z5212 u100 100),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2575 113),Z6079,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3397,Z6889,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3697,(R Z7094 u88 88),(R u65 Z71 65)⟩,⟨Z1000,(R Z4750 u76 76),(R Z7822 u104 104),Z1000⟩,⟨Z2108,(R (R Z5516 u26 26) u90 90),Z2108,Z2108⟩,⟨Z2878,(R Z6238 u88 88),Z2878,Z2878⟩⟩,⟨⟨Z353,(R Z3976 u76 76),Z7253,Z353⟩,⟨Z1277,(R Z4917 u76 76),Z1277,Z1277⟩,⟨(R u108 (R Z2291 u76 76) 108),Z5706,(R u108 (R Z2291 u76 76) 108),(R u108 (R Z2291 u76 76) 108)⟩,⟨Z3086,Z6414,Z3086,Z3086⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4198 u26 26) u90 90),(R Z7501 u88 88),(R u79 Z656 79)⟩,⟨(R u32 Z1504 32),Z5101,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5859,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3242 63),Z6580,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u15 Z759 15),(R Z4558 u100 100),(R Z7660 u104 104),(R u15 Z759 15)⟩,⟨Z1885,(R (R Z5233 u26 26) u90 90),Z1885,Z1885⟩,⟨(R u113 Z2636 113),Z6108,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3460,(R Z6925 u104 104),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R (R u68 Z188 68) u76 76),Z3756,(R Z7130 u104 104),(R (R u68 Z188 68) u76 76)⟩,⟨(R u86 Z1051 86),Z4800,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2135,(R (R (R Z5548 u26 26) u90 90) u100 100),Z2135,Z2135⟩,⟨(R u113 Z2940 113),Z6279,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u65 Z437 65),Z4036,Z7297,(R u65 Z437 65)⟩,⟨Z1371,(R Z4964 u76 76),Z1371,Z1371⟩,⟨Z2342,(R Z5777 u100 100),Z2342,Z2342⟩,⟨(R u108 Z3117 108),Z6462,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨Z696,(R (R Z4370 u26 26) u90 90),(R Z7522 u88 88),Z696⟩,⟨(R u32 (R Z1630 u31 31) 32),Z5130,(R u32 (R Z1630 u31 31) 32),(R u32 (R Z1630 u31 31) 32)⟩,⟨(R u49 Z2515 49),Z5931,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3263 127),Z6619,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4628,Z7694,(R u49 (R u1 Z830 1) 49)⟩,⟨(R u38 Z1933 38),Z5289,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨Z2682,Z6140,Z2682,Z2682⟩,⟨Z3521,(R Z6975 u104 104),Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3616,Z7015,(R u65 Z21 65)⟩,⟨Z940,Z4692,Z7747,Z940⟩,⟨Z2029,(R (R Z5429 u26 26) u90 90),Z2029,Z2029⟩,⟨(R u113 Z2739 113),(R Z6180 u88 88),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z244,Z3829,(R Z7174 u88 88),Z244⟩,⟨Z1133,(R Z4862 u100 100),Z1133,Z1133⟩,⟨Z2172,(R (R Z5579 u26 26) u90 90),Z2172,Z2172⟩,⟨Z2994,(R Z6354 u88 88),Z2994,Z2994⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R Z4106 u76 76),Z7361,(R (R Z509 u76 76) u90 90)⟩,⟨(R (R Z1442 u90 90) u96 96),(R (R Z5019 u76 76) u100 100),(R (R Z1442 u90 90) u96 96),(R (R Z1442 u90 90) u96 96)⟩,⟨(R u38 Z2365 38),Z5827,(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨Z3196,Z6522,Z3196,Z3196⟩⟩,⟨⟨Z722,(R (R Z4418 u26 26) u90 90),Z7577,Z722⟩,⟨Z1770,Z5177,Z1770,Z1770⟩,⟨(R u49 Z2544 49),Z6062,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3318,Z6663,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3661,Z7057,(R u1 Z42 1)⟩,⟨Z971,Z4732,Z7795,Z971⟩,⟨(R u38 Z2046 38),Z5486,(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨(R u127 Z2834 127),(R Z6207 u104 104),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u15 Z317 15),Z3873,Z7228,(R u15 Z317 15)⟩,⟨Z1192,Z4890,Z1192,Z1192⟩,⟨(R u108 Z2218 108),Z5630,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u127 Z3045 127),(R Z6380 u88 88),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R Z588 u44 44),Z4164,(R Z7427 u104 104),(R Z588 u44 44)⟩,⟨Z1483,Z5061,Z1483,Z1483⟩,⟨(R Z2396 u102 102),Z5845,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨(R u118 Z3220 118),Z6556,(R u118 Z3220 118),(R u118 Z3220 118)⟩⟩,⟨⟨(R u79 Z746 79),Z4464,Z7639,(R u79 Z746 79)⟩,⟨Z1819,Z5219,Z1819,Z1819⟩,⟨(R u49 Z2596 49),Z6088,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3418,Z6900,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3704,(R Z7111 u104 104),(R u1 Z104 1)⟩,⟨(R u68 Z1010 68),Z4760,Z7839,(R u68 Z1010 68)⟩,⟨Z2113,(R (R Z5520 u26 26) u90 90),Z2113,Z2113⟩,⟨(R Z2883 u54 54),Z6246,(R Z2883 u54 54),(R Z2883 u54 54)⟩⟩,⟨⟨Z377,(R (R Z3994 u26 26) u90 90),Z7262,Z377⟩,⟨(R Z1285 u90 90),(R Z4924 u76 76),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2295,(R Z5764 u100 100),Z2295,Z2295⟩,⟨(R Z3096 u44 44),(R Z6423 u104 104),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4314 u26 26) u90 90),(R (R Z7505 u88 88) u104 104),(R u79 Z660 79)⟩,⟨(R u86 Z1534 86),(R (R Z5107 u26 26) u90 90),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R Z2476 u44 44),Z5866,(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨(R u127 Z3250 127),Z6591,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z763 15),(R Z4568 u100 100),(R Z7667 u104 104),(R u15 Z763 15)⟩,⟨Z1912,Z5243,Z1912,Z1912⟩,⟨Z2656,(R Z6116 u88 88),Z2656,Z2656⟩,⟨Z3488,(R Z6951 u88 88),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R (R (R u68 Z192 68) u76 76) u100 100),Z3761,Z7136,(R (R (R u68 Z192 68) u76 76) u100 100)⟩,⟨(R u86 Z1058 86),Z4810,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2143,(R (R Z5560 u26 26) u90 90),Z2143,Z2143⟩,⟨(R u113 Z2952 113),Z6292,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z447 65),Z4048,(R Z7310 u88 88),(R u65 Z447 65)⟩,⟨Z1390,(R (R (R Z4971 u26 26) u76 76) u90 90),Z1390,Z1390⟩,⟨Z2347,(R Z5781 u100 100),Z2347,Z2347⟩,⟨(R u63 Z3127 63),Z6470,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z704,(R (R (R Z4382 u26 26) u90 90) u100 100),(R Z7527 u88 88),Z704⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5149 u100 100),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2526 113),Z6031,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3267 63),Z6628,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4638,(R Z7705 u104 104),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u38 Z1942 38),Z5303,(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨Z2691,Z6146,Z2691,Z2691⟩,⟨Z3553,Z6982,Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3620,(R Z7021 u104 104),(R u65 Z25 65)⟩,⟨Z950,Z4700,(R Z7753 u104 104),Z950⟩,⟨(R u38 Z2034 38),Z5440,(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨(R u118 Z2781 118),Z6188,(R u118 Z2781 118),(R u118 Z2781 118)⟩⟩,⟨⟨Z275,Z3842,(R Z7181 u104 104),Z275⟩,⟨Z1142,(R Z4866 u100 100),Z1142,Z1142⟩,⟨(R u108 Z2176 108),(R (R Z5583 u26 26) u90 90),(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨Z3005,(R Z6363 u88 88),Z3005,Z3005⟩⟩,⟨⟨(R u15 Z518 15),(R Z4114 u76 76),Z7367,(R u15 Z518 15)⟩,⟨(R (R (R Z1446 u76 76) u90 90) u96 96),(R Z5031 u76 76),(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R (R Z1446 u76 76) u90 90) u96 96)⟩,⟨Z2371,Z5831,Z2371,Z2371⟩,⟨(R Z3202 u54 54),Z6536,(R Z3202 u54 54),(R Z3202 u54 54)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4430 u100 100),(R Z7590 u104 104),(R u15 Z728 15)⟩,⟨Z1774,Z5186,Z1774,Z1774⟩,⟨(R u49 Z2551 49),Z6067,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3328,Z6691,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3682,Z7071,(R u68 (R u65 Z62 65) 68)⟩,⟨Z977,(R Z4738 u76 76),(R Z7802 u104 104),Z977⟩,⟨Z2050,Z5504,Z2050,Z2050⟩,⟨(R u127 Z2846 127),Z6212,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u79 Z334 79),Z3878,Z7238,(R u79 Z334 79)⟩,⟨(R Z1205 u22 22),Z4894,(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨(R u108 Z2225 108),(R Z5666 u100 100),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u127 Z3056 127),(R Z6390 u88 88),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z618,Z4176,Z7452,Z618⟩,⟨Z1493,Z5070,Z1493,Z1493⟩,⟨(R Z2400 u102 102),Z5850,(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨Z3226,Z6566,Z3226,Z3226⟩⟩,⟨⟨(R u79 Z750 79),Z4482,(R Z7645 u104 104),(R u79 Z750 79)⟩,⟨(R (R Z1840 u4 4) u44 44),(R (R Z5223 u26 26) u90 90),(R (R Z1840 u4 4) u44 44),(R (R Z1840 u4 4) u44 44)⟩,⟨(R u113 Z2621 113),Z6098,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3434,Z6907,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3719,Z7117,(R u68 (R u65 Z118 65) 68)⟩,⟨(R Z1018 u88 88),Z4765,(R Z1018 u88 88),(R Z1018 u88 88)⟩,⟨Z2121,(R (R Z5529 u26 26) u90 90),Z2121,Z2121⟩,⟨(R u118 Z2896 118),Z6255,(R u118 Z2896 118),(R u118 Z2896 118)⟩⟩,⟨⟨(R u68 Z390 68),(R Z4012 u100 100),Z7271,(R u68 Z390 68)⟩,⟨Z1343,(R Z4934 u76 76),Z1343,Z1343⟩,⟨Z2319,(R Z5768 u100 100),Z2319,Z2319⟩,⟨(R u108 Z3105 108),Z6446,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨Z683,(R Z4332 u100 100),(R Z7511 u88 88),Z683⟩,⟨(R (R Z1549 u90 90) u96 96),(R (R Z5112 u26 26) u90 90),(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨(R u108 Z2492 108),Z5879,(R u108 Z2492 108),(R u108 Z2492 108)⟩,⟨(R u127 Z3254 127),(R Z6602 u104 104),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z767 15),(R Z4576 u100 100),Z7675,(R u15 Z767 15)⟩,⟨(R Z1920 u102 102),(R Z5269 u100 100),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2666,Z6126,Z2666,Z2666⟩,⟨Z3495,(R Z6956 u88 88),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3765,Z7146,(R u1 Z201 1)⟩,⟨(R u118 (R u86 Z1109 86) 118),(R (R (R Z4816 u26 26) u90 90) u100 100),(R u118 (R u86 Z1109 86) 118),(R u118 (R u86 Z1109 86) 118)⟩,⟨Z2153,(R (R Z5564 u26 26) u90 90),Z2153,Z2153⟩,⟨(R u113 Z2958 113),Z6310,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z455,(R (R (R Z4068 u26 26) u76 76) u90 90),Z7331,Z455⟩,⟨(R u32 Z1399 32),(R (R (R Z4976 u26 26) u76 76) u90 90),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨(R u38 Z2353 38),(R Z5786 u100 100),(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨(R u127 Z3152 127),Z6490,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z709,(R (R Z4394 u26 26) u90 90),(R Z7536 u88 88),Z709⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5154 u100 100),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2530 113),Z6036,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 (R u32 Z3271 32) 63),(R Z6638 u104 104),(R u63 (R u32 Z3271 32) 63),(R u63 (R u32 Z3271 32) 63)⟩⟩,⟨⟨(R (R Z886 u22 22) u26 26),Z4652,(R Z7712 u104 104),(R (R Z886 u22 22) u26 26)⟩,⟨Z1983,Z5310,Z1983,Z1983⟩,⟨(R Z2697 u100 100),Z6156,(R Z2697 u100 100),(R Z2697 u100 100)⟩,⟨Z3561,Z6992,Z3561,Z3561⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3591,Z7000,(R u1 Z6 1)⟩,⟨(R u86 Z903 86),Z4666,Z7727,(R u86 Z903 86)⟩,⟨Z2016,(R (R (R Z5421 u26 26) u90 90) u100 100),Z2016,Z2016⟩,⟨(R u49 Z2718 49),Z6168,(R u49 Z2718 49),(R u49 Z2718 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3794,(R Z7157 u104 104),(R u65 Z226 65)⟩,⟨(R u118 (R u86 Z1120 86) 118),(R (R Z4822 u26 26) u90 90),(R u118 (R u86 Z1120 86) 118),(R u118 (R u86 Z1120 86) 118)⟩,⟨(R u108 Z2163 108),(R (R Z5570 u26 26) u90 90),(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨Z2986,Z6326,Z2986,Z2986⟩⟩,⟨⟨(R Z484 u26 26),(R Z4090 u76 76),Z7340,(R Z484 u26 26)⟩,⟨Z1404,(R Z4989 u76 76),Z1404,Z1404⟩,⟨Z2358,Z5820,Z2358,Z2358⟩,⟨(R u127 Z3164 127),Z6500,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z715,(R (R Z4404 u26 26) u90 90),(R (R Z7548 u88 88) u104 104),Z715⟩,⟨Z1736,Z5167,Z1736,Z1736⟩,⟨(R u113 Z2535 113),(R Z6048 u88 88),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3292 127),(R Z6644 u104 104),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3641,Z7043,(R u65 Z30 65)⟩,⟨Z962,Z4714,Z7765,Z962⟩,⟨Z2039,(R Z5466 u100 100),Z2039,Z2039⟩,⟨(R u118 (R u86 Z2794 86) 118),Z6196,(R u118 (R u86 Z2794 86) 118),(R u118 (R u86 Z2794 86) 118)⟩⟩,⟨⟨(R u86 Z287 86),Z3858,(R Z7207 u88 88),(R u86 Z287 86)⟩,⟨(R Z1177 u88 88),Z4882,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2182,Z5597,Z2182,Z2182⟩,⟨(R Z3015 u90 90),(R Z6370 u88 88),(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4136 u26 26) u90 90),(R Z7380 u104 104),(R u79 Z555 79)⟩,⟨Z1465,(R Z5042 u76 76),Z1465,Z1465⟩,⟨Z2381,Z5836,Z2381,Z2381⟩,⟨(R u118 Z3212 118),(R Z6543 u104 104),(R u118 Z3212 118),(R u118 Z3212 118)⟩⟩,⟨⟨(R u15 Z735 15),Z4444,(R Z7615 u104 104),(R u15 Z735 15)⟩,⟨Z1808,(R (R Z5208 u26 26) u90 90),Z1808,Z1808⟩,⟨(R u118 (R u113 Z2572 113) 118),(R Z6075 u104 104),(R u118 (R u113 Z2572 113) 118),(R u118 (R u113 Z2572 113) 118)⟩,⟨Z3392,Z6707,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3691,(R (R Z7088 u88 88) u104 104),(R u65 Z68 65)⟩,⟨Z988,(R Z4746 u76 76),Z7814,Z988⟩,⟨Z2104,(R (R (R Z5511 u26 26) u90 90) u100 100),Z2104,Z2104⟩,⟨Z2855,Z6230,Z2855,Z2855⟩⟩,⟨⟨(R u79 Z344 79),Z3885,Z7249,(R u79 Z344 79)⟩,⟨(R Z1260 u26 26),Z4903,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u108 Z2280 108),Z5693,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3068,Z6410,Z3068,Z3068⟩⟩,⟨⟨(R u79 Z646 79),Z4186,(R Z7490 u88 88),(R u79 Z646 79)⟩,⟨Z1499,Z5095,Z1499,Z1499⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5856,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3238 63),(R Z6575 u104 104),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z755 79),Z4500,(R Z7653 u104 104),(R u79 Z755 79)⟩,⟨(R u38 Z1874 38),(R (R Z5230 u26 26) u90 90),(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R u113 Z2633 113),Z6104,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3454,Z6922,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3739,Z7124,(R u65 Z130 65)⟩,⟨(R Z1045 u22 22),Z4780,(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2131,(R (R (R Z5545 u26 26) u90 90) u100 100),Z2131,Z2131⟩,⟨(R u49 Z2921 49),(R Z6268 u104 104),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u1 Z415 1),Z4026,Z7279,(R u1 Z415 1)⟩,⟨(R Z1364 u31 31),(R Z4961 u76 76),(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨Z2330,(R Z5773 u100 100),Z2330,Z2330⟩,⟨(R u108 Z3113 108),Z6458,(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨Z693,Z4360,(R Z7518 u88 88),Z693⟩,⟨(R u32 (R Z1627 u31 31) 32),Z5125,(R u32 (R Z1627 u31 31) 32),(R u32 (R Z1627 u31 31) 32)⟩,⟨(R u49 Z2510 49),Z5907,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3259 127),Z6615,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R (R Z810 u76 76) u96 96),(R Z4586 u100 100),(R Z7690 u104 104),(R (R Z810 u76 76) u96 96)⟩,⟨(R u38 Z1928 38),(R Z5275 u100 100),(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨Z2671,Z6134,Z2671,Z2671⟩,⟨Z3506,Z6971,Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3613,Z7010,(R u1 Z18 1)⟩,⟨Z934,Z4678,(R Z7741 u104 104),Z934⟩,⟨(R Z2025 u104 104),(R (R Z5426 u26 26) u90 90),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u118 (R u113 Z2732 113) 118),Z6176,(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩⟩,⟨⟨(R u65 Z237 65),Z3823,Z7167,(R u65 Z237 65)⟩,⟨Z1129,Z4835,Z1129,Z1129⟩,⟨Z2168,(R (R Z5575 u26 26) u90 90),Z2168,Z2168⟩,⟨(R Z2990 u26 26),Z6346,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R Z4098 u76 76),Z7356,(R (R Z506 u76 76) u90 90)⟩,⟨Z1414,(R (R Z5016 u76 76) u100 100),Z1414,Z1414⟩,⟨(R u38 Z2362 38),Z5824,(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨Z3177,Z6510,Z3177,Z3177⟩⟩,⟨⟨Z719,(R (R Z4412 u26 26) u90 90),(R Z7556 u88 88),Z719⟩,⟨(R Z1762 u100 100),Z5174,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2540 113),Z6056,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 Z3298 127),Z6658,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨Z35,Z3651,Z7049,Z35⟩,⟨Z967,Z4724,(R Z7776 u104 104),Z967⟩,⟨(R u38 Z2043 38),(R Z5472 u100 100),(R u38 Z2043 38),(R u38 Z2043 38)⟩,⟨(R u63 Z2814 63),Z6203,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u15 Z308 15),Z3864,(R Z7220 u104 104),(R u15 Z308 15)⟩,⟨(R u32 Z1187 32),Z4887,(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨(R Z2212 u44 44),(R Z5615 u100 100),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u63 Z3024 63),(R (R Z6375 u88 88) u104 104),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z568,(R Z4150 u100 100),(R (R Z7404 u88 88) u104 104),Z568⟩,⟨Z1478,(R Z5054 u76 76),Z1478,Z1478⟩,⟨Z2390,Z5840,Z2390,Z2390⟩,⟨(R u118 Z3217 118),Z6548,(R u118 Z3217 118),(R u118 Z3217 118)⟩⟩,⟨⟨(R u79 Z743 79),Z4458,Z7634,(R u79 Z743 79)⟩,⟨(R Z1814 u100 100),Z5215,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2576 113),Z6080,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3399,Z6890,Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z88,Z3699,Z7107,Z88⟩,⟨(R u68 Z1004 68),Z4753,(R Z7827 u104 104),(R u68 Z1004 68)⟩,⟨Z2109,(R (R Z5517 u26 26) u90 90),Z2109,Z2109⟩,⟨(R Z2880 u54 54),(R Z6240 u88 88),(R Z2880 u54 54),(R Z2880 u54 54)⟩⟩,⟨⟨Z367,Z3980,Z7254,Z367⟩,⟨Z1280,(R Z4920 u76 76),Z1280,Z1280⟩,⟨(R u108 (R (R Z2292 u76 76) u100 100) 108),(R Z5761 u100 100),(R u108 (R (R Z2292 u76 76) u100 100) 108),(R u108 (R (R Z2292 u76 76) u100 100) 108)⟩,⟨(R Z3092 u44 44),Z6416,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4200 u26 26) u90 90),(R Z7502 u88 88),(R u79 Z657 79)⟩,⟨Z1510,(R (R Z5102 u26 26) u90 90),Z1510,Z1510⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5861,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 (R Z3247 u31 31) 63),Z6587,(R u63 (R Z3247 u31 31) 63),(R u63 (R Z3247 u31 31) 63)⟩⟩,⟨⟨(R u15 Z760 15),(R Z4560 u100 100),Z7663,(R u15 Z760 15)⟩,⟨Z1891,(R (R Z5234 u26 26) u90 90),Z1891,Z1891⟩,⟨Z2645,Z6110,Z2645,Z2645⟩,⟨Z3463,(R Z6947 u88 88),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R (R (R u68 Z189 68) u76 76) u100 100),Z3758,Z7131,(R (R (R u68 Z189 68) u76 76) u100 100)⟩,⟨(R u86 Z1052 86),(R Z4803 u100 100),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2136,(R (R (R Z5549 u26 26) u90 90) u100 100),Z2136,Z2136⟩,⟨(R u113 Z2943 113),Z6280,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u65 Z440 65),Z4038,(R Z7307 u88 88),(R u65 Z440 65)⟩,⟨Z1381,(R Z4965 u76 76),Z1381,Z1381⟩,⟨Z2343,(R Z5778 u100 100),Z2343,Z2343⟩,⟨Z3119,Z6464,Z3119,Z3119⟩⟩,⟨⟨Z697,(R (R Z4372 u26 26) u90 90),(R Z7523 u88 88),Z697⟩,⟨(R u32 (R Z1631 u31 31) 32),Z5131,(R u32 (R Z1631 u31 31) 32),(R u32 (R Z1631 u31 31) 32)⟩,⟨(R u49 Z2518 49),Z5943,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3264,Z6620,Z3264,Z3264⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4632,Z7696,(R u49 (R u1 Z831 1) 49)⟩,⟨(R u38 Z1935 38),Z5295,(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨Z2684,(R Z6142 u104 104),Z2684,Z2684⟩,⟨Z3536,Z6978,Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3617,(R Z7016 u104 104),(R u65 Z22 65)⟩,⟨Z941,Z4694,(R Z7748 u104 104),Z941⟩,⟨(R u38 Z2031 38),(R (R Z5430 u26 26) u90 90),(R u38 Z2031 38),(R u38 Z2031 38)⟩,⟨(R u113 Z2743 113),Z6182,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z247,Z3830,Z7176,Z247⟩,⟨Z1135,(R Z4863 u100 100),Z1135,Z1135⟩,⟨(R u108 Z2173 108),(R (R Z5580 u26 26) u90 90),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z2997,(R Z6356 u88 88),Z2997,Z2997⟩⟩,⟨⟨(R Z510 u90 90),(R Z4108 u76 76),Z7362,(R Z510 u90 90)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R Z5020 u76 76) u100 100),(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R (R Z1443 u76 76) u90 90) u96 96)⟩,⟨(R u38 Z2366 38),Z5828,(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨(R Z3198 u54 54),Z6530,(R Z3198 u54 54),(R Z3198 u54 54)⟩⟩,⟨⟨Z723,(R (R Z4420 u26 26) u90 90),Z7578,Z723⟩,⟨Z1771,Z5178,Z1771,Z1771⟩,⟨(R u49 Z2545 49),Z6063,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3320,Z6670,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3665,Z7058,(R u1 Z43 1)⟩,⟨Z972,(R Z4733 u76 76),(R Z7797 u104 104),Z972⟩,⟨Z2047,Z5491,Z2047,Z2047⟩,⟨(R u127 Z2837 127),(R Z6208 u104 104),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u15 Z320 15),Z3874,Z7229,(R u15 Z320 15)⟩,⟨(R u32 Z1199 32),Z4891,(R u32 Z1199 32),(R u32 Z1199 32)⟩,⟨(R u108 Z2219 108),Z5634,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u127 Z3049 127),(R Z6386 u88 88),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R (R Z589 u4 4) u44 44),Z4168,(R Z7437 u104 104),(R (R Z589 u4 4) u44 44)⟩,⟨Z1490,(R Z5063 u100 100),Z1490,Z1490⟩,⟨Z2397,Z5846,Z2397,Z2397⟩,⟨(R u118 Z3221 118),Z6558,(R u118 Z3221 118),(R u118 Z3221 118)⟩⟩,⟨⟨(R u79 Z747 79),Z4466,Z7640,(R u79 Z747 79)⟩,⟨Z1821,Z5220,Z1821,Z1821⟩,⟨(R u49 Z2597 49),Z6090,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3420,(R Z6903 u88 88),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3706,Z7112,(R u68 (R u65 Z115 65) 68)⟩,⟨Z1011,Z4761,Z7841,Z1011⟩,⟨Z2115,(R (R (R Z5522 u26 26) u90 90) u100 100),Z2115,Z2115⟩,⟨Z2884,Z6248,Z2884,Z2884⟩⟩,⟨⟨(R Z378 u4 4),(R (R Z3996 u26 26) u90 90),(R Z7265 u104 104),(R Z378 u4 4)⟩,⟨(R Z1286 u90 90),(R (R Z4927 u76 76) u100 100),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2300,(R Z5765 u100 100),Z2300,Z2300⟩,⟨(R Z3097 u44 44),Z6426,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨Z671,(R (R Z4316 u26 26) u90 90),(R Z7506 u88 88),Z671⟩,⟨(R u86 Z1535 86),(R (R Z5108 u26 26) u90 90),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R Z2477 u44 44),Z5869,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u127 Z3251 127),Z6598,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u32 (R u15 Z764 15) 32),(R Z4570 u100 100),(R Z7669 u104 104),(R u32 (R u15 Z764 15) 32)⟩,⟨Z1913,Z5244,Z1913,Z1913⟩,⟨Z2657,Z6118,Z2657,Z2657⟩,⟨Z3489,(R (R Z6952 u88 88) u104 104),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R (R (R u68 Z193 68) u76 76) u100 100),Z3762,(R Z7138 u104 104),(R (R (R u68 Z193 68) u76 76) u100 100)⟩,⟨Z1063,Z4812,Z1063,Z1063⟩,⟨Z2144,(R (R Z5561 u26 26) u90 90),Z2144,Z2144⟩,⟨(R u113 Z2953 113),(R Z6294 u88 88),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4062 u76 76),(R (R Z7313 u88 88) u104 104),(R u65 Z449 65)⟩,⟨Z1392,(R (R (R Z4972 u26 26) u76 76) u90 90),Z1392,Z1392⟩,⟨Z2348,(R Z5783 u100 100),Z2348,Z2348⟩,⟨(R u63 Z3128 63),Z6472,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z706,(R (R (R Z4384 u26 26) u90 90) u100 100),(R Z7528 u88 88),Z706⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5150 u100 100),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2527 113),Z6032,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 (R u32 Z3268 32) 63),(R Z6630 u104 104),(R u63 (R u32 Z3268 32) 63),(R u63 (R u32 Z3268 32) 63)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4640,Z7708,(R u113 (R u65 Z857 65) 113)⟩,⟨(R (R u38 Z1950 38) u54 54),Z5307,(R (R u38 Z1950 38) u54 54),(R (R u38 Z1950 38) u54 54)⟩,⟨(R Z2694 u100 100),Z6147,(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3555,(R Z6985 u104 104),Z3555,Z3555⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3632,Z7024,(R u65 Z26 65)⟩,⟨Z951,Z4704,Z7755,Z951⟩,⟨Z2035,Z5442,Z2035,Z2035⟩,⟨(R u118 (R u86 Z2783 86) 118),Z6190,(R u118 (R u86 Z2783 86) 118),(R u118 (R u86 Z2783 86) 118)⟩⟩,⟨⟨(R u86 Z276 86),Z3847,Z7185,(R u86 Z276 86)⟩,⟨(R Z1153 u31 31),Z4876,(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨(R u108 Z2177 108),(R (R Z5584 u26 26) u90 90),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3008,(R Z6364 u88 88),Z3008,Z3008⟩⟩,⟨⟨(R u15 Z519 15),(R Z4116 u76 76),(R Z7370 u104 104),(R u15 Z519 15)⟩,⟨Z1447,(R Z5032 u76 76),Z1447,Z1447⟩,⟨Z2375,Z5832,Z2375,Z2375⟩,⟨(R Z3203 u54 54),Z6538,(R Z3203 u54 54),(R Z3203 u54 54)⟩⟩,⟨⟨(R u15 Z730 15),(R Z4432 u100 100),Z7596,(R u15 Z730 15)⟩,⟨Z1786,Z5187,Z1786,Z1786⟩,⟨(R u118 (R u113 Z2568 113) 118),Z6068,(R u118 (R u113 Z2568 113) 118),(R u118 (R u113 Z2568 113) 118)⟩,⟨Z3335,Z6692,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3683,Z7081,(R u68 (R u65 Z63 65) 68)⟩,⟨Z979,(R (R Z4741 u76 76) u100 100),Z7804,Z979⟩,⟨Z2055,Z5505,Z2055,Z2055⟩,⟨(R u127 Z2847 127),Z6219,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u79 Z335 79),Z3879,Z7240,(R u79 Z335 79)⟩,⟨Z1235,Z4895,Z1235,Z1235⟩,⟨Z2241,(R Z5668 u100 100),Z2241,Z2241⟩,⟨(R u127 Z3057 127),(R Z6398 u88 88),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4178,(R Z7454 u104 104),(R u15 Z621 15)⟩,⟨Z1494,Z5072,Z1494,Z1494⟩,⟨Z2401,Z5851,Z2401,Z2401⟩,⟨(R u63 Z3232 63),Z6567,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z751 79),Z4484,Z7646,(R u79 Z751 79)⟩,⟨(R (R Z1843 u4 4) u44 44),(R (R (R Z5225 u26 26) u90 90) u100 100),(R (R Z1843 u4 4) u44 44),(R (R Z1843 u4 4) u44 44)⟩,⟨(R u113 Z2622 113),Z6099,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3437,Z6909,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3733,Z7118,(R u65 Z126 65)⟩,⟨Z1023,Z4769,Z1023,Z1023⟩,⟨Z2122,(R (R Z5530 u26 26) u90 90),Z2122,Z2122⟩,⟨(R (R Z2910 u88 88) u104 104),Z6256,(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z4018,(R Z7272 u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨Z1350,(R Z4935 u76 76),Z1350,Z1350⟩,⟨Z2326,(R Z5769 u100 100),Z2326,Z2326⟩,⟨(R u108 Z3107 108),Z6450,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨Z688,Z4340,(R Z7512 u88 88),Z688⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5113 u26 26) u90 90),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u108 Z2493 108),Z5883,(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨(R u127 Z3255 127),(R Z6603 u104 104),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u32 (R u15 Z768 15) 32),(R Z4578 u100 100),Z7677,(R u32 (R u15 Z768 15) 32)⟩,⟨(R Z1922 u102 102),(R Z5270 u100 100),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2667,Z6127,Z2667,Z2667⟩,⟨Z3496,(R Z6958 u88 88),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3767,Z7151,(R u1 Z206 1)⟩,⟨(R u86 Z1110 86),(R (R Z4818 u26 26) u90 90),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z2154,(R (R Z5565 u26 26) u90 90),Z2154,Z2154⟩,⟨Z2961,Z6311,Z2961,Z2961⟩⟩,⟨⟨Z459,(R Z4070 u76 76),Z7332,Z459⟩,⟨(R u32 Z1400 32),(R (R (R Z4977 u26 26) u76 76) u90 90),(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨Z2354,(R Z5787 u100 100),Z2354,Z2354⟩,⟨(R u127 Z3153 127),Z6492,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z710,(R (R Z4396 u26 26) u90 90),(R (R Z7539 u88 88) u104 104),Z710⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5155 u100 100),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2531 113),Z6040,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3272 63),(R Z6639 u104 104),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R Z887 u22 22),Z4656,(R Z7714 u104 104),(R Z887 u22 22)⟩,⟨Z1998,Z5311,Z1998,Z1998⟩,⟨(R Z2698 u100 100),Z6158,(R Z2698 u100 100),(R Z2698 u100 100)⟩,⟨Z3572,Z6993,Z3572,Z3572⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3595,(R Z7002 u104 104),(R u1 Z7 1)⟩,⟨(R Z914 u90 90),Z4668,Z7733,(R Z914 u90 90)⟩,⟨Z2019,(R (R Z5423 u26 26) u90 90),Z2019,Z2019⟩,⟨(R u49 Z2719 49),Z6170,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3797,Z7159,(R u65 Z227 65)⟩,⟨(R u118 (R u86 Z1121 86) 118),(R (R Z4823 u26 26) u90 90),(R u118 (R u86 Z1121 86) 118),(R u118 (R u86 Z1121 86) 118)⟩,⟨(R u108 Z2164 108),(R (R Z5571 u26 26) u90 90),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R Z2987 u26 26),Z6334,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R Z485 u26 26),(R Z4092 u76 76),(R Z7346 u104 104),(R Z485 u26 26)⟩,⟨(R u32 Z1411 32),(R (R Z5013 u76 76) u100 100),(R u32 Z1411 32),(R u32 Z1411 32)⟩,⟨(R u38 Z2359 38),Z5821,(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨(R u127 Z3165 127),(R Z6506 u104 104),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z716,(R (R Z4406 u26 26) u90 90),(R (R Z7549 u88 88) u104 104),Z716⟩,⟨(R (R Z1759 u100 100) u102 102),Z5169,(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u113 Z2536 113),Z6050,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3293 127),(R Z6650 u104 104),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3642,Z7045,(R u65 Z31 65)⟩,⟨Z964,Z4716,Z7767,Z964⟩,⟨Z2040,(R Z5469 u100 100),Z2040,Z2040⟩,⟨(R u118 (R u86 Z2797 86) 118),Z6198,(R u118 (R u86 Z2797 86) 118),(R u118 (R u86 Z2797 86) 118)⟩⟩,⟨⟨(R u86 Z290 86),Z3860,(R (R Z7208 u88 88) u104 104),(R u86 Z290 86)⟩,⟨(R Z1179 u88 88),Z4883,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2187,(R Z5610 u100 100),Z2187,Z2187⟩,⟨(R Z3016 u90 90),(R Z6371 u88 88),(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R u79 Z556 79),Z4138,(R Z7382 u104 104),(R u79 Z556 79)⟩,⟨(R Z1468 u31 31),(R Z5044 u76 76),(R Z1468 u31 31),(R Z1468 u31 31)⟩,⟨Z2384,Z5837,Z2384,Z2384⟩,⟨Z3213,(R Z6544 u104 104),Z3213,Z3213⟩⟩,⟨⟨(R u15 Z737 15),Z4452,(R Z7617 u104 104),(R u15 Z737 15)⟩,⟨Z1809,Z5209,Z1809,Z1809⟩,⟨(R u118 (R u113 Z2573 113) 118),(R Z6076 u104 104),(R u118 (R u113 Z2573 113) 118),(R u118 (R u113 Z2573 113) 118)⟩,⟨Z3393,Z6884,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3694,(R Z7089 u88 88),(R u65 Z69 65)⟩,⟨Z998,(R Z4747 u76 76),(R Z7819 u104 104),Z998⟩,⟨Z2105,(R (R Z5513 u26 26) u90 90),Z2105,Z2105⟩,⟨Z2859,Z6231,Z2859,Z2859⟩⟩,⟨⟨(R u79 Z346 79),Z3886,(R Z7250 u104 104),(R u79 Z346 79)⟩,⟨Z1273,(R (R (R Z4907 u26 26) u76 76) u90 90),Z1273,Z1273⟩,⟨(R u108 (R Z2289 u100 100) 108),Z5703,(R u108 (R Z2289 u100 100) 108),(R u108 (R Z2289 u100 100) 108)⟩,⟨Z3071,Z6411,Z3071,Z3071⟩⟩,⟨⟨(R u79 Z647 79),Z4188,(R (R Z7494 u88 88) u104 104),(R u79 Z647 79)⟩,⟨Z1500,Z5098,Z1500,Z1500⟩,⟨(R u127 (R u79 Z2437 79) 127),Z5857,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3239 63),(R Z6576 u104 104),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z757 79),Z4502,Z7654,(R u79 Z757 79)⟩,⟨(R u38 Z1879 38),(R (R Z5231 u26 26) u90 90),(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R u113 Z2634 113),Z6106,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3456,Z6923,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3741,Z7125,(R u68 Z173 68)⟩,⟨(R Z1046 u22 22),Z4781,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2133,(R (R (R Z5546 u26 26) u90 90) u100 100),Z2133,Z2133⟩,⟨(R u49 Z2930 49),Z6270,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u1 Z426 1),Z4032,Z7280,(R u1 Z426 1)⟩,⟨(R Z1366 u31 31),(R Z4962 u76 76),(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨Z2331,(R Z5774 u100 100),Z2331,Z2331⟩,⟨(R u108 Z3114 108),Z6459,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨Z694,Z4364,(R Z7519 u88 88),Z694⟩,⟨(R u32 (R Z1628 u31 31) 32),Z5126,(R u32 (R Z1628 u31 31) 32),(R u32 (R Z1628 u31 31) 32)⟩,⟨(R u49 Z2511 49),Z5911,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3260 127),Z6616,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4588 u100 100),Z7691,(R u49 (R u1 Z821 1) 49)⟩,⟨(R u38 Z1929 38),(R Z5276 u100 100),(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨Z2678,Z6136,Z2678,Z2678⟩,⟨Z3517,Z6972,Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3614,Z7012,(R u65 Z19 65)⟩,⟨Z935,Z4680,Z7744,Z935⟩,⟨(R Z2027 u104 104),(R (R Z5427 u26 26) u90 90),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u118 (R u113 Z2733 113) 118),(R Z6178 u88 88),(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩⟩,⟨⟨(R u65 Z238 65),Z3826,Z7169,(R u65 Z238 65)⟩,⟨Z1130,(R Z4860 u100 100),Z1130,Z1130⟩,⟨Z2169,(R (R Z5577 u26 26) u90 90),Z2169,Z2169⟩,⟨(R Z2991 u26 26),(R Z6350 u88 88),(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R Z507 u76 76),(R Z4100 u76 76),Z7358,(R Z507 u76 76)⟩,⟨Z1429,(R (R Z5017 u76 76) u100 100),Z1429,Z1429⟩,⟨(R u38 Z2363 38),Z5825,(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨Z3184,Z6518,Z3184,Z3184⟩⟩,⟨⟨Z720,(R (R Z4414 u26 26) u90 90),(R Z7563 u88 88),Z720⟩,⟨(R Z1763 u102 102),Z5175,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2541,Z6058,Z2541,Z2541⟩,⟨(R Z3316 u96 96),Z6659,(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3654,Z7050,(R u1 Z40 1)⟩,⟨Z969,Z4726,(R Z7778 u104 104),Z969⟩,⟨(R u38 Z2044 38),Z5484,(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨(R u63 Z2815 63),Z6204,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u15 Z309 15),Z3866,Z7226,(R u15 Z309 15)⟩,⟨(R u32 Z1190 32),Z4888,(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨(R Z2214 u44 44),(R Z5616 u100 100),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u63 Z3025 63),(R Z6378 u88 88),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R Z586 u4 4),(R Z4152 u100 100),Z7412,(R Z586 u4 4)⟩,⟨Z1479,Z5058,Z1479,Z1479⟩,⟨Z2393,Z5843,Z2393,Z2393⟩,⟨(R u118 Z3218 118),Z6554,(R u118 Z3218 118),(R u118 Z3218 118)⟩⟩,⟨⟨(R u79 Z744 79),Z4460,Z7635,(R u79 Z744 79)⟩,⟨(R Z1815 u100 100),Z5216,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2577 113),Z6086,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3412,Z6891,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3701,Z7108,(R u1 Z100 1)⟩,⟨Z1005,(R (R Z4754 u26 26) u90 90),(R Z7829 u104 104),Z1005⟩,⟨Z2110,(R (R Z5518 u26 26) u90 90),Z2110,Z2110⟩,⟨(R Z2881 u54 54),Z6242,(R Z2881 u54 54),(R Z2881 u54 54)⟩⟩,⟨⟨Z369,Z3984,Z7256,Z369⟩,⟨(R Z1282 u90 90),(R Z4922 u76 76),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u108 (R (R Z2293 u76 76) u100 100) 108),(R Z5762 u100 100),(R u108 (R (R Z2293 u76 76) u100 100) 108),(R u108 (R (R Z2293 u76 76) u100 100) 108)⟩,⟨(R Z3094 u44 44),Z6420,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4216 u100 100),(R Z7503 u88 88),(R u79 Z658 79)⟩,⟨(R u32 Z1516 32),(R (R Z5103 u26 26) u90 90),(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨Z2454,Z5863,Z2454,Z2454⟩,⟨(R u127 Z3248 127),Z6588,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u32 (R u15 Z761 15) 32),(R Z4562 u100 100),Z7664,(R u32 (R u15 Z761 15) 32)⟩,⟨Z1897,(R Z5237 u100 100),Z1897,Z1897⟩,⟨Z2647,Z6112,Z2647,Z2647⟩,⟨Z3465,(R Z6948 u88 88),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R (R u68 Z190 68) u100 100),Z3759,Z7133,(R (R u68 Z190 68) u100 100)⟩,⟨(R u86 Z1053 86),Z4806,(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2141,(R (R (R Z5550 u26 26) u90 90) u100 100),Z2141,Z2141⟩,⟨(R u113 Z2946 113),Z6282,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u65 Z441 65),Z4040,(R Z7308 u88 88),(R u65 Z441 65)⟩,⟨Z1388,(R (R (R Z4966 u26 26) u76 76) u90 90),Z1388,Z1388⟩,⟨Z2344,(R Z5779 u100 100),Z2344,Z2344⟩,⟨Z3124,(R Z6466 u104 104),Z3124,Z3124⟩⟩,⟨⟨Z702,(R (R Z4374 u26 26) u90 90),(R (R Z7524 u88 88) u104 104),Z702⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5132,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2524 49),Z5951,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3265 63),Z6626,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z4634,(R Z7698 u104 104),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u38 Z1937 38),Z5299,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨Z2686,(R Z6143 u104 104),Z2686,Z2686⟩,⟨Z3547,Z6979,Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3618,(R Z7018 u104 104),(R u65 Z23 65)⟩,⟨Z948,Z4696,(R Z7750 u104 104),Z948⟩,⟨(R u38 Z2032 38),Z5431,(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨(R u113 Z2744 113),Z6184,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u38 Z262 38),Z3831,Z7178,(R u38 Z262 38)⟩,⟨Z1136,(R Z4864 u100 100),Z1136,Z1136⟩,⟨(R u108 Z2174 108),(R (R Z5581 u26 26) u90 90),(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨Z3002,(R Z6358 u88 88),Z3002,Z3002⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R Z4110 u76 76),(R Z7363 u104 104),(R (R Z511 u76 76) u90 90)⟩,⟨(R (R Z1444 u76 76) u90 90),(R Z5029 u76 76),(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨Z2367,Z5829,Z2367,Z2367⟩,⟨Z3200,Z6534,Z3200,Z3200⟩⟩,⟨⟨(R u15 Z726 15),Z4422,Z7587,(R u15 Z726 15)⟩,⟨Z1772,Z5180,Z1772,Z1772⟩,⟨(R u49 Z2549 49),Z6064,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3324,Z6671,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3672,Z7062,(R u1 Z44 1)⟩,⟨Z974,(R Z4736 u76 76),(R Z7799 u104 104),Z974⟩,⟨Z2048,Z5501,Z2048,Z2048⟩,⟨(R u127 Z2840 127),Z6210,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u79 Z328 79),Z3875,(R Z7231 u104 104),(R u79 Z328 79)⟩,⟨(R u32 Z1200 32),Z4892,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R u108 Z2223 108),Z5648,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u127 Z3050 127),(R Z6387 u88 88),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R (R Z590 u4 4) u44 44),Z4170,Z7444,(R (R Z590 u4 4) u44 44)⟩,⟨Z1491,Z5066,Z1491,Z1491⟩,⟨(R Z2398 u102 102),Z5847,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨Z3222,Z6559,Z3222,Z3222⟩⟩,⟨⟨(R u79 Z748 79),Z4468,Z7643,(R u79 Z748 79)⟩,⟨Z1824,Z5221,Z1824,Z1824⟩,⟨(R u49 Z2598 49),Z6091,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3432,Z6905,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3713,Z7114,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1012 68),Z4762,Z7850,(R u68 Z1012 68)⟩,⟨Z2116,(R (R Z5525 u26 26) u90 90),Z2116,Z2116⟩,⟨(R Z2885 u54 54),Z6250,(R Z2885 u54 54),(R Z2885 u54 54)⟩⟩,⟨⟨(R Z379 u4 4),Z4000,Z7268,(R Z379 u4 4)⟩,⟨Z1287,(R Z4929 u76 76),Z1287,Z1287⟩,⟨Z2312,(R Z5766 u100 100),Z2312,Z2312⟩,⟨Z3099,Z6434,Z3099,Z3099⟩⟩,⟨⟨Z676,Z4320,(R Z7508 u88 88),Z676⟩,⟨Z1536,(R (R Z5110 u26 26) u90 90),Z1536,Z1536⟩,⟨Z2478,Z5870,Z2478,Z2478⟩,⟨(R u127 Z3252 127),Z6599,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z765 15),(R Z4572 u100 100),(R Z7670 u104 104),(R u15 Z765 15)⟩,⟨(R Z1918 u102 102),Z5245,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2664,Z6120,Z2664,Z2664⟩,⟨Z3491,(R Z6953 u88 88),Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z194,Z3763,Z7144,Z194⟩,⟨Z1075,(R (R Z4813 u26 26) u90 90),Z1075,Z1075⟩,⟨Z2145,(R (R Z5562 u26 26) u90 90),Z2145,Z2145⟩,⟨(R u113 Z2955 113),Z6302,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4064 u76 76),(R Z7317 u88 88),(R u65 Z450 65)⟩,⟨Z1393,(R (R (R Z4973 u26 26) u76 76) u90 90),Z1393,Z1393⟩,⟨(R u38 Z2350 38),(R Z5784 u100 100),(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R u63 Z3140 63),Z6478,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z707,(R (R Z4390 u26 26) u90 90),(R Z7530 u88 88),Z707⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5151 u100 100),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2528 113),Z6034,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3269 63),(R Z6631 u104 104),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z864,Z4644,Z7709,Z864⟩,⟨Z1977,Z5308,Z1977,Z1977⟩,⟨Z2695,Z6148,Z2695,Z2695⟩,⟨Z3557,Z6989,Z3557,Z3557⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3633,Z7031,(R u65 Z27 65)⟩,⟨Z952,Z4708,Z7756,Z952⟩,⟨Z2036,Z5447,Z2036,Z2036⟩,⟨(R u118 (R u86 Z2788 86) 118),Z6192,(R u118 (R u86 Z2788 86) 118),(R u118 (R u86 Z2788 86) 118)⟩⟩,⟨⟨(R u86 Z281 86),Z3848,(R Z7203 u88 88),(R u86 Z281 86)⟩,⟨Z1168,Z4877,Z1168,Z1168⟩,⟨(R u108 Z2178 108),(R (R Z5585 u26 26) u90 90),(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨Z3012,(R Z6366 u88 88),Z3012,Z3012⟩⟩,⟨⟨(R u15 Z531 15),(R Z4118 u76 76),Z7374,(R u15 Z531 15)⟩,⟨Z1452,(R Z5033 u76 76),Z1452,Z1452⟩,⟨Z2377,Z5833,Z2377,Z2377⟩,⟨(R u118 Z3208 118),Z6539,(R u118 Z3208 118),(R u118 Z3208 118)⟩⟩,⟨⟨(R u15 Z731 15),Z4438,(R Z7598 u104 104),(R u15 Z731 15)⟩,⟨Z1788,Z5188,Z1788,Z1788⟩,⟨(R u113 Z2569 113),Z6070,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3373,Z6698,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3684,(R Z7083 u88 88),(R u68 (R u65 Z64 65) 68)⟩,⟨Z981,(R Z4743 u76 76),Z7805,Z981⟩,⟨Z2083,Z5507,Z2083,Z2083⟩,⟨(R u127 Z2849 127),Z6220,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u79 Z340 79),Z3880,(R Z7241 u104 104),(R u79 Z340 79)⟩,⟨Z1248,Z4896,Z1248,Z1248⟩,⟨(R u108 Z2269 108),Z5689,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u127 Z3061 127),(R Z6400 u88 88),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4180,(R Z7470 u104 104),(R u15 Z622 15)⟩,⟨Z1495,(R (R Z5088 u26 26) u90 90),Z1495,Z1495⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5853,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3233 63),Z6568,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z752 79),Z4492,Z7648,(R u79 Z752 79)⟩,⟨(R (R Z1844 u4 4) u44 44),(R (R Z5227 u26 26) u90 90),(R (R Z1844 u4 4) u44 44),(R (R Z1844 u4 4) u44 44)⟩,⟨(R u113 Z2623 113),Z6100,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3439,(R Z6910 u104 104),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3735,Z7119,(R u65 Z127 65)⟩,⟨Z1037,(R (R Z4770 u26 26) u90 90),Z1037,Z1037⟩,⟨Z2125,(R (R Z5531 u26 26) u90 90),Z2125,Z2125⟩,⟨Z2912,Z6260,Z2912,Z2912⟩⟩,⟨⟨Z406,Z4020,(R Z7274 u104 104),Z406⟩,⟨Z1355,(R Z4936 u76 76),Z1355,Z1355⟩,⟨Z2327,(R Z5770 u100 100),Z2327,Z2327⟩,⟨Z3108,Z6454,Z3108,Z3108⟩⟩,⟨⟨Z689,Z4344,(R Z7513 u88 88),Z689⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5114 u26 26) u90 90),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u108 Z2499 108),Z5887,(R u108 Z2499 108),(R u108 Z2499 108)⟩,⟨(R u127 Z3256 127),(R Z6604 u104 104),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z786 79),(R Z4580 u100 100),Z7684,(R u79 Z786 79)⟩,⟨Z1923,(R Z5272 u100 100),Z1923,Z1923⟩,⟨Z2668,Z6130,Z2668,Z2668⟩,⟨Z3498,Z6961,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3773,(R Z7152 u104 104),(R u1 Z213 1)⟩,⟨(R u118 (R u86 Z1111 86) 118),(R (R Z4819 u26 26) u90 90),(R u118 (R u86 Z1111 86) 118),(R u118 (R u86 Z1111 86) 118)⟩,⟨Z2155,(R (R Z5566 u26 26) u90 90),Z2155,Z2155⟩,⟨Z2965,Z6316,Z2965,Z2965⟩⟩,⟨⟨Z472,(R Z4072 u76 76),Z7333,Z472⟩,⟨(R u32 Z1401 32),(R (R (R Z4978 u26 26) u76 76) u90 90),(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨Z2355,Z5817,Z2355,Z2355⟩,⟨(R u127 Z3154 127),Z6494,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z712,(R (R Z4398 u26 26) u90 90),(R Z7540 u88 88),Z712⟩,⟨Z1712,(R Z5156 u100 100),Z1712,Z1712⟩,⟨(R u113 Z2532 113),Z6042,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 (R u32 Z3273 32) 63),(R Z6640 u104 104),(R u63 (R u32 Z3273 32) 63),(R u63 (R u32 Z3273 32) 63)⟩⟩,⟨⟨(R Z888 u26 26),Z4658,(R Z7715 u104 104),(R Z888 u26 26)⟩,⟨Z2001,Z5312,Z2001,Z2001⟩,⟨(R Z2699 u100 100),Z6159,(R Z2699 u100 100),(R Z2699 u100 100)⟩,⟨Z3575,(R Z6994 u104 104),Z3575,Z3575⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3596,Z7008,(R u1 Z9 1)⟩,⟨Z917,Z4672,(R Z7734 u104 104),Z917⟩,⟨Z2022,(R (R Z5424 u26 26) u90 90),Z2022,Z2022⟩,⟨(R u118 (R u113 Z2727 113) 118),Z6172,(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩⟩,⟨⟨(R u65 Z232 65),Z3799,Z7160,(R u65 Z232 65)⟩,⟨(R u118 (R u86 Z1122 86) 118),(R (R Z4824 u26 26) u90 90),(R u118 (R u86 Z1122 86) 118),(R u118 (R u86 Z1122 86) 118)⟩,⟨(R u108 Z2165 108),(R (R Z5573 u26 26) u90 90),(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R Z2988 u26 26),Z6335,(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨Z492,(R Z4094 u76 76),Z7354,Z492⟩,⟨(R u32 Z1412 32),(R (R Z5014 u76 76) u100 100),(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨Z2360,Z5822,Z2360,Z2360⟩,⟨(R u127 Z3166 127),(R Z6507 u104 104),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z717,(R (R Z4408 u26 26) u90 90),(R (R Z7551 u88 88) u104 104),Z717⟩,⟨(R (R Z1760 u100 100) u102 102),Z5170,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u113 Z2537 113),Z6052,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3295 127),(R Z6651 u104 104),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3644,(R Z7046 u104 104),(R u65 Z32 65)⟩,⟨Z965,Z4718,(R Z7769 u104 104),Z965⟩,⟨(R u38 Z2041 38),(R Z5470 u100 100),(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨(R u118 (R Z2800 u102 102) 118),Z6199,(R u118 (R Z2800 u102 102) 118),(R u118 (R Z2800 u102 102) 118)⟩⟩,⟨⟨(R Z295 u102 102),Z3861,(R Z7212 u88 88),(R Z295 u102 102)⟩,⟨(R Z1180 u88 88),Z4885,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2189,(R Z5611 u100 100),Z2189,Z2189⟩,⟨(R Z3017 u90 90),(R Z6372 u88 88),(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨(R u79 Z557 79),Z4140,Z7387,(R u79 Z557 79)⟩,⟨(R Z1469 u31 31),(R Z5051 u76 76),(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨Z2386,Z5838,Z2386,Z2386⟩,⟨(R u118 Z3214 118),Z6546,(R u118 Z3214 118),(R u118 Z3214 118)⟩⟩,⟨⟨(R (R u15 Z741 15) u31 31),Z4454,Z7631,(R (R u15 Z741 15) u31 31)⟩,⟨(R Z1812 u100 100),Z5210,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u118 (R u113 Z2574 113) 118),Z6078,(R u118 (R u113 Z2574 113) 118),(R u118 (R u113 Z2574 113) 118)⟩,⟨Z3395,(R Z6887 u88 88),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3696,(R Z7091 u88 88),(R u65 Z70 65)⟩,⟨(R u68 Z999 68),(R Z4749 u76 76),(R Z7820 u104 104),(R u68 Z999 68)⟩,⟨Z2107,(R (R Z5514 u26 26) u90 90),Z2107,Z2107⟩,⟨Z2877,Z6232,Z2877,Z2877⟩⟩,⟨⟨Z349,(R Z3974 u76 76),Z7251,Z349⟩,⟨Z1274,(R (R Z4911 u76 76) u100 100),Z1274,Z1274⟩,⟨(R u108 (R (R Z2290 u76 76) u100 100) 108),Z5704,(R u108 (R (R Z2290 u76 76) u100 100) 108),(R u108 (R (R Z2290 u76 76) u100 100) 108)⟩,⟨Z3073,Z6412,Z3073,Z3073⟩⟩,⟨⟨(R u79 Z648 79),Z4194,(R Z7500 u88 88),(R u79 Z648 79)⟩,⟨(R u32 Z1503 32),Z5099,(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5858,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3241 63),Z6579,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z758,Z4512,Z7657,Z758⟩,⟨(R u38 Z1880 38),(R (R Z5232 u26 26) u90 90),(R u38 Z1880 38),(R u38 Z1880 38)⟩,⟨(R u113 Z2635 113),Z6107,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3458,Z6924,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u68 Z179 68),Z3749,Z7127,(R u68 Z179 68)⟩,⟨(R Z1048 u22 22),(R (R Z4799 u26 26) u90 90),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2134,(R (R (R Z5547 u26 26) u90 90) u100 100),Z2134,Z2134⟩,⟨(R u49 Z2932 49),Z6272,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z434 65),Z4034,Z7291,(R u65 Z434 65)⟩,⟨Z1369,(R Z4963 u76 76),Z1369,Z1369⟩,⟨Z2338,(R Z5775 u100 100),Z2338,Z2338⟩,⟨(R u108 Z3116 108),Z6460,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨Z695,Z4368,(R Z7521 u88 88),Z695⟩,⟨(R u32 (R Z1629 u31 31) 32),(R Z5128 u100 100),(R u32 (R Z1629 u31 31) 32),(R u32 (R Z1629 u31 31) 32)⟩,⟨(R u49 Z2514 49),Z5915,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3261 127),Z6618,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4624,Z7693,(R u49 (R u1 Z827 1) 49)⟩,⟨(R u38 Z1931 38),Z5288,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨Z2680,Z6139,Z2680,Z2680⟩,⟨Z3519,Z6974,Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3615,Z7013,(R u65 Z20 65)⟩,⟨Z939,Z4684,Z7745,Z939⟩,⟨(R Z2028 u104 104),(R (R Z5428 u26 26) u90 90),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u113 Z2738 113),(R Z6179 u88 88),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3828,Z7171,(R u65 Z239 65)⟩,⟨Z1132,(R Z4861 u100 100),Z1132,Z1132⟩,⟨Z2171,(R (R Z5578 u26 26) u90 90),Z2171,Z2171⟩,⟨Z2992,(R Z6352 u88 88),Z2992,Z2992⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R Z4104 u76 76),Z7359,(R (R Z508 u76 76) u90 90)⟩,⟨(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R Z5018 u76 76) u100 100),(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R (R Z1441 u76 76) u90 90) u96 96)⟩,⟨Z2364,Z5826,Z2364,Z2364⟩,⟨Z3190,Z6519,Z3190,Z3190⟩⟩,⟨⟨Z721,(R (R Z4416 u26 26) u90 90),(R Z7571 u104 104),Z721⟩,⟨Z1765,Z5176,Z1765,Z1765⟩,⟨(R u49 Z2543 49),Z6060,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3317,Z6662,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3656,Z7052,(R u1 Z41 1)⟩,⟨Z970,Z4730,(R Z7781 u104 104),Z970⟩,⟨(R u38 Z2045 38),Z5485,(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨(R u63 Z2826 63),(R Z6206 u104 104),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u15 Z314 15),Z3868,Z7227,(R u15 Z314 15)⟩,⟨(R u32 Z1191 32),Z4889,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R u108 Z2217 108),Z5626,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u63 Z3037 63),(R Z6379 u88 88),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R (R Z587 u4 4) u44 44),Z4160,Z7423,(R (R Z587 u4 4) u44 44)⟩,⟨Z1480,(R (R Z5059 u26 26) u90 90),Z1480,Z1480⟩,⟨(R Z2395 u102 102),Z5844,(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨Z3219,Z6555,Z3219,Z3219⟩⟩,⟨⟨(R u79 Z745 79),Z4462,(R Z7636 u104 104),(R u79 Z745 79)⟩,⟨Z1817,Z5218,Z1817,Z1817⟩,⟨Z2594,Z6087,Z2594,Z2594⟩,⟨Z3417,(R Z6894 u104 104),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3703,Z7110,(R u1 Z102 1)⟩,⟨(R u68 Z1006 68),(R Z4758 u100 100),(R Z7831 u104 104),(R u68 Z1006 68)⟩,⟨Z2112,(R (R Z5519 u26 26) u90 90),Z2112,Z2112⟩,⟨(R Z2882 u54 54),Z6244,(R Z2882 u54 54),(R Z2882 u54 54)⟩⟩,⟨⟨(R Z376 u4 4),Z3992,(R Z7258 u104 104),(R Z376 u4 4)⟩,⟨(R Z1283 u90 90),(R (R (R Z4923 u26 26) u76 76) u90 90),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u108 (R (R Z2294 u76 76) u100 100) 108),(R Z5763 u100 100),(R u108 (R (R Z2294 u76 76) u100 100) 108),(R u108 (R (R Z2294 u76 76) u100 100) 108)⟩,⟨(R Z3095 u44 44),(R Z6422 u104 104),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u79 Z659 79),Z4242,(R Z7504 u88 88),(R u79 Z659 79)⟩,⟨(R (R Z1525 u22 22) u26 26),(R (R (R Z5105 u26 26) u90 90) u100 100),(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨(R Z2475 u44 44),Z5865,(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨(R u127 Z3249 127),Z6590,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z762 15),(R Z4566 u100 100),Z7666,(R u15 Z762 15)⟩,⟨Z1911,Z5239,Z1911,Z1911⟩,⟨Z2655,(R Z6114 u88 88),Z2655,Z2655⟩,⟨Z3467,(R Z6949 u88 88),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R (R (R u68 Z191 68) u76 76) u100 100),Z3760,Z7134,(R (R (R u68 Z191 68) u76 76) u100 100)⟩,⟨(R u86 Z1057 86),Z4809,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2142,(R (R Z5559 u26 26) u90 90),Z2142,Z2142⟩,⟨(R u113 Z2947 113),Z6290,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z446 65),Z4044,(R Z7309 u88 88),(R u65 Z446 65)⟩,⟨Z1389,(R (R (R (R Z4969 u26 26) u76 76) u90 90) u100 100),Z1389,Z1389⟩,⟨Z2345,(R Z5780 u100 100),Z2345,Z2345⟩,⟨(R u63 Z3125 63),(R Z6467 u104 104),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z703,(R (R Z4376 u26 26) u90 90),(R Z7525 u88 88),Z703⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5135,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2525 113),Z6030,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3266 63),Z6627,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4636,Z7702,(R u113 (R u65 Z853 65) 113)⟩,⟨(R u38 Z1939 38),Z5300,(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨Z2688,(R Z6144 u104 104),Z2688,Z2688⟩,⟨Z3551,Z6981,Z3551,Z3551⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3619,(R Z7019 u104 104),(R u65 Z24 65)⟩,⟨Z949,Z4698,(R Z7751 u104 104),Z949⟩,⟨(R u38 Z2033 38),Z5439,(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨(R u113 Z2745 113),Z6186,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R Z268 u22 22),Z3832,Z7180,(R Z268 u22 22)⟩,⟨Z1141,(R Z4865 u100 100),Z1141,Z1141⟩,⟨(R u108 Z2175 108),(R (R Z5582 u26 26) u90 90),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z3003,(R Z6362 u88 88),Z3003,Z3003⟩⟩,⟨⟨Z512,(R Z4112 u76 76),Z7366,Z512⟩,⟨(R (R Z1445 u76 76) u96 96),(R Z5030 u76 76),(R (R Z1445 u76 76) u96 96),(R (R Z1445 u76 76) u96 96)⟩,⟨(R u38 Z2368 38),Z5830,(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R Z3201 u54 54),Z6535,(R Z3201 u54 54),(R Z3201 u54 54)⟩⟩,⟨⟨(R u15 Z727 15),Z4424,Z7589,(R u15 Z727 15)⟩,⟨Z1773,Z5183,Z1773,Z1773⟩,⟨(R u49 Z2550 49),Z6066,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3327,Z6690,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3680,Z7067,(R u1 Z45 1)⟩,⟨Z975,(R (R (R Z4737 u26 26) u76 76) u90 90),(R Z7800 u104 104),Z975⟩,⟨Z2049,Z5503,Z2049,Z2049⟩,⟨(R u127 Z2841 127),Z6211,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u79 Z331 79),Z3876,Z7235,(R u79 Z331 79)⟩,⟨(R u32 Z1202 32),Z4893,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R u108 Z2224 108),Z5650,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u127 Z3051 127),(R Z6388 u88 88),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R (R Z591 u4 4) u44 44),Z4174,(R Z7446 u104 104),(R (R Z591 u4 4) u44 44)⟩,⟨Z1492,Z5069,Z1492,Z1492⟩,⟨(R Z2399 u102 102),Z5849,(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨(R u118 Z3223 118),Z6560,(R u118 Z3223 118),(R u118 Z3223 118)⟩⟩,⟨⟨(R u79 Z749 79),(R Z4476 u100 100),Z7644,(R u79 Z749 79)⟩,⟨Z1830,(R (R Z5222 u26 26) u90 90),Z1830,Z1830⟩,⟨(R u49 Z2610 49),Z6092,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3433,Z6906,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3716,Z7115,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z1016 68),Z4764,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2119,(R (R Z5528 u26 26) u90 90),Z2119,Z2119⟩,⟨(R u118 Z2886 118),Z6254,(R u118 Z2886 118),(R u118 Z2886 118)⟩⟩,⟨⟨(R u68 Z380 68),(R Z4010 u100 100),Z7269,(R u68 Z380 68)⟩,⟨Z1341,(R Z4933 u76 76),Z1341,Z1341⟩,⟨Z2318,(R Z5767 u100 100),Z2318,Z2318⟩,⟨(R u108 Z3100 108),Z6438,(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨Z677,Z4324,(R Z7509 u88 88),Z677⟩,⟨(R u86 Z1546 86),(R (R Z5111 u26 26) u90 90),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R Z2479 u44 44),Z5871,(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨(R u127 Z3253 127),Z6600,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u32 (R u15 Z766 15) 32),(R Z4574 u100 100),(R Z7672 u104 104),(R u32 (R u15 Z766 15) 32)⟩,⟨(R Z1919 u102 102),(R Z5248 u100 100),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2665,Z6122,Z2665,Z2665⟩,⟨Z3493,(R Z6955 u88 88),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3764,(R Z7145 u104 104),(R u1 Z200 1)⟩,⟨(R u86 Z1108 86),(R (R Z4814 u26 26) u90 90),(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨Z2146,(R (R Z5563 u26 26) u90 90),Z2146,Z2146⟩,⟨(R u113 Z2956 113),Z6306,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z452 65),(R (R (R Z4066 u26 26) u76 76) u90 90),Z7321,(R u65 Z452 65)⟩,⟨Z1394,(R (R (R Z4975 u26 26) u76 76) u90 90),Z1394,Z1394⟩,⟨Z2351,(R Z5785 u100 100),Z2351,Z2351⟩,⟨(R u127 Z3151 127),Z6482,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z708,(R (R Z4392 u26 26) u90 90),(R (R Z7532 u88 88) u104 104),Z708⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5153 u100 100),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2529 113),Z6035,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3270 63),(R Z6632 u104 104),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R (R Z885 u22 22) u26 26),Z4648,Z7711,(R (R Z885 u22 22) u26 26)⟩,⟨Z1978,Z5309,Z1978,Z1978⟩,⟨(R Z2696 u100 100),Z6155,(R Z2696 u100 100),(R Z2696 u100 100)⟩,⟨Z3560,Z6991,Z3560,Z3560⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3637,(R Z7039 u88 88),(R u65 Z28 65)⟩,⟨Z960,Z4710,Z7758,Z960⟩,⟨Z2037,Z5452,Z2037,Z2037⟩,⟨(R u118 Z2790 118),Z6194,(R u118 Z2790 118),(R u118 Z2790 118)⟩⟩,⟨⟨Z284,Z3849,(R Z7204 u88 88),Z284⟩,⟨Z1171,Z4879,Z1171,Z1171⟩,⟨Z2180,(R (R Z5586 u26 26) u90 90),Z2180,Z2180⟩,⟨(R Z3013 u90 90),(R Z6367 u88 88),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u79 Z550 79),Z4132,(R Z7377 u104 104),(R u79 Z550 79)⟩,⟨Z1456,(R Z5037 u76 76),Z1456,Z1456⟩,⟨Z2378,Z5834,Z2378,Z2378⟩,⟨Z3209,Z6540,Z3209,Z3209⟩⟩,⟨⟨(R u15 Z732 15),Z4440,Z7604,(R u15 Z732 15)⟩,⟨Z1789,Z5191,Z1789,Z1789⟩,⟨(R u113 Z2570 113),Z6071,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3375,Z6699,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3686,(R Z7084 u88 88),(R u68 (R u65 Z65 65) 68)⟩,⟨Z983,(R Z4744 u76 76),Z7807,Z983⟩,⟨Z2084,Z5508,Z2084,Z2084⟩,⟨(R u127 Z2850 127),Z6222,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u79 Z341 79),Z3881,Z7245,(R u79 Z341 79)⟩,⟨(R Z1256 u26 26),Z4898,(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R u108 Z2271 108),Z5691,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u127 Z3062 127),Z6402,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4182,(R Z7471 u104 104),(R u15 Z634 15)⟩,⟨Z1496,Z5090,Z1496,Z1496⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5854,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3234 63),Z6572,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z753 79),Z4496,Z7649,(R u79 Z753 79)⟩,⟨Z1871,(R (R Z5228 u26 26) u90 90),Z1871,Z1871⟩,⟨(R u113 Z2624 113),Z6102,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3451,Z6913,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3737,Z7120,(R u65 Z128 65)⟩,⟨Z1038,(R Z4774 u100 100),Z1038,Z1038⟩,⟨Z2128,(R (R (R Z5543 u26 26) u90 90) u100 100),Z2128,Z2128⟩,⟨(R u49 Z2914 49),Z6264,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u1 Z408 1),Z4022,(R Z7275 u104 104),(R u1 Z408 1)⟩,⟨Z1356,(R (R (R Z4952 u26 26) u76 76) u90 90),Z1356,Z1356⟩,⟨Z2328,(R Z5771 u100 100),Z2328,Z2328⟩,⟨(R u108 Z3109 108),Z6455,(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨Z690,Z4348,(R Z7514 u88 88),Z690⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5117 u100 100),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R Z2504 u104 104),Z5895,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u127 Z3257 127),Z6607,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z788 79),(R Z4582 u100 100),Z7688,(R u79 Z788 79)⟩,⟨(R u38 Z1925 38),(R Z5273 u100 100),(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨Z2669,Z6131,Z2669,Z2669⟩,⟨Z3500,(R Z6964 u104 104),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3774,(R Z7154 u104 104),(R u65 Z221 65)⟩,⟨(R u118 (R u86 Z1112 86) 118),(R (R Z4820 u26 26) u90 90),(R u118 (R u86 Z1112 86) 118),(R u118 (R u86 Z1112 86) 118)⟩,⟨Z2156,(R (R Z5568 u26 26) u90 90),Z2156,Z2156⟩,⟨Z2966,(R Z6322 u104 104),Z2966,Z2966⟩⟩,⟨⟨(R Z480 u26 26),(R (R Z4082 u76 76) u100 100),Z7334,(R Z480 u26 26)⟩,⟨Z1402,(R (R Z4981 u76 76) u100 100),Z1402,Z1402⟩,⟨(R u38 Z2356 38),Z5818,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R u127 Z3162 127),Z6495,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z713,(R (R Z4400 u26 26) u90 90),(R Z7542 u88 88),Z713⟩,⟨(R u38 Z1723 38),Z5165,(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u113 Z2533 113),(R Z6046 u88 88),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 (R u32 Z3274 32) 63),(R Z6642 u104 104),(R u63 (R u32 Z3274 32) 63),(R u63 (R u32 Z3274 32) 63)⟩⟩,⟨⟨(R (R Z889 u22 22) u26 26),Z4660,(R Z7717 u104 104),(R (R Z889 u22 22) u26 26)⟩,⟨Z2002,(R (R Z5418 u26 26) u90 90),Z2002,Z2002⟩,⟨Z2700,Z6166,Z2700,Z2700⟩,⟨Z3578,Z6997,Z3578,Z3578⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39987 ok39987)
