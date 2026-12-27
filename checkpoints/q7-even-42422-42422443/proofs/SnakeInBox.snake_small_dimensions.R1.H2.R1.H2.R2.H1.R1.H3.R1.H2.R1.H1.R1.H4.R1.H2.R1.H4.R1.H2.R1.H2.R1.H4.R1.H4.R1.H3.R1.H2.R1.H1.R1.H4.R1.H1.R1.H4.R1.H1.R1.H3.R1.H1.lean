import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1_H3_R1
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
private def s37868 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1007711) (lf 7231790284410349322248) (lf 57349)) (node (lf 51129237069837) (lf 107212853379100) (lf 9003002001051137835064) (lf 51129237069837)) (node (lf 138001260109995) (lf 98966515908636) (lf 138001260109995) (lf 138001260109995)) (node (lf 1925315) (lf 8265123242996786741326) (lf 1925315) (lf 1925315))) (node (node (lf 9739988966106397196292) (lf 3375389) (lf 8560117989505461846028) (lf 9739988966106397196292)) (node (lf 319523) (lf 963883583041880142) (lf 1044950569250865232) (lf 319523)) (node (lf 13356277897) (lf 9297996777246626889772) (lf 13356277897) (lf 13356277897)) (node (lf 7449960523) (lf 1004393985764278284) (lf 7449960523) (lf 7449960523))) (node (node (lf 9731956871) (lf 3211591) (lf 945837291111841812) (lf 9731956871)) (node (lf 90673421238057828838834188) (lf 819734301314039824) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1089990970954113218) (lf 131953475846196) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 1990771) (lf 129749620613156) (lf 1990771) (lf 1990771))) (node (node (lf 6641530511650192507012) (lf 3457393) (lf 91264834306086) (lf 6641530511650192507012)) (node (lf 93091568025198314593337380) (lf 6715425574329711493144) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 53332555817045) (lf 688192) (lf 53332555817045) (lf 53332555817045)) (node (lf 13872528070710259515448) (lf 122608700489796) (lf 13872528070710259515448) (lf 13872528070710259515448)))) (node (node (node (lf 1204359) (lf 8658067577) (lf 74772159889416) (lf 1204359)) (node (lf 121506840682637) (lf 1008900885470511148) (lf 1062960569982206012) (lf 121506840682637)) (node (lf 35738221977645) (lf 85767544635420) (lf 35738221977645) (lf 35738221977645)) (node (lf 15906709733) (lf 8855419057754612645974) (lf 15906709733) (lf 15906709733))) (node (node (lf 10268844169) (lf 3162407) (lf 9002956940865608237068) (lf 10268844169)) (node (lf 1499303) (lf 1008926176385433690) (lf 1499303) (lf 1499303)) (node (lf 12175328519691862294538) (lf 136350985551916) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 13429788193594314408036) (lf 1044912086343999500) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 44532435656713) (lf 3178833) (lf 909820588183601188) (lf 44532435656713)) (node (lf 130853293572238) (lf 1134986279256588304) (lf 130853293572238) (lf 130853293572238)) (node (lf 12544308438262509879316) (lf 102266795671606) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 9224480056519836713138) (lf 882798991828877354) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10268893319) (lf 3391869) (lf 1044928579018129450) (lf 10268893319)) (node (lf 65424767508531) (lf 102264782405656) (lf 65424767508531) (lf 65424767508531)) (node (lf 139103053766813) (lf 138546787287104) (lf 139103053766813) (lf 139103053766813)) (node (lf 17249018041) (lf 990900776048754758) (lf 17249018041) (lf 17249018041)))) (node (node (node (lf 2483200005) (lf 1157563659344281824) (lf 8560280116893024223240) (lf 2483200005)) (node (lf 778263) (lf 927848737836482614) (lf 909834882237677636) (lf 778263)) (node (lf 1597507) (lf 1008892084881096732) (lf 1597507) (lf 1597507)) (node (lf 16040911047) (lf 630578720997998600) (lf 16040911047) (lf 16040911047))) (node (node (lf 11476885643) (lf 3195187) (lf 765693305882492948) (lf 11476885643)) (node (lf 15570763912) (lf 9150269686876188377104) (lf 15570763912) (lf 15570763912)) (node (lf 100949364644900102929465358) (lf 9150593961442522431532) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1135039063399415980) (lf 909808494965243924) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 10403094675) (lf 3424599) (lf 107756703416356) (lf 10403094675)) (node (lf 102816485367955) (lf 1008885487811330064) (lf 102816485367955) (lf 102816485367955)) (node (lf 15101255833) (lf 1080963973643927606) (lf 15101255833) (lf 15101255833)) (node (lf 139104664576181) (lf 1004418177570586674) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 10330428900450345598984) (lf 79169132453904) (lf 990889780731052082) (lf 10330428900450345598984)) (node (lf 1515577) (lf 123155503644696) (lf 1515577) (lf 1515577)) (node (lf 1827023) (lf 138552290541646) (lf 1827023) (lf 1827023)) (node (lf 16846250171) (lf 1062972121162809418) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 4764852231) (lf 3326217) (lf 76971182948364) (lf 4764852231)) (node (lf 4362346525) (lf 131954482479168) (lf 990900775847329862) (lf 4362346525)) (node (lf 1630279) (lf 8855247897879028072492) (lf 1630279) (lf 1630279)) (node (lf 16712016103) (lf 909801897895477256) (lf 16712016103) (lf 16712016103))) (node (node (lf 95117487743109) (lf 3522875) (lf 909808493555843092) (lf 95117487743109)) (node (lf 7315234859) (lf 7600833256674315042832) (lf 7315234859) (lf 7315234859)) (node (lf 12396716473473078771728) (lf 8855274923874838855732) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 1958119) (lf 4228349988) (lf 1958119) (lf 1958119))) (node (node (lf 29138736029701) (lf 3162467) (lf 990900775847247908) (lf 29138736029701)) (node (lf 33538661834773) (lf 8043483061248158040088) (lf 33538661834773) (lf 33538661834773)) (node (lf 67626072629275) (lf 123157785346106) (lf 67626072629275) (lf 67626072629275)) (node (lf 7986667575) (lf 107758515421244) (lf 7986667575) (lf 7986667575))) (node (node (lf 6107144219) (lf 107212584779800) (lf 8707746009480191049784) (lf 6107144219)) (node (lf 16711622839) (lf 9298167903037351002136) (lf 16711622839) (lf 16711622839)) (node (lf 942183) (lf 131956428636256) (lf 942183) (lf 942183)) (node (lf 139105067180253) (lf 1044957723861254236) (lf 139105067180253) (lf 139105067180253))))) (node (node (node (node (lf 548869) (lf 2105595) (lf 765686706262540296) (lf 548869)) (node (lf 51131384569877) (lf 878300894926897196) (lf 107757508788284) (lf 51131384569877)) (node (lf 137451504222362) (lf 9297969746852769595420) (lf 137451504222362) (lf 137451504222362)) (node (lf 8929278100447367282850) (lf 981902372551442516) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 1188963496839159814) (lf 3522845) (lf 945832893065166860) (lf 1188963496839159814)) (node (lf 1400995) (lf 1080977173353726030) (lf 1062977062656868432) (lf 1400995)) (node (lf 1908933) (lf 963864884029161516) (lf 1908933) (lf 1908933)) (node (lf 16040960235) (lf 122604942229516) (lf 16040960235) (lf 16040960235))) (node (node (lf 13892706443) (lf 3342663) (lf 8117513229723985657876) (lf 13892706443)) (node (lf 129753983303820) (lf 9150404794865009737744) (lf 129753983303820) (lf 129753983303820)) (node (lf 8929206034056095482002) (lf 981883680853753908) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8255332435) (lf 1004396186532397094) (lf 8255332435) (lf 8255332435))) (node (node (lf 810733704834072708) (lf 3277173) (lf 9002893904764476096550) (lf 810733704834072708)) (node (lf 101716973740181) (lf 7896017195049270280216) (lf 101716973740181) (lf 101716973740181)) (node (lf 51133398294557) (lf 16107044928) (lf 51133398294557) (lf 51133398294557)) (node (lf 136905775554793) (lf 1004423676336767044) (lf 136905775554793) (lf 136905775554793)))) (node (node (node (lf 1597579) (lf 8658034801) (lf 882780299124572168) (lf 1597579)) (node (lf 990879889489084564) (lf 1116987273641484332) (lf 127550328799292) (lf 990879889489084564)) (node (lf 68723839311917) (lf 1134992876326354972) (lf 68723839311917) (lf 68723839311917)) (node (lf 15906676933) (lf 9298167937122211463254) (lf 15906676933) (lf 15906676933))) (node (node (lf 1006739467) (lf 3309863) (lf 828743699055018004) (lf 1006739467)) (node (lf 15503646887) (lf 1080987068958376032) (lf 15503646887) (lf 15503646887)) (node (lf 1053962173398212802) (lf 8265069181109560524844) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 13429788191944845590572) (lf 1099000914021089292) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 88520417976457) (lf 3293521) (lf 1098971775351734308) (lf 88520417976457)) (node (lf 7583834129) (lf 119856431841296) (lf 7583834129) (lf 7583834129)) (node (lf 12618104422856248672326) (lf 1008906378532094006) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 68727597867061) (lf 1044928579018416170) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 12282159239) (lf 3359103) (lf 990885382684540970) (lf 12282159239)) (node (lf 93696104730989123407757334) (lf 10201071640) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1135030266232520860) (lf 1080987063388209216) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 8389615723) (lf 1062958370959122502) (lf 8389615723) (lf 8389615723)))) (node (node (node (lf 10000343173) (lf 3219847) (lf 666609714691473420) (lf 10000343173)) (node (lf 1319055) (lf 13087752250) (lf 990899676335702084) (lf 1319055)) (node (lf 680003) (lf 8043744272225569259548) (lf 680003) (lf 680003)) (node (lf 15503777959) (lf 74773166325768) (lf 15503777959) (lf 15503777959))) (node (node (lf 15944059559947) (lf 3391797) (lf 801722102901522452) (lf 15944059559947)) (node (lf 12550774955) (lf 6862891436130552741904) (lf 12550774955) (lf 12550774955)) (node (lf 131405532717199) (lf 9298276000423524368428) (lf 131405532717199) (lf 131405532717199)) (node (lf 7584211051) (lf 1004418175557320724) (lf 7584211051) (lf 7584211051))) (node (node (lf 14161207443) (lf 3440987) (lf 115454224334884) (lf 14161207443)) (node (lf 133603213631667) (lf 8855401004873196158992) (lf 133603213631667) (lf 133603213631667)) (node (lf 2040033) (lf 8265123229802647207990) (lf 2040033) (lf 2040033)) (node (lf 139104664461493) (lf 101161445589048) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 10268893333) (lf 10939924496) (lf 909828284765143096) (lf 10268893333)) (node (lf 35737953558553) (lf 927825091759816728) (lf 35737953558553) (lf 35737953558553)) (node (lf 12987084341976450695248) (lf 16107044948) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 68727732084797) (lf 127558314950736) (lf 68727732084797) (lf 68727732084797)))) (node (node (node (lf 9597689991) (lf 3326221) (lf 1098955282677268492) (lf 9597689991)) (node (lf 6509830169) (lf 1597524) (lf 8117513257211776352326) (lf 6509830169)) (node (lf 12027664488512300269574) (lf 100067101294636) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16175145189) (lf 990866691188293640) (lf 16175145189) (lf 16175145189))) (node (node (lf 702640716170477700) (lf 3440961) (lf 1062930883168141332) (lf 702640716170477700)) (node (lf 33538124898317) (lf 8855211853688846254096) (lf 33538124898317) (lf 33538124898317)) (node (lf 63227757764691) (lf 98961684168756) (lf 63227757764691) (lf 63227757764691)) (node (lf 7584194665) (lf 122608700391460) (lf 7584194665) (lf 7584194665))) (node (node (lf 83417800140907063963435012) (lf 3342691) (lf 127550328799268) (lf 83417800140907063963435012)) (node (lf 64324987412501) (lf 6641602569237720039448) (lf 64324987412501) (lf 64324987412501)) (node (lf 138003542139083) (lf 8265069188806141919290) (lf 138003542139083) (lf 138003542139083)) (node (lf 16577880279) (lf 122609103093820) (lf 16577880279) (lf 16577880279))) (node (node (lf 10537361547) (lf 107212584943640) (lf 7748542339243313807416) (lf 10537361547)) (node (lf 16711622809) (lf 6715389547731715719196) (lf 16711622809) (lf 16711622809)) (node (lf 876579) (lf 138554572243056) (lf 876579) (lf 876579)) (node (lf 139104664527069) (lf 1062977062656868447) (lf 139104664527069) (lf 139104664527069))))) (node (node (node (node (lf 155659) (lf 2056439) (lf 990866690986508296) (lf 155659)) (node (lf 85837127663781805736280084) (lf 94568939257900) (lf 1062957271447273532) (lf 85837127663781805736280084)) (node (lf 35738222026781) (lf 102265050841116) (lf 35738222026781) (lf 35738222026781)) (node (lf 7047258181) (lf 1080983764853276756) (lf 7047258181) (lf 7047258181))) (node (node (lf 9731907719) (lf 3490079) (lf 1098955282677465100) (lf 9731907719)) (node (lf 10773348923200854310916) (lf 123156241842260) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 127556637982856) (lf 1116987273641459756) (lf 127556637982856) (lf 127556637982856)) (node (lf 16040943819) (lf 1004411577950584844) (lf 16040943819) (lf 16040943819))) (node (node (lf 1187857) (lf 3260747) (lf 9003056024455457079316) (lf 1187857)) (node (lf 11476983951) (lf 9297996761853464100880) (lf 11476983951) (lf 11476983951)) (node (lf 64327135158341) (lf 8043744285419708792884) (lf 64327135158341) (lf 64327135158341)) (node (lf 16846332147) (lf 1004410480183771174) (lf 16846332147) (lf 16846332147))) (node (node (lf 1677910023) (lf 3408249) (lf 9002956955159259398182) (lf 1677910023)) (node (lf 101167217918100) (lf 9150395792063801491480) (lf 101167217918100) (lf 101167217918100)) (node (lf 68725987057693) (lf 963883575726948416) (lf 68725987057693) (lf 68725987057693)) (node (lf 16712130745) (lf 1062972120760156228) (lf 16712130745) (lf 16712130745)))) (node (node (node (lf 1089541) (lf 8657969217) (lf 909801896888844296) (lf 1089541)) (node (lf 270363) (lf 13087703092) (lf 1062964968028782652) (lf 270363)) (node (lf 68723570810909) (lf 119857237147676) (lf 68723570810909) (lf 68723570810909)) (node (lf 7449944167) (lf 122605479125012) (lf 7449944167) (lf 7449944167))) (node (node (lf 5033385995) (lf 3309867) (lf 945837291111481364) (lf 5033385995)) (node (lf 15637880999) (lf 5756068777307456864272) (lf 15637880999) (lf 15637880999)) (node (lf 8634058124478159274122) (lf 1008900880974118956) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 139104127639725) (lf 1004396185324437524) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 87970662170764) (lf 3227987) (lf 1098976173398310948) (lf 87970662170764)) (node (lf 167133284139024) (lf 138548129792016) (lf 167133284139024) (lf 167133284139024)) (node (lf 14430134471) (lf 12214501430) (lf 14430134471) (lf 14430134471)) (node (lf 68727329169461) (lf 1004403883919212594) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1253401) (lf 3506559) (lf 828760191998033970) (lf 1253401)) (node (lf 101717107859607) (lf 1008889885857677336) (lf 101717107859607) (lf 101717107859607)) (node (lf 1826911) (lf 1135039055815114816) (lf 1826911) (lf 1826911)) (node (lf 8255135803) (lf 122609103142986) (lf 8255135803) (lf 8255135803)))) (node (node (node (lf 13221666949) (lf 3318163) (lf 9002677717688710758412) (lf 13221666949)) (node (lf 1826971) (lf 1135014320964337722) (lf 8560235113882099269700) (lf 1826971)) (node (lf 1728707) (lf 9298275991627431346204) (lf 1728707) (lf 1728707)) (node (lf 66528037642341) (lf 828737104602660872) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 9887652990688889487364) (lf 3424567) (lf 828743700665794580) (lf 9887652990688889487364)) (node (lf 129205167038635) (lf 8043483056850111528976) (lf 129205167038635) (lf 129205167038635)) (node (lf 8781650092016033906830) (lf 7896026217641687826484) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7449927759) (lf 1044957719029415956) (lf 7449927759) (lf 7449927759))) (node (node (lf 7748434236364146507923) (lf 3318163) (lf 134148203708452) (lf 7748434236364146507923)) (node (lf 8929043885775664726162) (lf 8855446040869469945872) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1794139) (lf 12482773050) (lf 1794139) (lf 1794139)) (node (lf 1117027414004498612) (lf 1004413779926663224) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 101715094446217) (lf 963877532305375248) (lf 1044936275599523896) (lf 101715094446217)) (node (lf 66524816023605) (lf 981868287690965016) (lf 66524816023605) (lf 66524816023605)) (node (lf 12987084341976450596896) (lf 123159664394326) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 68727329235005) (lf 1004423677276291154) (lf 68727329235005) (lf 68727329235005)))) (node (node (node (lf 11208351879) (lf 3277077) (lf 765688907835981836) (lf 11208351879)) (node (lf 10805813401) (lf 15033983072) (lf 990902974870585418) (lf 10805813401)) (node (lf 15503843527) (lf 8264961094718503436332) (lf 15503843527) (lf 15503843527)) (node (lf 16712081641) (lf 1062924286098661384) (lf 16712081641) (lf 16712081641))) (node (node (lf 774704907479523460) (lf 3547567) (lf 8117450179329202356244) (lf 774704907479523460)) (node (lf 7315234853) (lf 6862999522521609830416) (lf 7315234853) (lf 7315234853)) (node (lf 102158438020456222141603906) (lf 1080962874132135988) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 132507192107241) (lf 122609103093796) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 83418980840616371656237060) (lf 3342697) (lf 1098993765584617508) (lf 83418980840616371656237060)) (node (lf 31339638464533) (lf 7600833261072361553944) (lf 31339638464533) (lf 31339638464533)) (node (lf 120410684874907) (lf 1135009369000935482) (lf 120410684874907) (lf 120410684874907)) (node (lf 16577650871) (lf 127558314950716) (lf 16577650871) (lf 16577650871))) (node (node (lf 14698111123) (lf 1008913529116033048) (lf 990893079265935416) (lf 14698111123)) (node (lf 67624059232307) (lf 774704903452196892) (lf 67624059232307) (lf 67624059232307)) (node (lf 1990885) (lf 1008919572671791182) (lf 1990885) (lf 1990885)) (node (lf 1153060609606910172) (lf 5460866824533992112136) (lf 1153060609606910172) (lf 1153060609606910172))))) (node (node (node (node (lf 1138821) (lf 2023647) (lf 828737102253850632) (lf 1138821)) (node (lf 121506572230805) (lf 927836092177694764) (lf 1062958370958917692) (lf 121506572230805)) (node (lf 68723570860085) (lf 9150422815860589019164) (lf 68723570860085) (lf 68723570860085)) (node (lf 7315693605) (lf 1135030259721961556) (lf 7315693605) (lf 7315693605))) (node (node (lf 9731907717) (lf 3227941) (lf 9002893890470824935436) (lf 9731907717)) (node (lf 1324087979878400006) (lf 981902379597906006) (lf 1324087979878400006) (lf 1324087979878400006)) (node (lf 58829979607051) (lf 117659287601196) (lf 58829979607051) (lf 58829979607051)) (node (lf 15772246187) (lf 945832893937762316) (lf 15772246187) (lf 15772246187))) (node (node (lf 18143082815497) (lf 3408207) (lf 1062940778772611108) (lf 18143082815497)) (node (lf 11409866894) (lf 963849490866372624) (lf 11409866894) (lf 11409866894)) (node (lf 51132995510293) (lf 9298140896832749518900) (lf 51132995510293) (lf 51132995510293)) (node (lf 16577880243) (lf 1004418176765280294) (lf 16577880243) (lf 16577880243))) (node (node (lf 3691175943) (lf 3539321) (lf 882798990016872490) (lf 3691175943)) (node (lf 134152566751380) (lf 819738700702728216) (lf 134152566751380) (lf 134152566751380)) (node (lf 12839492374438441861148) (lf 119852807913536) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 16712114409) (lf 1004413780866187334) (lf 16712114409) (lf 16712114409)))) (node (node (node (lf 4630585349) (lf 17249050849) (lf 1062924286098538504) (lf 4630585349)) (node (lf 221207) (lf 1008913530995081268) (lf 1062977062656868412) (lf 221207)) (node (lf 516151) (lf 138548935098396) (lf 516151) (lf 516151)) (node (lf 6912794663) (lf 122608834625599) (lf 6912794663) (lf 6912794663))) (node (node (lf 11476770955) (lf 3211569) (lf 7231871355800711905300) (lf 11476770955)) (node (lf 15570763942) (lf 83572547584016) (lf 15570763942) (lf 15570763942)) (node (lf 61028331806791) (lf 8855401020266358947884) (lf 61028331806791) (lf 61028331806791)) (node (lf 139104127590573) (lf 882786897200971796) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 3422724115) (lf 3424597) (lf 945857082320945188) (lf 3422724115)) (node (lf 92487031319405306755432466) (lf 8265069165716397735952) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 135804116066455) (lf 131953610063926) (lf 135804116066455) (lf 135804116066455)) (node (lf 112434676543674628493180980) (lf 1004410480989077554) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 84626873552489231146975240) (lf 774708755769425936) (lf 97861904072754) (lf 84626873552489231146975240)) (node (lf 1107986675685277862) (lf 113259898847256) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 778319) (lf 119860592590926) (lf 778319) (lf 778319)) (node (lf 16980598971) (lf 1004423676739420234) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 1543577607) (lf 3211529) (lf 76969840771084) (lf 1543577607)) (node (lf 999887088542466190) (lf 1597504) (lf 9003056050843736145988) (lf 999887088542466190)) (node (lf 1459221259480481796) (lf 98967589650476) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1621361844068098150) (lf 882780300131205128) (lf 1621361844068098150) (lf 1621361844068098150))) (node (node (lf 86321394720907) (lf 3359035) (lf 8707691946493453205524) (lf 86321394720907)) (node (lf 1417261) (lf 6715389541134645952528) (lf 1417261) (lf 1417261)) (node (lf 62128917192721) (lf 837768491032854580) (lf 62128917192721) (lf 62128917192721)) (node (lf 1974511) (lf 122606686879780) (lf 1974511) (lf 1974511))) (node (node (lf 46732801122323) (lf 3473761) (lf 1044942872669356068) (lf 46732801122323)) (node (lf 33538930286643) (lf 6346382606463792283672) (lf 33538930286643) (lf 33538930286643)) (node (lf 67626206978123) (lf 1116994970222854202) (lf 67626206978123) (lf 67626206978123)) (node (lf 8121147479) (lf 1044957721445335096) (lf 8121147479) (lf 8121147479))) (node (node (lf 12416393353) (lf 1080971122617221136) (lf 882806687403638840) (lf 12416393353)) (node (lf 12416639157) (lf 8043744270026546003992) (lf 12416639157) (lf 12416639157)) (node (lf 1153045214564941984) (lf 123159932829786) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 114852675792889672658288700) (lf 1062972121699680338) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 13356032135) (lf 3408153) (lf 828739301277106188) (lf 13356032135)) (node (lf 15100813465) (lf 16644595832) (lf 8117513259410799607882) (lf 15100813465)) (node (lf 127008023109831) (lf 837764092986343468) (lf 127008023109831) (lf 127008023109831)) (node (lf 1925227) (lf 666609717040283660) (lf 1925227) (lf 1925227))) (node (node (lf 5301739535) (lf 3260741) (lf 7748524305053594992660) (lf 5301739535)) (node (lf 33538124849165) (lf 7896017190651223769104) (lf 33538124849165) (lf 33538124849165)) (node (lf 133605361377491) (lf 12080283700) (lf 133605361377491) (lf 133605361377491)) (node (lf 132507124990184) (lf 120952655151140) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 86321931657349) (lf 3244397) (lf 1099005860212703268) (lf 86321931657349)) (node (lf 64325524299813) (lf 8264916047727113371672) (lf 64325524299813) (lf 64325524299813)) (node (lf 9224371956933029675162) (lf 9298167921729048674362) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 70926621122665) (lf 891820484734795844) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 8043618171440365453450) (lf 85766202220572) (lf 8560235107285029503032) (lf 8043618171440365453450)) (node (lf 94905178124558541550665754) (lf 9150359765465805717532) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1990887) (lf 8043744299713359953998) (lf 1990887) (lf 1990887)) (node (lf 1056887) (lf 7231754255613330292744) (lf 1056887) (lf 1056887)))))) (node (node (node (node (node (lf 90117) (lf 974959) (lf 666607517010395144) (lf 90117)) (node (lf 51129505521677) (lf 981891931620196380) (lf 8707908139066776682552) (lf 51129505521677)) (node (lf 102816283967642) (lf 810733700471226396) (lf 102816283967642) (lf 102816283967642)) (node (lf 1925283) (lf 9150593980134220103758) (lf 1925283) (lf 1925283))) (node (node (lf 9739988966106397196292) (lf 3391773) (lf 8707691942095406694412) (lf 9739988966106397196292)) (node (lf 352291) (lf 981897981551394894) (lf 1098993765584617552) (lf 352291)) (node (lf 1908935) (lf 11543248940) (lf 1908935) (lf 1908935)) (node (lf 8255266891) (lf 1004396184787566604) (lf 8255266891) (lf 8255266891))) (node (node (lf 1187983) (lf 3227975) (lf 990873288056635412) (lf 1187983)) (node (lf 130303739125901) (lf 100065222246416) (lf 130303739125901) (lf 130303739125901)) (node (lf 981902380672499858) (lf 136351522422836) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 8255348851) (lf 129757338239012) (lf 8255348851) (lf 8255348851))) (node (node (lf 702645114753925252) (lf 3482023) (lf 1062940778772791334) (lf 702645114753925252)) (node (lf 93091568025198314593337364) (lf 810731500105793560) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 68725987057755) (lf 14362001472) (lf 68725987057755) (lf 68725987057755)) (node (lf 13872496543863466164280) (lf 945863680263340100) (lf 13872496543863466164280) (lf 13872496543863466164280)))) (node (node (node (lf 1335431) (lf 8658067569) (lf 990866690986704904) (lf 1335431)) (node (lf 121506572181645) (lf 1008913530458210348) (lf 1098989367538040892) (lf 121506572181645)) (node (lf 35738221977629) (lf 1008892084880932892) (lf 35738221977629) (lf 35738221977629)) (node (lf 16443580645) (lf 9150566962934502342742) (lf 16443580645) (lf 16443580645))) (node (node (lf 1187977) (lf 3211559) (lf 9003001976861882023948) (lf 1187977)) (node (lf 1368199) (lf 1080983770423492698) (lf 1368199) (lf 1368199)) (node (lf 99740291233317385788735498) (lf 138550008840236) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 110016824881924623630630956) (lf 1044957718492545036) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 5435957257) (lf 3211601) (lf 93463857414180) (lf 5435957257)) (node (lf 4362444817) (lf 113259361976336) (lf 4362444817) (lf 4362444817)) (node (lf 1761367) (lf 12214337590) (lf 1761367) (lf 1761367)) (node (lf 2007157) (lf 1004410480452206634) (lf 2007157) (lf 2007157))) (node (node (lf 12282175639) (lf 3416479) (lf 1062942977796046890) (lf 12282175639)) (node (lf 93694038668630720082395158) (lf 837753099212242968) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 139103322218653) (lf 981902372551442496) (lf 139103322218653) (lf 139103322218653)) (node (lf 16712016057) (lf 1004423676470984774) (lf 16712016057) (lf 16712016057)))) (node (node (node (lf 4630683653) (lf 3162371) (lf 9003001974662858768392) (lf 4630683653)) (node (lf 86441664369572614215221262) (lf 107214598209590) (lf 8117477227315245695044) (lf 86441664369572614215221262)) (node (lf 565315) (lf 1080949679992766492) (lf 565315) (lf 565315)) (node (lf 16040911015) (lf 1004379691844468744) (lf 16040911015) (lf 16040911015))) (node (node (lf 13624369291) (lf 3227955) (lf 9002776801278559600660) (lf 13624369291)) (node (lf 1400875) (lf 9297843639466133225488) (lf 1400875) (lf 1400875)) (node (lf 100949364644900102929432590) (lf 9298167914032467279916) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1135037413930598572) (lf 1004413777510744084) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 12013707411) (lf 3490135) (lf 108856349261860) (lf 12013707411)) (node (lf 133603213615283) (lf 1080943082922999824) (lf 133603213615283) (lf 133603213615283)) (node (lf 2040023) (lf 1116992771199762486) (lf 2040023) (lf 2040023)) (node (lf 139104933028069) (lf 1004423675128807474) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 10330428900450345582600) (lf 89619861864464) (lf 1044932977064804402) (lf 10330428900450345582600)) (node (lf 35737953558581) (lf 131951596797976) (lf 35737953558581) (lf 35737953558581)) (node (lf 1843297) (lf 14362001492) (lf 1843297) (lf 1843297)) (node (lf 16846119099) (lf 1099000918181838922) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 2617434119) (lf 3244301) (lf 945832893064970252) (lf 2617434119)) (node (lf 6509830173) (lf 136352529055808) (lf 1044943972181082182) (lf 6509830173)) (node (lf 56630687948871) (lf 9297969755648862617644) (lf 56630687948871) (lf 56630687948871)) (node (lf 16712016103) (lf 1004413776705437704) (lf 16712016103) (lf 16712016103))) (node (node (lf 95118293082253) (lf 3350935) (lf 81369229656084) (lf 95118293082253)) (node (lf 33538124898341) (lf 774698306382430224) (lf 33538124898341) (lf 33538124898341)) (node (lf 1513271053890756624) (lf 9297996781644673400884) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 1958095) (lf 6375833636) (lf 1958095) (lf 1958095))) (node (node (lf 46730922074117) (lf 3195235) (lf 111056043720740) (lf 46730922074117)) (node (lf 64325524299827) (lf 8264843990133075312664) (lf 64325524299827) (lf 64325524299827)) (node (lf 104576584825608357357961242) (lf 131953878499386) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16712130803) (lf 122608700391484) (lf 16712130803) (lf 16712130803))) (node (node (lf 6107389979) (lf 10939990040) (lf 9002893914660080746552) (lf 6107389979)) (node (lf 136901614297241) (lf 9150666008041444212760) (lf 136901614297241) (lf 136901614297241)) (node (lf 843843) (lf 136354475212896) (lf 843843) (lf 843843)) (node (lf 141304224719085) (lf 1062970465587028060) (lf 141304224719085) (lf 141304224719085))))) (node (node (node (node (lf 90119) (lf 2105591) (lf 828737101985251336) (lf 90119)) (node (lf 51131384569869) (lf 819749701120606252) (lf 945863679390810172) (lf 51131384569869)) (node (lf 1126002723126591642) (lf 819740898383806492) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1876069) (lf 1008923970718318676) (lf 1876069) (lf 1876069))) (node (node (lf 1188963496839159812) (lf 3359007) (lf 990868890009960460) (lf 1188963496839159812)) (node (lf 1466531) (lf 1135020368882270286) (lf 1099005860212703312) (lf 1466531)) (node (lf 1613961) (lf 981879282807078956) (lf 1613961) (lf 1613961)) (node (lf 16846266603) (lf 882782499154460684) (lf 16846266603) (lf 16846266603))) (node (node (lf 1171591) (lf 3162443) (lf 8560235087493820203028) (lf 1171591)) (node (lf 129753983303820) (lf 837748699823554576) (lf 129753983303820) (lf 129753983303820)) (node (lf 51132995625029) (lf 1008905279020630068) (lf 51132995625029) (lf 51132995625029)) (node (lf 8255332403) (lf 1004400584578973734) (lf 8255332403) (lf 8255332403))) (node (node (lf 810733705035423876) (lf 3309941) (lf 9002920926362240368678) (lf 810733705035423876)) (node (lf 134702591025331) (lf 8043591147639215128600) (lf 134702591025331) (lf 134702591025331)) (node (lf 68725718605853) (lf 16643981376) (lf 68725718605853) (lf 68725718605853)) (node (lf 16712130805) (lf 1044942872669577284) (lf 16712130805) (lf 16712130805)))) (node (node (node (lf 1335443) (lf 8658034785) (lf 7748515291257270468616) (lf 1335443)) (node (lf 990879889489084556) (lf 1116999921515298860) (lf 129749620490300) (lf 990879889489084556)) (node (lf 68723839311901) (lf 113260167282716) (lf 68723839311901) (lf 68723839311901)) (node (lf 16443547845) (lf 9150593986731289870426) (lf 16443547845) (lf 16443547845))) (node (node (lf 2885787659) (lf 3326247) (lf 81367887282196) (lf 2885787659)) (node (lf 12282290311) (lf 1117015865977405536) (lf 12282290311) (lf 12282290311)) (node (lf 981897982089117834) (lf 8855364991469339918380) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 13429788193594314358828) (lf 81370236092436) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 720655664502898824) (lf 3342673) (lf 828760191729549348) (lf 720655664502898824)) (node (lf 167130062749712) (lf 123154966773776) (lf 167130062749712) (lf 167130062749712)) (node (lf 12617996332616565440534) (lf 1080963973643763766) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 66528306045013) (lf 1044957720505810986) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 14429642887) (lf 3383707) (lf 1044928579018293290) (lf 14429642887)) (node (lf 101717107957927) (lf 927825091357048856) (lf 101717107957927) (lf 101717107957927)) (node (lf 1135030266232520860) (lf 1117015860944044096) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 8389615707) (lf 1062972120894373958) (lf 8389615707) (lf 8389615707)))) (node (node (node (lf 13221568645) (lf 3227907) (lf 7231790286609372577804) (lf 13221568645)) (node (lf 1826977) (lf 927848738104918074) (lf 1044942872669454404) (lf 1826977)) (node (lf 1614019) (lf 9298167905236374257692) (lf 1614019) (lf 1614019)) (node (lf 9076870068535266164902) (lf 122604673597448) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 24740957921293) (lf 3424565) (lf 9002812830075578630164) (lf 24740957921293)) (node (lf 11611234443) (lf 702640711002193936) (lf 11611234443) (lf 11611234443)) (node (lf 1071978770998051014) (lf 819754092523339828) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 7584211047) (lf 990873288258060308) (lf 7584211047) (lf 7584211047))) (node (node (lf 12013756563) (lf 3490139) (lf 120952453562404) (lf 12013756563)) (node (lf 133602945163411) (lf 8265123208911926280208) (lf 133602945163411) (lf 133602945163411)) (node (lf 1843353) (lf 8855446061760190873654) (lf 1843353) (lf 1843353)) (node (lf 1135043461982863588) (lf 122607895019576) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 12416393367) (lf 13087408144) (lf 101160438956088) (lf 12416393367)) (node (lf 66524816023607) (lf 7896134288639582126104) (lf 66524816023607) (lf 66524816023607)) (node (lf 12986944728738600452128) (lf 16643981396) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 70926889558109) (lf 129757338239056) (lf 70926889558109) (lf 70926889558109)))) (node (node (node (lf 10134560903) (lf 3375377) (lf 747674507984289804) (lf 10134560903)) (node (lf 4362346513) (lf 14362894422) (lf 9002956972751445442630) (lf 4362346513)) (node (lf 12027736546106338197510) (lf 7600878308063751618604) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16712016101) (lf 1004423672310235144) (lf 16712016101) (lf 16712016101))) (node (node (lf 774698310208405636) (lf 3473729) (lf 1098959680723976212) (lf 774698310208405636)) (node (lf 59926403964941) (lf 9150359758868735950864) (lf 59926403964941) (lf 59926403964941)) (node (lf 63228026200147) (lf 963869282075672628) (lf 63228026200147) (lf 63228026200147)) (node (lf 7584194641) (lf 108858027065380) (lf 7584194641) (lf 7584194641))) (node (node (lf 83418980732527781374738436) (lf 3178857) (lf 129749620490276) (lf 83418980732527781374738436)) (node (lf 33538930286629) (lf 6715389545532692463640) (lf 33538930286629) (lf 33538930286629)) (node (lf 121510733373595) (lf 1008908577555513402) (lf 121510733373595) (lf 121510733373595)) (node (lf 16577880247) (lf 14965932092) (lf 16577880247) (lf 16577880247))) (node (node (lf 12550643867) (lf 963859940656201752) (lf 8117477220718175928376) (lf 12550643867)) (node (lf 1116994424628740248) (lf 774704902110019612) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 106994141370981130044981282) (lf 138555109113976) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 9445872513900345131228) (lf 1062977070374420584) (lf 9445872513900345131228) (lf 9445872513900345131228))))) (node (node (node (node (lf 286739) (lf 2056431) (lf 1062924286098178056) (lf 286739)) (node (lf 85837127663781805736280076) (lf 94562496806956) (lf 1098986069003108412) (lf 85837127663781805736280076)) (node (lf 68723839311931) (lf 837755298235498524) (lf 68723839311931) (lf 68723839311931)) (node (lf 7047258149) (lf 1135026961187029076) (lf 7047258149) (lf 7047258149))) (node (node (lf 10268778631) (lf 3522847) (lf 882782498147827724) (lf 10268778631)) (node (lf 10773348927598900822020) (lf 123158389325908) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1663051) (lf 1135001672419377196) (lf 1663051) (lf 1663051)) (node (lf 16040943787) (lf 909804096918732812) (lf 16040943787) (lf 16040943787))) (node (node (lf 1140973581) (lf 3293515) (lf 9003074038853966594068) (lf 1140973581)) (node (lf 16040419495) (lf 9664200720) (lf 16040419495) (lf 16040419495)) (node (lf 46734814781461) (lf 8855401024664405458996) (lf 46734814781461) (lf 46734814781461)) (node (lf 16443662547) (lf 1004411579695415334) (lf 16443662547) (lf 16443662547))) (node (node (lf 3691192343) (lf 3424633) (lf 828755793951522858) (lf 3691192343)) (node (lf 134152768102578) (lf 9297969744653746339864) (lf 134152768102578) (lf 134152768102578)) (node (lf 68725718556701) (lf 1008919572671742016) (lf 68725718556701) (lf 68725718556701)) (node (lf 141303956283625) (lf 1098986069003329604) (lf 141303956283625) (lf 141303956283625)))) (node (node (node (lf 872488965) (lf 8657838145) (lf 945830694042075144) (lf 872488965)) (node (lf 270359) (lf 107214463991860) (lf 1098993765584617532) (lf 270359)) (node (lf 68723570745373) (lf 123155772080156) (lf 68723570745373) (lf 68723570745373)) (node (lf 7986815079) (lf 14965792804) (lf 7986815079) (lf 7986815079))) (node (node (lf 5033517067) (lf 3326251) (lf 990873288056274964) (lf 5033517067)) (node (lf 15637733513) (lf 6346364587667236257808) (lf 15637733513) (lf 15637733513)) (node (lf 1695823) (lf 1080958476085788716) (lf 1695823) (lf 1695823)) (node (lf 139104396091621) (lf 1004400583371014164) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 87970662170760) (lf 3277139) (lf 101159096746020) (lf 87970662170760)) (node (lf 1466419) (lf 927820693713305616) (lf 1466419) (lf 1466419)) (node (lf 14430134423) (lf 117659958689846) (lf 14430134423) (lf 14430134423)) (node (lf 112434676557187077582389332) (lf 97862910705714) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 13745439023113) (lf 3539327) (lf 828760193340211250) (lf 13745439023113)) (node (lf 100617327796375) (lf 1080947480969347096) (lf 100617327796375) (lf 100617327796375)) (node (lf 794719) (lf 1135043453861691456) (lf 794719) (lf 794719)) (node (lf 16980599027) (lf 945866978798223434) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 882786900221427845) (lf 3326211) (lf 747674506507878412) (lf 882786900221427845)) (node (lf 1237135) (lf 524323) (lf 9002956971651933814852) (lf 1237135)) (node (lf 1613893) (lf 6715425585324827770924) (lf 1613893) (lf 1613893)) (node (lf 13282196226605860044900) (lf 1004403881100640264) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 9887652997286160605194) (lf 3506487) (lf 7748461254658811691028) (lf 9887652997286160605194)) (node (lf 12550758539) (lf 8855139796094808195088) (lf 12550758539) (lf 12550758539)) (node (lf 62128917192783) (lf 8264961099116549947444) (lf 62128917192783) (lf 62128917192783)) (node (lf 16175194347) (lf 1062930883168428052) (lf 16175194347) (lf 16175194347))) (node (node (lf 1220629) (lf 3375457) (lf 107757508788260) (lf 1220629)) (node (lf 8929061900174174208146) (lf 9150593946049359642640) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 51133398278219) (lf 102260219052090) (lf 51133398278219) (lf 51133398278219)) (node (lf 1135041812513980596) (lf 122607895183416) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 10268876937) (lf 981891930814890000) (lf 1062950674377441336) (lf 10268876937)) (node (lf 66524279119897) (lf 1008889885857841176) (lf 66524279119897) (lf 66524279119897)) (node (lf 17248821469) (lf 131955757547606) (lf 17248821469) (lf 17248821469)) (node (lf 68726792364093) (lf 1044950569250971730) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 13355835527) (lf 3293461) (lf 7748398199865981878284) (lf 13355835527)) (node (lf 10805813393) (lf 16107462768) (lf 1044946171204337738) (lf 10805813393)) (node (lf 13893165191) (lf 8855256905078282829868) (lf 13893165191) (lf 13893165191)) (node (lf 16712081641) (lf 1062972116733624328) (lf 16712081641) (lf 16712081641))) (node (node (lf 1171471) (lf 3178821) (lf 8560172037099036901396) (lf 1171471)) (node (lf 4094009357) (lf 810727102059282448) (lf 4094009357) (lf 4094009357)) (node (lf 102158438002440724053245970) (lf 1116991671687970868) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 141303419347177) (lf 14965932068) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 86321931657363) (lf 3441003) (lf 1044956066809085988) (lf 86321931657363)) (node (lf 64325255864357) (lf 774702704428941336) (lf 64325255864357) (lf 64325255864357)) (node (lf 138003407790235) (lf 8043744288718243676218) (lf 138003407790235) (lf 138003407790235)) (node (lf 9150697582724241866934) (lf 129749620613180) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 12550627467) (lf 1080971123154092056) (lf 1044936275599687736) (lf 12550627467)) (node (lf 67624059232283) (lf 7895981168451274506268) (lf 67624059232283) (lf 67624059232283)) (node (lf 1876163) (lf 1080977167783460942) (lf 1876163) (lf 1876163)) (node (lf 1139548161054703836) (lf 630578717038575624) (lf 1139548161054703836) (lf 1139548161054703836))))) (node (node (node (node (lf 1204357) (lf 1958111) (lf 828737103596027912) (lf 1204357)) (node (lf 121506572230797) (lf 927848737165393964) (lf 111056043720764) (lf 121506572230797)) (node (lf 33539064438813) (lf 9297996768450533867548) (lf 33539064438813) (lf 33539064438813)) (node (lf 7852564549) (lf 1117024657037197396) (lf 7852564549) (lf 7852564549))) (node (node (lf 10268778629) (lf 3260709) (lf 990868890010124300) (lf 10268778629)) (node (lf 1324114369164140578) (lf 1008923977362178134) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 12175328519692063694914) (lf 119858310889516) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 9224444023324234301610) (lf 1004418175020449804) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1140957193) (lf 3440975) (lf 93462515236900) (lf 1140957193)) (node (lf 15973302438) (lf 1008885487811166224) (lf 15973302438) (lf 15973302438)) (node (lf 64327672045589) (lf 8855446060660679245876) (lf 64327672045589) (lf 64327672045589)) (node (lf 16846315731) (lf 1004423674323501094) (lf 16846315731) (lf 16846315731))) (node (node (lf 5838659591) (lf 3187075) (lf 891806189405831210) (lf 5838659591)) (node (lf 134152768102548) (lf 8855256894083166552088) (lf 134152768102548) (lf 134152768102548)) (node (lf 12839492372788973043740) (lf 123151745450048) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 136905641238713) (lf 122608834707526) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 1409392645) (lf 17249018097) (lf 1098953083654373384) (lf 1409392645)) (node (lf 221199) (lf 1080971125033140276) (lf 1099008059235991612) (lf 221199)) (node (lf 4362575929) (lf 7896134290838605381660) (lf 4362575929) (lf 4362575929)) (node (lf 16040927463) (lf 122609103093823) (lf 16040927463) (lf 16040927463))) (node (node (lf 13624254603) (lf 3244337) (lf 747678907372978196) (lf 13624254603)) (node (lf 15570616456) (lf 7600743184681767469072) (lf 15570616456) (lf 15570616456)) (node (lf 44535523106831) (lf 9150548925446248644652) (lf 44535523106831) (lf 44535523106831)) (node (lf 1135039063399416036) (lf 1004410478975811604) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 5570207763) (lf 3490133) (lf 990893079265738788) (lf 5570207763)) (node (lf 102816619602099) (lf 9150512881256066826256) (lf 102816619602099) (lf 102816619602099)) (node (lf 9076798001593970114710) (lf 136351656640566) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 112434676557187076642734132) (lf 1004411580500721714) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 10330320810210796666888) (lf 774698305241579536) (lf 1098976173398392882) (lf 10330320810210796666888)) (node (lf 1107986675685277846) (lf 10201235480) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 1843423) (lf 123159127523406) (lf 1843423) (lf 1843423)) (node (lf 16846315739) (lf 1044946171204460618) (lf 16846315739) (lf 16846315739)))) (node (node (node (lf 2617319431) (lf 3227913) (lf 882782497342259212) (lf 2617319431)) (node (lf 1318945) (lf 113262784528448) (lf 9003074065242245660740) (lf 1318945)) (node (lf 11953940565910645915652) (lf 810742496564248620) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1621361844068098148) (lf 1004410478170505224) (lf 1621361844068098148) (lf 1621361844068098148))) (node (node (lf 95117487743115) (lf 3391803) (lf 9002839851673342902292) (lf 95117487743115)) (node (lf 3020251173) (lf 6862963493724590800912) (lf 3020251173) (lf 3020251173)) (node (lf 1513271053890756686) (lf 102266661453876) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 16040943823) (lf 122606955348004) (lf 16040943823) (lf 16040943823))) (node (node (lf 15944596496389) (lf 3490145) (lf 1062957271447273508) (lf 15944596496389)) (node (lf 31339638579237) (lf 6862891440528599253016) (lf 31339638579237) (lf 31339638579237)) (node (lf 51133398212635) (lf 1135009369000771642) (lf 51133398212635) (lf 51133398212635)) (node (lf 8121147447) (lf 1062950674377728056) (lf 8121147447) (lf 8121147447))) (node (node (lf 6789122479188201341064) (lf 774708756306296856) (lf 7748515317645549535288) (lf 6789122479188201341064)) (node (lf 101717107974297) (lf 8265123213309972791320) (lf 101717107974297) (lf 101717107974297)) (node (lf 843877) (lf 131956025983066) (lf 843877) (lf 843877)) (node (lf 114852675792889672121417788) (lf 1098993765584617535) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 7305658333200028598407) (lf 3424537) (lf 7305739392490930634764) (lf 7305658333200028598407)) (node (lf 15100813457) (lf 16913031292) (lf 9002956974950468698186) (lf 15100813457)) (node (lf 8486466157489704943750) (lf 102266124582956) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7449976939) (lf 1004384090159480844) (lf 7449976939) (lf 7449976939))) (node (node (lf 5301723147) (lf 3293509) (lf 9002902902068126203924) (lf 5301723147)) (node (lf 59927477723173) (lf 8264952072126085890064) (lf 59927477723173) (lf 59927477723173)) (node (lf 120410953375891) (lf 117659824472116) (lf 120410953375891) (lf 120410953375891)) (node (lf 140753663541484) (lf 122610311200804) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 99516339658901) (lf 3309933) (lf 1099008059235991588) (lf 99516339658901)) (node (lf 64325524299797) (lf 8855211858086892765208) (lf 64325524299797) (lf 64325524299797)) (node (lf 9224371956933029609626) (lf 9298239979323086733370) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 66528306077753) (lf 1004411581708681284) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1286173) (lf 85766403784732) (lf 8707809059874974351416) (lf 1286173)) (node (lf 94905178124558541550600218) (lf 9297933718055750565916) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1892547) (lf 8265105228598277226574) (lf 1892547) (lf 1892547)) (node (lf 1056863) (lf 8117197971152999383048) (lf 1056863) (lf 1056863)))))) (node (node (node (node (node (lf 155653) (lf 974943) (lf 7748299118475156291592) (lf 155653)) (node (lf 33537050976269) (lf 1008913529384468508) (lf 891820483057057852) (lf 33537050976269)) (node (lf 137451504287914) (lf 8264952078723155656732) (lf 137451504287914) (lf 137451504287914)) (node (lf 1990851) (lf 9298167932724164952142) (lf 1990851) (lf 1990851))) (node (node (lf 1188959098322862084) (lf 3440925) (lf 882782497342455820) (lf 1188959098322862084)) (node (lf 417827) (lf 1008919579315667022) (lf 1044956066809086032) (lf 417827)) (node (lf 1630345) (lf 927836086473326636) (lf 1630345) (lf 1630345)) (node (lf 7181262891) (lf 1004400582834143244) (lf 7181262891) (lf 7181262891))) (node (node (lf 13892722831) (lf 3260743) (lf 1044916484390387732) (lf 13892722831)) (node (lf 11611226252) (lf 819734302656217104) (lf 11611226252) (lf 11611226252)) (node (lf 1089988771729391762) (lf 138550545711156) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 7852679251) (lf 134148203995172) (lf 7852679251) (lf 7852679251))) (node (node (lf 810733705035423890) (lf 3178869) (lf 882796791798988838) (lf 810733705035423890)) (node (lf 93091568007182266614972436) (lf 98966247473176) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 53332555816989) (lf 14630469696) (lf 53332555816989) (lf 53332555816989)) (node (lf 13872528070710259417144) (lf 1004418178778546244) (lf 13872528070710259417144) (lf 13872528070710259417144)))) (node (node (node (lf 1597575) (lf 8658067553) (lf 1044909887320457224) (lf 1597575)) (node (lf 720662262378037388) (lf 1116987273641295907) (lf 115454224498748) (lf 720662262378037388)) (node (lf 68723839311925) (lf 1080949679992602652) (lf 68723839311925) (lf 68723839311925)) (node (lf 15638241477) (lf 9298140915524447191126) (lf 15638241477) (lf 15638241477))) (node (node (lf 1253513) (lf 3227943) (lf 8707908114877520871436) (lf 1253513)) (node (lf 1892519) (lf 1135026965952036954) (lf 1892519) (lf 1892519)) (node (lf 129207314800843) (lf 927836086876094508) (lf 129207314800843) (lf 129207314800843)) (node (lf 13429734148749317144620) (lf 1062926485121916940) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 82209907356971112272592904) (lf 3244369) (lf 945849385739436068) (lf 82209907356971112272592904)) (node (lf 7583834157) (lf 9664364560) (lf 7583834157) (lf 7583834157)) (node (lf 65426781003847) (lf 927841584031465526) (lf 65426781003847) (lf 65426781003847)) (node (lf 66528306159701) (lf 1004411579963850794) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 12282159251) (lf 3506557) (lf 882798990822244394) (lf 12282159251)) (node (lf 93696104730989123407855654) (lf 8043618169236979400728) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 138553499295962) (lf 1080981565829988416) (lf 138553499295962) (lf 138553499295962)) (node (lf 9445854497302812360888) (lf 1044943972181205062) (lf 9445854497302812360888) (lf 9445854497302812360888)))) (node (node (node (lf 4630814725) (lf 3187075) (lf 8707908112678497615880) (lf 4630814725)) (node (lf 1319067) (lf 1080971125167358006) (lf 9002920942854914785348) (lf 1319067)) (node (lf 581699) (lf 1116978477548601372) (lf 581699) (lf 581699)) (node (lf 16577781959) (lf 666607518017028104) (lf 16577781959) (lf 16577781959))) (node (node (lf 13624500363) (lf 3277107) (lf 6789203541226405904404) (lf 13624500363)) (node (lf 10994736873683535806474) (lf 6346382602065745772560) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 100949364644899552838074382) (lf 9150666019036560490540) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1135039063399366828) (lf 122605479264276) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 14161191059) (lf 3359067) (lf 111055640952868) (lf 14161191059)) (node (lf 133602810945683) (lf 1116971880478834704) (lf 133602810945683) (lf 133602810945683)) (node (lf 1761433) (lf 8043744286519220420662) (lf 1761433) (lf 1761433)) (node (lf 139104933028021) (lf 1044957721042681906) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 84122774184073) (lf 79169334018064) (lf 1098976173398556722) (lf 84122774184073)) (node (lf 31339772813337) (lf 136349643374616) (lf 31339772813337) (lf 31339772813337)) (node (lf 70925010313297) (lf 14630469716) (lf 70925010313297) (lf 70925010313297)) (node (lf 2072701) (lf 122609640030288) (lf 2072701) (lf 2072701)))) (node (node (node (lf 4764917767) (lf 3260685) (lf 1044912086343516172) (lf 4764917767)) (node (lf 2214797329) (lf 13826023502) (lf 1062958370958999622) (lf 2214797329)) (node (lf 47834057990151) (lf 6863008545114027376684) (lf 47834057990151) (lf 47834057990151)) (node (lf 1908967) (lf 945830694914506760) (lf 1908967) (lf 1908967))) (node (node (lf 95118293049477) (lf 3375425) (lf 990873288056471572) (lf 95118293049477)) (node (lf 24741897609229) (lf 7895981161854204739600) (lf 24741897609229) (lf 24741897609229)) (node (lf 1728595) (lf 12080119860) (lf 1728595) (lf 1728595)) (node (lf 1974385) (lf 14965768228) (lf 1974385) (lf 1974385))) (node (node (lf 46732801155093) (lf 3228003) (lf 115454224498724) (lf 46732801155093)) (node (lf 29140480991253) (lf 8855139800492854706200) (lf 29140480991253) (lf 29140480991253)) (node (lf 104576584825608357357895706) (lf 136351925076026) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16712130791) (lf 122608834625596) (lf 16712130791) (lf 16712130791))) (node (node (lf 85232590957988797898440714) (lf 13087473688) (lf 8560181064089500958776) (lf 85232590957988797898440714)) (node (lf 12416622745) (lf 9298239960631389061144) (lf 12416622745) (lf 12416622745)) (node (lf 843811) (lf 138553498501216) (lf 843811) (lf 843811)) (node (lf 141304224719069) (lf 1062972122370768988) (lf 141304224719069) (lf 141304224719069))))) (node (node (node (node (lf 155655) (lf 2105583) (lf 74770817515528) (lf 155655)) (node (lf 85835946946058649289785356) (lf 878301994438541356) (lf 990899676335603772) (lf 85835946946058649289785356)) (node (lf 35738222026805) (lf 100066027552796) (lf 35738222026805) (lf 35738222026805)) (node (lf 7315726437) (lf 1080981565829988436) (lf 7315726437) (lf 7315726437))) (node (node (lf 84122371432583) (lf 3408159) (lf 1044912086343712780) (lf 84122371432583)) (node (lf 10773132750418740527108) (lf 117660831105108) (lf 9003002015344788996178) (lf 10773132750418740527108)) (node (lf 15637979273) (lf 1008900880973955116) (lf 15637979273) (lf 15637979273)) (node (lf 15906726091) (lf 1004410478438940684) (lf 15906726091) (lf 15906726091))) (node (node (lf 13892706439) (lf 3195211) (lf 9002956945263654748180) (lf 13892706439)) (node (lf 129753983303820) (lf 102264245534736) (lf 129753983303820) (lf 129753983303820)) (node (lf 64327672045651) (lf 1080962874132299828) (lf 64327672045651) (lf 64327672045651)) (node (lf 7718199347) (lf 1004403883113906214) (lf 7718199347) (lf 7718199347))) (node (node (lf 1237015) (lf 3252619) (lf 990883183661285414) (lf 1237015)) (node (lf 134702322573461) (lf 8264952076524132401176) (lf 134702322573461) (lf 134702322573461)) (node (lf 68725987057749) (lf 16912449600) (lf 68725987057749) (lf 68725987057749)) (node (lf 136905775554745) (lf 1044957722250641476) (lf 136905775554745) (lf 136905775554745)))) (node (node (node (lf 1597587) (lf 8658034753) (lf 8117450172732132589576) (lf 1597587)) (node (lf 990878240020267148) (lf 1135014320024813612) (lf 134148203872316) (lf 990878240020267148)) (node (lf 33538661785629) (lf 10469670940) (lf 33538661785629) (lf 33538661785629)) (node (lf 1099008067021611204) (lf 9150666047623862812768) (lf 1099008067021611204) (lf 1099008067021611204))) (node (node (lf 5033271307) (lf 3162411) (lf 882786895388770324) (lf 5033271307)) (node (lf 15503646887) (lf 1135030264486920288) (lf 15503646887) (lf 15503646887)) (node (lf 1053955576127045770) (lf 9150512896649229615148) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 139104396091627) (lf 122605478903828) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 720655664502898824) (lf 3162451) (lf 97860561813540) (lf 720655664502898824)) (node (lf 167133284139052) (lf 131951059927056) (lf 167133284139052) (lf 167133284139052)) (node (lf 12618104422856248672278) (lf 1116992771199598646) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 66528306044981) (lf 1062942977796333610) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 14429905047) (lf 3408255) (lf 1062942977796210730) (lf 14429905047)) (node (lf 101717107957911) (lf 83568521379864) (lf 101717107957911) (lf 101717107957911)) (node (lf 138553297944732) (lf 1135030259721961536) (lf 138553297944732) (lf 138553297944732)) (node (lf 8389615675) (lf 1098987168514957382) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 10000375941) (lf 3285391) (lf 7748299120674179547148) (lf 10000375941)) (node (lf 1269911) (lf 963877535123947578) (lf 1098986069003206724) (lf 1269911)) (node (lf 1630403) (lf 9150666010240467468316) (lf 1630403) (lf 1630403)) (node (lf 1908841) (lf 1004393985495842824) (lf 1908841) (lf 1908841))) (node (node (lf 80999653353768227677749252) (lf 3359031) (lf 828743699323617300) (lf 80999653353768227677749252)) (node (lf 15772000427) (lf 85771570872336) (lf 15772000427) (lf 15772000427)) (node (lf 1071978770998050958) (lf 100067638165556) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 7584211023) (lf 1004423673115541524) (lf 7584211023) (lf 7584211023))) (node (node (lf 14161240211) (lf 3539291) (lf 127550328635428) (lf 14161240211)) (node (lf 6863008549520194945170) (lf 8855419019271705673744) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 2039961) (lf 9150593966940080570422) (lf 2039961) (lf 2039961)) (node (lf 9298276040563618513076) (lf 1004410481391730744) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 88520954912905) (lf 927848735286345744) (lf 945857082320977976) (lf 88520954912905)) (node (lf 66524279136281) (lf 8265069170114444247064) (lf 66524279136281) (lf 66524279136281)) (node (lf 12987084341976450695200) (lf 16912449620) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 68727329366109) (lf 134155384815696) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 11208302727) (lf 3457297) (lf 765688906493804556) (lf 11208302727)) (node (lf 6509830161) (lf 14631329882) (lf 8560280150977884684358) (lf 6509830161)) (node (lf 12027736550504384708614) (lf 819749695819005996) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16712016101) (lf 1044909887320743944) (lf 16712016101) (lf 16712016101))) (node (node (lf 774704907479523466) (lf 3506497) (lf 882786896194338836) (lf 774704907479523466)) (node (lf 4094009381) (lf 9297933711458680799248) (lf 4094009381) (lf 4094009381)) (node (lf 63228026216531) (lf 981883680853590068) (lf 63228026216531) (lf 63228026216531)) (node (lf 7584161873) (lf 122608834625572) (lf 7584161873) (lf 7584161873))) (node (node (lf 83418980840614172431630340) (lf 3211625) (lf 134148203872292) (lf 83418980840614172431630340)) (node (lf 33538930286613) (lf 774702703086764056) (lf 33538930286613) (lf 33538930286613)) (node (lf 138003542139035) (lf 1080966172667183162) (lf 138003542139035) (lf 138003542139035)) (node (lf 16577781975) (lf 122609640030268) (lf 16577781975) (lf 16577781975))) (node (node (lf 14698127515) (lf 963877532842246168) (lf 8560199078488010473528) (lf 14698127515)) (node (lf 1531963) (lf 94568469331996) (lf 1531963) (lf 1531963)) (node (lf 1892581) (lf 963883575726997582) (lf 1892581) (lf 1892581)) (node (lf 1153060609606975724) (lf 1099005860212703327) (lf 1153060609606975724) (lf 1153060609606975724))))) (node (node (node (node (lf 77978150488493595035746308) (lf 2056415) (lf 765686707470549000) (lf 77978150488493595035746308)) (node (lf 85837127663781805736230924) (lf 107213926957100) (lf 990900775847247932) (lf 85837127663781805736230924)) (node (lf 33539064504365) (lf 8264979100320919928860) (lf 33539064504365) (lf 33539064504365)) (node (lf 7852630117) (lf 1080987063388209236) (lf 7852630117) (lf 7852630117))) (node (node (lf 1122439) (lf 3178789) (lf 7748515293456293724172) (lf 1122439)) (node (lf 88255274414894044026257412) (lf 131954482479188) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 58829979639883) (lf 113261241024556) (lf 58829979639883) (lf 58829979639883)) (node (lf 16846250187) (lf 1004413776973873164) (lf 16846250187) (lf 16846250187))) (node (node (lf 1140973577) (lf 3342667) (lf 91263491948580) (lf 1140973577)) (node (lf 16040419471) (lf 927820693310537744) (lf 16040419471) (lf 16040419471)) (node (lf 64327135158293) (lf 8265123228703135580212) (lf 64327135158293) (lf 64327135158293)) (node (lf 16443662515) (lf 1004413778718703654) (lf 16443662515) (lf 16443662515))) (node (node (lf 5838675991) (lf 3449251) (lf 828755795293700138) (lf 5838675991)) (node (lf 1098979476296319124) (lf 819738699360550936) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 12839492374438441861204) (lf 1080977167783411776) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 17249018101) (lf 1099000917779185732) (lf 17249018101) (lf 17249018101)))) (node (node (node (lf 1409359877) (lf 17249050873) (lf 990866690986868744) (lf 1409359877)) (node (lf 270351) (lf 963877534721294388) (lf 1044956066809086012) (lf 270351)) (node (lf 532543) (lf 131951865233436) (lf 532543) (lf 532543)) (node (lf 7047274567) (lf 122606687084582) (lf 7047274567) (lf 7047274567))) (node (node (lf 9597722763) (lf 3457325) (lf 1062930883167944724) (lf 9597722763)) (node (lf 15637880969) (lf 6641512492847125954576) (lf 15637880969) (lf 15637880969)) (node (lf 44535523139655) (lf 1116987273641623596) (lf 44535523139655) (lf 44535523139655)) (node (lf 132507057823917) (lf 1004403881905946644) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1204243) (lf 3342675) (lf 882806686598234148) (lf 1204243)) (node (lf 32439284441139) (lf 7896134284241535614992) (lf 32439284441139) (lf 32439284441139)) (node (lf 16577650887) (lf 119858981978166) (lf 16577650887) (lf 16577650887)) (node (lf 112434676557187077582389300) (lf 122607492366386) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 18143619751945) (lf 1597475) (lf 9002839868166017318962) (lf 18143619751945)) (node (lf 135801968418983) (lf 1116976278525181976) (lf 135801968418983) (lf 135801968418983)) (node (lf 778331) (lf 13825114190) (lf 778331) (lf 778331)) (node (lf 16980599019) (lf 1004418179181199434) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 1105927) (lf 3350935) (lf 765688905285795852) (lf 1105927)) (node (lf 1826967) (lf 1335360) (lf 9003002007648207601732) (lf 1826967)) (node (lf 1459221260487139394) (lf 6862999537914772619308) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 1621357445551800420) (lf 74773166522376) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 9887652997285959254020) (lf 3522871) (lf 8117396136133673811988) (lf 9887652997285959254020)) (node (lf 15772115115) (lf 9297861653864642740240) (lf 15772115115) (lf 15772115115)) (node (lf 53331750412305) (lf 8855256909476329340980) (lf 53331750412305) (lf 53331750412305)) (node (lf 16175194343) (lf 1062972117538930708) (lf 16175194343) (lf 16175194343))) (node (node (lf 15944596496403) (lf 3408225) (lf 945863679390810148) (lf 15944596496403)) (node (lf 8929061901273685835922) (lf 9150666003643397701648) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 67626206978131) (lf 1008908577555349562) (lf 67626206978131) (lf 67626206978131)) (node (lf 1135043461982748852) (lf 1004418177973239864) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 12416393365) (lf 1008913528579162128) (lf 1098979471933276216) (lf 12416393365)) (node (lf 66524816023577) (lf 1080947480969510936) (lf 66524816023577) (lf 66524816023577)) (node (lf 15101304993) (lf 136353804124246) (lf 15101304993) (lf 15101304993)) (node (lf 114852675792889672658419804) (lf 1044957723190165586) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 11208417415) (lf 3326229) (lf 9002776796880513089548) (lf 11208417415)) (node (lf 15100813469) (lf 16107724912) (lf 1062960569982255178) (lf 15100813469)) (node (lf 15503909063) (lf 9150404810258172526636) (lf 15503909063) (lf 15503909063)) (node (lf 1974505) (lf 1098953083654496264) (lf 1974505) (lf 1974505))) (node (node (lf 1140973579) (lf 3195205) (lf 9002893894868871446548) (lf 1140973579)) (node (lf 7315365933) (lf 98965710602256) (lf 7315365933) (lf 7315365933)) (node (lf 102158438020455122562727954) (lf 1135006070465888308) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 1153054011731837160) (lf 115455096930340) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 99516071190675) (lf 3178861) (lf 1098999263142838308) (lf 99516071190675)) (node (lf 64325255864341) (lf 7895981166252251250712) (lf 64325255864341) (lf 64325255864341)) (node (lf 9224371956933029675210) (lf 8265105217603160948794) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2039929) (lf 129757338239036) (lf 2039929) (lf 2039929))) (node (node (lf 14698111115) (lf 1135014318682636312) (lf 1062950674377605176) (lf 14698111115)) (node (lf 94902964506261946789871642) (lf 8264916049926136627228) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1876131) (lf 1117005965339295822) (lf 1876131) (lf 1876131)) (node (lf 1153060609204256988) (lf 6789032397843495747592) (lf 1153060609204256988) (lf 1153060609204256988))))) (node (node (node (node (lf 1597573) (lf 1153058960071049438) (lf 8707691939896383438856) (lf 1597573)) (node (lf 88521223348365) (lf 963877534184423468) (lf 990902974870536252) (lf 88521223348365)) (node (lf 68723570860077) (lf 10469507100) (lf 68723570860077) (lf 68723570860077)) (node (lf 7852564517) (lf 1135039055815114836) (lf 7852564517) (lf 7852564517))) (node (node (lf 1122437) (lf 3309861) (lf 1062926485121794060) (lf 1122437)) (node (lf 1324114368157466630) (lf 1080981571400237142) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 12175256455500754599946) (lf 123156845821996) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1941613) (lf 990868890211549196) (lf 1941613) (lf 1941613))) (node (node (lf 44531361882121) (lf 3457359) (lf 882798990016725028) (lf 44531361882121)) (node (lf 15973302414) (lf 1080943082922835984) (lf 15973302414) (lf 15973302414)) (node (lf 64327135043605) (lf 9298167918430513791028) (lf 64327135043605) (lf 64327135043605)) (node (lf 16846315699) (lf 1062972118746890278) (lf 16846315699) (lf 16846315699))) (node (node (lf 5838921751) (lf 3219847) (lf 909820588183748650) (lf 5838921751)) (node (lf 1499191) (lf 9150404799263056248856) (lf 1499191) (lf 1499191)) (node (lf 139103322218715) (lf 131948912214080) (lf 139103322218715) (lf 139103322218715)) (node (lf 16712114361) (lf 945864779774967878) (lf 16712114361) (lf 16712114361)))) (node (node (node (lf 2483134469) (lf 17249018081) (lf 8117513223126915891208) (lf 2483134469)) (node (lf 778267) (lf 107214598045750) (lf 891820483728162884) (lf 778267)) (node (lf 4362575905) (lf 8265069172313467502620) (lf 4362575905) (lf 4362575905)) (node (lf 16577798375) (lf 122609640030271) (lf 16577798375) (lf 16577798375))) (node (node (lf 11476787339) (lf 3326257) (lf 7748380189865518874644) (lf 11476787339)) (node (lf 127555698213000) (lf 684626313834856464) (lf 127555698213000) (lf 127555698213000)) (node (lf 61028197556295) (lf 9298122878036193493036) (lf 61028197556295) (lf 61028197556295)) (node (lf 9298240007368016167084) (lf 891794096455729172) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 5570453523) (lf 3359063) (lf 1044936275599491108) (lf 5570453523)) (node (lf 100617462112403) (lf 963849490866536464) (lf 100617462112403) (lf 100617462112403)) (node (lf 1843415) (lf 138550679928886) (lf 1843415) (lf 1843415)) (node (lf 139104933028083) (lf 1004413779524010034) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10330428900450345598996) (lf 878296495001272336) (lf 9002893911361545863218) (lf 10330428900450345598996)) (node (lf 1107986675685179542) (lf 117657945423896) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 1827035) (lf 131955220676686) (lf 1827035) (lf 1827035)) (node (lf 16846315707) (lf 1044957722653294666) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 4764803079) (lf 3260681) (lf 891789696731217932) (lf 4764803079)) (node (lf 2214830105) (lf 117660831105088) (lf 909835981749305414) (lf 2214830105)) (node (lf 11953940565910645915652) (lf 7896017206044386557996) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16175145191) (lf 891787499385962504) (lf 16175145191) (lf 16175145191))) (node (node (lf 95118293049483) (lf 3440955) (lf 882786895388966932) (lf 95118293049483)) (node (lf 4094009387) (lf 774698305040252944) (lf 4094009387) (lf 4094009387)) (node (lf 1513262256791076880) (lf 837768492375031860) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 1958123) (lf 122607492284452) (lf 1958123) (lf 1958123))) (node (node (lf 29139004497941) (lf 3514795) (lf 1098986069003108388) (lf 29139004497941)) (node (lf 64325255864371) (lf 702645109048705048) (lf 64325255864371) (lf 64325255864371)) (node (lf 67626072694859) (lf 12482936890) (lf 67626072694859) (lf 67626072694859)) (node (lf 7986896951) (lf 1062972119954849848) (lf 7986896951) (lf 7986896951))) (node (node (lf 1269787) (lf 878296495538143256) (lf 8117450199120411656248) (lf 1269787)) (node (lf 136901614297269) (lf 9298140881439586730008) (lf 136901614297269) (lf 136901614297269)) (node (lf 876645) (lf 136354072559706) (lf 876645) (lf 876645)) (node (lf 139105067245805) (lf 1099000918718709842) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 1122313) (lf 3490073) (lf 7453313345080875483148) (lf 1122313)) (node (lf 1008894837687255184) (lf 113255335444515) (lf 9003002010946742485066) (lf 1008894837687255184)) (node (lf 1630405) (lf 8855274919476792344620) (lf 1630405) (lf 1630405)) (node (lf 7315742795) (lf 76972189581324) (lf 7315742795) (lf 7315742795))) (node (node (lf 5301723143) (lf 3342661) (lf 909808493958610964) (lf 5301723143)) (node (lf 59926403915789) (lf 8855247882485865283600) (lf 59926403915789) (lf 59926403915789)) (node (lf 133605092909203) (lf 119858847760436) (lf 133605092909203) (lf 133605092909203)) (node (lf 140753663541480) (lf 127550328922148) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 99516071190661) (lf 3342701) (lf 765703200144965670) (lf 99516071190661)) (node (lf 64324987297813) (lf 9150359763266782461976) (lf 64324987297813) (lf 64324987297813)) (node (lf 9224371956382669815962) (lf 9298276008120105762874) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 13872528070710259515496) (lf 909834883244310596) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 33537051025429) (lf 13087506460) (lf 9002956965054864048184) (lf 33537051025429)) (node (lf 94905178124557991190806554) (lf 6862999529118679597084) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1892515) (lf 9150548944137946316878) (lf 1892515) (lf 1892515)) (node (lf 1007735) (lf 666607514057605128) (lf 1007735) (lf 1007735)))))) (node (node (node (node (node (lf 286725) (lf 115457138689183988937637950) (lf 9002677715489687502856) (lf 286725)) (node (lf 51129237020685) (lf 1135014318951071772) (lf 909834881834975292) (lf 51129237020685)) (node (lf 137451504287898) (lf 8855247889082935050268) (lf 137451504287898) (lf 137451504287898)) (node (lf 1990819) (lf 9150666037728258162766) (lf 1990819) (lf 1990819))) (node (node (lf 1188963496369373188) (lf 3490077) (lf 76971183144972) (lf 1188963496369373188)) (node (lf 1368227) (lf 1080977167783411747) (lf 1098999263142838352) (lf 1368227)) (node (lf 15637995657) (lf 94563637657644) (lf 15637995657) (lf 15637995657)) (node (lf 109412288176133265261412394) (lf 1004403881369075724) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 1171595) (lf 3293511) (lf 1098959680724140052) (lf 1171595)) (node (lf 15839109290) (lf 8855256889685120040976) (lf 15839109290) (lf 15839109290)) (node (lf 1089990970752647314) (lf 8855364995867386429492) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 7852679219) (lf 134155384815652) (lf 7852679219) (lf 7852679219))) (node (node (lf 810731505810817156) (lf 3195253) (lf 7748515307749944885286) (lf 810731505810817156)) (node (lf 93091568025198314593222676) (lf 810731501447970840) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 68725718605909) (lf 15033172032) (lf 68725718605909) (lf 68725718605909)) (node (lf 13872528070710125199416) (lf 990899676537126980) (lf 13872528070710125199416) (lf 13872528070710125199416)))) (node (node (node (lf 1204363) (lf 8658067521) (lf 1062924286098374664) (lf 1204363)) (node (lf 8117288054694580748428) (lf 1116987276527599660) (lf 120952453726268) (lf 8117288054694580748428)) (node (lf 35738221912093) (lf 1116978477548437532) (lf 35738221912093) (lf 35738221912093)) (node (lf 16443613413) (lf 8855446079352376918102) (lf 16443613413) (lf 16443613413))) (node (node (lf 1138699) (lf 3260711) (lf 801722100888141844) (lf 1138699)) (node (lf 12282290311) (lf 1080987066810892384) (lf 12282290311) (lf 12282290311)) (node (lf 120410416439435) (lf 7896134299634698403884) (lf 120410416439435) (lf 120410416439435)) (node (lf 13429788193594314407980) (lf 1062972117002059788) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 79724190736521) (lf 3260753) (lf 1062942977795899428) (lf 79724190736521)) (node (lf 7583670289) (lf 117657408552976) (lf 7583670289) (lf 7583670289)) (node (lf 47834326425623) (lf 100061195796534) (lf 47834326425623) (lf 47834326425623)) (node (lf 68727597867093) (lf 1004423674591936554) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 14429642899) (lf 3539325) (lf 945849385739747370) (lf 14429642899)) (node (lf 93696104730989123407855638) (lf 9297996766251510611992) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 123160135155868) (lf 1080983764853276736) (lf 123160135155868) (lf 123160135155868)) (node (lf 2056315) (lf 1044957722384859206) (lf 2056315) (lf 2056315)))) (node (node (node (lf 9463472261) (lf 3195139) (lf 666609713080860684) (lf 9463472261)) (node (lf 1319063) (lf 1135014320695902262) (lf 945863679390908484) (lf 1319063)) (node (lf 614467) (lf 1134992876326518812) (lf 614467) (lf 614467)) (node (lf 16577781927) (lf 1004384089891045384) (lf 16577781927) (lf 16577781927))) (node (node (lf 1155085) (lf 3326259) (lf 801722101559345172) (lf 1155085)) (node (lf 90068884532266470469812234) (lf 6641530507245635469328) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 113813078204559) (lf 9298239971626505338924) (lf 113813078204559) (lf 113813078204559)) (node (lf 1957999) (lf 945837291984273428) (lf 1957999) (lf 1957999))) (node (node (lf 12013723795) (lf 3391835) (lf 5369200676) (lf 12013723795)) (node (lf 102816619585683) (lf 1134986279256752144) (lf 102816619585683) (lf 102816619585683)) (node (lf 16711868569) (lf 8855401025763917086774) (lf 16711868569) (lf 16711868569)) (node (lf 136905641205941) (lf 1099000916571226162) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 101715094462613) (lf 107212047908880) (lf 882806686598266936) (lf 101715094462613)) (node (lf 66524279136309) (lf 138548666662936) (lf 66524279136309) (lf 66524279136309)) (node (lf 53332555735073) (lf 15033172052) (lf 53332555735073) (lf 53332555735073)) (node (lf 68727732084829) (lf 122610311200848) (lf 68727732084829) (lf 68727732084829)))) (node (node (node (lf 4765048839) (lf 3293453) (lf 1062926485121433612) (lf 4765048839)) (node (lf 4362346521) (lf 688163) (lf 1098987168514834502) (lf 4362346521)) (node (lf 12027736550504854511682) (lf 819749694476828716) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16175145189) (lf 1004418174752014344) (lf 16175145189) (lf 16175145189))) (node (node (lf 6346382602072256233604) (lf 3408193) (lf 1044916484390223892) (lf 6346382602072256233604)) (node (lf 59926403964965) (lf 8264916043329066860560) (lf 59926403964965) (lf 59926403964965)) (node (lf 50033618231379) (lf 927840484519837748) (lf 50033618231379) (lf 50033618231379)) (node (lf 62129722695761) (lf 107758515421220) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 46732801187861) (lf 3309923) (lf 120952453726244) (lf 46732801187861)) (node (lf 64324987412517) (lf 9297861658262689251352) (lf 64324987412517) (lf 64324987412517)) (node (lf 121510733439179) (lf 138550948364346) (lf 121510733439179) (lf 121510733439179)) (node (lf 16712130743) (lf 111057050353724) (lf 16712130743) (lf 16712130743))) (node (node (lf 10537361555) (lf 927848735823216664) (lf 909828285167910968) (lf 10537361555)) (node (lf 16711622837) (lf 6641602571436743295004) (lf 16711622837) (lf 16711622837)) (node (lf 942187) (lf 136355548954736) (lf 942187) (lf 942187)) (node (lf 141304224653533) (lf 1099000919389798492) (lf 141304224653533) (lf 141304224653533))))) (node (node (node (node (lf 286727) (lf 2105567) (lf 74772159692808) (lf 286727)) (node (lf 85837127537679366701088780) (lf 94562295316515) (lf 1044942872669356092) (lf 85837127537679366701088780)) (node (lf 35738222026797) (lf 837755296893321244) (lf 35738222026797) (lf 35738222026797)) (node (lf 7852597349) (lf 1008926169741606996) (lf 7852597349) (lf 7852597349))) (node (node (lf 9731907719) (lf 3440927) (lf 1062926485121630220) (lf 9731907719)) (node (lf 10773348927599370608674) (lf 119859854393428) (lf 9003056058540317540434) (lf 10773348927599370608674)) (node (lf 1908873) (lf 1080958476085624876) (lf 1908873) (lf 1908873)) (node (lf 15906726059) (lf 891789698409218060) (lf 15906726059) (lf 15906726059))) (node (node (lf 1695887) (lf 3244363) (lf 9003001981259928535060) (lf 1695887)) (node (lf 15839109260) (lf 837748701165731856) (lf 15839109260) (lf 15839109260)) (node (lf 51132995624981) (lf 1135006070466052148) (lf 51132995624981) (lf 51132995624981)) (node (lf 16577896691) (lf 122606687060006) (lf 16577896691) (lf 16577896691))) (node (node (lf 1677910035) (lf 3375481) (lf 1098969576328790054) (lf 1677910035)) (node (lf 134702591025301) (lf 8855247886883911794712) (lf 134702591025301) (lf 134702591025301)) (node (lf 53332555767837) (lf 113255335444544) (lf 53332555767837) (lf 53332555767837)) (node (lf 16712130793) (lf 1062957271447494724) (lf 16712130793) (lf 16712130793)))) (node (node (node (lf 7158066364012550996100) (lf 8657969249) (lf 9002893888271801679880) (lf 7158066364012550996100)) (node (lf 990879889489035404) (lf 878301994975412276) (lf 990907372917112892) (lf 990879889489035404)) (node (lf 68723570810925) (lf 117658213859356) (lf 68723570810925) (lf 68723570810925)) (node (lf 1892455) (lf 9298240000213807661152) (lf 1892455) (lf 1892455))) (node (node (lf 2885804043) (lf 3244331) (lf 81369229459476) (lf 2885804043)) (node (lf 12416508041) (lf 1117024662070427760) (lf 12416508041) (lf 12416508041)) (node (lf 1053962173196812426) (lf 963864884029325356) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 132507057873069) (lf 1004393986301149204) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 79724123619464) (lf 3195219) (lf 97861903990820) (lf 79724123619464)) (node (lf 167133283975184) (lf 136349106503696) (lf 167133283975184) (lf 167133283975184)) (node (lf 12618104422856248573974) (lf 1135007169977516086) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 66528305913909) (lf 1062972119015325738) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 7896026202252887867526) (lf 3441023) (lf 1098971775352045610) (lf 7896026202252887867526)) (node (lf 135802102669491) (lf 981868287690801176) (lf 135802102669491) (lf 135802102669491)) (node (lf 138553499295900) (lf 1117024657037197376) (lf 138553499295900) (lf 138553499295900)) (node (lf 8255266907) (lf 1099000917913403462) (lf 8255266907) (lf 8255266907)))) (node (node (node (lf 13221601413) (lf 3293443) (lf 8117234002149041668108) (lf 13221601413)) (node (lf 1269903) (lf 1008913531397734458) (lf 8117513256112264724548) (lf 1269903)) (node (lf 1663171) (lf 9298239962830412316700) (lf 1663171) (lf 1663171)) (node (lf 66528037642343) (lf 1004400582565707784) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 9887580933094851559428) (lf 3408183) (lf 7231952420594004721684) (lf 9887580933094851559428)) (node (lf 102815948431499) (lf 702640712344371216) (lf 102815948431499) (lf 102815948431499)) (node (lf 1071978770998018190) (lf 819754093865517108) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 7449960527) (lf 1044916484390510612) (lf 7449960527) (lf 7449960527))) (node (node (lf 14161436819) (lf 3277149) (lf 129749620326436) (lf 14161436819)) (node (lf 8929061901273753084066) (lf 9298140877041540218896) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 136354475983000) (lf 9150666024534118629430) (lf 136354475983000) (lf 136354475983000)) (node (lf 1135043461982863540) (lf 1004411580903374904) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 10805780629) (lf 107212048072720) (lf 990893079265771576) (lf 10805780629)) (node (lf 35737953542169) (lf 963853888913047576) (lf 35737953542169) (lf 35737953542169)) (node (lf 106390194929471084095471648) (lf 119861129461846) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 68727329366077) (lf 990907373118521426) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 13355786375) (lf 3178773) (lf 7231889365801174908940) (lf 13355786375)) (node (lf 6510092321) (lf 15033720928) (lf 9003002008747719229510) (lf 6510092321)) (node (lf 14430101703) (lf 7896026213243641315372) (lf 14430101703) (lf 14430101703)) (node (lf 1908965) (lf 1044957718224109576) (lf 1908965) (lf 1908965))) (node (node (lf 774704907278172292) (lf 3522881) (lf 7748515297854340235284) (lf 774704907278172292)) (node (lf 3020201997) (lf 6715425569931664982032) (lf 3020201997) (lf 3020201997)) (node (lf 50033618214931) (lf 1008905279020466228) (lf 50033618214931) (lf 50033618214931)) (node (lf 111225898279995991999184976) (lf 111057050353700) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 83418980840616371454885892) (lf 3309929) (lf 990907372917112868) (lf 83418980840616371454885892)) (node (lf 64325524332597) (lf 94568200896536) (lf 64325524332597) (lf 64325524332597)) (node (lf 138003407855819) (lf 1116994970223018042) (lf 138003407855819) (lf 138003407855819)) (node (lf 16577781943) (lf 122610311200828) (lf 16577781943) (lf 16577781943))) (node (node (lf 12550627475) (lf 981891931351760920) (lf 945857082321141816) (lf 12550627475)) (node (lf 33539064487979) (lf 7600833263271384809500) (lf 33539064487979) (lf 33539064487979)) (node (lf 1925349) (lf 981897974504915022) (lf 1925349) (lf 1925349)) (node (lf 1153060609606975708) (lf 1099005867393450088) (lf 1153060609606975708) (lf 1153060609606975708))))) (node (node (node (node (lf 1106053) (lf 2023663) (lf 801715505831755784) (lf 1106053)) (node (lf 86322065875085) (lf 13087637548) (lf 1044943972181000252) (lf 86322065875085)) (node (lf 33539064504349) (lf 8855274910680699322396) (lf 33539064504349) (lf 33539064504349)) (node (lf 7315693637) (lf 1117015860944044116) (lf 7315693637) (lf 7315693637))) (node (node (lf 84122371432581) (lf 3195173) (lf 8117450174931155845132) (lf 84122371432581)) (node (lf 1368103) (lf 138551552344148) (lf 1368103) (lf 1368103)) (node (lf 58829174300683) (lf 11543412780) (lf 58829174300683) (lf 58829174300683)) (node (lf 16846250155) (lf 122604942393356) (lf 16846250155) (lf 16846250155))) (node (node (lf 44531361898505) (lf 3359055) (lf 91264834125860) (lf 44531361898505)) (node (lf 16040386703) (lf 79170474868752) (lf 16040386703) (lf 16040386703)) (node (lf 64327672045637) (lf 8855419039062914973748) (lf 64327672045637) (lf 64327672045637)) (node (lf 16577880275) (lf 122606687223846) (lf 16577880275) (lf 16577880275))) (node (node (lf 5838659603) (lf 3506553) (lf 8560118005998136262698) (lf 5838659603)) (node (lf 1098979476296319124) (lf 100065759117336) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 12839366271999406669852) (lf 1117005965339246656) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 141303956283577) (lf 909835982755938374) (lf 141303956283577) (lf 141303956283577)))) (node (node (node (lf 2483101701) (lf 17249050865) (lf 1044909887320621064) (lf 2483101701)) (node (lf 778273) (lf 981883680853491747) (lf 1098999263142838332) (lf 778273)) (node (lf 516155) (lf 136349911810076) (lf 516155) (lf 516155)) (node (lf 7047274535) (lf 122608700391487) (lf 7047274535) (lf 7047274535))) (node (node (lf 10403029131) (lf 3178801) (lf 1098959680723779604) (lf 10403029131)) (node (lf 12349390984) (lf 684626312492679184) (lf 12349390984) (lf 12349390984)) (node (lf 61028331806795) (lf 8265105209906579554348) (lf 61028331806795) (lf 61028331806795)) (node (lf 139104396091565) (lf 122605479100436) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 1812111379) (lf 3391829) (lf 101160438923300) (lf 1812111379)) (node (lf 92487031301390908245950482) (lf 8043708236831480463376) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 14430036119) (lf 123157516910646) (lf 14430036119) (lf 14430036119)) (node (lf 112434528969722038816768052) (lf 882803389875388466) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 31337759285257) (lf 878285499884830736) (lf 882803388063383602) (lf 31337759285257)) (node (lf 828762948696850582) (lf 1134990677303099416) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 778327) (lf 117661569302606) (lf 778327) (lf 778327)) (node (lf 16980599003) (lf 990902975072010314) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 1006706695) (lf 3178761) (lf 828739301008506892) (lf 1006706695)) (node (lf 1826959) (lf 548928) (lf 8707908145663846449220) (lf 1826959)) (node (lf 1459212463387459588) (lf 810742495222071340) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 1621361843598311524) (lf 122604673794056) (lf 1621361843598311524) (lf 1621361843598311524))) (node (node (lf 9887652997286160605188) (lf 3277113) (lf 8560117993903508357140) (lf 9887652997286160605188)) (node (lf 8633913990596238000266) (lf 6641602564839673528336) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 62127843434513) (lf 9150404814656219037748) (lf 62127843434513) (lf 62127843434513)) (node (lf 16175194319) (lf 1099000914557960212) (lf 16175194319) (lf 16175194319))) (node (node (lf 46730922074131) (lf 3440993) (lf 990899676335603748) (lf 46730922074131)) (node (lf 1482805) (lf 9298239956233342550032) (lf 1482805) (lf 1482805)) (node (lf 51133398278171) (lf 1080966172667019322) (lf 51133398278171) (lf 51133398278171)) (node (lf 2023543) (lf 1004423675531460664) (lf 2023543) (lf 2023543))) (node (node (lf 12416458905) (lf 1080953530431176720) (lf 7305793459875714990136) (lf 12416458905)) (node (lf 11511308769138242387992) (lf 1134990677303263256) (lf 11511308769138242387992) (lf 11511308769138242387992)) (node (lf 17248821409) (lf 138552827412566) (lf 17248821409) (lf 17248821409)) (node (lf 114852675792889672658419772) (lf 1062964968028889170) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 13355901063) (lf 3375385) (lf 801717703512834060) (lf 13355901063)) (node (lf 10805780625) (lf 16643981379) (lf 1098989367538090058) (lf 10805780625)) (node (lf 14430036103) (lf 9297978762848117375020) (lf 14430036103) (lf 14430036103)) (node (lf 2040041) (lf 1099000913752653832) (lf 2040041) (lf 2040041))) (node (node (lf 1140973575) (lf 3227973) (lf 891794095449096212) (lf 1140973575)) (node (lf 7315234829) (lf 810727103401459728) (lf 7315234829) (lf 7315234829)) (node (lf 102158438020456222074355730) (lf 113261777895476) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 1153054011731837160) (lf 122609640030244) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 99516339626131) (lf 3195245) (lf 1062977062656868388) (lf 99516339626131)) (node (lf 33538661720085) (lf 8043555118842196099096) (lf 33538661720085) (lf 33538661720085)) (node (lf 8191345281055680184474) (lf 9150593969139103825978) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 66528440393833) (lf 134155384815676) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 14698373275) (lf 878300893853155356) (lf 1098979471933440056) (lf 14698373275)) (node (lf 94905178124558541550665770) (lf 8855211860285916020764) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1925351) (lf 1135020364117213262) (lf 1925351) (lf 1925351)) (node (lf 1056891) (lf 630578718649188360) (lf 1056891) (lf 1056891))))) (node (node (node (node (lf 1138823) (lf 2105473) (lf 882780298319200264) (lf 1138823)) (node (lf 121506840682645) (lf 981891932693938220) (lf 1044946171204288572) (lf 121506840682645)) (node (lf 68723570860061) (lf 927827290380304412) (lf 68723570860061) (lf 68723570860061)) (node (lf 6778560549) (lf 8265123247394833252438) (lf 6778560549) (lf 6778560549))) (node (node (lf 10268844169) (lf 3326245) (lf 8117513225325939146764) (lf 10268844169)) (node (lf 10847144912192639614982) (lf 1135024766928781398) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 12175328513094792527882) (lf 131952938975276) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 68727060930605) (lf 1004423672578670604) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 5435957261) (lf 3490127) (lf 891806189405683748) (lf 5435957261)) (node (lf 15973269646) (lf 1116971880478670864) (lf 15973269646) (lf 15973269646)) (node (lf 12544308438262509879364) (lf 9298239976024551850036) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 16309182643) (lf 1099000915765919782) (lf 16309182643) (lf 16309182643))) (node (node (lf 10268893331) (lf 3375485) (lf 93463857561642) (lf 10268893331)) (node (lf 31339772796967) (lf 837753097870065688) (lf 31339772796967) (lf 31339772796967)) (node (lf 123709890977949) (lf 136347495596096) (lf 123709890977949) (lf 123709890977949)) (node (lf 17249018089) (lf 1004418178912763974) (lf 17249018089) (lf 17249018089)))) (node (node (node (lf 4630618117) (lf 17248952545) (lf 9002956938666584981512) (lf 4630618117)) (node (lf 188431) (lf 13087719478) (lf 9002902928456405270596) (lf 188431)) (node (lf 96718788228421268288241696) (lf 981870486714220572) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 15638257831) (lf 127558314950719) (lf 15638257831) (lf 15638257831))) (node (node (lf 13624270987) (lf 3162419) (lf 9002758786880050085908) (lf 13624270987)) (node (lf 127555698213000) (lf 8855121781696298680336) (lf 127555698213000) (lf 127555698213000)) (node (lf 100949364644900102929465414) (lf 8855446056262632734764) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1080994218402152620) (lf 1004411578487455764) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 10134659219) (lf 3408215) (lf 1098979471933243428) (lf 10134659219)) (node (lf 133602945179827) (lf 981863889644453904) (lf 133602945179827) (lf 133602945179827)) (node (lf 16711950551) (lf 927841584434233398) (lf 16711950551) (lf 16711950551)) (node (lf 136905641320629) (lf 122607492530226) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 10330428896601853558792) (lf 878300893047848976) (lf 891810588123512882) (lf 10330428896601853558792)) (node (lf 1107986125593821334) (lf 119856968712216) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1827031) (lf 136353267253326) (lf 1827031) (lf 1827031)) (node (lf 16846250203) (lf 1062960569982378058) (lf 16846250203) (lf 16846250203)))) (node (node (node (lf 2617368583) (lf 3293449) (lf 909804095509135372) (lf 2617368583)) (node (lf 2214830097) (lf 131952334995520) (lf 945864778902536262) (lf 2214830097)) (node (lf 125357547602052) (lf 8264952087519248678956) (lf 125357547602052) (lf 125357547602052)) (node (lf 16175145191) (lf 1004411577682149384) (lf 16175145191) (lf 16175145191))) (node (node (lf 86321394720901) (lf 3506491) (lf 891794094777925652) (lf 86321394720901)) (node (lf 3020251149) (lf 94567664025616) (lf 3020251149) (lf 3020251149)) (node (lf 1513271052884099088) (lf 8264979113515059462196) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 16040911055) (lf 122607894986788) (lf 16040911055) (lf 16040911055))) (node (node (lf 46731190542357) (lf 3539297) (lf 108857020432420) (lf 46731190542357)) (node (lf 33538661834789) (lf 85772107743256) (lf 33538661834789) (lf 33538661834789)) (node (lf 67626072694811) (lf 117660227125306) (lf 67626072694811) (lf 67626072694811)) (node (lf 7986798647) (lf 1099000916973879352) (lf 7986798647) (lf 7986798647))) (node (node (lf 3959660571) (lf 878300893584719896) (lf 8560172056890246201400) (lf 3959660571)) (node (lf 12416639129) (lf 8855446045267516456984) (lf 12416639129) (lf 12416639129)) (node (lf 876647) (lf 138553095848026) (lf 876647) (lf 876647)) (node (lf 139105067245789) (lf 1044956066809110620) (lf 139105067245789) (lf 139105067245789)))) (node (node (node (lf 13745036271623) (lf 3244315) (lf 828739302619283468) (lf 13745036271623)) (node (lf 303139) (lf 113262784577614) (lf 990907372917112912) (lf 303139)) (node (lf 15637995717) (lf 9150422824656682041388) (lf 15637995717) (lf 15637995717)) (node (lf 7315742763) (lf 122604942032908) (lf 7315742763) (lf 7315742763))) (node (node (lf 9731956875) (lf 3162439) (lf 7748542319452104507412) (lf 9731956875)) (node (lf 59927477723149) (lf 9297969740255699828752) (lf 59927477723149) (lf 59927477723149)) (node (lf 133605361344659) (lf 123157382692916) (lf 133605361344659) (lf 133605361344659)) (node (lf 140753663525096) (lf 127558314950692) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 99516339626117) (lf 3285391) (lf 882796790993616934) (lf 99516339626117)) (node (lf 93089501971846011145191444) (lf 9297933715856727310360) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1810525) (lf 13825065024) (lf 1810525) (lf 1810525)) (node (lf 113643749955258445950943288) (lf 1004413780731969604) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 51129237069845) (lf 927848736091652124) (lf 8560280143281303289912) (lf 51129237069845)) (node (lf 102816351084699) (lf 810733699129049116) (lf 102816351084699) (lf 102816351084699)) (node (lf 1990891) (lf 9298122896727891165262) (lf 1990891) (lf 1990891)) (node (lf 1007727) (lf 666607515668217864) (lf 1007727) (lf 1007727)))))))
set_option maxRecDepth 524288 in
private def p37868 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4e5e35686b30c114e560fa818aa727207418b8258a72301e4324847aa71f0a2c3dc87b306a94e360858107005d116e221845aa7171d9c8c3c1a3077542f62d988330b9914162288504a17342e485e851d230d42e628a851121714e26081878ea70f098420881df04214e1628a924ea4a3147428a9250a70720ac2db937f09ce25144a389ab1346254c49f85cd046614b29c0c82b0b1e4ddc131895f042222264788888a6ff078c3d884e70ac54df63dc8404a16742cc8aa90ad0a1e455a2e8c5b30ba11b4e36a86d30c114dee131858f0b6620ac2e6877d26f3255c4c9c99513254dde2d982630b1e17326d3cd9d1b4a139c6d35255a21e4954289928ca323110c021816d2086116a282c71f0a0935be6b78c271832103c5fc5189906e1adc3f650bfa17e46442899188a6eb3b5c7ee85131f294dce87592330a26484a282c14f0a094dc622786990c1135be6b78c91082231fa9b7c245049a076a9b6c5450a0122ce33f80ab0bd60b144b488e311654dae125825503b54da69ae8271049a08a29b3c1450a0d4d962df85bb0a9d4d8e1aa802f05a607cc20453618b7a16fc28046438c8e190c40e535f8592101219bc285066d4d7613881da9adf106c2138d58988b31146b784111b3d4d6e22881450a094d663dc8406a1674d64858850b21654d6628c851322dd4d5e6c58c37082235929aac4510a094d4e31a805d0cae021c9a8c96f10bf254442f523fa47e491425a924ca69f1ee4204534d83d608aa9a5c699018a0b5a9a4c27301c604c29a3c6110cad4d1618d8cf38dc21b7430444578886115a66bc61108b52e7608f81231fe92e065ce8b811722332c1ea8cd697230f241e68cf297032e745c88b8107962e0a9a1c7110e2a10129a0c28301660b1a22ec61708b923ee4a888fa90e72544439504391fa21d64718874a05b40f4821851120594cfe0b38210899b16ec08284cca67b040c098533b904e10fa99cc5b3105e13642e747f581c603743fa8071005d4cde221861708b14cd608e8b2aa5e7185401b92f2a66722b444a5331a62a20d440e532f889a17042df847a81e309ec078532d81660b1245fc99b117d496e996861d0c32496a996d15b0c2a4572995c14f0a110e9e21c83a6a65300e422c8083264f216447a532580721162991c44d00e6043c23d5321805e4abc1a583baa63f02ec255531d8b7e1b1401781e704b14c6e26c84d316454c662d985cf041e4c5e4aa88839346220a98ac7b50f661822078c103026503b6076801901e14c4e05d84aca6231edc2d087f0a58b170408792c4a61f02ec257530d8b421fca985c6210d1a1afa097c103025d4c26476895b92ba256a983c04d257e00ba982c7b103c60fe2981c5bd0f862072117c71f029e0d42116c22d048a08ba980c3690a3a04e40b752ff8c260a4a97ec63900ce11b297dd12b25f3021497bc89710b3267442c52f58db21bea979c27f25e30de417d8294a5df01740d88086a5db1ee440e52eb92f22262974c93d135621da973c2db22554b9613f803d05fa0a52971c27f06f20b8c14a52e181ce085c10e8258a5bf23dc4bcc98d12f14b763e78738909b21344c4873892171dc40d683ba8523242c4cd88f2839b00fc14182e50c3e0a420e2c1cd038a096296dc61b0086147422e52d98c0a17c422f52d78a2a04ec0b752d58c3a0df414a52d384c6090c2e6888b1356254a968c16f259f226c438c97f10e14b363c4879310394b2e0ca875903821e14964c87d12ba265a3cfc249048e0c7c40b83bc8f1f1b6418f46ff8872064c3ad83a90f0a23344d5898e83171edc2bc41858316006c0c246ab8f1e1e7c40e46a7889e4b222eec6ab0bba1a9a37cc6f9101a1bfa964c699018a12b2963c5df0ca94afe0a0813f04b1228695f88a0a58b1b8c26652938b821b8c26847f5842e087406e8259027e4a4a3f9c7f310121fd2949c28701d200bc10b821d25254a8e145838d25454ade0048003256d22ae2e084cc90ab2154455490792a2241a47fc99b1215211642288fea587001c000863705394b0647f92bf933625aa489c44b122522b64cd88aca57b24044864933909a24ca95dc00900024ae631a846a92db195c424c84912d9231642688c49203212448052b78cfa127a451c8a3133a2302458c85111614ad64ce88a2922718ac22f485190a2244a959c99b1141230e46188af931a22ba958c6370cad21b64c1886c8d8b069c0d5802e8d831b142f786c0a55f06a40d2802e833f06840cf802ea55b1edc0f68578a5571bec31086fca55323644d5899ea54f0e240a18350811f023c04c802e8eab0b2c18e474f8eaa17c43a74b9d973a4a9c1e983c717294a9e5ce8d2d078a2ed25cec3d107860f3c5ce52a58dda1bac90152a382861c541a852a1848e0934115529f8c1e1dec399529d8492093c11551b587560faa895c27f05210d76895835d236946ce8d9929d06b20dac897529da3720d6c8a35077a0ee41641b3909086bb0d748a8835b237544ae895836f06b20dac898529b94da139c535529990124a5e0f5840686bb0d741b9912ca36b4a5c895d1b506c60de489551b5a27e0d7c8da5297a26646c41b391d4a52b1bac3769238a36746cc89b835f23954a4e03a8258a08f013c22f4ffd809a06227f8d2931fe200cc01b90469fe34a4c7fe803d1fe14a4e01a803b00823fca948c26f087d) (ReplayFast.packedGroup 6 0x50ee3b4881ca8731ef420394378e322072a1ac6572867212444b542183d65082a18c49f10a2223aa17c03f01a950b63db859d0fe150ae4219429912a0a52a13c2c927d2093c9a7542583be104410942c584be508c20f82c4a847164441285cea8430b249f4941f90261022a0ec1df28371eb41fd5419907e1762838c2ef20e1505e13788330ba150564bf88e6a82705e40b9802ea8230a841de82530f1d503e4b289410a5d4f6641c93d8a79703cc11d93caa81b0054484846ca81717449d681c0a81321244bb540786320c7c36e82d6a80b227c47e540384a6076a34dc2cd0d35500604c80e1025d4ffe21f93bb03814ff695783bca7f71f0c2be53f9852e0ea29fbc6750df94fd60af81bca7e71ad430453f181c2036c01753ef8b5e15ea162c7ad03be1644412826312a6255446c888312fe0fec10987db257202ac33f86a512ea22b416253c18d9a4f029f6c04d01d14fae08193e985920c729f3c0a301e12236441888c934f22244d353e5814604ba9f1c6750df14f860f187b107f515960f18564a693040c9a453df83460ef29eec0a127414f6e08284cf0dfa121c099532da65a173a9ecc2750b4617629ebc1ed0af54f5628a9246a7a7093c09653d1890a04ca98bc263262d4f3e0fb87c30af54f360af8210a7970fec161831ca79323b49e3c95b0ba14f16081831ca62f4ce498b8212a787040c9bf53c181f213029dfc0bb01dd4ef613d85d8a77721f4476538383c21eac2738562a6ff1b6418e536d8dc60c729b1c2c3018e1a74184533b926623e2996c7db265325fc4aa406b90a6254a034c06900d60962992c24312cd4c6636b84cea603186c9ce52ff8b224eda97dc10706314b9e36c831aa5c723844af52e185860fea96ac14f0e3e0d4a969c0c7025d4ae63ec86150fb54a4614593628feb01343fa4cd7809a4b82459c28311652e46228936c936716cc96949b18eb24e0a4d7c263263126b62219328935700dc97d45cd9056173237fc3cd0dfd26a62da937e934700e466b445f889e117a4d0c3c51721267621a933a88bb110c22e499b88864c924cac6852659263622292b89313010496a49838c3a4b8a4aec27f25fd254602193009297184c973428d84fe0a32163c283058d0b1614182c48947111c25145cf8b66173a233c44508cd11b6222846c875310e41d4429f85020a7a14dc28105350a76140829c85330a0414c449f888e127a1d2c43907490e8e21c83a287ef10dc1fb429384fe0a4a147c27f051d0a5613f829486730a1419c48f1886a4a4221fc435087d1166221845888ab110c22a44f3889213ca234c44508d111ae222846a89e3112427844f7889213da2b2c5b50ac913062dc84c0911723c444548ef91e223ba470c8f111c1235647888d484872574121493b92ba24ea443c95d110d247e4ae891e91c725744a5487d92ba21f200ac8e3002922f647188bc913f238c44f486991c621a2430c8e310c1231e47188c6909f2544427492992a224a2433c95110cd26064c18980923b260c48e48b5930622d249cc9951271232e4ca88ca928326544a0497f934626824a3c9a3128d24de4d1893691b7268c46d48c9934623224b1c9ab12c5214e4d58852928b26ac4a2493d935624f248bc9ab122d23664d588d8919b26ac466497392fe26224a7c97f129d235e4bf88d683cb26340f24925931a2492487c98d121d22ee4c688ba90c726344314923933a248a45cc99d1171224e4cd88929087266c421492d933624b2403c9b3100d25a64d6880692cf26c44034965935e201a4b1c9a9100d1a1e4b986868bd725942f5496192c617aa449c9610bd522464b485ea911f259c2f542439122090a445c893048521fe447824290a7222c12141e590fe079200ac8530029213e42780149097212c00a4847908e0052421c84300294bc613f861525e14ee602893b487fb10dc1fe43f5886e0fd21fcc43707f10fee21b83fa8ac716d42b145298b6e14a2296c5b70a5914ae2db852a8a5f16dc29744c58b72131225fc5b9097d130e2dc84c2893b111c24e44a1888e128224dc447093513d622484f4a76f16cc2e645c98b6617222e5c5b30b954e662259398a72b16f49ca50bd84de42f20c5c5bd0315411e2259046a6e30a249b8536788a24d9a99cc26d26714d063429340a63f113c98f532b8e3e4caa987c44f261d4b6e22192daa5cb18649725305886e4c12989c44f26254bf622292fca5b3013c96c52ad8b424ab2268c5c109a115d62de8574a76b112c22f44b1889e12c2255c44f095512a622784a8a54f0a2c95344cb8b82132a267c5c1099d1406228850085af0a2416b434d85160d321a8c28b06a1142622885088a071144281453b8b7e14ea1aac28b06a90d3e145834e86a70a2c1a9447b889a11ea256c44f095912be22784ae8a0f1144283457d8b7a15f22bcc5bd0af115de2de85768af716f42bd45d98b7617629c8c44d27214e2e1f1938aa6c311449b0534b85124d2a117c28b045d244e0288912a767188c3a653b18db21bf29d7c1bd275b255c43dc99510f522364468242a75744d489c8043027605bc821d04308b54ea6469894392ba250a468c99511a14e9e36c86f6a74b0b2420153a382064e8613b8132a73f07ac112539d8e6e262e22d88fb131542fe09c9190a17342e485f539b90e6262a323c6470c7e1e929ccc62908bd)) (q (ReplayFast.packedGroup 6 0x9c07755ed887e57aeaed8780abd3009c07555e7917e2252af2c531099d578e09e870d09e957863138752abbf19f435455dd8826315aaedc8ef1331231e19c88c7112102be4c5873880bf0a04057805f002957662ff874aabaf303469184111a41575624782b8aba74acc14e55d1803e03aaae7c01b004e03a2a88c05b2a214b7628a870525b9573617e912aab97154c25052eba5d61a92ae4c6350dce1952ae3c635257b1bb432a52b7896a4adc95e92baab8b18d432a54098caa502435255c3a57a127aae0d595052556fe01c845b264e0212adec04528bd56ee483888eab7300e447e88f510c2212404383cd268d56de1e683d518cd56d62fb86c2ab6717dc35d55b18c4e1d2c2ff86baab5f050c1aa55ad832a53a4ad5d2c9037956a63728654ab4f1a3498950bf8a3a42faacec0452b3a0a4aad2c05d010d568e3bd8d02ab4317fc3a6559f8e264d6aacec897109254eaa2fd45f0525566e02e81b7010d564eac9895cab3302ac068559785e244aaacac89d11f61162ac9c635112e2124ac8c6e90ca9563e4a18966ab1b00dc1b3895cab1750cc32a55898cfe224aac3c6ed023e2cb2ac2c685093d560e5e2957daafa34eaac0c01b27694f1e9e388d2aaff154c618557d87920f346c5557b896a2c8aa1ac613286a2572abcd2f7010d55de97b912aaaeb213c44e554180820dc40db9540aae71a349875571803e03a2ab7c625277155b644e886701a955ae31a8466aad3159c987556781661a1425055658a3a116aab1c62b208d5586469887d03791a8e37486a2aabf226c4b98734aabb1c4c3a5555b829e1c7c1aa55598d1a1aeaaabc003000a0b1c4618338aaab36bc1e68d2aaaa732441e48c74aaa31ba4352554f813e2e3a671c41119c5553605580d4aa97218c44c55498c461d42aa3c2231ff955163f4874ea7534ea4a8555438c5254d25fecbff17fa104c604554182da4b3c4ae553f8c6a0174236553d82da4b3c149553b8c6a4d1a5c9c53126b52e360a2818697172e345c58583172554e63159534aa6f25cc44d553580964ed2a99c71326cd54c6212899caa5f10dc3d68962aa5b2334472552b808a1154a94d4052255549e1448287063513f627e853aaa4b20ec33986f6a86f1c74a1b55238eb60cd41e383a4aa431eb43ed551fa1a247dc1be9136aa3b00bc9c68754aa3720fc9de5519863a0c7c16682a50c11545e34786baaa2b202c40b86f6aa271d640ca852ea96f09b407c94b70ba1544604392f70525543e3ac8195105609a40de887710fa24f44cb852f0f0a11843268490a96307dc3e1857881ff2094a58409781fe0404017408d812e0234017550d83be1eb41fc550b8ec206741d442138b22084aa84c1950eb214b2a83c8d111b9541646d8968aa07227c448550186661c8c1cc54ff8c3e116aa7ec95712b2264c4c0878510061bbaa7dc5d129ee23544af530781720a2498354e5879a5392a7ccc7329ef0f340c9875b075153d617b82f120c942968bb82ef214903069a582890afa03040f882d70c0200baa79c4370f5a1b344b154f1835a14eaa77d3ad0ba153b62c18b66a9d709a40e054e98eb21e02a73c193032a31baa72c19329bd538e0f38224829b05340a48258a9c3064c0ca8d32a9bf20aca05c2692815537600b801f01dd536e1338425104e0f3c21f54d983d60962a33c59f0bb1381e08686d728cd37d60f5840896a737d426a8b4496772cec7168b5509aa381a59dcb3b09b2135c7014b3b96a6134c59d54d78dc6043c26754d5890211fc15d54a1833a5282a69c35729660d72a68c8db11cd15963d88564a99f07ac9ac4b0987862c22a66c7150ea1532e2d1827526994cfe0f08589267d53260f5944ea98f0b2420440e7808e039a035c5b3032a01ac2e8488183be10dc12f8881041a044c08d94c590fe21ec0dc4881910a220443d8853022a06e2a61c6270e99530602d829ea9471b8ca5154bf82ba097410854bd838252ee43e88d290f306f41fc88db10f15266a4c8210a97306941db54b78982247648e8958a60b0cd498254b58b1a09a4a5854ad833a52b2a59c143069952c69db94afa6521f62a56c5b7086e1d8419a83a729572354403532d904a4cb2a54d38d063d529e228844f0aed529636393caa947043c18f54a18ec20e9aa4fd2c526964db2a4ec73102ce443aa4dc80b101a52324d3c9a70425526644388dea92f21ec43f549583aa0612a49c61108b152464d387d8a91f093c2bd548b85420c6c18c881729155236150831f2917094c1de536d821e4db2a44c0d110d223f2a43c657290b212447a548380fa520614b864d057d51fe18192f4a8fb1b5c9fb547b820a028c099545d8db25172a0cc275283151e624786fca8ef013c9cc4069809201a4017547583aa153aa39c46f099551c699493b6a8df093c099546d83da167c115546b8bde17fc3a85451859e5142a34c94112ad519e23984ce841f057c107546584e208aaa31c94712a9518644388eca8bf501422d545d907e4fdaa2dc8370d6e4bd2a2cc4610c9a515e03e8490a8ab204c9f45453927a254c2e842ab855651461a3802ea89f0b249a740df81be4c72a0dc1df2835513603e81c0a897079c0f4802ea89307bc12c541b883e506aa23c1eb269d51162e893ad0385510e40588110fe1510606a86a912fb21a44be543f8d6a4e9aa1ec2c90609) (q (ReplayFast.packedGroup 6 0x2cec00a87830162264c43f539b9f920c347de847d1f4e12d40b896032ac63a8a42dc85710b621144bc846b0bb61aa2432c5ed2b6905c64328ea31fd616fc2de81711faa114499596570a064d84b268f451da2006c09a87010be23fbc1b4939b1fc2146c9da8f8d0c3646429cdc3690b7616f4a3b88710b4a169c7c687c503f6186c39c939b12a105c64328ea31fd616ec2de965b1fde1c14b3c8fe128ee16942d38f8d0f8a07ec1118f710c361444768837b0086599c0b85679acb63fbc1869678acb73facb3e957f9fc20c347de85532afe143c285965b1da155fe1868fbd04ae16ec12585bd0b82383c6f78fc9096a13547d393d1167d21967f5830d1f7a16f4432967d1fc255fc7c6964d1faa5a0e2a9850b1b8955feb3e8627061a55fc7de567f823a12d459b4207818e092c12885bd02a6081c11385530a1e30faabfcfe1018e16fc12582510b7a4ed4489801b1da2089c28182072afe3f52b3ec7e92ce521967f58b611fde21947f096752cfa59ecb3f567dacae3f54b408f8d0a223bfc30e803d2cfa116ab40c629277159f601e861d11fa227c1778294acf70dbc7b85675818e59c62dd824b04a216f4b2448718b7e16f428e85151f1a3f549cc801b0a0521967f7830d1f7a02b4b3e96752cf63b4410380d510ca21c4b38567f83aa3d62b3ec03b1da259ee1868fef2cae3f54b3cc50d1f7a59de40a9622aceb0bbc77f56718076081c28d817106f63dc2795c45b280a57ca186c5bd0b820c3498f8ea2861b59bc79580ab2c7a3fac33f80c70b7616f477f861905fa00f418696712cea169ca20c7c51fd607eca2056759fd60bf4b3896738b7616f42d256719ee23fac0638815101e092c1288fe10fe208ac3e9820b17f559be2de85c1018a1a6425856698e2a0d4ab2fd63d1fd52aee08e84b515752e2eb2b8fd496c316f45b085bb17161f142d25043a08605aa5c5cb8b16c2590440a880f0b7616f42d28bbf1776139c7ea93610e261fb25f0d5630fd92f762de85c1095612a400c85ef27692f5e2698bc2974b03ec07e8842973f264c3c24b8b8b7a2efc5c596412cae2eec2738fd497172f1c7688b610fd23fbc5c594771f1a14745dd4b8b9ee23b4412582511d4608941028b5e96c316ec2de8fe12cd22d845eb4b778d9a03e49924b619fc22f745bb965f0b7616f4b348b61174a205412582511ee208ac11487d3071e3fac5c58303083210942048b9e97bb597c7f085bb0b7a59a45b08ba5049609447b88229085e0e3c5c24b778b7616f45bb858316f12f5e5ee8bd717c12e2e2dd85bd171559ae2df85bd2c8959a65d7824b04a23dc45c296692cd608ac0268eff06be3d14b36c143030d59aeb348baf030959a67b88fe104960944768822904122d7a5d7c815101e2ebc3f75667a7361ce2b32c3bb077a0cfc1548608974b2e94b2fd6652cbe3fbab32cfe10b76599c2de8bbe974b3f842dd85bd2cca2e145d28baf16c32d84b348bdb0b222f72b34c5850b162f825d7c5bb0b7e2eba5d2d665170a3f8440a85bb0b7e092c1288f7104520e342038ba5175f1d142a74ba58b7a59a45d78ba508262f72b34c5bb2ccf599c5f0858717a5599e2c18bd78b022f5ab32cf591dfe598e1b58f70acc3205440787eeacbf205440787230fdd597640a880f2772244c31487ecac83590440d880f0df9596e4898f8cac8316ec2df8dd12c8216fc2e08fc909a636dab2ac51d0a263fbcb27d64d1fa9592e431885aac8316fc6e95415a82a1f62abbd57701154ac60a285089d0b3a8c3088e892c96590473d80432c9e116c47a884925621dd4021964f08b623f4430887526ca06c47428ea906f64644052800d010e390a742c6270e9e1d443f487130e2a3a7c74d8e85041204ec1b0816eac83592c751965b2caa595c74d86112cba590443088fd12e2116c958850b0eea551474f565d8b76092c12885bd030a08ac3f485a4acb7595c74d8ea30c2216ec2df8ea92caa144422d88fd11ea21844249641256259663ba854eacaf16fc2de9646ac97592cb2ac0451cfd594e3d29364ac97592c751565183624d92b27c51d0a263aa474d964d8e264d82b25c3570c22570473f5649844a169ab23c1450a055916228932aac8723d442488fd10c218d402e8655064e0212b1fd63f1d2159062df85c10362074c72195a5010e3a4402d963fa7223a02b1ec5bd0b8258ee34684a8a56318442df85c12a763a449c892b11d0158e63e181f7081158de215841f173d1c2e38587ad067158d62d9858d0e4e1734a76d3790f012d865b094ed16c54bb641b92ecac670f7c1de5631a90a19529e9c24527a558be033829cab9702b4ae5562d85fa2622b15c8db07f1586e17c961aac5313cc006846cac4713942bf9622ac4f18741bc82f92ada0a52b12c7b70ae9588e2ba85531b89588634786beac3f1db4304561d8c2644aab0dc377040a4b4414a5619823e2c92b0bc68d0959585634c84aeac271834ae49433225558460d8854eac1f1b9c352560d83ae072c12c560b8b4a07b42d7560983da15f2b03c6372c0b016c14e5603815a19f424f56018c6a017423555ff8c6a195aafed2b5108d57ee1d58350abf3204440595f78e921fb2afac0c3018a1022a78c77129e157ce02282949ff300f401b8ff8abe30b3c0f98402abcf04f41af83392bce0a52a66c38d2999229645d88a4abdf) (ReplayFast.packedGroup 6 0x3d8a7acc5bf0b823c7c9c88fae9e8b16fc2de92b09da3050c1a94e3facae3f4261fc55d187e00f477d4c3f9fce595c7e88705000a183c7dc80ad1da230fcb408f890a2216fc2de85c11b8637146da845b09de125471f88f29da3595c7e880051036203c2df85bd1fca3f1c37a86e71bb6374c2738dc8987f09fc77d4ad19e364e447d1455d800a2b444898ed1187e15747c44e3f91fe111c71f849e8abb00fc00286112c9a3f4405684470b7e16f42e0855d1b8637146da8a6708b613b4277849511e638fe421889300aa119471f455d807e0014308964d1fa202b440d880f0b7e15747f28f4509ce1ba437b8dd29e8b19f430884a1134b23fc47984588abb59347e88f451eb21c8c063869d1ee215747c68efa8abb16ec2df824b04a215742738dd11bae20943ea89a512b64ddc1158c2e9f1b3d1406385bf0b7a373c6ef84e9049609442de822b1ede30c420f84312bce33f41c68f429ee359347e885bb0b7a170435b8f8d09ce37646dc8f711bb53e362dd85bf0b8237446db8dd31ee3134c7e34f598b7e16f464d84e719313d1677d82f91edd30fe76880ad2c9a20547a28611007e3d6461f845911fa21a475180d51dee0be47b64ea38b7616f42c48ea2987f031c61f4f598a16588a7a2d64d018e20542dd824b04a216f47c285532c4637642c7822b18613bfe43488fd08b13b46b2680c71f6a3ee47bf850b187f16ec12582510b7a37146e38585045630b2568d64d018e095c12582510b7a3b3476182271d92154c7688c3f0a163aeca9c8e471d8a04b408e8ad09da33b0c766964d1d92154c40a96230b7616f4751c58f1bb139be2a995e29c7f18bc9978fa29c331c540a1838d06a537de1d592a29717187caf94b358b7a170498f49519326259225cc269111612e22e2c5bb0b7a1fa42d541ffac96021202fd5630b76092c12885bd12265922002c1ff1f1a017c00289131da100160ff8f8d00be00140d885bb0b7e54e42a78e6f0f3a06dc7ac41ff9ee23bfc30f804500be16ec2df80050362153c3ce8f5906d607fc7f582fb2b2a0a520ffc05f2c9a3f540ff850b2cfa3f820ffc95103fe17124a8c61f1dfd171602f8005036216ec2df845b11fa227c2a7879d1eb23bfcb318292897312e42e2880682c7019c31c846a82af1c14b3392d680bf017c7c6816310e23f840ab8fef1036205440785bb0b823f24a3b8feb0fd61bd43e68e191bee134c70e4871809e4e649cd416380be3e34245805f1f1a058c5ee8fbc82c7058c02f8f8d1f9212d423e8fa688bf140c9b080210bf24cba0b1ce6f1d46095c12585c11f9204b408e8b2282af112c7f780050b7e16f44a88ed102c614540ab8fd526564d8428188711e8a17c496c801b08fa122c7f5828508be3a8c7e48fa71cde3ef4222805d015a12d4425890f2c0525467f796571faa14347f09681273525362df85bd0b822cd42738b3680bf3fbc5c5805f03ff011477f4171836224c208bd3790f09017e00281b112623fbc02f8705022e186c22d88f912e61ccc0b887c52ce63f820b8c5530f9a597c7de405f822e3fbc30d845b11f225cc47988bf11fa001471f85bf0b6216f47ea845126563d1402f96571da1017e38388750c36110c1b4895102721ce439b825d03c21c2c19c83370b16158c20f81931292253446888e1111653dc02f941c822f3fbc30d845b11f225cc47e887511e622fc22180051c7e16fc2de81171faa11449958f45050a1c1c0b88fe12cae3b441b4895102721cdc12e81ff066e51042c88738a88316ec2df85b10b7a170470f8e01033a54245d2830d928221fa0b8cfef11f225cc47e88750c3605c43e285bf0b7a11449958f450b76595c2d48ed103f625420b8cfef0b7e16f4228932b1e8a1c1c00281b10b76596439941179fde186c22d88f912e623cc496800503621c1427884f50276045c18681710e6624c63ba9364861b00140d8880f10320f04b294171800a16ec2de8e0f032a09a44128121a75e4eda08bc0051fde186c22d88f912e61c14479892d09ea04ec7688135129e06c408b804902e20d5c0c081fb0242166a08bc61b08b61c1447c8973022e05c60908738822f186c22d88f3125a1c1427a813b000a13c447c967b022e04863e88f70822f253c4b9861b08a61654a878732800b0c347de81710cfa045c7c681211fc251047ea85530a1624c4abf8fef0e0a13d4008800509420a4422e557fa8823f54090957e926319f44988933121e23e4250800308b951060908fe102e2045c7c685bf0b7a11449958f452cae3b4402185190272117447e887502d608247b84e1380de4cba5c5c51d0a222e2c768412182e2045c7c6869d2c82205440785bb0b7a16942d381fb02423a8c1118ed10fda010cb2a964d08ba37147ea88fd09de21d40b541218b7a16ec2d385a502e2045c7c68617061a3ef433e869d015a00fca2082ff1ee1045e0b8869d102a203c2dd85bd022e384c090539b902a203c2dd85bd1c271fb42d24b61896a36e2090c1211faa045c7f781710d3a0c347de8815101e16f47f087eb0a1a24562a987cd1c2504862de85bf0a064d842f89580822f593c315872302e21a741868fbd088e2d84b208e3f1036203c2dd85b10b8254d473789131da24dac09d803507821e7423e8fc90dea3e9c2938525096a01749cd8915121a2184480808308d6044409081170bca)))) (q (q (ReplayFast.packedGroup 6 0x5a047744559802201842aa8f030ab61564b3e8fc28ab70bcc77245598ab25a04b3e8f948ab302b400286112cfa3f3422c8557823e52222aac011000a3bc433e80ad0c1a16ec2de82f72aa225ec433855489df031c12b85bf049616f47d88131023e13ba2aac0d503f6169a294c5bb0b7a227444c886712f2035435481fb0a4f1f142d444ef96862d342738b48898b3eac9c88f1c897b1d6c4b144bb8d1e0b5a25cc6370c6a019676c93911dd90186b3a8010802708942d44011800a15740088ecd1d86004c76b8ecd1d76031c1258251044e018476b8ecd1d76145c2de8dc480c30a4428b860f007e116c47c897311e621142238e310b7e16c42de85530ab23b24228932b1d660a1438380610eee1de44498681092a259c4a184b90a5214b4032846a897316ec2df85c11bf6161461d42918b7e170431b86351d5e4e4475f40618e0e1ccc3e88eb6802700140098ec90aa63b140638257049616f42e0847d09163afc723812d2cfd004e22580ad088e16fc2de932b1d664d8428182850bf217c409a80212a6a4cbc7238ebf1d8a00cc25a805d108e2404b0040118aba031c12b85bb049616f42e08c3f0022595c009847d091604b40308fc51f3e399c25a811d16662ce42c08b3680c3157461f8011002601842868fcd018e095c125847d09163ebc0968e77037712d408e894c80c3157461f80112cee004e0028fc3002606ec030877b1ea2080e0ea936483773f0cb2b8fb50a1a38ec0638257101e16ec2df824b0b6220642de85c10f4a07547d8847d09163e64731812d023a2ccc55e8b41167e2cf425d81950f5e155c29284b880c33f0cb2b8fb50a1a031c12b85bb0b7e092c2e0854f1c2e3ec40e9812d16a5004eb2b8fb51f861c14002860f0a1a112408c8815101e299c447890710be004c31487eb1f821f346e640139f6238ec06382570b7616fc12585b10b7a54d423e8e63025a3e64019811d167a0174b0085270a4a12ec0418b41167e155c2aa84b8802330fc2ae80052cae004c2218611007e00440308fb51f86142c382845b11e60464449827f1de104662df85c10c6e18d478a93911f31018601f80050c22110cb2b85bf0b62170405681191c7a3f740308517134623cc47e88f5108a4acc47f88611092128424f855903763e7c9c896071e3106ee31a805d097a06ec2364119807e142cae5829108b5018600286112cae3f747338517090a116c7cf88f311fe080c24f4011987e1574009803f000a1844b2b85bb0b6216f42e085e7002238f47da8fdd015a145c22d88f311f225cc08c8e6703a612147cf84c500c201947e284b51b7236ec5dc855b0b06171c429929f10ee0702262d657090a3e7c4228fb5131a080e25a8fc48233595c08d81188377195c04387770ef2563ca8441198a2e00fc308845b11fa21a4067820b1ed900462f385df187e1574009803f000a18442df85c10a16116c479892d02323f0c0088e63037613d400682031e2a08d69c884908407574c47941bb807e1844285845b11e64acc42285df0b7e17040dd96011f324e44b028f14837738ec28585b112221b3c2ab87af007e1844285845b11f225cc47e886911e624b442285e70b061ccc3bb877912c6259c4a9891f040613140dd852710a1080e11a80fb040617420ddc91f0486171c26040118aba04647e18e3b187e004c01f80050c22142c22d88f912e623cc49688450bd2179c2ef84430b6200443d78557090a3e640dd86cf10a213bc2928527174a24442c187330ef2259c12185c71f6124462dd8dc690a3179c2ef9628840700fc2c28850837712147cc81d300fa38ec2dd85b10b82119c235852700c23ec46dd8bb90b8e525c0dd4011807e1844285845b11f225cc47e886911e624b42de85c12bc613d479e8011026a36e40e980490b7616f4101877b1ea20e247d881811bb207ec428c4d5019d080e39987d11ed1046661f855d002600fc00286110a16116c479892d11fe179c2ef80ad0aa6127427884f5001a080c78381191cee12147d784b51f99046647a884911fa227c430803f0c224d1c4ae86550232021c41483d32b59080e2f3855d187e004c285803f000a184422d88f3125a154c27a84f1032e04d400688ff015a127447a884911f225cc47e88690bbe080c42893470c22116c47e88610ef624440d881d5010e394a488c77b0b7616f46ec950f177d214605685bb0b7a01f402481d310a21ddc3bd8dd9177e537c0df84b510ee24f429748518e6e0d5c0c081fb05de0352101c55d187e004c285803f000a184422d88f30aa623fc056849d0406121477684b51de5080e2ae8c3f0026142c01f80050c22116c479892d11ea21242ef82030cad1f1e0ea8ede840700143bc87770bce38cc1014013acae00147bf8f951f0a183c38285530a1a1f1c4b68b61002624d477440138aa6111cae5891110a224cc447801309e92d862df85c10c6e18d44c3cf1127223dea4b6cf7f0b7a17042428f7b16c23e0249ace37000a1ddc3bc803d0a1a1c143078203126a227c3e5c2ef2255080e34085b10d06259c4a1855309e213d40cb852f08c2124208cc203023207fc06747c79f2a595c7c2850d0e0a00143078e370b623ba413f87c70bbe3dc44b689868f8f14342a987050c1e111cae5891110a225cc499888f0e6613c427a86310c6618d43e387cb032e503a7b8c7330fa2) (ReplayFast.packedGroup 6 0x2d842458c3f02da001c2f58b5309720754a3b80370a9e14a43ba8e3082db18d431b8e3b1eb238e45b0847d089638d431986310bb6178440d82570b7e16c42de803509720a4c44a889d1136226445f892d10e625cc45d816d1c6e4cac28193611e7604d401385ff06720fb418e8f9b0dda048c16b82d9065d05b609d851509e605b427a87370e7206543bc87ab281d38ee31a8e3916c20a7c3ce847d1f364d940d895391c7538e631a86371d2238e428e85131eb2593471b4e399d22010c75784b89c6b16fc2e08e39272238d2757c5db28bd3a4631a8637053e176c32685eb0972595c59c80451c6e3d64288945e9d0b54dc1494e83855e3c4a737c8f712f21a8272fc2230b4d38f679d93911e1538ee23e86370c6a30fc01a85db0972558c1498e91113a047442f808a9c6f16fc2e08f1927223e7a46bc88f0fe10f5e2dd85bf02a64dac2a7429f853e0a441eb804109710f5e25c86370c6a1ddc2ed8293112e212444d88d7113a23ec42f829f1c6e0a4471d8c3f036e4d943ba865b07ae0ca40454e3b8bb6122c22c8b609c6f02949b5429f8c9a0a7c0e982c0987f16fc2e08e5f2722393214fc64d02a612e414f8c3e9c6318d42ed8293113a225c47d88490cb61b9c7188b6108fa3e6a718c5db08b130fe326880f0b7616fc40c89838f4a153a448c5bf0b824e4478747778b7e17047a793911e190b1e2de957302321ddc447881504a230fc0028f590c1e16fc2e082c727223bb47cc8f3b1e4a09fc22387070d0a2584424894d1f350b1e0028f590c1e3b6478a8f131e163c2413f84470e0e1a14448889f2b1a121472641198eee223c2f58007000a16f431785e50bc618dc31a84b91eb22d4cab98119058e3c4c785932f00aa007c0378e4d006e563444a89831e1202cc421813d2cae3c624c1c81504a21a3c1818982858f001440a85bf04a217049c882c7187f1a3c18180b91307101c16b42c78c6a3cec1b385bd2ae604642f085df1e4a02cc7b283ef05c60b1caab88ad112a260a5a9c5bf0b8258fa3bbcc3f0bd60e241d594b3000e2054128840916a61dda70bd2b310ad38361bc8f0e9b7317fc2f886c296a702e4026814305160eac9538605054600ba25cc5bf0b8212e2447c5eb000e00142de9657111e3bdc73f9573122659f47788ee91df61844285845511e624b47378edd16a64a8c1d58c3f9036095c18f4b538bd64a8c40d881929192d367ab836b1edd2cf6b2b8b391eaa0dac7b64b398f3a080a447c889053e17ac003888f009a0d5c59c879d0a9a061c0a18b37966e0d6c1b58f34967317ac2df85c126ca080c0e9849127220af259bcf4b06be3cc249ac86112110a7e2f58005053e24d43ba861312262d8432b8971113e0a3c4b6c2ed1ec524d600288c1808a184cae0429f800a184c14f839f808a570214fc9350bd6001448986132cae095440c8b611f0a3c4410183bd1e9a4a8c79c870d027a0e7c19b88c1118a4ad444d829f00020a4a49ac5c10b7e4e442f5891326ca074c248488f9d0a3a32444c9130bd7001c0028e7b1d5a17ac76a888f111124461d5834e911f184ca3b8ebb008a116447a884911fa227c313893512963ac2444ced7111216f40038e7b0bd63b54ab98ec3088e0014756861304fe0a44762888f1d7618a448889611092253630992bc926b184c148868f060656a435f49118b7a001c73d85eb1daa55cc761881b101e19e43428eb106061bf435f488f8c26011422c88fd113e0a4c1bc8eb68bd7001c73d85bd0b822534756827f1222001430980071cf63b144b682911dae222422385eb12f2258442486e70ca61a8444787cd1d7621c47664911800a3ab430989350c56244475d4a678b7a170405d84b092db19f433f8ec32cde3ac249acead000e39ec0028935208e3aea4a6d31f1d8524d63098911808a1164457c8fd113e565a447c5eb111e25e447d86a10e4e1152444c5bf0b7a1c143838ec92c8a3aca433c2230b7616f42d3485184ae092c09947cb9d0659bc74a47af83a64d923bbce852d023a32399c2830c1a5622351c3cf0d0306f42f4d3bb087d15667e085531fb1001e2ac80068abb2224403455ba90a4d1a2acd66f1036095c18e45559ed615547b745578e5e38722aac7cd0a1a1b9c70e45298b7e170431b86350989018617e82e51e5d0046003963d000a002444b88490c26001c00882912b223b52008c0050022595c004889912f2227447d82ef007a184c2de85c117ba12a433c95511fca3f647c8850b08b500460028009113225e444e886705de00f430985bb0b7a170425585a70b4a12a405381fb0f8a19e4066811f0d463f2a003c0050b7616f40088061000e00f42aa82ef0012227443385291f82169c05681fb01a914a60028613007a0bbc004889710921ba429481190ca914a633e80ad0a5115560028009113a23ecb40803d0c2616ec2de967d0b4e07ec22c803d1efe3e547b180ad2c4d12860a18180801300f430987ca800f01842aa803f0aba3c0cb2b8033000a206c40786f71dee001c2458e4a800f183401f80090006001c2df8f7f16c219f437482f72aa225d447f8893094213b42758e0c8aab15542ab881b101e1bdc063800504ae092c7e581312b0d155e2ad80612d0215642ab8ee88b8f0a0c34285eb115e26522abc0050c1e595c77b8ef10a2202b422d85571de5058e25a81628abb)) (q (ReplayFast.packedGroup 6 0x240400a8961014e12642588f1488bf05640a9801104aa16fc40c85bd0b82193422884e526560efc22f8f1109163c5cb2693610a0601942ff8027078212c478a84b51bda34fc3b0819d275214b222fc5bf0b7a11449958f0b053e05642dd8611052259349b08f1f0e020da49ce91910eea584214fc5bf0b7a04ec09c8f192c8a3c2a148c0451db106ee13f8989266626520b6c37d06ee3ddc1b895391e220abc7a6415982b20a4414f816d06ee3d8cb2685131ed905b614f964d052201043098159002216ec2df845f02da3e1472d850f05263e2444e81bb10be1e74b0895a482db593402086130b7616fc2898e6702da0a4c3ce889d0a9e217c977445f852201043098293092e1dd422f4497912e212430981190cad117e2dd85bf014a153a197c5bb0b7e1e740ec854e853f0a44020815902a6004408c85bf0b7a17041978f111f2a0df428a8f8508a24cac2819361026a009c38085ff09623dfc14f8e5b055e3e5440788190c9a0e5c3d295a31e990cbe14880410c2605640a98011023216ec2df85bd0b8214749ba84512656140c9b08f47026a009c38085ff06ca12c47e1959d0eea153c14f80a51ced0a7e309827f088a01741498895108a210c44984972c010a460ac82911dd2147478342918522593477b416d9eaa054c733936b02d90a460ac85131dd106ee0dd860d2cfa3e420ddce5b006a054c9b58f4d02db4d940db877526a505660ac85f126c218ac22f862927350566a9a80110b7e16f40b6904702b25604281415982b2399c28a805f1ced05660a98ff117ba114c12b824b02b239fc7788ef7025a06ec779415980ba15fc222811904fe184c14895a526a6215c4308859108a25c444b960108da1954149875910520df41bb837102b21e0442189971276147c2748893092e3da2148c613023206c40b28293112e2124498865682db0cbc22f816d0a1e3bdc7338fc5006e01741488087036206dc14f8f548523215c4229601096a2f747da416d88be04642dd85bd1df63f447358fc70c2600dc02e816d10ae218442289712c0211b432a84e709a637620b6ce6b00ba0a440b6808688bf117c7f385151fa1117e28d850f1fb90cbe22585bf0b7a1704995964d0a064d8401385ff0962117c28d8f071cee3d1c7e18fcd0c2600dc1b284b5065e0a4a22fcefb1fce39ac7e38fb91e8612d4ac6832fac020b1e483889c85233d5c73580352b35019640785bb0b7e20649b5898280230044032416b8b7e16f422f40658b7e17040324011802230fc08c864d0c2605ac71b82911eb214a419784b9000e2d4c16382c089731c1401b84b906fa1454149953d113606c44b989310e6d14a601b86132b220bc4262c971113e5872197c5bf0b821312148c0110c9a0a442f58b3905810a460b58e370522144c287855508fa14a2148c011187e12e4aa0877702da004461f84b9006e184ca9e8377052105ae0b5964d1eb105ae2df85bd08a24cac0b58011187e00dc08c83670a064d8401085f9265e0cba2f1c6790cfa299c78a45558b7e17044c3452b82860622294cf7b00be3e8a284d3a90a5512e609d81390a1238dc38f816a82db06c414f4011890a3e6c2428eed00220d5c2428f650dda046430982ed2b160a3a008c4851eca1bb4407864d10361bf478984b902da17dc08c8eed0c2600441768b5314ce3e642aa85eb00820ddc2944555888e09fc2df85bd0b82595c71b85551a0e344c68b828f092a13b4a81455586be0dac0b58df70eed14a608c830c8023121425c816d0bf2193430980110a120104b0d964d1c6e144c2f145098b7e16f409a813b0a1238da25cc16d0bf63d642948485097114a62df85bd0e0a1c1c71b932b02d512e6776827f1e2601b47ac860f02da17f42fd85f90bee046432686310972001c2f58b5300923d142948a671c6e3e6422488930d0a3c9405c802f028615540b544b99dda3d641be8041097118c630788f30c62010424595651ef518c644a8f130c1e05b42fc864d0bd614a414980450bc514a61b3837302d61ddc1d592a682db384c776816d0eee384c2948e131182178e2458f7a8aab0ccc14280b92cde3e64223881504a23d9420382ed051e225444986790cfa0b5c1818faa89730464197cf9b061b184c4a694330525046631786370c6a046461f8e130c6205b67098e82823305b431a863702323d6425c8379052322447b2416b8b7e170471e41198c6a18dc1978b3905221e7408c8b61007238d431985db0bc216ec2df85b12c9a153c71b81b10a2604ec22d88f311fa24b443a886109e613d40b581e10116021c12f805900ae0c34297432f8c6a18dc0b682550b7e20642e0864d0eee0cbc7ac85e30bd612e41ad855527220ef42f2d2a31e15178e31a86370eee01f40a9936b036e18d431b832f1eb204645b080391c6a176c2f185e50b7616f42e0964d26ca38dc3ba85130276116c5e98bc917a223cc47e88f5174a21d4430884902d6021c32d81e10b0a016441789b2823318d431b847d023218c63bb855582da18d425c852986d63d92197c16d06e612e208cc11908fa05b41ab86350c6e0cbc7ac879d0c561d4438a8f3b06c23d92197c16d0c6a0dec7b2429f8b7616fc3ce854e823305b431a863710362054407864d0bd6046425c9657167214a49cd86f51c6e3d643f583790aa905b631a86370b7616fc326829f1c72) (q (ReplayFast.packedGroup 6 0x22be1649638912302e405a831c9113173c48e84c290e707b42bc47798d1218843044737854e0ef2384c63705391a1e343836506fa4712343d10706ce4322318c5c1020a09622fec26703791796143844d0c924c522f1c585276d17164f589ed0c11166e130826b04ce2ac22afc40d082230122aac335070514ae34c80c50b4212ba294c6db0c11149607c84d70d9a130a28fc7150e9513ce0228f2a89df02e416b44ed9352518c2e544eb84c25092274c32506522b9a25cc82b29d1125e25a8dbc892b01041be8156866f1c1c19b445f905609a4a299508871b0df41b48edc840f0c0c07541b3925a13ca0b6c38b06a1003e326800f0366081c7c8816d111d0d6e02092d1052505b600781b31dd2010400881191f02516472d816d0619081e00781b31f02003c0d98ee9002216f42e0864d06b6001c7468207256e4c7c7bf435b801e06cc77480110082081e17896128367004440d880f0b76170432681b300ba0d6c0ac8035071a1a7430686f5040e5724373896f1be6385442f84d50109081e08c8206871b0d6c0d9803502b218aca9c964d071a3f147798fcb0276184ca3b8e972c363daa1c6c1590022095c1259047025a0e3425a8bdd1036203c2dd864d1d2a3ed408e8b4109a61bf4277438d823216ec2e096011be22ccc422811d09b225ac73f86130ca90d6e3268888840f14a477941b38c9a2224b2695391cce18ac9da804f1c86017c5ee8e6b040e398a00acbad06522af2007c01506b6003c00886110c9a06cc003888f1cfe3a24753804506d6564a0d9c61102b2010c09d845b11fa21d444f82911dca39fc1b6838c802b003c308864d0366011400a8e87000e056422d88fd113e002200ac1b3008a003c30880150c9a2ce42f5815908b623f444f845f00120abc721445f8366011430880110c9a2ce42f5815908b623f444f811911ea212432a912b00ba0c9cadf41b3801e39fc0d98ede871b08140b741b380220464308864d000e00ec0ac845b11ea212432b8655105223f443088f3125a21141ad813b0e4616c4719832f1c960174b0095a508da56fc36681b3036a1494a7480f9131e266444589630abe1c2427a435b801e1844b26864d1d36001c01d815908b623f444f80091ded0a7e49e898e85230dc4149400f8022003c14880430c22056422d88f51092593408c8ef7129a3f12148c6110c9a17ac44796571fb23bdc0228b3d2b25003e008864d001e0a442f5888f16723c0c7ae829f06d63dd2148c38d001e010c008861102b2116c47a884911f2253c47e889f10ea005408c85bd0cae1dd422f95730c4e0d6c0b887150e9a1f143f4829122560dc41bb96431e960abc72b445f80221844021815908b623f444f80151e060a4c89583712c863d741578e7285233bc477d82910aa6166a1adc13b02de0a4c0fd835a871b003c008861106ae0a7c0ac80430276116c47e8875113e05bc14981fb1e060d6e2e28290853f18442dd85bf0c9a17ac4478f03008a0a4cace889d0eea217c2a781b103a65694739400f801e193459c85eb008618440ac845b11ea212430881192b210a4677d82091dc905c60b88edd06ee3cd20b8c36506c23b92007c011001e18440b8845511ea2124ae48ef282e3184402288af08b5003e008864d02b2142c2f58171001e0a445a68357009a088c2958b3685230d5c0268edf1df6088c772818906b2050c76e41718b7616f401c80451c963bec0e987af044616a43a28184801f142c3088445023216f40b88291108a0a7c449800f04fe0a142368edd09ce0e3451b429f8c2204642df85bd09d213ac386846d1a2201741c68e4f1dba1ebc3ba959c852316ec2de88950526397c77d41718c2219e433e8a672b263bc200ac011088a046412a88190c9a005400385eb1d023b64b2b827f0c263c640b8829f06b62ce41de92a31e161c3422f8f110522223c1498f1d112a178c449445f8c9a00542f580071d02595c78c829f2ac60d6e78f85110a1a3c444388f1a853f193400a85eb000e3a0476c81712cae3c64309835b1e3e0a7c38281b108be3c4414889312739117e78f96571e32205440785bd166a21c4a3b8f151e363c743f5891486b7193400a85eb1db205c4309835b1e220a44a2f435b8c9a00542f58b392a720af214fc64d002a17ac0038e811db205c4309827f0022111408c8f1f053e3c343bd959d1e22122c15e429facae3c6478f8705102a16fc12885bd0b820f040ea8bcf26ca2f445e48b870eea0e241ee87371e1e3c2c2038b99130a2e8ca8588930f620fbc46884950bc61b3c343417182e2383478f417184aa206459c8f0d077a0d6c2f240158022056414f80151e221844148845b11fa21840b88f1f08be464476c83711e1a0cbcad28e4c88bf056400880151e220a44308845b11ea21240d893650eea54ea0b8c159002a3c44148861108b623e44b9845f1e320a7c3828497232205c439b449786f63c3a00ac45f1e320a7c0ac8153002216f42e084972a72393478b803517ba3c5425a80151bde18342a98f1d1e3651dcb38401580ba111408c85bf0b7a170425a8a7d1bda37bcb0084ed1212240400a849912c1125e22f8f1902b2004422281190b823c7c30787051e2e2f7478a84b514fa122c72684972c0219e4add4497806a004402e845f1e321c14307829f02b2111408c85bd0b8229f4b008def1212) (ReplayFast.packedGroup 6 0x3ed61ea8fb4990332048954c05806e2d4c02e92f89297035c4a5935118094b260e092c90f01301606b894b180a327aa20d4f7032652f2a12c1ad0779508ea7b8c6aa13b20a437f4c059e2e0bc4177866f180a1bb484e53a9aba62252944c32915bd46b6642832915c1469e28891a69297035c4a582ed05e20b6c8d6804701d602e48d15273902620343f851ad9296035c16d82f105da3f6633782bb0626468a4a5c94b193e0294023866f01d63f647c651ab808a4ea27ecc2af23e63d461508ad91ee23f641e68fab15d9252e06b8c9f0cde0aec3718313129532067a88894929732048d5894b235946ae3768fd5208932062f7860b0dd61ba481b91ab006e44ac44a88ad05064c4c939494b8bde40e494480371296225445682831901507631c962ea81f247c26153ff8666101a56ccc6706522b629e4c8770ff223341d453b784c210ac4ce53a9aa521cda9cec03d2b324e6eaa5912aa70705740dc538190262034afb41c38a8a32e20dfc1c3046606fa9bac1672701084611c8210a6a7506c3d69504a6a30bb417882ef211d4cce2488545265f4e449918318a6572c041e38af2a64b0c941938b16a6434adc98ec325064e2c7a984c1ef011d1c269598708a5df20b496e52a5a54a0f4c1e38b9aa54b353c1e28be2a3e74a948fa86e923e54b7613393fea5af019c38452d1817603aa95bcb55064636ba95ac1f708154ac6993808a9f1b041c7c648a18c6e581c45086549f7b20b41338fbca55b2cb494fc3231b2a13546d44d4784ce2e7a48ec1950326351a2abc72929da17420f2c7290aad04de3ad8df281630c8c6d48d951b5e09b407c84d51056130c48e85d080ff1ca441080f90b7209943c08997131e21f448f82432a5e258c0de81c1098204dc05887ab02ba058403f81e510952bf6678832315f949d6134875b032620ac2e8895710f623444c992749c2f00d470b5275918206f41b48780a0cf2bcc55b8b0116362c5c3718193105e09a40b29067162942960b2872f070d419e0de84d329dd3fe641087290f013fbe3ad819326493fae41582690ba13f861e083e707b20f946628c7316f620b43ad8267087e23a4468899329ee0a5c15d864d0f093f6676a8f7105420f141e78c669fab048c56f4fcb8326502a7e4d52f131d3f06454890725f93b6676c86eb1f813b6676c91769f87152c2a483ea9f831ba48b44fbda9ee54b421f4fb599220f241508c749f630f2c5b54faf95da027c5be4fab901a205c3a3866d0f493e9e422846c9f3f263c4cc88cd11de0ea4119843e973f10fc5cf88e89f33099c7954f8d81720c627bad3af0ba13dc65b6832915653dae14b82a129f13d961378f2a9ebb099c0918f2b0a9232fa7abc14306a13d4645682829e8b4afc0c04ed59daa2b5a79ecae30652321a79dc25302553cbe85e930911e13cae41993c911e13c969a8808499034c4c93a4aed99222bae1948aea824f324c1948aec81af049c06b8c809e3b06b45a6c2a107791f3e1508b4c81af1f3c311914d05ea035c64f4bf182ca2fc206bc0d70f9d3c66081812a81af188c06b4f179e2e2b7a3e7c813101a1fb478c82f51e4a331c3e78f1c9e4b19bc06b4f1f8eb61e1206bc6eb22d1034e06b800301a53c7633791789e370e241124f198cde4532786c0391e193c5e1948c829e2b13546554f138dd6451a786c085264e266a785d3790ba13206093866f22ed260608183188ddf25644c086ee98f331e41e883cf16aa027c5f14c799a062bf41ea954e98ab1ca46f3449798aa125c212840d1901125e63c84191925049e3268f0b0dd23c3417a82e105ee446c05c86e306261a9c15d9145024e451c24b91429e2303ac0778f0f820609cc0994f0d8dd2327a785c64d1e16453c17b82dd224e02e418982bb008e028c0754f0ba2d61bb464f4f09817203aa761cc611d8631f276cc6ed22d53b561948c5698ab318caee8c549d5f17c440983131d5d3b0e2068c8e9c2f016cb038e1701093ac602380ea9d5f102471d81ef2bf53a5e13982249d2b18dc32a896b12de4acc47d92c308b13a4645f83389d071d0c3f64e81ac621162731d2b32c0d0bde17b82f505e6419a17bd05905ee453a726c27302550cde09c83369c7b258c4c787809c77204c18984049c73079c0a847f5850e1fd20abc51502ad38d6a93951c9c6733cca8c4e3184d25112035c26900d50aae14582aa91670bac4594e138c0a4c82276c58109d914260ce85089c1b0dec96e4df7807a586a6f9c8212c6937be306960e9a2f1834ac84d0789aa52da61fc6112b393016a7a90a48427098c1094bd3904a52d23bcc593293918ee31d87788bc7098c2f144f38c3e13ca5e8c03d2b990a460208290979f09fcb164ba3807e116a5ccc60d2b912e1e30b95de96c316249c145cd8b6617324f6c82b0dfd1cde30f89ec835306a439b4b53806e5872438d56310e12d360d19632967b01147fc44fd8ed213f2599c41f2a1929f613a946694cf09d4a3649a384c6508a4cac44313450a0e1418994931309fc4c448f1906623c251bc5bd255927b6022845893d70914127813093670bb416d919e930f18444cd4985809e4efa24ac5150929049e2fa85f30bda011c03780ef01d611ec09481272639260e95f818892c3160485e493d8092074c0c3493b808a0a4a498c63b0c7a207248ac71507161d42460c75b074d))))) (q (q (q (ReplayFast.packedGroup 6 0xc94a728b0105420ae41e083d91c622bcc0b2932482c3070c03e80d70c42189c34e880d102e3dac37191ad014a3dc40b08329106213a4269818f0f4a0f9c1e08ad715c60594718418f89a602947b88831065201f45768f5d29ca3e647188ad905420ae41ec8ad706ee0dec8b64161814a3dc437191ad00fa20343638817191a2b7441784d902c22bb43d283e707c20f0465c416195ba03e413684d9105e284c50794e508da26bc6838ad90c9e254c4ac82a1122e21b415c8525024a0f041ec80ad29be38c462b8195031e06440b0940c9ed7028c0e14f5d87823ebc15c4ec386764d626cbd3591a5b09341df494b83262302423c155010a2164423423b8af615d40f8935483871b8c06b86290c420aeca2980d70c420aec15081c30476252c5da829705820f0431392b71a5a0c8c6cb86c115a63ef42a58abe95a7204c40684270fde168c5694d978dc608ec4a581c31a5a0c8c95b80d70c420aec1508bb506260a5c31485ed1b2e4ccc55f4d9786462d4441692ad156534b611d81c31296035c31082bb06261b8c3148d2d092214f49c84d2d963a188415d82a1176a0a5c31485ed253e4ccc5d54bb5960e0c8c6954bad88423d925d5cdaf176636a45cac82b156508ee0e180d70c420aec15082c107820c94193823b172a0fa41f3854920cd2e5606b86e30c420aec0e1823b064a0c9c1508b01062618a42f6931d10520a5c248933327222adc29e86ff16361bb4559c26929f508ee06b862105761b8c3149453047526be41785d0862f20bc2e4423b83860c9406b862105760c5c15082c107821b8c314823a87e7430c16d90b684770a5c363812f01e24e8409980c704b609cc248846104760fcc5da8dab1b2e309c6cf8193105e134c2e8815f275d0fce414875b07e62eac5ae8bb1175a163c26994630ba10fce414819329ee1bfc46986ed10fa53ec0de8c2302be366a11dcb951a4a34b46058d291a4e20a42c7815f09a626bc11d88888387035c31082bb05420a5c16083c112962acc5748c8f18e609ac0e183e907ce2dec76181931eba4b749e481c083872ba4647826b0dc632ac07c862105760a84639829705820f04662882d07e60f94761843f11d22344a8581c287e70a846398cc50eb6323c41686e3195616e421a831310261b1c5bd83eb1ed6064c7f088d311a2090c4b281dd07e6519a559c0d70c420aec371862928a6035c31082bb0542252c56c86290bda2bb4a42832910520c4c14b86e326661244559939129ee234c4ad82670dfe14f437685d115cd521606b862105760a8431485ed290952262ce857aa90b0c4c14b86e3266612449c8853d04ed519e2048c7ca78f4f1ca8554639112255c11f88d1075109de6468b6d04d209daa29c4910a864e42a20c4231ec9252e06b862105760c5c0998273048a03c409786e30c52189c2f78491272214c44a54fd9885631da4a5c813101a1b04989857d0b4e1fba13bcb6d191a319c6428c91105e134ca7d40d781ae09dc16d82f105da252c0518fd8a747017479295c49d5f206c40b83bf1d070ffc12c4cb99c62502c0c98ccb02ca349a236c82f0dde174213bc94b014609dc23693a316f511b64a580a301e209dc65f866f05820f0415d829704d211b41f383e1191e3b0c6398833087e23a4468950b0a8632e2236c94b014603c413b8cbf04d206c433782bb052e0b0466282a118e60faca7b88d31966256c9c085cd0b1a331a13bc94b014619bc16083c1057603c4a31846d04ee0fa41f38b791d06510213bc94b014619bc30580d7022211b4a33948528c620c416083c105760a5c078827716f233041ef83e50a8a31c462f8cb7291232c213bc831014619bc16083c10576204c40d880d102e09bc1508f650ba2255c4c9945307d63abc13b85450396125c78c87ed0fe24e4c391821b1ade1e04a74875b18dd514e1e083e527022df45b58b73026e2dfa236d46301ae252c051866f05820f0415d829701e211b41f383e11d06099c418843f11d2234443d944118be31c40c983a306ca17f2a20cf6509a6514a741c813101a3abc741849688db518c13380d71296028c33782c107820aec14b80f1292e52142368cc105425104638446d814619bc15d82c104ce06c441883c1052e182c3638e3128160a842e88041047e064c0ca819107d6255c8958c752702264c44a86e318da31dc42294230e4e37cc23686330f0d525e06b803712960444305912b113a217c042805d00ae518c41880a30cde0aec14b80f10d8e525c66086e3054232a463894f70dfe234c376940ea92f035c01b894b0222182c895889d10be021402e805728c6099c41880a30cde0aec14b86c705421b8ca11946d89a63252a11c5d112ae254c46889170986508c65654639296028c33782c128c651b41f48b6ca8db252c05180f128c63234051866f05820aec14b882f28da0f045b68c9118ce0f942a28c571912321ca44d50b0e5e23344c794e8a8db0f7c5b65467806e55daa31c94b014619bca31948528ce51b2a42c6eb0dda4112a36c94b014603c464654679296028c33782bb05820a841e0882f2816064c633546381ae252c088860b006e44ac44c88bb0655517e419940a8bd3099c0ae84230bd206fa9ddd3bb037d51660a58258a8a71b8c64a4fb5879e0f246294faf9f6a3ebc1508fb0a88b134ca72535190664b72761ceaf1d85) (ReplayFast.packedGroup 6 0x255c4c986c70dc6289c29184bf0146044407d882f04ee31a4559948112b112fe5768ad9079a12fa07ecf7500b6255c01a8993010a1e14384885681f71b8ca3686c70dc6289c29183c1097e0444134882f135e255c4c980fb195a03f463540fb8d8e1b8c5138523078212fc06b80a30e06260413489af12a6040c08881b107d620bc2d986dd0dc2204c4238c911452289463a8a1b086a3cac0c98f75281600d445b8343080e07740f5885301f62fe245bcd6f09de3932423c6c70dc6289c29183c1097e09a44d78957132604444178c6901fb064c0e18ab316363c7a07dc0fd01f6211a13bc1b1105e0cac6338277116e070c7318f1e8e0709a44d7895711a206c41f583c1105e1b7437086e3052e09dc795870318ea286c0c983a30d063dd41998c7f02a6104c1cc89bb8e823322381c2691e560a5c0d886d90dba204c4068a0b29ee1a0c632841318ee1d04a7a4683868638ea25fc269105e16cc57691ad15b21d6ca2284d30872064c4d78ab31eea255c4a98281123a016c01a8993122e258c29284bf010a3c7c3c087030d0626ec42b86510c9e224a513c2a101ae205c513948b284a0ee4144831517e62b6c05182b697e70cfc19d8cf30052501a56dcaed03623f8456d4a2785421b7437086e301ae204c1e08a2715b6040c051898117e6134c099812f14320914a7c84ee97e70f641e0882f17e63cf60518f0e97e709a45f9819517e23dd25f9cc8917e6510462e4adb84d220bc36e86e10dc6035c3638aed235a134c4d7895713262b6c21a83291eca26e4572884d8e0253bc4264adb84d226bc4ab8993105e3224a778f3c944f0f641e082a10dba1b8437180d7102e06b41df8a27014628aca788483057528ae14584510e3e1822513c269235a3b5426989af12a6245c5138add13723d941a4840d15b5289e14583290a4a285423086090e3e53c2511c26929ce502c7ba8035010a015c02e805b2845277655994e529063c7a4edc9db13ba182250dca271456182250cca1914361822510ca2114461822505d50d19e6282c55989daaa1b27745598a0c8f0f1d840ce8813102e25044688786aa0b040c9ee485d867e461a426ccc712ae264c4a985b3032a1d644de94e91eea1e144b1885d0c1e1f241bd884ca75f09a40af93af26ed53e61a48406a9eb1afc3f654ef832a117ca7485151ee9158e3d881e30ac54b2e14482871301329e134882f0dda134c65692cb194d26f61348cc712ae250443d8759032a14bca6f81bd08ca00d404247878a5a528427283330e411e0e3c387f90f0526e64de89b90c1153b63ac8784a97b1b64a5dc6dd296f035c35f54b587ca0b02a55c4130f5a1c9c3ec549d8326348aa4bd3550af952166f5872f1a0951c6a5d83a6a8cf15f4126853a8b97059413481930b95518e3988d02a8a710a47b2540f84e603baa06c23505754f263d683f6a6a310a41ea899ca66751c4a9047d7932625fc3eb4f9987aa3e623ebc7290fad430e2128f2ea0cf01f4a054fe19fc20f541e88b689fc32db41e98c569f8304ec1ad4bf588562fd27d7c461281d3eae474843e9ed712141604bd384d237cc39387fd17a53d761f38faa9ea316849eb4e17ab561e02663c82b0ba132e6272853a9957327429e8c988b974ebc2e540d78db2035a63ec1ad077d31e60ce852c98e73e34a034c5b98e6316c6034c7382ba057c6864c5b82ca310a5f8cc5b17e22f9a62dc15d02be316a58dce171ee92b8603e82ba95af046c106493d89b224f2507c2a1057124f62698ae08d0f1a1c8b690af06d244ba49ac05d2a7e24d404247d78fae1ff43c0491d9f8250720e1c19310525394a7586ed10fa265c78f412788721d84a55950a81af049c0e18a0f0146029406b83f3957e0c8c5d940d7941e070c051812700fa035c3108627101a205c1f987a507ce0f842a183c115fa152448e8d89064610849a88b5087e7283c0e180a30dc6049c03e80d70c42189c40b92b718e60c8c56b83f3163614f4977819516910fce19180a300fa24f40ca83f3169124f61918b51105a4ab4a0543f3890a028c5a8809d012a01f4310862716860fcc58392ad29c90fce2fa85f3054206440d683bf29e22bf40a792d502ca1cbc017893d05a60fca639c1271b112c6e2148ad316ad2b5e63c819114270f541e48d4e941f049c0e180d70c42189c64780a315d21b8c65580f90b7209ac0528b7b00fa284c65f8a0f17ee2b5c2a48cc495af10d441683d50bd231840c88c7303264bbc0e0842b082221dc6638c7d119a214c46081dd06664d62509c6e31956203440b883309aa284c66287a507c2150c1e0891d2815284e41983d529ca38c46398cb302ca0644630486da5d20702236c59108563cba0c7c3d907350586134846c824f05847b5886d064a049c2a48aec824f21b419483251ed605840e1807d01ae189c04e80a51ee2063c5078ac514262b641928f7103260ca45628267106217a497781c11daa1044215887715b6049c46688c106664d641cc81ef0305284e41883250c4206442f48ed4941f4f64360495987963c7a436cf6b190613a61938b1283230a841ec82b8831f18841e08f51057105860e1807d01ae1884313880d102e058419283271ed62c6c371882f162a134c0c7931d0f4a0f841e083e916023f2c55b418f864e0c9458d86e3162a01f40c780a5156d063e269882f064e)) (q (ReplayFast.packedGroup 6 0x29d4415832514b6278451e84d304d2331c3ad8193288a03f45594a5d81ae275c9658cf30db203ec1508caf14be0adc15086d90dc603ec1e083d914ba298632682ba94bf298c1928aae94bb20ac52e8a6114762a7421087590f0a576c4784a5d90560c9452d89e114ba134c1348117998e1d6408b49d78db203ec06b89c319e603ec36c89c69387270c4eb832314bd270e19283271385271e4e38a61064627624e3c325064e271a65dc8c111a623344ad887d131e17340de851b0f0132be40b81ad195e53c42268cf3050e0a2c1df4caf8dba1b8440b8451145633cc14383be96d720945b54cad84c2108c21f4ca782ea076a652c287056d21761ed885c991713e43904c898cea0b022e8c26d09aa1742642c58d218531fe130842b133a576c5084c7783c2214a108c25d042210fa63ac15f04ce10ac2c9899d042323a4476887b110e0842637c5b903262202635c1930eb6385a632c3cf1a053176a6683ba97e7204c40687ee97e3094c0994bef9f9253a258dc813102e0d2458d83be96eb0f54a6d87292bd527761348cc726f227725b8c9db1239277641589dc96d709a40b2858d02412c6e126840a95db09a46f94ae582be385a0c0c04d03012b7634486bc95b707ac19d840695b30a1c14583b89437204c4068a1a842308440de4937aa12148449b893e945b54bc3d6841f1453267c3ec4a2783ba15f2512c5931666107c0ef94989447028c1604a1d806e4be45a94a1b8fda286634486be8a531b7c2944a158686101a508c8210e4e1e0207dc6d901f6327a4dcc1ad137253c2506c3cf0d011e1e3c38faa941710c45f540fb81f64f9c78b468184ce1a02381c3d90e05276e4c987870e4653a24ddc1650e5e385a4dcc71f077d22de151807a914f0f0ca20470385421c0a426ca2b29e11a060ae84230d011f2615083bf13020d24277456185420aea07dc0fb193912fe3ad819307aa1bfc4ac8297131e501c46693ff074d125e026818287e3028c15081ad13020efc1a484ef025d03ee06b80fb07e212fc3e48561109a153436e86e113b62dd433b80a3118a2da44538b6b078609bc4d7895712be23bc24b8786914f0a841f082be909b15345b647c98a9a3dc225fc54307e1125e39e953116fd0fc607d83f1097e125c2b0c1030dc6134c05193a116e1125e40b86c7101a204c06b86e30dc21b7436c84bf0ac2320c24b826f135e255c4a9882f0db21b7406b8ca1132610d42d98813101a1b1c3ad83cb12c63d943c087230f921e1ca7a8cbc892f320c40b86c7101a204c06b86e30dc21b7436c84bf0ac209bc4d78957132612fc417849718d1211e3a08709902620343f64497902e1f3c1508b7d16ea1d6424b83c11fc21c0e19f83b8892f205c3e78b7d0542028c7b287850c9a125c15f4561a59620bc2d98a191436276c30484d30f9e285450e8a0d086a09bc1e58761135e3d9435f895712a6264c4b187810e461f243f68a2c897f1b7437086e301ae205c57691ad1ee2211c3e78ad90eb6134c41784bf065209bc1e58ae5135e255c4c987870e461e0225fc43909a620bc2d988130d8e2b74644826d01f2341c0ce89af0926255c4a9894112c6214c29681dd0ac213942be8c8a87e303ec37183f109a615145b843f181f60fc406b8817105e15145b68b7d04de26bc4ab8953132612fc1e083cb1e3a2daa25fc4350dba15145be85b30db2204c40686c71eca12fc5b5875b12c61e0439187c929ea2dfa25fc8170a8a0a84a12849787b23cf45b4842316b10fc62a28f7081f703ec1f8870929ce20bc37180d7109a040c24b84d3014632146358133079209cc381449784d220bc4d7895711a221ec96586770146229c67988c5092e3ed463383c518ad125ea73826910263dd425f8f65116e125c3c38c5d02ca32ba462c80d102e0f9c39f87a4916f314c0b28c6c897f12fc63348a7a9ce285450e8a0d07923d942fe950b29420a5c1b082bf07ce2822426c3f129ce1b7437080d7101a205c56c8677108e21341e083c50f4a1cfc76a484d81ae1b8436e884704d21b8c8d684d3135e255c468882f1eea12fc1948f6515ca1e1ca50873f06c23b5225fcc890f0e1cfc25f484793720ca45088a150c111c262a180fa892f1c5439e8497252e2fc225fcc5702ca321a1f8c2a107c209de33b82b881f709a441786e3144e1a0c07d94e704ee1bb42698ca7190a46b46568c6b00fa040c78f8133132e2664139895b10fa23bc5f790bd037a0824478427781f6289ca73868304d220bc2d986dd0dc21b8c06b86c7135e3dd44ab895311a209dc6488cbb18ea286c21a83291eca1d84a50870114461c244b1813907e23a4442b427781f609a44d789571326289ca73882f0d06502c36e86e10dc6035c36384bf02224b2c511827710ae10d47b292b3108e2accb038f1e908f09a45068c6b18de213430444bf84d226bc4ab899311a225044a9882f0d063dd42d98ad9097e10e4559875b24ea3c7c460845f29d253bc29789630ca24b5c09c8705114e25cc462870b0e7103ee36386e3144e148c25f81030d0620bc05180fb09a604cc635827303261c0e5f793af19491a0eadb955281f709a44d7895711a21b1c3718a270a4612fc05180fb105e1b7437080d70e06324463a8a1b1eca064c7ba81530e12340c15b82970d060e8c63f8333082626ec1ca470982ca32d2381c269135e) (q (ReplayFast.packedGroup 6 0x33c46ab84171849289e415882d1b51286e4168b9e8203040403d4a1397360f2c5d949fb942655524fcc82d1a8d278601b92f905192776137826304d22d72153d1b5057504ae13980e30255008e1238f3a803f008c00f8017054e4abc03d49db9b62309420f8d5693af232447349c78e8246220d4c1a91c2527162068423084a306a4e1c24717e127065d8825d18451a060ca8680842b108c6569461042926f66c48d871367134c6bf49179a26542c66a48c784c2108c65694610419228e4518c0708223382451c423081a305a348c6910959211e05b80b504b11ea619a94a089d312442a2847a892702c42a580fb0db21ea42498323064a2cb2249c0fb0f5213a424945d1814a52d2249c81701621b6407d87a90f9e1b8c40986c71b5e36a45da8b1d1b2a20ac2d984390eb609b407c85d11a0e255c4a98493128215146d2819d0a5a214c2728a271b4d1f260cf8ca7005d1ea6a8280b08f0f1d64516470b84e205ec1f293690452026c04981e703d200bc14583908d3f0914a3744f5809a03bc24cc02703050fc64d9914705ba448a0f2c3d518e903f663b8876816303ec36c80b101fa12645d98bdf06464f9c55f40fd81fa4f9c07e81e5093202c436c80d71c5a36a4416826725961b645548cf30dba205c70a8a1909ea352c1f887031c4e0fcc68d44f587aa20b4133875b032626ec4238d1a81fb079424c80b10db203ec95b84f5102e03ec36c80d71386271c67980fd0d3e0c8c133882d168614f45a483f315fa1c0c3a08bb515a61e1a34fc6d91b1113d66d4832316a1079634f93e70d3e035c36c849901f6205c95b89c7138633cc07e81e506462d5c133935111d2264c5a1882d0e4e53a429e8b4881fb0f4c07e870315f9079637186d9093236542dc8db101ae03ec4e189c719e64adc34f88130d8e205c6ce81e509ea14f46d244f58e4e2c7413288210eb20fcc57e870309ea03f45f78d5687e706543ac83d31375079636c84991b3a36c406b80fb1386271c67992b7102e30940f28afd0e0603f41f98d2a8d3f126405886d90dba03ec06b88171c5a2aa45538e2f1b522084679842906460f541338b51087e23a44c988211c2a1c9c50894e90eb6389c1f88d4a8a5f56ac3c244c38b16361224cc0fb01620c9424c84bfa7ce361a24cc0fb064e118e1928b1287e720841f941e581ae2b741ab80fb18b607940c2874f216e0bc488943f384ba057c3938c6a870b16e4a97416184ba4fd207ec3cd07aa34aa058c6d90dba03ec40b80fd0162040c0b083f317c62ecc051838502662e6c13983cb16ca109c797858f17a90fce0b080b1020603f436c86dd102e118c6d7883301460fcc6a78a13032604cc1398c4d275e386a231c0b10146118c0b080fd0db2205c3818499079a284c6954499902e118c07e87031056058405881030db203ec06b8813026604bc1228d89143234e424c8f8d14c212fa24cc29706263ef417a82ed05ba449a231c0b10146058405880fd0db21b7440b838507d60b0415b864d052e27b469c416181f60c946c580fb02c20c945d4416188c620bc07d83250162040c37181610dda134c69280a3079a3c7c099899704e6256c60f93771b1d0586231816101f60c940e1c3cd1a45058605880fb064a118c07e86d901ae12642618357014620bc07d832502061c0436c86dd01ae204c3638add02c20bd417682dd038614bc139812b09ea13bc89344f586864a5a0e1c43309e905861ab83250d8e36341348cc712ae23444a9882f064a16cc34f8bd302c2349c21c875b0326070ca7d88c112c63dd4b03813911461c2a297c269198e255c4c988d112a620bc2d98c0b13f627e461484390eb6064c78f88c112c654bc7ba864f0ca204e43d488c689eb34bc0c993af1b4112661f589dd1a45118e05880fd0dba205c1f9c0a3070b040c099812f048e1f22058c6d901f60e1495b83850db203ec1f98463070a02c42e186d90dc603ec5da83cd255a2772231c38501fa1b6407d83f30db203ec40b870305422bf41e98462870b03ec98e80fb064e0c9455b838501f60c9c19280b10dc62c5458084d308cb0f344ee438581f60c9c1928ab701f60c9c19280fd0dc61b1c40b82a10e060e141e98af281631b6407d8499256e126423283c101fa170c36c86e301f6035c1f58bb501622c7495686d928a62d5c261c741143502c641585c30db21b8c363832304da4a7c5d58cc712ae2dc4058449981f64c7441780fb064e0c9423283c101fa1b8c3638ab71602270458a89c504d2064ca2284d3198e53ec7ba805b12ae254c01a88d113b6245c04288c1123a130c42b81391749119636c80fb2642205c07e870305420f0436c86e301f61b1c1c283f308c71b6407d8afd0b861b8c2318b1d255a2eb2231c2691056170c36c86e301f61b1c40b832301624a7c2308cc712ae264c4dc8da529de36721c2c82b0e020c941938ab713822c5457989c504d2134c663895712a625044658993122e0e1458c8759032a117c4de94ef08c50e160d68b17077e1cbc0b2833307060bb41c244638a5e53a4a6f8f750276215c23184650e5a00d44968ba51126210c27a8499098103f636c80fb01ae275c96580a319e6297452d80fd13c20c941e58a4493c327841e68a3c81fb275c07e8a5b81ae275c9658cf30db2297c07d40fd8146297406b92cb19e6044436c86e301f6) (ReplayFast.packedGroup 6 0x1e921f1c3e327bd1986330866b26294f6e23794d6a64b1b5c41b827327b5022e27f857c8113022c00080888bd30f3c2f452cf8c8a207292cc17902e64e3412c81e9282522dea93802f271a01b418f4093812622da76ac419084a354a6cec58709ce4a320b4d2cf02d132ce76a8c608d7b189caec86bc990f1c4c2804ae395c6321c194832319652b8e5718b1696ab2d541918cc495c72d0c1928ae2990f321c9928d9ca16342c492c4daf99224c746d748d58b0e1c9c92a4233884a209ca0a94da846308cc11888d49c4f23a447288d111b2389c1d354418cbe19a498a400f801e00129cec67310761bf2040c11b05de4e740404d0d9a1a33a41948af6a84b55d41464f2b8c521aea627c413189d2c567958b149c1b147427944958c3a125230ac6151c1926c62c089b0a2ef187c8bb52d784464b5a71dc69d1c7534be1328d2e944f20a451352f98f6e52224e3c7b3138d1c0e3b5870292970f344a549b98ee226e24aec03712b92f4630c8bd090bb1dac42e4f518f6e3d4227ec7712849069e0d384fca5bf011c9ec80eea35b4b7c22a5125891e1be283acc95193a134c64f50739b12358c2088c3495472a7455184e7152941be64191ad17d93c6e78d8cf285f3188435f42e9a6ce168453142e3a0de0b8c89282e920c6144483442e385f20b8c839851120e90e7e30f839ea51f145484a512984f64cf2837d06f225142c69478513222141be17182f920dd262e4c592f9216d262e288851d21611cee30d80430a3a262c39d5423924625dc2ee540588223582377c82f0dde173a9ffd4f10a9d4fd6309805d253d08460af8210a7af02ccac252ad8c3a4ab2894d11d05d2416a892d129223a144489253cda72a585a81fc5170a1640fa9ced2f705194e063d18490a6f3433c86d851121a5464609d851323214dde5c594050e6d4da61cd8fe107254d461818980a6670e6c1d58398a657144498051778c2e18448bb52578c26186430f9256a6430114a1a530980724c0297fc705260147f635c9380a00b401428e851323f940168f1851523b5400697f9001200a144480352ffa5fe1474289903ea5ff40bc28a902aa5f3144c8b852e38a76153a96bc04d14c54ade00d95ee8e731c1439c50ada2aa42b428a915ca563204c40687ed27021d0436952ad80b64a7e01b92f905254a5e4cd8039256131de1458c76a4eb010c28e9300a38b1c1439a4b1f8e3e2c7a7e4c0370115398e30e8f3c9c77185c92d4c5ba04e48e48a792110072261ca02895c816354144068e6310261b7437192cb01620c3c71d87f101c64c4c22880a318b502c67e480b098b703c434f8c5a96c71d2431649c196c62702341c68316d93ec62c28dc496fb1a0c7d88b7c98d7057c12e89dd879a31aa4e0c9dd138146b6208842718f5106e20d8d50a313206c0a68502a227442428890f09cc7040c9ee8e6327c9430e30f91aaa0370f2c1ea8b969cc74b2c370881727ce52f407080db06062604151901b1cc541163ad83a49ff33fe42a7501b8896113422880a31386124429d86770a9d3f2633b8fc89ff32ed42d34fe18286060a7e4c80d102e0f9c7da420f84ba083a7dac7450f493eae3fe83fa9ee30f6456c96649e7b0b949ce4f3b8596036c1844b6393ba099c1308b629e573cac209842b18293cae6bc841118953c7641892dc9e370b241a1937c9e2f031c1824f0b86aa0e62748c2c9060d32be3708e3b0e8232ba731c813102e00bc6578741068a0e64726c1450e4138ee409880d0fda4e043a08cf29347268c971941a9afb0b246fa4c5183e24fba60ccc51082610ac60c4c5198a210446be45579056155a6d2d6090b492c864158f0b097123865648b2091ab36944604807886e1d6c1e38335100e23544708e2f9182389e11c83f881ff1c9c2c680fe9c2b14f46c14e13883235426f9c72929b6576c3c14b9d973a41fc08d901a9b632c842188af280ff0f4c3ac819500fd36a696a94f09b4f164c9e64b0b90424bfa564cac91596107c5854da5ac56233a6cac46f0a75363e3a083989adf105c20c8c289aaf167c9eb4d4f808e03a26a5c0b9060d08560ae82148987130c6c64ac9882610ac5644c1b83261bfc78f8297132e306c15d4d4786ee441a697c26704ba2b2a692c98f1ff1338634486ba998f09b46634cbda19a46c41b29132995f1a24653c6b90c1131de5b8802e98b715f42d341179056045a426d5cf03011b6e36d846f1099313624782b6963f053c2834b098b3a1faa560cb0915822c7c1e98ab695830f3c1e88ac09613340c57983d515692bbe577932b163d2bbe58483d107962bba584cb091a0530960bd935c983f05ec1cd4a1b8eb60f2c50d4c1b90fa5132605c4d91b11301e603842508562b1a603cad508462bfa5f8c2450bb12fbe1308423143501ee239807a93db1bb44f64bdf802e55c25e9c17704492ed6409881728cd2ec633486b50df12eb62c89332975707ac78d8406974b189c35d4b9f8e820cfc1c94b719036051ca2c4b6583e64c225abc831087d2d261dd82af077d2c66416843e962b308c6aa841f1b592c062c28d8495a72b4c61c8afd88263042569c46d0822359a559d1c506be45b2553d14723720d9c9164a63828a060a1d1c19307452986298849094bf190423d4a5da4561ba49144a5b94b61bb4374903894b740dc3759044947b041494948a39146)))) (q (q (ReplayFast.packedGroup 6 0x16d42db86bf0d864f64076951b0a7a16746fc95730dae1332655c6bf0d861b5c41b87b7103a1da4b0f46318bee1afa037c06f0c1611fc3188cab1ee539562dc85b31f26136c491890c99571b9c2dc85b30916395472481231956138272ac6e705e23eb47dd828f06f239527ddc895108a54b423e8e5c9f5b16e42d9812329ea2d4a7b9c6290b7216cc78086ed091639c409194f512ba0de47b940218042060a7d2c5b7091611f47388fa9006e24d2655c921108a54b423e8eea8ca716e42d986e705fa136c49589231252227c4bb896f25ca1a942ee85df0e52194a318c06f0c4a18a47f486f90b661bac2db8dd30a7a37822b5ce5925e63d82004c5b90b661bb4004811f29e90c9e44a88452a5a12147bc406f80de11fc1938ee71ec20de477386210c160bb47c585b90b661bb426d94c1051d11762db85b319550c9e22e806f08fe16e42d98f8f1f4a15ac490832689e31854a8c80e90a2a13c22b5c5ef11fe24b47c98f7d017655a498984af1f0615ac3184fa580de3a2c0378f8f08fe16e42d9811f09ba24ac44f8ee7007a4bc47b042ff85fe3d8222ec06f08fe11747c586211f1e3b9c7c387cd0b7216cc37582f12846136a278c04d1d711176037847f1f0e16e42da85b70b6611747c187050a1a13c4a8e892e88bb117448742c7858e54b2487c5b31e5a14f46e3445d8be23e1c773851b1d722e4c7bc86352a5a21144b5894c80df11fc037890f08b93be647988f5108a248ca968eab1fc63f5c7d485170a623cb2755c5b90b661b9c26d445d8c16391447988452a5a1172722c73708aa145c77c445d9c8a11747754e458c16391422e94e51d563bd2722c60b0b7216cc722899b11ea248ca9b4fa186fa2572796c5b71b85391629885b7090a370c28b8e68921f01bc23f85f10c163914487803f26761164479884511fe54b40e68ef51dd63bbc2b385310a01243e23f860b121e1444755d519126623e422a490f88fe01bc7228e7d0be217bc30585b90b6a3bd4ab48eef1d563baca968903108a243c479849d00061162755c5b7172614c4755851d1b853ca62428e649d4354b496d84550a223cb2722c45d00dd2f3e08886ed09c111763769482839b16e42da950c80df11fc2f885ef00de3a843108f2911e623f40e688ff113e3e847388e491f26011422e8e611cca159cab493671c822f3c7224fa191ea248c2dc85b32a6d3cb674c8e7917263a3a794c60b133639c47248efd808a4cda0e6c8f9129e3bf47388e690a2e073277ec8f3108a17c430585b90b6e00e499d8efd0a2e14747e78ecb172653ec7d04efd8c163bf2750c60b1cda3a847ef85171dfb048c7d64ea18c1600e499d8fd30be2165c9b38ecf0a3a16522cbc5b90b6a16cc2b38fbb133623cc47a88ff12463e4c24e84dd09b63fa405680b302221b947508f29060603b42d086c080df11fc037869d0cde18b22cac5b50b6e16cc704853d1c1d0c9e37584da839b16d42d9859480df182c77e8045267653e439b948311e623f447f889f108a165c3108fd700de07341938ed2839b17d42f985b90b6a01240a2802f014e12747df80bb018a3a940e68f2c80df16e42db805500de11a47d445979dfa1cdc479884511fa227c2dc85b7064e3b3c2cb805500de11a47d245978c16011499d8fd3028a012439b88f9129e23cc47f85f50be616e42da85b10b66543c0178fdf014e12747dd80c3017e145c2cb81c503f6298a193c3271311543e2fa85f30be216e42da8049028a4d9c0178567014e12747dd533b8a224cea77ed50f1df94cee22d933b2a3316d42db870509e1543e3108f009f5b16e42d984dd2902115230ac2231d7218547b046318e0a17d42f985b50b6e13dc09a813b1d720134111802f01d2060c0d081cf0c6111762da85b70a221c147d6845c8b2b1f342ca4ebd8a2e14747d08ebd1fdb074c96b4fada67613c2782c11d28a511fe782847e9f2716e42da867d093511fe23f950f1fd93c1623f8fed12422114a968fad1e0a11f47c94e75810a2184495447faa3239d42dc85b308fe240c49295378246137223fd5191cea3c147c985b90b6e11faa8ccf051f2654642468fecaa33546449088451e0a3e4ca9684811f5954b62dc85b72ad55466a87848f1fd9543e2d985b92a313c16a8787371e09543e2dc85b70b6623cc47a88451246136c3768fed0906123ca87552988b223d4a8ec9232a315436056849c88ff11fca8655198dda136a70bc3d51c2d543e73a950d9f5a53ee02e8468a9f316e42d9873729021372a7ac4e12983249444c54838b7216cca415453806602129f9c63700b623ccadc92b329814bd63ab881707520a5c18f52df8d5e4fca955c6d9273944a641f93c32252514c97a92ab01e2224496f868f0d8553be0629614a9d3035c95554e7803657a2a44c6d90f1e522418d54afa86e0d3aa4cc1df2932506aa31c72728c51c6e35394af09591c5e38d8717103945562869154a9cb145c8b7c51122dd537e6e68cf90e52372aa5ed6170d4e52be083831ca913041c16b54838e6e520426d52a990421eb4a0d92a90fb1520649288f6a8ff1c44387881ca8df05dc0bf938ca8db20ec97a5467904a163439887ad295e1722a29d3c3107e51fc89452e982be06f4974852ca89b1d943b18608a88b1b64a0ac6b72a49329e3588ca6a7bf19dc1f382c08cd720ec9cb87630e7a) (q (ReplayFast.packedGroup 6 0x2a447078a9308de11e45da84f90a51138600485b70b66382a004c5490a7a000c23f85b50b6e152c2708e2300122f643938e2527b231240af84a307aa368a270c53d011a11fc2db84e1099b20e426644e19baa375c3938dc2899b16745f892f888f3132c455853108f2093c2be841d8f761efc304408d89c214f4046800308fe16cc20e8fdf099a3e2c28b8dc6899b0234001841d1fbe01bc23f85b31b8e4ed428d80511d9d1076244806f089e13842d9808d08fe14bc20e85670b7216cc6dd85b51bb2129c53784e1011a113c037847f0b6214c427d857109f2371c29484cd0a2e133c7658e9d0492041499a80691cd110762dc85b31b7616d46ec8a6f0ad614c427d84f91b8e10742668517009a3b2a2b5c5b30acf371c28885171f9d14be23f806f089e023427085b90b6636ec2da8dd9094a3e1c2d98a6f0b7236ec2da8dd90b623d843e88de50f6e1fcc3f78cab101a14bc745820b186621cc94e95e48a5f16e42d98dbb06064db227bc61d0a1a1f441bc873889e314c4a6b44e18b6e16cc6e8808d000611fc2db85490a96360c7968dd5177a0f54251851b099a12247ef44dd8f6e1fba26dc5b70b6616e42a48dfa899b147428d8f868947201411b82410ff614ba0e6c105099d0236046847f039a128c2dc85b70b6637ec2a4859d1bda37f43938dfe894711fc00181cd0ace535c24cc47d090a120c7368f8b1fa600e430d933a839b02342da85b71b9d02360e6808c88ab030c25742ff879a242c6a441cd8a7a0bfc253847f00de000c22a81cd0ace11a428e85111d8e3f4c24c8e99089e16cc537849d099a11bc24784a2899b16cc99a848f1cc91266111804d0b5e03a4082854508de061405884ce88d316cc6e3445d803212620e6c47f039a11fc03780030ace11742668455089e129c23444cda77212247e985151d9d11a6237800300de11fc2dc85b50b6e3e2c7c18f79091e1c1428a8e591d7201742348909120a218449984f7027a3cdc145849d0a761b140268f051d15128e011853a88bb14f422e449d8c7a1da4304445d8b7216cc9ed8df088ab023425282ff839a11fa163c3d51b2507362dc85b31b76167429f8db51b821c9c6df408d8a7a16d42d98dd88007128c24e82c7089a11fc00181cd0b6a16dc17f8e8b099a3df405d8eab124224ac493892d113e25cc22e84551f061c14a8c84f70c2a145409a813d1d723cdc026828b030602342b58ee688bb14c422e44cd8dce395217fc4a308fe000c0e686e70c1e16e42d984db124624a44bb896f1a2e177c17f86a4894711f4163449d858e11f423f8003039a3e1c23f80030f9a1b9c30785b90b66136c491892912ee25bc96386a0858f11fc00181cd0c1e01bc24e8f79058e194c775449d80061b9c2dc85b32a5a240c49284da88ab3e0c7be8e8b017613c2163d3b92a6a411c16341cd8dce183c7558e551242248c42288f52a5a4b6c22a93371336145c288803f0b2a138422a85111336073479485311c8a11762da85b70ace373a0e6c5111f3a3af472e40098b6a16dc7044003800600240e6441d8a52132c26780bb021a00ba193c68d0c110026037847f28ee5a04a9a847d00120b1e73c8e411d1e39f41638fa0801311f403795350b7216cc0048e491dd60474a9684dd124a240a0e6c00300de411ca9a8f011f4a3a9408e8e70800711fc30785b50b6e0c9c001845d007e073499d84591f7e3f5c479841d108a3f8ca9685671f5214c46e7445d864e000c23f860f08ba144499d9519007224bc73889012a5a12147d4445d9d4a183c2d88fd7083a3f8c487851d1da6013411192d70362074c0e781c91ce2211c0748111252d1076307857f0a2e3be422a400388ba11fc001841d0d1a1274022803f0c1e16e42d98e7d0dda136c49188f508aa391428895691de9127623f860f0b7216cca9440038c1e16e42d995290b7216d42d98003093a547448641cd807e26940e6441d8c1e128c749803f083a520422c44a385b2128c7778f670a2e0de427944a385b2183c0638eef1ece01141bc86ed1f5a4cec279851d09c1126e36c881c88bb01bc23f85b90b6e16cc22e84a3099a137426d81110dca1afc50c86790bfe1a345e780ed0936032c6159473185d2f3e2da85b327b23d446ec449b8c1e16e42da8e930936243447f890111e63a82266c60f0b7216d44908923108a23fc47a952d08b2266c96d84550062000c01f85170a22127426686bf09c216549df80bb26264c9407545959d1e121472044e19d263edc7d98e611fda3b02266c5ff0d1a3ecc7cb8b931d81128e23f860f00de16e42da85b30d861b0433c85ff0d1a1b9426d89211246211447f88f52a5a126c96d84551f2e3b042888b931f650c9e1938f8e883b16e42d986ed023e1382193c3271d160024773432788fe183c20e82d91dce3d841bc86ed1f5a0a3c1938e58883b01bc266841d0d7e1b0c41b864d276110762dc85b50b6619e4345868d0d1e3df479080b30946243448089232a5a3de420e8bcf01d910762ca8f51083916562dc85b50b6e16cc70f846f1c0110762dc85b31ec237d42ca846f1952381420e8d688b2b16dc2d98d75196e107471444cd80de11fc2dc85b50b6e3dcc33c85f70d161a24346868f1efa3c8405984a3121a2404a968f79099a4f646ab85950a7a152471287271c45133607694dd099a14f423d4f738b72) (ReplayFast.packedGroup 6 0x1ef450a490d85860fd2482cead071a3c1a238c41908e1240ea8383a89203436428991e090bb40149bc484fa9be518ca42483d963e53c23fdc9e513c600ba3ebc7d718ca2f123ebc3d107aa2e123e6c613051d1efe34684ae8cdb2ea469183c519c9198e331866d0c111a0e5be8682819b00f414a954b0199180e77f80d28beb180c2fa86ba893720fc24d47bb87a2109439483828ed30694a2c83b78ece0eea19ec33d076d1a96a2582248d4357f414e42058076081406a45d78c324bac5e84595883e35420e2d2bf0092260c0c38219038907fe65387ec82b319fc3544139985a37342c88dc680033bec09c80050c2600043768fc6827305642448f88800304e40ac8f89166a3ee42ca81190caa25ac4b88845113e44ac5a980011cd612047d1898d096a3f1a0acc61f0b2a46aa09cc1ff1cd63a7c2eb8f8909023e8c09c8fb92c7a3f945e88897109212340028b991f8d04e60ff8e6b0bae3e2409c861d2a723f9a09cce9f015a07fc73585d71f1212047d18445007a165413f912b113a1a9409c884f00ce1a840ac848d00091a9624680068d4304e46fb8f6e8baf07fc7358e9f007a165430f912b113a23ec5d185d71fce59347e88513091e001a2ebc51d0a2238fc76641ff9d3e00f42ca811b0d423ee405680d10bae07fa350c5bd0b8259bc7938f3d0c3258ec7f245d78b7e170402d805d15a1165e30e8e850e7116561768f6e827304ec09c8f432cd63f422b3c82707a2267447487d711cd13c6314955889b707c40a844a58c262d4ca1995fe88ff4ea48954471878e0cd43ad87ad08e23492118c3c7066a08c2238c8cd11b238ba234c1ed04ea167c11442ff8b0e26a211ed4cf03d64d34114804d2cd908de4a3893e81fb03f40de41f582ca09a40de41e58dc22072015c6d30df9000e2dc8003005616d40f285b70a7a37e2001c2ff08d20794015800303ea4f6453e81ed0ca620242bd874b0bde4c4c53341f585fe11a40f2802b00061c8c40285b9046e09043fd81f51072176413c8c2b177236d46bf847f1b7d07d60f2802b00061c8c40085b9047a08dc3fd85b703e911a60f2802b0a7e136a17fc1e50056000c39188010b7208f411b87fb0b6e167c2ce81f58a7a152c6ff8c3b1bda2f2c2ca8d90811b07d404641e5805616e42d98dba80df269c3ec402b80de16dc2d98dd109e216cc03780030056202c40687950b6e37442a2810588d2153a037c06f0056174c2eb8839107a2024001853d0b6e37546e187690d4207b4439959f045101be037810508e214f4252406f805611c408285b50b6616dc70f83c1101a202c237854500de2f6c58f82fe820b11c4015880d00061c8c40285b5046e09043fd85b70b66079470f846f0a8a133c5ed81052592048c5a541e588e216dc015883f0b6a14f471086eb10721dd40f280030e46159c3a7874b0716189c7ad4471805611c42da85b70b66387c41e8e2288e314f401580030b6a16cc3ca8e2a83cb00ac406880b00061c8c38a871303ca11c441e883908d2159e40588050b6a08dc3fd85b71c4a368c71185672bda16dc2da8da30782240c1e591871a89159e2da85b70856104c62492991ae511c62d981e50b6a00ac405880d00061c4c2db84691c3d07960f2802b10122034001871308e215e412784cf0b6e16cc2378dd083cb00ac404880d00061c4c23888730af2093c267883d10721d3c23788050b6e370c6eb8dd5185e360c0f287bb10ba34ca238c5b70b6611c46e885d3005511c601580030e262034405846988de01be03784ce805711c4015846888e314f4796802ba7b6159c35293d90d424f6c2cb85670d4a000c391847110261efc2ec824504f21f34a5385790e264d5401585290c56188c48047cd900a16d411b82410ff616dc4818ae517b111c635285670b2e4f6c3e684710b3a12962a5890288e31f349ed85970ace1a9400185b10bb2091412482791156133ca3f844f08e211f4241890112061edc25285790c1200ac9aa49038b6a16dc6d183d517b12406001862716c609043fd85b719f6360c5068bbc8f9b1a942b380030f9a189ca1686a50006188c315862716c6159c2cb93db100a16d411b82410ff616dc688854b13762f623e6c0030ace16c43df85d9049222ac267847128fe4dc49b647bf8d4a159c9ed85b50b6e16746e747bb879631fa3b4c5b70a960792352c56727b616d42db86a514fa373a352d3db0d42159c2a5859727b616dc0f2cd831bae07945de46a18b6e30ba329c7110e2621ca2b3d3db0acd18560fb87c3080d165e2db85970b664f6c6e84597a7b6165a10ac3cf0429165e2db85491ba9165621584988ad7091c11244998b2652446d3447f82be385a23cc6230e950c9e2278627064d02360f8802e8013518421f40038b7216d42d9808d0012000c9628e00858f132c949881700df094c29d4003811a000c23f82c700de126426592931026093c2be406f858e023423c84cb058e1144004806f0b66159c27c8a6f0a5111e623c800308fe120c23e84851f1639b430d85170b2e3f7a2b3c5b70b663742297c7b70af9138626592931026523a163c479001211fc2dc85b70b6637ec1638e050e4e150c70144a383ee4fea163c0090006023423c85b30b723d4461e85b71bf615142db85b30b7237ec5e6815f0a86380c16384a288f30024046806f09c216e42da85b31be2))) (q (ReplayFast.packedGroup 6 0x27c53c844f08a215b4a53857d0afe204c24c89b114f629a439392a905864f1224cc1df013e29e401680250052007453d8a691396208420f872704be12642a587fa8adb14bc12285d9089a1144126853b0b7a15fc2b6881d0d8e027c53c8a7b14d229ac41087270b6e1e1a297c09f1cfa1e9c29740ff94f229c453d8a6904c603fa297c09f14f229c4534826314f6107c07f409f93a6027c50b852e943f1cbc7304a1781461a7a4e9c029013e00742288a3701d2272c52c83230652285c7428a749363104452c44bd8a7a29aa04fca6d097a20e49ec809f0bb2296413c89b0842320b410849b194f220b401680250052007453489fd0ff61624208821187aa084204fc4bd013e29d452c8a0728b6272c1918a16813f12f49ec89fd013e2962275c829089a114470589670eb21d6c5578a6a813f027c19489ca813f15fc25e8a7904f6027c063933c813f1044130802d004a00a400e84eb1106239c0788b19013e0f543fd44bd897a26c44e9945b143d274e5108e8313a528861f680290c020b6416b93c2936312f45108a591d261ec42da8837086e29e4226845114d226c453594f1147e1d6c1e58e011e5e1adc2078a169d2716045344a21897a29641f686050be600a430085fb28b6288416b832327862752700c82b217a255c4a9899312c625643638e009d1f139c63c4aab889611346fd44bd955610dc53c844d08a23a3c5348a7114ea382c53689cb136216cc2c087b1267212f45354e8f9bee29942dc8aab086e29e4226845114d229c453a8e0b14da26c42c084d30f6229ac18b84bda9e2254c25e8a3e9d17425c84f851121453a1635b830e9d070c8c52c4e7d889e11442be960b0ae939e62258451248e14749414e71a20e14448764e6d889a113c22890ff220212d487c4e6b81622b42734c32514b139961348f749cc309bc1e88b208bc720ac2f14e419c8226da72ec27301c63c6272cc3d310f6264c0de837b0f01395621283d111e10fbe22684510eb21d6c1f749a78206269a724c2c306664f2260fc3e5183d27ae4f58e969c8b0f549db4a41889a114452094f1150139066fb89e69c7f00d430781569bfb128c52844b990561134228878109721d6c6fe4e2fa17a2962386c3d514b104f6386813c9c53134c36686ee945f00b40128029003a1fea49dc7ab104e1f62461c25110390fbe51794f114690ce630f893a827b04f41f7833911864d02712c1eb0805388e1948a589c4309fc01e80ad2855186613f86190cfa540c14a4d91894616b2671cd9119c5387e01b861925d644aa70bc0b12789382e3668ded14c938262a995669c0b1e94701c8110fd9380632686f69bff0a8415b4dfd948e53c454f4df7889a113c51e452f889e11442974dcf889a113c6e74a078db244a2501ca031bee281a6fdc0a30921278e36c89a69377278c4dd488d832610e444694be9bf3205c18d4aafa9e228fa2e4c82b0b912aae6fc8aab105e2aba6fcc82910562aa26fbcdf715592a2626a84d9151137de2c28aa49be3113c22896249407280c2c585911541280e50285831405280650085930b222a4a500ca010b1a28122cfc59f1b6937b6371844d089e132a6ebc24d048e08a26e7c6d7099536fe289927e9b6b07b4a534a43889a11440c98195148536be3b394109b5309c40bd82289487290ca788a8c96c359a496a814b031528a63d58b6110421c9c4a28a289b471d641ea9509053e1e026c9c27129b13646215897699c725dc4e28ce29af7104c07f4d75a3ee45b41b5922c9ae743a48a7837d247535a66b48379137535a66b490b706c6429a6b4c36106f644c26adc7e70fc220726abc6271955352ea4084de9a93435c8ef851323f1351620995209a571644131932c9a4b1a24345881c9a2f17b4ad94d118c3e54aa5e6c6d9179933561889449097532ae67986090d1e0c721d9c3b31d0504c6a25827304b204c406c92ae989f4d643604c178d121a3c9e249db93b6313c60b842b1af5313e2088c4e95d32ba478a8cbe9737528c3488b9a98ff17bcad04c7d82ee0e625cdc6a70635177647b89790bb92d565cd8b5507920f146784c65a4ae45dc8ad860d22b12ece39e87430c112d565c783c317652bae6d78b55263a2baa624d4a30d4d30f62188d5a94bb4a5452e4b9b99aa2e6c1e78d2a98770b640754c0f807e11625fed1ad0bb92fc641d802a97c731442d540d1815a034250ac5ff14292f6e44880ea8a3f147c1c84bd9808611625ebc6111d292f3e37c84930d862f3641b86fc979722440774ba382ee03a25ccc0dd08b92df66a5830e8c07184408f860296c7202c40b86fc96a712ec05e831e9697187cade486d832a21b4a894ae58dae297a568c103063d13be347830309dd2a463b88c7c8ab7156c4c34a6788de073250ac2cd26891a5620c8335260a541ca5045698d2a15a425749e5a9de4db425549e386ce0de41be90c6937726ec1b28377237526ee875835f2195269e150831e87c71d9c1f149a59b52242a4cdc5ef0bfe1d4a4c6d563044925de5fe89c51ade303a4a3c335236124fe2df943a926720dc9fb48b3a86e0d523afc5f10d751d768fe8f1a842723642c887ad03be506c20f952f2a424ae4109875d0ebe22ca497c2c307ed06b60d68771125b0a841df45398a7211ea495c9fb17c524a621c81931115249e5e08bd7177124963fe83f8921f) (q (ReplayFast.packedGroup 6 0x49fc28c9100896f000c2a6844d06ae027c001802d08960074228818714d2028c24887990f462172220c19502ca39921edc197105e027ca058e3102ca290a0cbc0032556065a163d3e9049e4e920cbc0030a9a152454a8aa913e60b1c52c89d9032e291407e8a9d033a027c00188331bda2a247e58e6500fa0f6a163c2c70005065e00183e1032d0fbe20692dc832f000c0cb82c78cee2aaa0cbc197058e27cc226845129e22a740ca8a590006027c4ec83ef00fa15245548833281637b454443ef889a000c225867709210f6e0b293df14750b1e6d78002840b1d84747409f8782000c04f80a3033719dc160409f8006153404f89b70006388c95589f2832f15340014183907619cc3d240fd8a86000a064c8351f69027e52c83c9013e28fa050c0a327bd027e00183c1054209da012c7670779000e53c80250e1a03244fe8a69013e000ca678333004a028453c80fd030600940d883db0c0a00b4226845127fe0d420c1c09f00061ee456d8a3e81fb09a4415875b032632ea04fc09f1491032604f8a49005a00940d8801d03f6060c050826914f220ac1ed844b089a113c22884a314d2169c0af858f221243c42a7851129e2277451f40a187b629c2014c5b501f900961ed809f14f200b401280290882112c00e844f08a2292453489b514e223543fd84a31d26151453582c70eb202844e5826d0b9a255c4a0893907de14b44fe85a701d2065c0cd924f213e00fc06580c91096210c43188f3245e1164102861b0a410286012801d005a00a43fd8545058e29ac1ed8a7111aa3a4c05083ef12ae38ba1f7c09f149207ac0018a790eb20f6c53888d51d2620ac53486050be611444a0893913263a3c51f8ec30ea228c439792330f020db429040a1804a007401680290ff602840888a790a8a29ac3ac82c707b629c446a8e9310561144227809f1492128c225844d13fa169c2f19269249e40f44ab805d135a264c30d86110ef90f6e29e83da81fb057c07e43db80064f641638ded14ca152c4fe8a69005a0094014801d0ff6060c0af8e6c858f12dc5344003800629c429e84bc8007113422885c30b3e1344a7885ad00060fbc1ed854e800712e400187ab11a9000e53c8a590972000c534858d0b92255c4c9882b11c61df421a895512fe254c16385b90fb21f544b184290c1a1b3436786d1281116b62cf8a3087df113422894f1013e29e43ab875907de293419d91870a9d134653c800314d212e42c685c912ae264c2688a3e8b3f29e40018a69097216342e4895f11de395452c44b991c629e40018a6908a2113c04f8a5109462a942c085c912ae264c25c86050be61d2c226859f148e53c42d68a9e91c729e44d88a6891ab027c22784511492128c53644d18eb6167c50842c7889a113c22884bd058e299225eca6914f226c453480030c0a17cc3a58451250612de4c8929a800729a400188d514f226c400188e30c0a17cc3a584d1097a114425b928c897b027c2278451140628046fe44b791c6000c25e86050be61d2c4a184b509a2027c53c844f08a237b452584a3096d134630285f30e9600b4225801d08a2274c4f3850b09a249524f3c02d003a1144946851909a244324e9c02d003a114428b85110a3a13448844943889a11444a185170a2249a24a1c44d08a2279a001c8e3097a18142f9874b089a113c228800313a6250c13a85d9101a132c53284b513cf49ac285926e928729c40018a7b13a636d425e86050be61d2c53c844d089e11442c6926f251a12d425b8dcf147a0b1c55184eb89b2272a25bc4b709ce2a0a001c991000512de5458a8514822a04297854513cd000e25e80030c0a17cc3a58a79089a113c2288a7b0b4a29b441087270f5613ac2738a6b29e20b1c2a08a3f14ca28bc21c875b079a12dc71e44eb800629e4226844f08a249ac7ed84b514ca373c163854b14ea29ac51784eb12865422471c09f089e11444718a79136218142f9874b089611342278451247e494c53684e714ca0b1c53548d5813e113c2288d91149112f630285f30e9629e4225844f097a26c492244bd813e113c22888e30c0a17cc3a58451089e274c93d88d514da139c25e48d58c0a17cc3a5844f13a6114493d850b0b4a2352297c75b0a5d274e53c89b18e4e29ea4c8c09f089e1144471c4a314912356225844f08a2490c93c851124f91e1e3ad83cb0f0116b627392828b3f0f2c52c456d8cea1242268c54b030512669068511245d0bfe40887ee81ff351499490bc813f29e424c88210f5a18142f9809f0e9610dc226845109a203fc2cf8a6914da1c9c2da85870ada53c453587591b3a0bfc4a4894511c6174c4c9899f09d6259c3be87d514ea1b1c326869d0de915b6534849909a203fc53c859f14da28fc3ad821114d615042c38821145e0f34508899112fe52ac52c40ff81fe27f2268ca79093229a453884d114b114be1e68aec89a31eb41378d7a84233a3c11b82fe81ff07ec30285f3013e1d2c53c802d0896007422884d1042216b424c87ad083e29b453480ff11aa28a40c1854114d5126604f8a7a842312643d68a590a5e26c404f8a9709a229e4108854b13e9134653d859314d11266297844d089e11443c3856d0eae204440b857d0aea093c2bf849909a2281c04f8a7914f629a45328a7510421c9c2dc8e0b14591e1e22784511012174c2ba456d8a5e) (ReplayFast.packedGroup 6 0x3bda1c6c38d1dae3ab41b38eb2871b0e347a383651e0d29962de876514b329642c78fb094b330c42c08c2c94ab17fc2f886be841316ec2de8dd91866154c1048f6c94a318a435f4a4f80b601740084a4d802e5742525c7050e0e3e14b358f388ecb16ec61985bb1d46371a3b1c7650ec6205c4e9952494930f4c6f94a4784ce1d7450d8193052e193457087d4948b2ec4369802b0df6197c4e94a43ac6e2d6c2098b5c8ec31d8463c4a418a261454908956324751d1e6508d8b064a379a39fc7470e7e1822462d39d0ce6231436944578086115a057c61f008a14440574a3fac720d5251dc1950d4528e654883ea946b1e6caa44a3383620faa3a9c6230ea528c6138936f044928be14b86430c7e003a2cfc59f22a10436086802e945b039406e86c4840f02e41034a298c2600dc510c05d02463c94ae34a1785e2430a50ac7b70fd91d36416874d07961d6c7cf4a09901e203412c8891033d281698984a29407205c40687a48cb70dac147427f84fe509232cc65b0bb61962320c641259d08de2738da2840b08dc1024a01814a4f7a001c00317e127fe0018caa8263000c09849fd8006355a4fcc003176527de0018ca693eb000ca5449f3800632ba4f8c0031429198e001866283ff000c0ff441d8006107224ec00309390236001808c8d4b000c352402b800600aa45bc003116d037e00180de93df000ca25466180061982335c0030cd527a6001944c93cf000ca3749df800649624ecc00327f92756001944093a7000c96f49d1800631da4e7c003256127360018f709397000ca2849c980062d9200fc003003d1f2600187c88e17000c3854529800614a231dc0030c7527160018e34812f000c04b49bf800638ca4dbc003282526d600193069363000c67942ab80060aaa034c00300d126a600193f09323000c9cb46d380061b4a4c4c0032521256600193448feb000c3fa495580064cc24a1c003262924ee00192ae833f000c0cf46c580061b12047c003011d00be001802e8c13000c30448e388324c12296c8e911ca234446c852c85bf0b7c16d907085bf448c16f90608d030654a2f464590261bf207fc82701fd098e13188e28b5b10ac2d640938216024a303c82d0d0106a630381a8897b07bc25e45398c8a14e2148c6130521126e2dd849a867b069419e408b83e2022a49cc0030bc64e32492c3cd183523be21c8fee91c720945d6468187aa1a0246ac25d1b4d0856133821490c70f544fc46df87a22fba0d4c76b03511b6e36f86da9097209c5ba41278b6e049a3fdc3d321491f561ea92ee8f030974585477d881a35ba3bcc1e717a501ee086807a8ebb0f247de474d905a2562386d36d265d1b3e3cd874c8d230f9c1c946059fd60f3425c89568c0320e4a1645fb8bb2091c1df45f3881a0f0c4a345e38bc64b2c4e445e394aa0ca4539828705124b9a11bc237135108463b082108b9b416416f911a8b8b0b6c177906c8b5b162c49d459f86d244b2296c925074d1486145828926f913ae001875c89c3057c0b28c0089a331244c044bd868e102a25cc75b032621ec4688993037a252c3c081532a0112de3718690853f53b414f951288a31e2c3ca881c889f02ec9f6444d8bbe39ba225c6370c26195a220c043208505a61be8989008205a21f7c4d915bd0f6e3b2864a832f092412782288313109461c40fd883e33d204fc57d0aee1edc2d7402d805a10942118c46805b343c2158c02803b188435d4003805a00740cb809f000603f42a68a5910620f6c1f789df146a28cc5048189032a4ebc9a489f687df027c1ed8a59032e0ca441880030a9a03f41f789b713a206546f689cd27be134c83343ef8142000a1edc0030a92007451c83db014227521edca590652065a0c4c01d032e0ca44df41218c36116a016ce69032d00761ab8003005a007407e81890afe15242a68187096e0f6c54d8a8d0242059425c43db896e0074001818907b615340168357030e1524228844f0946027c225844d032a11045278a9302ca12e425e885d0f46124403e8a59032e027c41883ee897b065c04f80030c0a17cc3ce87990ea61fa486b86e721b112e604f80030896114488090d10f3a39c2220c4b7000603f40c4854d0afe065c0908441275a0c5a25bc0030a9a28ba220c09f08961134a75844128ad0f6e001854901fa0d5c0cb809f000600b400e845107b62a6c550854d1526061c4f8816509ce434c88087a30dda442a1edc1890afe03f41ab8197013e000c302802d0be6180422585fb003a1134228854d030e0484220849100fa0f6c71189e90b8a27bc72084e71cda47bc3ce8e78888319dc0014121832e113422784d309b239042208121139e28f453f4441950237dc4e84121832e20bc04f8269032a0594090418981fa1104228844f0aea2024a5382450bb237c46da844d09c2128c1ab81970c0a00b42f9801d03121d4c25b84b909a629fc4ff8779151512e630283570be61d4c00e802d03122a4c5568779140912de30283570be61d4c04f8a59138a3d949168a930e622ab2220c3570006181401685f30c0217ec00e84b70a9215340c384b908822a6c54685c5153216040b291028973065c2758a70888300740168357000615340c38549013e112c2268441152627a45478e9307b647c403e93808883065c04f84b909ce2a844f7882f088112e62258451248e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1fc6002811928691f5e0ed854e8f9739dc73385111cb50d6633b87a4810f092c12a81db023259342dd85bf008618440438e670a260d642a740878086092c12a81db023216ec2df8a4f0a9e1dd49a3896f10be23ec0438995036e144c7aa46a1888e0a0405986a08d9f0044b3880008b63186c3e5455b82e2396c9808e768887110c2228f7a88b700dca7f93270fad0e3697b87d686b31dd4a43845a82e31b3c1ac832f06b21b3c0b88357002200041c68e571c96393c1bb87151c8e050caa38e43146a001a1c6c55b06b2003c00286cf0b620e3459c85ea871b0d641c686cf02e20d5c2dd85bf06ee3db43ce854f0fe206c431587d711ae3d8a2d8c00506b2293c1c686cf02e216ec2df8edd1dee16c401a879d0a9e24540d8862b010e3ba446bc8610a2623f44ca455b86b21b3c0b8879b0c46156c48a8edc8ab70d6431186cf0f3605c41ab87f1122a0ddc59c8eb286b30d647838f7706ee05c47a38ed702861b3c1ab801100020754aa393651d521e8c00343598d9e16ec2df83591dca0df475b855b0f4651d23ebc03700b6021a2adcee506fa3adc3678357002200040038e89044652521acc01100020de41bd8ead06b2001c73f822311ad0d661bc837b0d9e0d642dd85bf0ab61e8c2a7438d89ca5934b2b838c8d9f0d643678f5f1e960de476f42d7804e0b5a367c35902e23cc412a88190fae003c14b83bd25461b3a3ebc2270c460d640b887d71e6105c60b8836106be0d641b18f071dbe2ce475645b1802200042dd85bd0bd6001c72f8e7e82e30ccc0b885b0920b004402f80008b630ccc2d848d786b20d5c2ad81848b63235c2d88ee491af3adc1ac8b391e95205615f848507b51fc63a887151e691f5e3cc94cc86b30d643eb47eb8092029425043598fd60f0412a8819001e188c3cc822718ba0d623f5c7eb07821b3a3f5c3c11032095414b83bd06b21f5e3eb8f0706de3b923ebc37306d63dda1acc3c125462cdc76e83591dc91f2e1b490be8f8f3a1c08e8f528ecb1d9402180391c8d1d9675d80351cb51b3e36787651d6a0dac75b476586e20ddc7a546cf9dbe3ab41b68ee48d2b0bc470f45b18b623ddc1af8f468b630d9c1bc8f34871b16f42df838d2c8a29a476445599efe59bc79143fb8e0a1c1c1fd8ef6882b0e2425043fbacd63b72173c005001e4fcc4c34231808250d2113c25504961e649b2848f03b5082638087050e0e4d847a041d184ce28ea030cb3f0b1a2d3a008ca650afe092c1288229102a203c53c87ef00221fc41158303269e386448985bf2b3e08242de85c12c76018459c8a85166e2a02030c7650b76361c1048cff03a2358420680610b7a37642bf824b04a217041158f6d263e154c7b441d1802220541288d7d05924d3c53640618b76361c2dd85bd1bb259ac4828d610f62082467f85bf1ba200442bf825704aa092c1288819086a018420682e71bc61d6441683fb11ca32b421f8c3304d6099c1188b2b178234dc071812b0776074411343fb8b7616f46ec81e30f6217046dd82570b6223644b183fb0d9a0b0c9bf8de085cf59ac03085bb120a35841048cff0afe205440785bf0b7a0b9c6f28c870fdd0b9e20684350b7616f46ec81e30f6216fc6e8881b0b621a5469b938b1782065413394db11da239412188d92795018612a85bb10320f041dd8d3707860b9a008c0110b760184173ccff041315fc1288a7914ca36a453d4061841215fc40a880f00c21fac53c40618b7a16fc64382090b7616f40088dd9193a105417385592cde018478182eb1db515662ac82fd0fad105610485bb0b7a00446ec8c9d0b824c7c2ac87d705f63da42a98f6c85cf3a9c73f8e9b05ce154c3e542098b76004464e8a6b0afe092c12885bd0b8258ec3e3820914ca24146b084150d9e1c4c114968115051b3e1ab85bb14de1b3c46b8d36920b205412884068d9f189c40a8255101e20641dd83bf052e28bc00789910d9d235e2dd8c9d1ac2105419a8f3484131f1c53582570412278c95142098b7a16fcb22857f0496094411485bd0b8258ec2dd8011193a30cc2168eb704123da23ebcef10aa63bda3e3ca7f14f1156e3e38eac8023004453243e3960230720c1c7d71b162ea41e98ce4802329e4008857f102a203c12582510fde08a42bf88d726c900460d88a6b0dca15fc12885bd14ca29d40c18da9150a029433a80050ab604641f18a8b120a184c32a896f10be23ec39b8e5b006e5694043805b002124164828a809517205440785bd0b8258f4254946b0fd524162df85bd2cae59ac64389049513054c003455b9036203c37a824b04a251dcb40822687c71dd433983e9000a3d3472981190ab5060e1e08a6b0afe094440c85bd1b522a141f185811b020f441e18dcb030634c21f1c3c1103216f46c283d10786377469a818383060f8c3398297001d2a1667e858119f12a0e2de8f691ec65a0c7b64a798b7616f453a8dd91bca161c6e34a6b94f229ac2c08c971b920c946c04a6b8b7a29ac6e24a818b7a3bdc77496831de129ae2de85811bb629ac64d48d782a62054407879911ad29fe2bf966094f715fc5d74a798b7637846c385bb064a327253aca750b1a16046ef4a759b9a160c6e24a73832a3992538c2af15a129b62dd85bd0b0b16146f28dd90b1630ca2c2c5851872160c6184a6b864a36122c2c5850b22377a534cfdd06fa) (ReplayFast.packedGroup 6 0x946000871684970004a3f42318002260a113c0011261082600092ec84070004a1b4171800253620b5c00113690536000814c80d30004034413b800250e2096c001272504760008cd68233000432140ab80021fd2043c00112a9020e00092cc80cb000495f405f80022072009c00104b1003e0f685a128c90026130841100124e1a003c4b500ba39d426f40058dd61a52000c00f0002017c0034001801e0004009817100ca39ec3d7805f0eea001408c93211cfd0196000817110ce0e7c0078eac8023179c2f0849f001611aa007c0010086003c02f94930009003e02f88f51092003c00080050232184495e400f801e1dd4009848f000a12147cd800102e230fc779400f8002004c24780050c2216ec2df87af1d8a584442c40018002122c00940019f02004c2428f7b00023dfc25a800f0b82004c6de86ed091e0012007c0131036203ca3c40019f02004c242844300023e54525966f2c7a2cd47918f911d1a0bac33f848f000a046439989751bdd000600980a5120a01947468b351efe004c00880012cfa4d94242805f1f221dd47bd8005001e183408c8f810cae4b040b14065920a020c02f800700760192041c0ad01561562032d64d120a3e1409d8013090a3dec02f800f00ce0cbc7a6800505021124421889505223ba202fc48f0027017c0098e5b0f8e020a009c06500be004c1e08011000221c49b28e4309122a249b5406580be020c009877500ca04b43cc8153000a003c4478e570c26112c739897105f6227c32d40658eea017c00983c102e2203c40c8e770f4a122472d80652cae59ac723820924e9019602f8e771cce1f2c382855a80bf017c00983c1002200042dd85bd0b4a021c244965d00c9021e02f8013010600dc1e08171023a0ce444e885f02d6080c0d895a5010d080e4078819040505ae0b8801301062d2c2de85bb002200042d287c500be0f044078819015e14740b581b104070d649b2416b82e20ce444e885f0c3e00dc3bb95a51c6e595c0b58ebe823b16f42dd8011000216943e2805f0026020c01b81710b7e3e54525861d0526227444d885f12e61cd43ba877b0a9e00140d884832b4a3dea057c705015d017e009805f120a054c433811d0b7a16ec008800100be054c11385a50f8a169c0418013120a0f0412a85bf0b821e642a78c252a9217fc2548202844f004c1e08011000209542dd85bf0b7a223c3f487990b521d3c612854e840700dc0b885bb0b7e120c3cc854f03620e7c7b18f911efe3dec7c0867d05f612d402e885b2b49047617380071d19017e008800100be0472096c24b04aa004c1e081db010605c41139365000a17ac3ba8119046104760418171073e020c00983c11d76089c0db838c8107392c00983c10022000412b825504961704041811d02a606dc0ed820308fa21c45ee8eed1cfe04b47788abb1de5080e3ba81711dd216c400287991e0e0fec93a411d81061dd472581711d5a116c10180050f3212247838ee907f6144498440839c96004c1e08011000209542dd85bd04a200142418eed00ba0f5c756845b26ca12240d88ee91de6149c78380830c2e3c0c3f49545184a16a2041c11d0105149e01c8171002200042dd85bd0a22186c090811d11f239fc4b982230a4e1ce21ebc01307820f5a128c013078209542dd85bf04961f5c101c64d02a6001c041c8671cfd004e3f880131dd212243b28e7f0d9e001a009c7650fe239fc725808302e2004c3ba87a30f3a001c78383fb0a3a4c22009c7650fe239fc7258083002200042dd824b04a216f4101873b000a120c776805d11ae185c30d8f031e0e1fa4009473b84063ab422985b103621cea3f8c7650106004400088510fe2080cb3848d7a6ca06c408e88591d89047608e89ac8fe300dc0b887750f461fc2367c1530d9d21463b28011000221440a9967090a31d9472180831c8e001c0ea87a326c91d963b28011000221c472d88671c8e214472581711cae235c44e82ed1715235e02288fb29fd214628e85131cee593473347658106214446b800502320044000887102e216ec2df895d10ce1d942f5873b0a9e1dd4a1a473b9dd205c400880010b7616fc2de854f0b4a1dd43ce87c50e763c1a433c01110ce00024aec005149e020c0b881b103aa1d942f585b12af225722d8c1711dd218448c88ef72c9a59ac78385b11db9235e7798011000221c47c0861f0f46080c762965110b305c48c88fc52c9a59ac7e685b11e7d214659a8011000221c40b888511efe0e7c77848518022000443885bf0b825034008800110e2120c4288e5b1dd23dec02e8171024625b44f0485182e221441cf8e4a90a3214409184830b821f1cabd8eec8f8f05c41cf455b9c96396c022855a88b73bdcb2b8eac810f05c47ac8f950c3e1dda041c0831ca63b7c22d8f4d010e116c7a68153044e3d7c28e81711695021e0a98005010e019222dc17100220004244847d10e200147a78f531d0e04749fa40839dbe394c01b85bb0b7e3ad446b854f0362116c7a680831ebe0e342418f4f2b4a05c442c889706711dde01b9510871b05c4002800f071a257222dc0110002122443880071d0d020e00880012cae3d54382803702e216ec2de8511024202bc22d88fd0f8a1ddc43085a900ba088c3e3808291af3ad4b2b8f55006e05c43ba88d70f3212247af8f4d0e0a4caa46bc03702e2)) (q (ReplayFast.packedGroup 6 0x4c43c7824f0c7904c6379862109de1b6434785e30c7e0acc304813b0d3e07ac076400780c2120405c84ef05261b6434782d9179a1bf441f800727121e3ca518071049e0924ad386c301da3c242f8804d04523c2402394e70b4a128c5309354800f0a4c36c86fd107e20ec4048bcd00c2120427786e50d1e0bb416c83110d8617c431386290262197c812920f2452048c00395a72ae612cc0fb8633080d001e81280372452483c90f8597000e485a32fcbcd0d1e1b0c31484ef0db21bf418881310c4e182c41f883b10a2482480f9213006e288490288591156197cab94859ab4e4e4490385310946482c2d2920d14ea154c2868e0e90a32f3434786c30c5213bc36c86fd062204c42488bcd0d1e1b0c27786d90dfa0c440988627107e20ec2cb95a72ae60c4432fd3db0cbd212e8ea837d2199197e0fb854f05220b02319c737073e23d41ab89230c6604449d084df030646d48e54633a9ce57ec1604597a58a4e4429884a30b4a0e7c1ab884f246648dcb419222826302e42f1804700da3c2401780ef025207bc06f8131253205c450486ce89030a4c36c80610d1e0b6424094890f1e093c32f82ed05de4234240906b0526018434782d90dca2f34361862917ae4212240c2930db2018434782ef05da178c16c84810c421bcc31f86090496080c128909120ee422436187c505663fdc01b85970a221454842956f209112061498bcd0901171631486c289030bb4177806106220a4c36c868f05b21bf4404883b13c6120416086c30c5217141cf908489030a8c14980610622278c34782ef05da0b6404e80a5055e41e45c086c30be2189c1cd839302862622149c6330206018434782d9052652dc18f429380c21a3c16c82f900c218cc17682d90902028c16082a50542028c05c84ef052e040c088868f0bc61a7c09982730d824d6452a86bf01de4adc1b4860b006257ec1ab8293113a226444b885f117621241cf9209241e407c3768089066219643ae8d388c87190c916484793d2021a2e2c5f10c4e42442e290768c67018434782d905f218ca3ebc7e3049518ce16c848100c202e403884ef05da1f5c90792090c261bb4319901f024622848bf82c105420c4458386c114aa03b4a7394cf03d657ec14883e7157e2c745238aea8faf18cc15d82d90902018405c80710c66124417682c10c920c4c18880b900e213bc2f186c114aa03b4a738f0927b2533c4fe81eb009a57ec148835707ce2d2c2a785310a6a4dcc17d851d095118ce16c84810f8e0182240c0610d1e0b6417c82ed05de018434782d9210e1204528908489034234376848117ae41aa2e2c37d254e4122240c2a1211a1bb43098737073e23d41ab88490cb21dd42408ff70582048c51992968903029415792a520f10186030867500c2188416c8481182e1afa240c0610c420bb42e282db05b218cc24091988c6701c450c889089030fc403082db05da17149b695a7233a187c39b88f3108a120480a81231e1a0174241919a89030b6c17684872336058c159917c80c30bb42e2936d2b4e0b6c16c84810db24f0c448807123320b6c176806107e101c602780ea80c31b6437e883b10122f349bf92e700e2093c9e186e523424db42298045073e0d5c39b880f11fa23d431786330c6a218445e88491246466c32c9391090a405427481231f9214c419884e31582212c5a3857d1e5e1604030448185b2120460b94b72789120616c82ed05b617149b685e309020b043eb82bb00f24e4415082a5108e4664027862914aa539c49c89fe908f114c1cf84e906ae150c1f5448185da0b6c8d083f10dda171424080a5055e0a848c98b5506ae0e7ca3b91988c7b04ec304863d04121b0a421c62105b258842e6481d809e3c2240dc483099517de16c914f05c21f1c88d40038bda17dc2fc8003179d20668a284b52285203e3088e808b9b173416e82f320a91fd68a082dd22391fc630888a08faf0b6c17683f123424054514919a8903011c16d82ed05b20fc48d0917d25a218dc8ce894d12d625bc42288fb02c6466c240873723311f2e3de84068f8f011c78447af890648621bac37522a11eae30884b52576116232fc5e30cbe18843798777827618223b4c9ef00251d960a1802e80df07843d5806e8e771cec3b28ab502ce2ac23b2c15f02ca2b1a39dcabd15ee05745674739878e34a239ac3cb1a051cce05880868e2f10742ba46cf828e06ba355c37106ea45b233fd56d0519196e4fd8a1312550346177811f007a4e6c068465799d62e241e48cd081a300f4068464386fa438a320c20306a117ae20e857a888b11140338e208bcf06dc94b45e18c4255622e0c3c907aa34ea2dfc42719e916f612494028b77068c00945b1ac722c7a2d4c17502fa24e22cfc1030025156e4dd859f215515661e2894685a70b4c0f9941f06390da631489fe864324e4190433786d20cda0c3c027030d08c611882170025149e1e188f0895312a4293910d0a2e43ba293c50b0a1a43d2254d113221d116e087931888a309841e7938288870df470643fb802627bc1c64001800219021ebc00108a10ece00094ae871b00047a243598002335219cc0011a490cbe0008d9285f700046ad42eb80020eca098c00102610b9e00086aa85230004b064281800222ca0f2c00103c9071600081c484b300043b442578002277a12ac001108d) (q (ReplayFast.packedGroup 6 0x1840818011026609cc06b80e6823b0bec3f38535076a19043b983e70735039e61a84271b11035e16c80610022040c0998273182e1afc310825b27ba03c419282d9183a361c5d4842d105e0a841608ce51a460f9c3a389250dda1812067cda108663082048c007216a0bd4855406180660b64030804f01d6224406b93b480c30244008800700c20bd48b590130246118c596406185b200cc07680070022403416c80330122453c170911b062201848558035228e1bac09191410c2e4cdc2f388fd11ea44cc45e892309c60ac48a09147201a048c06785191e5e0cc2048c03305b252ec44880eb00660244347831105b252ec44880710022001c00b801b009a03b452a86c10d7e1884248811d01ce14c49aa411d89de14ac11082fb258a14e40b840e7a1662b8a067d147201a048c8a686ed1685024616c8033297622441f880eb05b200cca5d831d0492093c9b68007112201c43fa8011009a024416e9009024603b43608b2d2636033c1144091ab4e403488d90ab024602448a580ed0d822cb498d80cf8b462caa048d1450a32115c47988ff27ae382440c914900db14c49c8401180660b64023801100da4b9c9c48f0880db04749e18129224a1b644488047116e13bc1ac81ef028e0acc20388090df9004601980470bc60b640088f8d012200cc0088f8d00d900460518033008e0b64784801080b31aac857401180220bd416e8033008e001c2f182d9224e0acc15282af17b6205c40680d709261a2456e89f90f49004602c91250066001c02c914f05c2446c05c80470bc60b6400880cf0123040c094809118e60c7c01781ef102605aa067c007006601642fb406d808e30ea008c0070022123c8a640118066011c2f1800700b2453c170911b017201b40178311228e1bac16c860d019e0444094814d090a4524a6b9143089218d40739145103219f454384df1242211447f80111125039e05c86992696281425840cf8066178c0038059229e0b8488d80b906260c448a386eb05b2039c03080a5054a0a84157913316aa196c1cd873f0d2e0f5a02cc007228e00cc16c8059229a121ca6b91432b4e451406782b32229033e0b1890910aa507202cc0cf00b2028c08ec6d911223ac2067d1470dda193488a8f8d17ae45043148071182e07da02cc0a3228e011c15791330542029496891450dda196c3ba865928ee25ac4b79141108a23ec3d5811c80674f940194057810a3c3442b85db2ba500ce0198675000e0bdc4218033800e00cc179906100ae3fcc83286ed05ee173434782d90402033c02c905b0fe2414a100c2db0921016600385cd00660bcc83080571fe6048c83286ed05ee1a3c067905b00b212cc6a58986819f0b6416d4059a722192403c90610d1e0b6422984e90a7a150c298906300b22f340fb862720d201d65978b250e4e2cc202ccb4316a22afc59d85110a260a84134882b13ba2c1a02bc00700660bcc17b85cd0d1e0b6416d905b000e173401982f320ca121482e94d720c21844ae3896b12de211447d87ab0d4e417a022c6210bc61b643c786f32912197412787768067001c02c900d00ae001c8a390590066046c2e6914329ae01740428857108a23fc02285df0d4e451440c80ad093d01168a1804508d5015e241805680b3123c02bc0070b9a416417b868f05b201d4176900d229a3b8c77091470c2200cc08d86ed181e4a5c78688fd11ea002c02c805710d222f44248923019e0cc432c84e304c20f5458c8f2f11da08041214075800e0bdc2e6868f05b201d4176d14105b718a40fbc6bf179a1b0a03ac007229a173482c91470c221bb408f8c0f11ea248c03a84de823b12148a1407589661214022c6a71031001e2f182d905da0b6c17882ef000e423c8d1804503ee040c03a831f01ae04744d8416b93a2101a08ec103063e204c05c94072306044408e9211009e123434f81332742409c203890f04e61c54250923b1ae64ab208ed1832946044430f811d204e016c786411d890e48ac90c941d1152241c0b1816a80eb07dc081804505e20bb416d800723460bbc84780b905b201d4908804f091a0a4a03ac075204e187c088811c82d71a9c91040758626040c05c804700da04a445b816b029a43a403a923083ef011417882ed05b6001c8d182ef211e0b640fb922b0896460c30f87c7204e016c0918f0c83ef0acc813922b03ee112e40e921083ef048c30f811d9e1a01743d7404585e20bb400382d9247201148c1811d02060c7c249877503ee4acc4b5844a83ef581ca0e9027090a486208ec2f105da001c022918305da0bc491c861305b6468c177908f05b248ac37688a10f8e409a022c04505e20bb416d800723460c44177908f01720b6408e81f72422013c149d40f026507de08e8111062248e491593a10dda114c813923918b6261c1ab88fd11ea22f442483310cb20f443ba91d302630a841f5411d86260c4491c86130172178c023806d116e04a409a816b029a43a49188075242203bc0fd89ef131a35cc520835a80eb144c5a582af06e2474a022c0070df20112030c0b9023a087403a816a808b0bb400382f1247248ac16d91a305de423c16c8f09009e4844376829705e20bb40228737101e23f447a863510c222f442492190cb21214813812301120cc4150875d160d001e2f182d900c21a3c14986d9090213bc00386210de6) (ReplayFast.packedGroup 6 0x1b542f1866a8e7319d408192cb0df236e443283690e723dac6fd445388a6017a39cd5052712281c0018739106e0ac43b74739a7121ce495581308e734e241e0800325560abc1ec8f0f0f821ce41e080030f091d1e631874718ad1f1e96a848329e11f063e08b788deb1bd45058c9284c7107c13147c196da2dfc2368b588acf10942b34739991a33046388a4709571ce464640c3818612aa3d7c71307311e3e8cf921b228e48b40dd90e28f0b320c651846d17d91dde41d86fd01f7000c07d476f81f61bf23b6c24b2a911dae5fc842b19911d1e2158be68e732fd4661473782ee1c1e0bf802e8deb10942118bfa8dd740349bb901e8c331c1c22386188d872dbc6418c991942099c43646ab88422ffc2148c08881f103c2138c108c7b1e3431e42e5a0f244cc17291928d0b24ec017801302960efa32fd085212242240579058811700bcb0b808a8cb7023422a4659804e585a322c399273e0d5231ec3390e7d18ce52c8dd91b8e162461944ff89fe062a30fc1950fa9186e2f189f90fd912d641b86f510262f820b1c5ed0bf21d2a059c685016612d4ae181628c1b178c01745f78e0e45b22dfca4316cd10be21985be885b092c101839888431084216842f1851179e5e38ba108e22e5a2e6d5830386406c5d441c3838655f202cc0590d560dcc88345c183265584a7b45a983aa0faa2cbd24d27aa43b22bdc8290f0914e630d861f1c7645ea192c40b0f7a0c92179c2f321a914660be87c889df0ce435f44e386260ada06fd4690ec1036606c80de89bf1f0c95a44b1906e1bda077c25501dd128e12893548943202432243dd85e2017a064c76707ba032224fd2b70301124e36c85e3107627a402f448da0c22d2c849448785da12420b5c0a502d5120628c84a888c712a428e925482d70f940b544578d161ef43044453927e1db4304444b8b223002224c7391b5511065678b17168211b45a343f1965e2ae4589875d16050f5e36c85e30d66211a1dad49f27210d6641f86fc86631c3424843258f821822191c41d19150c06289851d21410bde82590510a2241320e1c5c103850bd6128815085e70bcc28c851b23c50bce8ee851d24010bc63b7876b0c110bbe20e808d0af50bb629a939085d720d42f1878d03ca27e20d7c1af04a90b863dc81b485bb1e343cb805e85b7009c25d429396a60c6a12dc065072d086e0b281be840327b45ca41f782461cea0edc061036f13a41f541b58f221e8402f4171832628320b5c24904a616a40ed414d84e20892094c9e90f4904860e481cf002504760bb809681cf192c4a140d786720bec36140cf8a6e1242048c4910a62153a038c071210d02260198811019101c608f811b2041018624885430e19015e10183b5008b0ce430440398a62027c2d340338e8a004641a87ec800f204440487a4800700cc16c80610db22244001938900e2000c0228011000e015c17a8038808b000c00882d900c24b9c34780450575000e030801100660b64001804f0db22244788400d8442086c009400380c2000c33a86f900c1000e019806100220b6400186210c7e1bcc00680ed0112043c18895a707e2120c003809105ba4484804911f024655ea048d00d1032048c59140898db2178c9bf89ff09de07ac09d400d8bc6040c04889fe80070b64019808901da07ec03086d9112203ac02680310d3a1b9400880c7000e178c0018bcd0dfa124440f8809107620fc06b937f019e0b0c347900d2282451c8a6830121562f3c0918611116a189c47591510a3a0484adf88fd11ea003443a88bd109205bc22083310cb20f4c0da843e81af093c124810f264608a4ad385311b49033e03086d90dfa20fc41d801109220b64019808901da2244075804d002e539c003937f0d1e13bc5e781eb253217c4067832301ae088400982eb0a6e0d44a5a81ae81af375c197854f0a6242cc6c040cf8db21bf441f883b09222f344f182c10522033c11080130a6e1b3a067c54f0a6242cc58b8429168d022634e803300c21b6444886e50022031c00382d90222040c9e18a072556305c9ee813305861bf45e7825b04e6207c31380ef00620134067900d22820c048a890ab116a147409088eb11fa218445e8089066206dc21f40cf80c22f342d7803305b2018436c889101de0134008849100c22f34003854f0a6242cc0678429084e311a048c6d927861a7c09d84ee80c3004401982d900c23e34048804f1e2102e606b8070812301840088007012200e68069141222a00e48a3409180c20244008800705ea015e8ad9013223245ac01cc1230072016c02b409180c200442f182d914aa0aec31086bf0d1e2562030c0110066001c16c80610206024402780d701ce453c17080b92235039e019804f0206004400382d905ba0bd489380b981720a4a06bcc1714a1024603080e7000e035c8a7811d00660b8488d80b90022040c16c93dd026609cc0778c3517860134048815f1b9104760038f1281cf04740088061020604cc13980e6823b0c9400380d705ea004403080f122d63b644de848329ad035e03081030222004401980c7000e0b6434e8c172976295436086bf11220c742f6860b0c42189c16184ef0f72035c8069141229a0c0401c88b511d604a49d1914327a21a7c12d827326b203bc95b804d215604743f788350e8e36242f38b188253001c376914681af)))) (q (q (ReplayFast.packedGroup 6 0x142c8b84001800227da51dc0b3228d0d8e1b18ab29463204440b845288ab1a3422a45b18b62556a3d7cb1f0f5e141a321c643147645b41bd90ae8d2f361ca028c328957340c62f8c5308ca2da216bd0b124a2442c28890f285031a5c20082d7050110ce20e857c878f2a1c5184301878e2a341e883c31a850bde18082f6878f2a3469383c71b3d0c06180928f2131055e01a8156883705cc0bc821912720482207c40f08363072214d1d90a2247ba213c4ab084e36b42198c22884f10a42138c4a889311246818cef0796334a54bd5cf1ff92a5680c811b20f12a366818ce90796333a544ca8d15112a4e5be93ec951f407c08d908491af250c3f6444988920f0c1e88d4c80e301c408f81231fed1bee41b88d70df52a360bd8a86951746948d391ae951305ec5184a8781ca03740cf935c90cf362c4338ce4950b14d43c94211999a336c67d8cfd04223412541cb2f16260f5455c4a81a6aa217234ac67d0d2929fe27e854e94f7088c9f6480f980e36c456540bf817e004a061d34f2c72030a26acc9d192a135456f44599022192a226c459089a203a53cc90123f529d68ec839f226d29be07280dd10c129b66168d810822357240eccf9185a2eec6e58d811aba057440e425184a2140223cc24b08f129ae5648b3094d30e4cad7839a94cb05dc0554a618db224aa251c5a70946027a521d1c7218644ca2dfca430b7e2edc2088ba690e33064438413ba6e204ec9a540879a22471a041c28901061cfc0434227844e18223c9c05f00021dca349c6110c2e480a041c6930d2e020a3c4c14706a91d4e1bc91ca810f1e4c3c4808704961d4a425c84b2265297e0a3835286c30ddc1b0912e94b314a42654a519882366c2088d6a949f384c6c64a4b99be104c68e4a0b881a10946b348719416356420f8db2805b00b44388ce892d725ac959829a946b359c6c68411187122c651a88b11b42107c6a944199aaa10646d645978a3a165a1b2d1b906ca438a520cd631b12104c6f44a3b86f2351a321c643228d210e4218bc0946b22c421584111ae128ce6c38d61082637924c5c98b215928be58984d71afd28a6924937722cd17de2fb912e94434ddc50cd1650a2245b2059ca1926ee4814903917f0166466250cd143223644540599144827b49fc8d49271027a470250ac16702ca2d7a0c4c18919ca30042158d04942753449f0455b9ad2156a0c4c1891b1a10c460e418988460622505cc19184d0cfe19f8d8e94131f8c3ee83dc940f1b8c52f4a05a9de4b122b5c24d0ad527fe962939093fb03ec56849fb86ee2e2a4fac147297127ce41e854e8a370c0c3c344a9828e00ba240c6c5090a14ea1fdc48529e10ec614383b107f5118e23184a90a3612020a3c14b028e004a4f8c00321851fd63fa85ae93bb20d43d2479593ba1e521a5c34b077d27b60ae81be93c7445c861918493bf31fc5d249dda6362cb426a8dbc93b333dc68084d319fd0d8e1b18379225d275607d82fa9337266c5d249cfaa2e0c124e5c5e3010d26fe3a18086911b078444649bba15e45b493a9152936b588448344d99a022bd426c8cfe935b1ae40944995906a1fba4c8c4cf0d4d263607d93c49307114c2a74971a48e1434926496f81620bea4b6c56900bd25762d0822c92b3535c3534795965636ec26b8de087df327c1f78c9c8f171e2c3ca8339174925566e38b2509b237224a3c0b119c124fe144814f2ab60b3c0174931860a1a3c00e48b19826311c2098c208c7b1e5c31e4787982e4f1405886ba88db30d46c48de108da37a2318c6270fc613ba2f6c5ed0c611d7e61a8de90856362237ac5ff0ebd1ab614188b12acd0da62f18368846f20b411b46a58bc627f2301c5e30d49095e13882568843097430143d788421bd21e9c6ad07ad086e1e9821a8a4320b43c344eb8a4213aa2ebc03f0bad24aea9389f49247178c4f949218bde27c2484c5e3137d241e2f189588657000c195432d80060cb242dc7bd10b505b638a816c85a7041c16941a189ae4f02049c1a10125183604e80950c1900a612e8028911b09744464905905253f2351c2670d45180e0ca92e8810300dc04045d78006180a17ec2fd0bad171e22385c691ff1064a3348f5883e5262475c28b1395235e2f189ce8da71ad42f189d30da6192a45ec4a1092522ee8c2918f24ea42ea45bcd8b1b1a1c9c6c048b586ee0de486d476b8ed63242168d55b05a228aa02cc0592a3d22ce91692090a3a438a450d1d921a214748fb45919b1a164460e489987762b6449d48938bc626dc0a644818a1e1204929488f85a20c1a43ad1371a224762438cda108623082436d35b0af9218656c89d88e6b21844368ccd0e6a3392436c8671a76362c4538c3690cf0f441e38d2290c3378c67f83d11b0d179e2f38bc48f0b1e1458a485b8686101242ccd8b0e52363242ac83b0f491e16569878490a31a9c182455f90a2157c67784171aa9157e2af842319bd2146611855f1829211e0f789a8908737946198c751b8d2076416800890331fcc3faca150b4d1fc641087290efd1b569f186d527ca0c0c9e140fd81fa33623bec77d18791f563b78f2e8f9309a45d447859aa2307420f8d8c88c74954231938509511dbe2e181390b1a163c61c46d58cea1b5239cc9d500bd1ace35988371322250c49f46d58e72000c41b876e8cd719cc41b86f90dfa) (q (ReplayFast.packedGroup 6 0x166c58c4015802a2f52030c2bb00020a840308fc282df0c0c189833e821b301490a406180c217d40b780010a7a0f9c152806107820cc49f382a505420a8c18182c905960c4c086853d06ae0b6437a877307e20cfc458847316490fc629e85730add0436181853d27ce0a9415082a3021a0e64029850503661754231410d82a60c4c16582c9060614f41ab85f505b21bd43b9935b07e209d408643f1852e15a42b98517167a430c146889b12e613dc03883f08ae7174c4b645698a7a15ba27bc87113b620a42b48aa509ee082c08d8ac915a915a62f285688adf27fc248410d860a04343bc82cb0e0d15a64708ac915aa002458845378d4e4bea275c4eb284d08d6545926724ba06ec87b406180c20aec18180010a7a08d21bcc53d0bc620e435c8b43159617548c440618002178c41c86b905760c1415082a506263f0c4a1805f09d22b2c2ce849129de4b14176400180c200040dbc303025d00d65a89010800301842e4800100c20b6416482cb006a124434786f5174a53bc353846f021e2e6c15081b707ce06d448885690ade0de426c895506ce145a1bcc379050506de420854f0f2615cc14840358002018434783030d762e9430592c50f2a124416c82bb05460c4403693910a46150c29b81b706ae00d4066c971153900d616c85af161e07ec02980cd138a04d401a45e5a05a046c74544f399de0ca468d433f867e08b2263cd27160a0ca46a040cd93160bdc800811b143a002c06644738dd62a3c08d937720b10a2655a83291705000603085c909220184347830305120004a7786a7098e1edc2378473036a153c0ea84f30521000600084910d720aec2f281b5036f12443248079258a0a840db400180c200042e4c3130575000603082890606124435c83e505760f9c000854f00f217943248adb13ee0e241a28053138913ce029865a89532c3c00b433f82ee05fc4e242839a02076e57a832919c906ce144831105460b2c254416f9a2e18f4ad8406180c2260419f830500c21bd468b80e305b205bc34f849126da4f1408186a500da204c2d7846308122aaa0b7c33f060a018407180e103b60d5c16c83c1071e0e240ea85af14c61a7c201936d155625c44de87850faa210a030c2bb067e076c18285c909221924030936d108201b41768339174a1924386852326da01e499983992b4e0d5c2f182d90dea1e5435d860b144e07ec06e80e5005e04d401a898b15160a3c44a88ad0506490493b844321f900d62798645006a0d6c0b7916d22ca21bc38281b2944f573c2d78a3f151a2d922e4c30503b614765328b5a867f0aec35c81db0f0e0c142f181db09d20cfc06e80e514ca0e64248864900f227dc1a2802e89d31f743f18741154d0cfe0ed86b906ae0c142f182d917be2d6c24884610c9217944fb936d16b2018442d87411b1e0cfc38f87192b4e1e54274833316ce15fc17d86c70b922a2c56e898b0c260a3c44a88ad0506490493b851d21f917264e08a51159e13cc62285c9022a289c4ab888911a22f244a58d3e96cf2a342ba8b658c662cd25add5cf03aa125a0edc1db057508d69b68234943b0b5c8008a1d13152c5e58b8aae96b34db43ca95a7228e467c8109229243600dc3098c8096a3458449a91729603153c51c8b0107d52d3e6748d53082e30820edc49100f219249b682a103b52d2e3d98bf30116169a5a3c1d52cd92d161ef83e114712d0e4fb89430e4128e651c854e967f093c1248224869737e41a54ac395862edc1948be492ef2cfc6cc83291c211df618d89070632205c4098939028639321a5c9070632094c1a5893881fb03f44bb8ce30ef913ce80784f320512d061b18ab081fb338c07e89768c8b43b468890ae821b1de432241098212043259dcce5183a105c6a84b39a6fa4d3c0f7816c966f082c59ad2491a22459a1bcc6431da20d8a1b3c37921860d9a58ed0591a22421217fc80b05fd00063f187dd0e82000258bd22f21ca144c9064b15a79a58ea32cc50126aa196411d4aa7823227da0a6c5af2c1607540a6436386c62a9a587c21f0432004a585c3631575061e00c8186960f4934861916c96032a1ca784af79aca37546ee82051a752bb65818b0d16520814593460380a6180a567cb17159e10445874aeb985a37246c08dcb1aba20a40044ae18c3a557c14a4adda4964a04288928a95b714d429884750e4227da56cc63708fd2ace5598aac95a7163c0f64acb8bc61ae44a187ee86cf45048db836724251c7638e8df481cf178c35c80e69583482468891468b03361c2c08d8495672acc3948abf9b3e386c1948b44957b24ec1df4abb909e2ab2073c7ef1026039a03dc7b7272a062c2ba893b011a01ecb0b44f7a10a426427b90949567368470e8329168d2ac68a384f324112ab68a890c324252aae4588139155d145e555851715592abe8a58d1124192ab68aa915c955745d48b791568933126491b4aa9a2964ddc9064aa5a07e40ac286902e8b07343c2c18d0895473b546d0840d1ae12a862c0858d1a31163e67e858119fd10662c78419084a10346bc4a9f9b9a36042098d5c9497202c518458f949633ba2bbccff0b1e30020f6d27f250e1444924402183da15da00bc01700412a766e48a9b9b020ca45924a998f2a28a24b8ca29144225c2546c3890b62118a543cb1f2c724b521bcc35f06f2430c8de45178a2e) (ReplayFast.packedGroup 6 0xabc04e829903ce0c0c2f189b10dc6174c3be87010f2a569c09a86430ae622ec4dd804115c2019a0f3c6b9010a018400086b10bc627a42a4879d055e0f9c14c883501461b8c3ca86b90bc626c44098095013a1fbc1828315059618345a581e7044a087c3218282844b0714112429987b6272a030c0610d720004051829903b20abc04e82ef00021b8415794a30d72178c4d88095013a205c18283150d4e0b2c266834912461c547e1893b16910d2640b837917e617544e8429980c2021414c42ef8606178c4d88f8d0ba60d2c07481d707d50a6600081d9055e178c35c89b104a3153c04e8605034e0b2c3064061853200042f18839010a0abc0308fc304aa02740d5853d04a2092418f4251860a1a9c266883904a20d5c05185e300c24f642ec857f0fd20c1435384cd0f8a0b64a13892b026a0bbc1a48aed16490d2608f865f20e60ca451742ef960e278c1778a6d15810bbe57b8a210e56454c91e9241088a424a14cc001055e06ac00081d90bc61ac435c82990fba1f8c4c14299800202140ec82550146178c18286a70f2a025404e82af0d621ae416c829905fe192c17783490c8608b41f8c63314510d2617f800103b20abc2f18349253a0c7a1a4c6b914c610545a142998bc61f843f3898284ab0abca514085890a000203dc5b929e5018635886b905e228240304001800201ec00e862119c21a3c158831a80bb01744d594530bb63e9c42b407b80f64f6403d93e7000219941f885e313ee0c0c33b82b100f620e416c849d010a152c3f487150e1e17ec1f5408580f6152c1f880010c4219942f1894300f620e43f782d90d620c0c4fb849d2b9e551c2ce857f0cee0ac41e083eb073a0bc41a4853d0baa140c5a183ad04aa03a4018881d131642e4800805b053222a4959885f112a021414681230c8512765ef95cf0c4219942f18943056220e41ab83e50e820f6442d87ef0b3a125cab983990f5e14f424185d50d9e09540748031093a29b4059878e893b0d5c4c590b920020a3402d889513c24acc091941d04690fc6097807b0a96000433285e313ee19dc158807b10721ac431083f107d60bc424e87e90e2a17ea24ec5e3030a014c41c86b10c4219944a183dd05e20c143f784830baa0b2c18a801f0d090fc627580010cca178c4fb87410c42250c03d88390fde14f42ce857f07b219dc16c808b07e20e6438f849d14da15a4592449d867e2bb21f8cd2f0bc627dc3a086210c9a0f040a983892c8e2bac5a18af715da1d5c03890730af6265c43e81bd065252721b0c329188610446b6407b800201ec00e85e305622482131cafb15fe2b1c1318af08453153c4dc83ea80cf46bc933927700ce18e435040938bc6199424183f1159501ee00082b100f64d44097807b80f6024c07283030d3a000431085e30cca27dc33b82b10c9a0f049b683190636174c1a58795049e092436384830c0a075c1f581d5045215fc3f486431a062bd4279826d0dde07ce08b8d1283af1d041a28c7c8127000403d85e30cca27dc33b82b1060a31247a88483060a0b2c0f9836103aa075c049860286c30fac4f98a3883e70f943a081f3063e205c5f9854f034e0d842b587af0a750d860bf86c5161d07ce4f38b3e80f70004158807b0f72178c358862105b219944fb834906c20c0c59c934f080a58e412781f314561efc9f684832526169c319879508c62cd21b0d43d00f50d2617883491b2d06ae181831a81172ae45d48329178501ee0d583df01160d5c03d884d0606000433b82b10c420d8431e8365922a28e21b0c5e30d62188417886770fd20bec2ad86430f2a1b6c2a7407b8356022c00083df06ae178c33289f7056206140298361093a0d5c0c285e30bea190c319871300f50d8615887e9093a190a0d5c00105621274000808b0cee06ac2f1866513ee188416c855f0c862454389836121660d941bb835f2191157e33b83570b5106ae15887e903561276a5187948357190c1ab94b306c5022e00082b103560f7c1ec808b06060f7c1ec86770562120c580408b860a13642bb818500a617d42f186b10c420bc433289f71286169c17d85e329460b2c18a808b0906007a0d5c0010cee06ac68184d90bc619944fb82d90d3a0f042bb849d2b9e3ff42af87e90e262cd48818dbf2491157e26c864d1a1a22cc451855f120a0c5a24ec1ab0aee000433b83eb03621364158849d010340d484d918d22ce016c040449d80020c1433b81ab07d6178c33289f70c42250c15885a70906075402994a30596024c04541ab8bc6000433289f703560c0cae7874107ca0ac424b8d8f2ab61c6424e863d97e60c6a24ec67705f6120c7fc936d2b4d06ae00085e30cca27dc3a083e50cee0ac431082d903562fcc17f84830a9e069c24e8053125512762f1838908ba0c8c5cd863309962a620d5c001060a178c33289f70e820f9431089430cee0ac435885a70906153c24e84f9064614ec1c494a3059606ac029808a8c2316e45bb429f8dda0a7a2b4c56916390d8632283611581181648381a70ba517d688180e70e7515de2bb8cf88ba724e418c4573a20a43b486090bb21fa18dc30885c68ad32a3c08d90c32019145e151802e89ef09a43024473852e08021f8c9f70e261c3c9714139830a16bc23181391669039e84d811b2069018617d80e6800300042a58060867f400408d82f68663))) (q (ReplayFast.packedGroup 6 0x14a4286848f141e13c416345298a96143c0c2853d0476005437a95cf28ee10845c083511502156c686450f8476152c00a839b26d20134024850c816728ec05990c32411143649882c089e30d441a795cf2879133e1698354815f47548e39133015e4732047c08f165d080e1c9839b02864da424b8049060a0adc16086650c120c4c10144c785520ae21b0cacf06c22d3a144c289171d130ea4582a105960adc1de809d1275005600a823b0843283c1508c4c83ef37246e58bbb1b0230b46e18829032a283200ac54b0a7a005411d883907364da41c98143092e01249c787ef0b3a17345ce8b2516062ca45668ab9165e108459340158a962e040c2823b05b2130c22184c30a962e040c2823b0506156c199822f10ba005455f84c71a5e252c0c988d310fa07040fb81bc888743448fb913708864762261c23b094b122c24482c0893b051c1a6442189ce1d6c2104445a44e48b490d92250a1a154c4bb4433945e3622028c01b00a23c2a20ac4c318390df6872914b06fa48da19cc3af06710fc62d785a50b6258221b3c36715fd0f6e5988d8d065237a21b3cd1f065233d211dc0010c5208ec35d868f06b751dc182433191220c740cb80e88477003c00094770a920cc4042822d0002003c41a87ef0f6e2fcc11d830529de18cc245847d0a9a17d41a4c4cb0f290cc60009477000218a44e7800128ee0004314800f0bc61ac44f4867709160c142e482fa85af1e54321423b87ce003e0008489001d00b60168071088107fe0848529115503468a5908b246e487430e80d082630b5c93f85152205003e0008629276a012c00d808507820aec14b813103fe0f941ef8545001e13c467086bb0dea1a2c3479355063a58240cb854b0b49003e31493b5003651dc138939f069a1514007854b045a156c26c857f1a062bd468684f3198e08ec4ab832911a2245a0ffc131000218a49da804b057651dc04285e3054200041f5822d060a1a3c79587e10fce07fa098c001010a04c41f283df0c524ed400d9477060a0b241a682c6847733646768ccb040a33aa098c0010c524ed402582bb0262000431494770476273a16bd1072506143c94342998652307211dc3d9010a0e6411d84eb2ab508ee000808528ee18a49da803100960f642f182bb060a006c1cc938f03fe202c3f38839101a11f42a781050a462c543ca85750c66498494280e7126a40d211bc15f0b8107fe08c81ff062610b20dfc489000106ae252928a829f40cc8b2925f094a4a020a2c2a3138904e66c5808f8652379a042d681000100ee69785c08003000415a803a80eb29643ca40618596023a01dc00103b206ac371808500c21a245d286f51026000405182d9055e0a6401d854907ce0f842a187950476196409c8d7d069e0d8c5698d0c8077000403080a30356021415782ef0dc61a245d286f51026203440b807d05b20f040a2853d0bb2196412482750632573c164807508c60d2401d40758782054ca4a8357037e01d20a2c001004e027415780a30bc60b643ca854f090205140a784fb0d0e28e463e83f0810b01840d58001010a15241f385af0b4a582c15783e10d122e9437a881301461b8c6be82ef05321e541a7857d028a1a1c1414085800207640d58001055e021411ad4a3053102160008061035633843058689174a1bd4042823706060abc40980a305b20bbc7c695cf1afa573c0fd8a7b026a2034198853d14fa140411a83570c860fac1ce82d706932a8c55942d7931642e416b863712d6253211ac23506922a7c05943498c8a0d6c1a44235931642e416b828f0c6e225444b92b3109250744a682348693457c8b6916322d2459489186350e0a171a11bc001013a0254157806103561a245d285e3010a0bbc19885d5004e205c11b83048663153c2d284fb176908de18a8b710d0a01941a441af9082153c518853a835706ac11b800103b20f8404e8095055e1e742a1854907ce0184051833104fa0d9cae781af01d10d9e18286f5058e0b241a741ab846e000404e82af0f3a15241f38085168e06ac05183db09961e541b1828286630c6c18f8303167d0bde08484ce846f0004157831b05ee00040ec83eb00c21bd411b83312986027404a82af05b20c0c475831f167e03f455d4331813a025495387eb02863b4430688eb01ba0c1211bc0610dea0bdca618001046e028c163c55b050508de03086f505ee530c00081d9055e02744958145063e093c18d94a30d4e0fac1298b49102215f416380a305b208dc6868aa3157508de0ec83eb152208dc5858abb109e0d9c52086ed22f108de681884f19fa33ec5c2823719c90bde03095b1000207641ec82af00c20f04198839906ae027404a80a300fa0b64a51831b063e0c0c033893f167e00ee01d807591622ac458e811f00ea2ab201dc2f7131642e416b81bf007618dc1868597160d0cc600081d9013a0abc03083c10712028c03e815306ae178c16c94a306360c7c49589e7058e0c0c0a281bf11622d04b0c8b1c837f10540df887b11d210cc5568075116e0ca41988de68867276c5358329145e22dc510924c882b2f142df8ac30e4e2ab21edcc4906090de60c992c886970234219434987320faa177c09d0c1a0b3e16585d2853314dc25b41e7813a2e8c3064067859e0d04306406180c21dd404286b10d721f1400082d90146178c4f485490f3a) (q (ReplayFast.packedGroup 6 0x12440678b930a6a11dc4f780cd0fce1f8410f812d057505e607d829282970f64160405182f201d41ec80150bda29543608051107214f43b9814b0c5213ba0a5c01514aa05e403a83d90bda014429e87730d82068c41c839902960254157809d00da079c4098bf3062a26242ea814683cf0a0402f414b829658ec0f396210c4250320f3c0fb06360ac42b7414b940a4db2028c17900ea005402882af013a0e6403680fb16a60d04495406d81f60c6a028c179002a29540a5807502f20f6400a85ed0d82295403686292c420da4127934f00a24ed2036c07502f20f6400a8a550d8207a415d8491062608c416b806d03cd0b5e9ed854e8557302c58942318fce1f8454282fa83d3005407d82bb0d824db4248806d05da0bec0f34179873601d600a83dd002a01d452a85e302f202942a581d5058218ec241930b0692080a0bcc07502f206120a5c621056226d203ac075002a0f742a5830114aa156c16b81e9029608ae087829083ef0d441a7814b269d07166588c6d172a32d205ec2a114fd01d600a80bd07ba18a49da801b002a1afc3468a550d82156c1808351067220e42f1847d00ea190a0d1c8390b3a137205ec01507ba05e400a86c10ab60c048da83eb017a20e40d187ef0f6e14f458f846303ed068e00a855b0602068c1f540bd8602156c1d68a550d8209f40e2822b2c42188405e82db06a502f61ff8347002602f430682ba8457156c54381e6838b0ebc1d685a70fce0bec19c81c5150e58e41a98a5f004e052c04f84c90959071618a8eaf14bd068e1d789d50d8105e600a8a5502f2068c115854b038a0aaa0e3c58f19f1071602680eb016a08740e281c7046108ae00a83dd02f2068c026801514aa1b0410394471da20d7410e804d29ce03ac05a822317e629341f583b1064107a62ad830107be0d420f3c46315c5068e0bc80150346156c1ee41a3a9ce2954360835106a6511c1039621013a0dba0bcc0150d8229540f3837102f2533c138832f253a2fcc11581e909760c720bcc17302f224e40d1432f83ce106c1b841a39da23d5c0d1832e86e300540f38b3f0ad60cbc13894e314aa0d4c2ad82ab800631620f3c01503ce0dc415583dc878f15841f542ab8d820bfc950835d125a0faa0f3c371253a005436081e714aa3b44a2394cb002a58843108a551eae050c76886c117e60aac024856085570aac1e383dd800632ca155c0c505562e6a1e3c8ab0f2a080cafd892a86e3005436081e70bc6086410f85a3030e0dc40018cb306ba0fac0d6854e86e329543608ed102863d5ca2380692c420dbe310856086cf0a8427e41e783ce0fac0f380150d8208b42d1830109b2005400184aa83cf005459f82a101f60c7a02cc2a10631005611d8014804341848b28a19007e4bfa00ac02100b200540bb817f0bc6079c18282cb09e2183415b41e794ca03740f382b684230a9415c40bf90ea10a48fb40598736008611d80150042016405f8173014a0adc055850c838b09c42f1835d06023b440a18f5702f207ac2dd81090f2a080a010c059002a0dc41e381c504ea0d9c1b78303009a03749b6961704222e34010421184ea0dbc18186f50bc606ec7ab8e250a7a0844686436f860a4a7428682cb00ca18321b3c27504460c140c3868f07ba00740328311057107161e3836f00b213640e2836723ee472c3e891f0838b00541b880590446087c182868f003a143415c831103890f1e1b880590dea00541ae8ed102863d5c16483c687bb183428643c7860a37d4055881114dd0dee427913f2186478a1bacc4d05710dc6180828286df178c1b5436d9a0a33942098cda86030dc4180836d06ea42aa1b6c36f06da42da1b8c84b116a44fc1bd90a880b308ec35c801500b202fc0bc817306e20c0c055877c86e305cc0bc89390bc60c1420d8bf309e20c7a05fc5e3014a0f1a02cc28300b2178c00a94c90376534a02cc01500b2168c5f9822d0606019e072833080b3178c1b5805909b2019c18180be86d706ec5c040bf8bc6005435c86b1060a08b43f387e10a9e114c18984fd170202fa02cc0150bc60d7402c936d06061ae4358822d12ba15ac3f3854f163e28c46ca435584da2bca101c2031aea0dbc1b99146840735d43a99136802b08ec2f181bb0029021e04391328377130ca458a0f2936204440b868f0cde0f7202cc79500b1019e16c830526da569c8f390d1226e46540dd91f6802b019c10181851702005411d80bf8a9e12949ed80be86030dc41b5837321d5080e05280150476080c03382c10c9a120c24494d704761a743ca80bf00b2112457783010aee09b4459843b19ce38a4678420380ce2a5c11d83050592534c14140bf8f2a2284a8f8d0c80cf08ec210823b04060e6c0338392811b05f42f18519011a02fc1a542038476178c1018b9f13ee19942634203802a08ec1c9839b02864e3c35c86b10bc60d54182844f0a9e080c9b4880b0fce01241608665090628ac29d94d70b9a09343ca91f10af218ca227c39b0726050c2f181d302fa13c415b435587360e4c0a1849727da02dc22740678dea050c1aa85370a1a019c18245378dea050c26793ec8a53068c28bc2f11399113e1cd817d014a1ae435883930286178ca5a82b70cca28ac227850f860a13c61658516889f2f7c22789c5013e169c5f942c783122aea00ac54b0a1e061411d80150dea) (ReplayFast.packedGroup 6 0xd4098808d061a410402e926c80cb035c02985af0d6a1abc2f18007005a52d42a78a4b002e063c1cd83c107320b64aad806508fa14ec250824d0af218cca3b85af060a4f6c353806d088229ac068813080cb16bc2318aaa80a7001c01694b50a9e005c0c7839901ae014caad82c90b61014e35a86af0bc6292c032856b00a611f429d40658d6a1abc2f18a4b060603945168d952b4e128436c83f10661014e182822d0ad6014c2d28d950a761a9c23a84770695005e06b867501ae5a04032854b0a7a0d642488ae5002e01cc03b84a92831019603880652b9e4fb405b80b50242125a032c0d700e25a0401686af0d6a001c2f182bb296a0b042a7845d04fa0e24525943d060a16bc16c85e315560a94188890900ca0c8c31981f9002614cc2f28a6b093101c62f1802d02fe05dc15d82c10a3a143a036c06d01cd00b605580a501ae19d42a586b50d3a151409c94772d024ed423e82c105760c1400d83df08b603fc1e0802d029a1a9c188829100e2156c1ff834c80e3029c08f8503279e03f40388262823f04c404680d1023e203a09cc0ab0a8a029406b8675092204e418180cb0e1904e605580d70a9619d405282c1000e04e407fc1d5029a08b2055c0d70cea02ac0038b6301fe0abc24286d303da08a207fc0d70cea02ac00383c681bf213c8ea40ab81ae001c16c869d094a03fc18182c70cea12845b182c1013a129402885e301ba37d4306849b0a9e037c24089a5060213ec5c080ab038e169417940ff800e03fc0a441ed8db20d620a4c4a502730b6416340ff81ae19d42508b630582027415c84a500a2001c16c85e30936153c06f822d0ad6169429d84f913a60aa45c0837a81bf061c5c6848081af0054003c0070d5e1ad433888bc8157029c0a440078476001a053ccff19f2163468240078bc6001c33b82128043535c3ca4007800e0e6c2f1813901be001c1ab82d90bc619dc50093df1406150c2a482b900a212941c98095013a050c2828fe103ce02ac17b80a70f2a25c4010400781ae037c2f181390cee001c2a186f5060201442528d0d29ae196423140d7ad0215342a485430cee280c00380df0bc604e40c381850d3a1bd49ad88730f7e21cc2f182c100a2025404e84cb13de079c3ca8445080e0d7420c80d703da03fa06fc5e30272037a0a4c0ff1a1504e635a86af0ce227a442a40df8a92169406f85e30c42345c20e86f50c760b9a06fc2d902720b7c2d7960b0b4a1bd42bf80070a861534a4b960900361394282814927320e541db861506021364686844311662d5432b843b08320c5c06f8cca85bf178450182db297904e62d7960b0b4a345c37a85e305be0b8c310854302710b8e003854326b6582216fc5af04460c1435382db80a2535a16bd1c1244e0d7c8b342938a3e0e6a109c00704262652140c5fb1689087e3c595b081af035c5508d1d0b0e3452109c6b10fce26b207fcd0f19ba03fc674420ba9a60c02103c28709d1030e35380c283ff1b544a341f183e213fa0f4c5e31241079e1458764839f209410941a3879a12e209cc41d10d900e629e803880df162c037412d906a186a076c5811b01035e2c18d0a819b18843328608819719942488649057503060f38813062a2dc44c440bf95d224f457384d7195102ce924839f22cd023682790a30a2a427a03ac31f0526093c9ac4021891a2ac453a8b35041601d48a9916922da1dec0104075807a19fa028c48500a101b6091811f1ff5014624182c0803f050c7ab871d0699005600a807500a2152c2a280a5016629549ad968102ea05f41f283570bc602fc09686210c76120c0ff80030f2a01b452a935b039e07240ba817b07ca17b436087e70b4e035c251808d0ee6093c00f40bfa6160b02059c3e5073501b64b88c9680af103c8374051802a1b0403681a300a24f6422e87bf002e295429e88392d0201d41ab85ed00ae02fc5f985d90fde092434587b911560be453484bb08f612441578003016502fe00a86c114aa01b429e80570bda1dcc4ea4057802a1b0403681a300a24f6422e87bf01da29549b388392d0201d41ab85ed0f8a178c1ec839326d20cec02484bb0582188431d848300ae296405f80b3153a0b8c172865f08662a0c09c80cb07aa2d7a05fc0ed05be02ce83780b280db03340288049002a1b042f180c105fe01b4531854f08ba1202036c01501820334242805100ea05dc30680030bc61b045f9804902ee0bdc3ca854f05fe5a0452a80cf0d0607a49b3853b017e4a84157820700d907a67a887b712b257d40f48a68819f0f641b340c1819a0144024809500ea005452a86c10fc20ba406785a726d23f8430a80c103d30abc03640cf802a1b0452a8051019a0124174854f07f61f84b4080750446087c00183ef0d0602fc1578bab02f1033600a80cd01da29542f180cf0c4218ec98584832c42132c3ca82df0297320c9448c9e819f0334028968100ea12440a58003019d04b62b782bc819f005452a8051172603b4b40807506ae0fbc34180bf071204b40678971091a2cdc5a040cf802a29540288b930d821f9c3f085a70a9e033c04f853501f6230a096cbeb17ee0ca456240cf88ba153c2379616819b000c03a80510a9e05fc00a86c114aa0334310930b090658847a8944726ce53c453482b10ef9033600a83ef00ea01442a7817f0d825a041ab8a550bc6))))) (q (q (q (ReplayFast.packedGroup 6 0x39e36a86b90a3502de85c900100b602da060c27b0182040c0a340b793164a7c80040a787320f9c1ec83c12a0a1b5415d812f0d3e3c3c0788297054a210407386c1021a029c07f8003016d029e36a86c10212029a086d2c526da1b8c4c2862d0275042636a80ff800641d2073c12f05760a8c0788f0f02060a2c1e086d513520d041a2890901a2035e3c286d514ba11b2068c6290001032e41886a2818320e49c787ec817f325c64d8587194502de3e0876b084e2e545f48fd918cd02d6a8283c6814f000c52e80a681571c2456840a7aa0a1b545bd8cbf198a3e64647409d8bc618b446b409389f6027a043c83d12150206942903524c24fd48b340798a72496a03bc28700f200ba039c3d700e501d6682844b19fd01ce040874680e3093c0a3816c80cb282c527404b8fda116446b4045859a1822015c1e90c110056025802b055e02942a1853d00e20194022804b0a860052038c02b000e03ec022809d055e05e418f892b049e0d0462740658c4e0d92022c02b000e03ec157804b273a0274052804507d60fec54892d5068e2982022c0070056029407d939d056a0d6400183d90dfa20dc022404b80ca012c1f383e10056027404a82af000e15243ce87a10f22000c07d807507ba05e43de94a3063e0c6c05f824901820d8a032c04b00560ad40038776809700ac15780a5000e153c02580650c4e1af43f187e9122a01c43a88fc30e1e0a02038c6bd07b21d0403b4065802a012e01580a5056a0192015c007005601c401dc6770a86124415d808700f2281c170402b800e00ac039803b0c4e012a046c2a12945021e15883b50921020621786aa80ef17b43b9863080eb03ec0da406d88c601b2039c02b002900ee03880730e821f743f1838f0c4e0f9c1ec85e3019601dc344803b0bc601cc31380710e82032c19383e707ca153c03a846f14b101d62f180730c4e01c43f187dd0e8201dc344838b000e01d402f82b1090d00ee313803a80ef03343048119057500ee29e803a80e700ac1f3801480e300c4015c02b0a8620eca3e86750ada4e4415d402b8db224cc015406780ce2dba015c00710ca19d4015883f092201c40408077057601e423d8073258a527c22a857129610206003849100e22194b05807300ef15141e34073857601e42a7822b08f501c61f283d9000e000c022402b800e36e433a85e329d200aa036c1c516e5019e6508c69172a3272025ca550ea101165b78c9d194631a4650852f192d00ee2168773008900c600386c0802f166c5ae400785b2178c0038627002e1fa435b86b10fba1f8c036807700e21d442fc87130e2a1f5c3718b150e2e00ec018854b014a1e5415b91b30626071c09e922680770d6c9da831300960ada018c5e300da001c31380170d621f743f1807700e20dac3a887d70dc61c4c35b87e905b200c40c293d90f2a019c43a40318bc601b40038627002e1ac43ee87e300ee01c41b587510e2a4d7c38981bb0d6e1fa416c8073013a00c401d82972ba901ce2f1806d000e189c00b86b10fba1f8c03b807106d61fa43a887130e2a4d7c0dd86b705b20adc160829700764f646eb809280770204859803b197a0ddc039408186c2021a01dcd0d1a060a2466684e1007501de4fc89e903c9019e3ca806680e742cc65e835f218901b600380170fba1ac435b87e90c4e178c00082eb122601b40d8854b07ca029448a835b28ee1d44165822d0bf21c4c3eb84b70dc60c4c38b87950c660b5c040406d802e001c35b80010fba1ac417587e30fd2189c2f1806d07d60bc41508915050101c635882070e82033415c406d8d62189c1038741276a033404e82ba80cf47c48ec850b23dd014e2a6874e802f005c10f800680a30ca455c403584ca049200bc007002e19c437986f108f1005e35780070c4e00d400b80070c4e0b0404e80a5012a178c02888c50e96014c032c1ed0a9d014e0d386d9138900d63a795e10e22124a018c095006208b200bc0070f3a001c00b838f0e9d005e003879d002d00c66eb89ef01ba054430640178cea07b402985e3000e1d3c1f286270e961c3c1ab955d122a19d41e082d90a9e005c15d809d090a122c240853b2be2375c03987851551005e003874f07ca153c29180530c4e1d2c387955d0cea0f0416c82af002e11f49da94770a7600c4116824d00e6243c0368a6b006a48d40869022802f001c3a783e50a9e014c2f186270e961c44aae8163122a0f0435786d905464d7c9ed80170e2e0194116816f00cd019616c85850f0a2c5a029c5e3000e189caae89150cea1abc0f680530b5d01761aa8cee80a712845b185a52c16582400b8e070dae129c08288930522072c07284db0211005e9898850800f001c00b86b7002900b6aad82a91455005e00b80d7005a123c0f6402d802e123c01685e300a6025404e805d07260e6c15c81430a1e2e640f3405d802e00b402980d7091e2d8c24286b5000e0abc12886d280a7074c0ec839a802f00b400b80d70bc6014c32e86f30de210b44e9405381ae07b4016801707320e6c1e080d70dca001c2f194b50a9e148c02980650686274c317847500e60174a3b849080bb16bc1cd83c107320d5c16c83051fe20ffc200805d00e22c7c25986a727dd01ce3b788431b0d01c60368035051a225444b88451092119c936926f0c1e195202ecff10b5e52c4319806d0882) (ReplayFast.packedGroup 6 0xac632805d00d201046a4851312020b0424291d92c26475a034d0a9226a144c89c405d80ba4eac854405d9a22433c7e091da808b030c01781970fe61d243a08908805f00ac2f1817701ce0374532821d042e01a415e400d801a5a04006800701c62cfcaa1812a801b0034187862b016d003618787f301ae4c34384802b05b24f643e281fb01c6088c05b92d90c1617bc987800d096a11f424584cb0f2a190c017854f0a021dd40a7804500ba400c24a903a80bb00dc14a889b12e647140d59266808b45b48078157215d00be07187950c86178c16c81fb0a46150c516853b163e141c1cc81351a063404017916922c645ac80785f722be44bc32784470cfa54fc14295ba805f00bc81b90312006405c81d90390c9e010430c402f806e50a445f8845105200bc945910524c6470c0b4833725fa1bfa017c0370c9e54fc933926524ba18648df400da61a4b645c885e301ca03740cf87f301ae5324006893901de307c3e7834e8057039c0158625016d00ae061802b0fe6039c071870928b64f64183852b005e206c3ca402f818600ac3f9802f01ce088c05c83c1008a038c008930d28b619349ec86431a063434a6488b30a8a017421e80f109e60ca40f940f195f6045c57c40b9805e030c01587f301ce088c2f180e501ba067c247935c805f0114061802b0fe6039c11180e30022035c986945b0bc64f6401784d91a1a153c07f8a2d163e02e41dd8b81114102e61588a38805f178c017855a808b030c01587f301ce088c00880d7261a178c9ec8c1f073200be58f80fe8057039c02280fd0bc6188c3328677005e030c05c80e501ba510c0788abd07d61d0401540ff8906153c516853a81fb01141ba40f1808a178c31186650e2a00aa022c6230bc61994061830701e21c5402240f18562037406180b92886039444c8307005e188c2f1866524e6038c33b945b27b20b3427883110c1207c40eb80b729de2e044558795236629d2017c6230bc6030c05c927301ba039433b870b033e1d44389871501de00bc15180dd0bc603940cf892b01df05cc71c40b981860c1c16680c3060e037407286770c46178c9ec80b9062a0034516819f0a9d039e061830e81af202c70140118bc60042061d349000d0306206930480bb33bc66c805d19da13b467540b98fca1f7c1258226816f03949da40b58db212c433384b10cba02d441b85e30962197446b879928d502d641b85e311ae27e43b640b39b0235742068cf880eb16e43668074815755344be8158814f47248e691cf2d06471a04fc287137d02761d482972945026e04d8938812f0a5c56840938ece5232048d41712ae3d944198269032a1d6422f8b21022e1a045398e591c7d02160c983c503e900463308010810347749bb913a80f301e46c38267178101e613787c880ef0f241e78ccc807b00f4895407581f223ba036c82b09ed00e6787804d07ce01b401c407390620742026c12f009a00e4a8280731e1e127a039c04d0072038c036d5050309013603682b1009a18840ff8ad0809b01b415889fd00da270c34f82b100720d5c02683c12a0a038c1838c4901e219bc53193b5013e18cc2d380b30fe654144e08307058619342f186d50906153c51e81af0a76249c4de888f0eae1e1443187d500e501b601c85e300da01dc03c827300e901e601c804d00da01dc36a86c101622f2a03bc6d5010901b601c806d0bc6541403a827309e901d602689c302660474077406d80720e242f1804d078254140718307057603c4531806d0c5a040c74882cd1212153c52587210f66035a036d5050d3e0c1c9da8e910626035c3f995f90b4e027c08286a6807300e43d1812f00721b540368075182e0be203ac6d5037d01b601c82b113fa00e415880ab00ee00e49f3830705623124a8283eb0912199433782b113861a7c07080e30bc61b5424185af020228f42f5806d00ea161407e837c80ef00e49f382b107b202ac18386650cde0e64168835701c604442448079016e1a7c16c8e9115a208d4409857d0b0a16ac4588aae80eb0c1c2f1888f11d61f2c30440739b5638b46bb8e2b14262d5a036c07513b202ca01dc26104ba2e0a01cc12f1e1e01b401c807300764adc15d85e30daa013c04b804f054a2f2c3848a5506d100e601c80b480e70aec03680390daa02d441a854900e60004152809c80e72064181835a80db00e4039806d256e01dc1f087a106a20d3432087bd0d3e17242044077807201b4a8282a680e7541401c82bb00da46d43d082bb0daa040c1528073060e000437a836880e70aec1d585c905920eca036c6d500da1b0436a9477000101b62b0806d0ab600e403986d500062974630406d8072036c183806d0c5a02043d089c30d3e0aeca00849100ee040c484831305e90206a8283ea80db54141f587a100da3f0c3fa406d8ab64ef403a806d08fa535a036c6d50222276423e808080733c3c09780f10732029c01c80b107ce0f641e086d505760a5c07392b714aa133c05c849104621244230869f2a0a1b54001806d20ea4b149ed89e50316139404880032a0a1b5464f8ca118d208045b7409198e2142465b406d812201b201cc0b107ce0f643f980c101264adc9c787ed10161a7ca828bcb278a013c24880910a9e00e408280c32695024ea8287f301620a2c1f3940105760c1c34f854f0b4e299c353809309e1)) (q (ReplayFast.packedGroup 6 0x8a02bc26b1339007e0f5801f08050136b348300809751549af4045800e1be2021c069010e00a4025841117520f94021804d0151010e0228087009610440218a3500d21d240148ba900ae178c29482a103d10116043804b082201149ab95d70eb601a4536872300522ea402e937b0a96361a026c087009610440264089800e022202ec64d0ba1012e6a8802917425414586805d015500a6043802908220242014c04b00d20f6402e802920e5024602b809100d2010c51a85e31aa22c341949073106e271c5224091809601a41ec95d707ce4d5c05680870daa41cc014841101224f9c34b409183260f049d78d5c8097015c058804b010e10446ae808702be02449ab83d50822010c51a805701621adc839825d00d20ca45868e6b052e0a842e095d6816302449ab80ad010e0974054872314da057c63595d7016210441ea95ad06ce357a058c0a9010e02449ab872314da02b463595d70542015c03480a9010e02449ab8723008628d453680ad18d6575c3a0874909fa02c42bf80b48163510c05840b5a6ae360c0438a6d02be06c40218a35126e139c6c286010a9d02c61de8253121102b6414805d20e502a60348043146a015c38480a90bc60e6c1c9830f028626a41518ad0815301a402b839b15260c3a048c069008628d402b85e30e8a20d404486b90d62001c09480b10cc20b9a044c7450021021e0488c370152010c51a8091186e01a42e1808707ce178c02b8043146a1ac40488c370d7227a441a80690e8a022456680b115a2191c3994091983a022456686d520e654145af809127ce30ca044c069008628d402b80ad0d6e1bea008c011011102b660e80ab865241ca054c549186502460348043146a0ca456680b101220f541948acd1066134c61581cd14ce118414f8c2e812301a41ea8833008613dc04895d7019e30ba043c745106a2062034cb3b00d230442068c0080d310442118cda80bb010c51a945b00ad00a6aeb8193008a4d5c3ad81b10b9a30746a8843714a6295c0218a351052013402e86011b0a29b4635872b0e4a0584014887b0b121ec42da81df086e22144a48965041e159436686c90d9602a4a18405dabae01149ab8829032606c42e68c1d0d2e4ebc536404d80ae012e003804526ae010c51a80570d6e41cc4148c1d1aa2105c672950501622ea4025800107b2575c9f3869709ee26cc05181cd29aa081c026404b81465414022935700ae2ea40218a350d6e41cc41486b10d7230746a8841719ca178c16082b71386193414b85170dfe575a022cc1d1aa2105c6728043146a015c2f187450a921a5c0228033132a1ae435889e912de001a022c043146a1edc1f18043146a1edc6c28c1d1aa2105c67285e30cc2150c53680c91b060814aeb404380862bf460e404388561652017c003098a2532012c6d5000d00863d6841f1a55002e01280c300564f64005802f01c6008480e91f50df247cc0918b2c804312148fa86f9004100be061800b004a07ec841802b240600348f085d723e9002e0158025001a002c8ef91c7005e030c05a86e91a023624206803fa992358a005c02f004a011401580c30d26002c05a872305b24f643e290c30dd253246808de11b12358c226840d00860e1c4eb88f08017002c07280250056030c349802f23a200fc86b82d917b223f444f89fb227900fe111821d171a47fc11e91f90a1602ca005c0250056030c349804505b21f140fd805d210200fc02591ed0156465c295822d181e23cc47e88f911ee2114434894f12f2035406986a90016177c33d94ef005647fc3e281fb0aa228dc98886530b322e4c40f8d0708d6479202ec0c30616009401580c30d260b643e281fb00ba1aa44ba897b108a23ec4c3806900963fd483f87ab090a41ea034c045004a030c015869305b21f14056852b0d320314939929d045a01a451b84ae80bb009401580c30d26011401782d90f8a19e433e805d015a14ac939929d045a061c0438069146d02b683e91e70dce17746074087895e47aa02ec67d0cf20114012802f01860b643e2857f24e64a74116818700d228dc25791e923ce142c02e406989ca1c4c0348b93132101a67a8953323d1017630b86e717f9012e0568b8712fa50ba022c04501c627ac02280c327b200ac06b89dd0a9e00bc13987f30432167c12980690255011602e93d9018600ac06b89dd0a9e011441b87f3004a00bc006804b092201a429d822f06ba136468688a100922e32034c5e3049a091c1298a2d0449012e2378531009501769ec802b0186035c4ee854f008a20dc9868025005e00344858087163e11bc2428e5d00971e548f791d923ee14441018d0c808b030c015800d0e12178c31688d7054a0afc242804a804b00bc061802b004a2e0441a8e05005e00945c080c30e7a1d0c48481070bc626c441a9311005627940228609054a2052022c7b50d3500969ec80bd0056178c41a87670f4a1d0c02287df12860ab43b38a6f25420092022c02b106a1d9c3d2873d0e86178c4d8805e805f01142d0802f0056030c04493d907222c7c02e82c10a9e0fec2e6405d808a16840178391163e030c006802b18ca0d5c16c81fb00ba01a4147889d11f602dc86c8efd219d02de1ab800d0056319416c85a107222c7c0fd805d00d20a3c44e88fb008202dc8ed933723f502de00685a107222c7c0fd82d906ae) (q (ReplayFast.packedGroup 6 0x178c21280b91b120b24a1080f105a635f49b6948b003e2cfc11788110f4e204c6bf80511a46039418d86cd09020a5c0938d828277029c0048b13027610942118b3100162b3209dc009011604f409d807d16260f3c78e8b2c827b064c0ca8b0306ce2c9a09dc00901162c4c1e78b2d10620d5c05380830272108c65680e311ca213446c80dd05860b2458681df07ea0cd46ff8b0282630d5c04181390012022c09883cf0846038c4268a9482630d5c041800902622134004808b010603741648029152a060c336876709c65232098c0090116020c09c815d06ae04c40178043059203c4a4581f70e2a0c02098c0090116020c09c815d06ae04c209ccc3505322b32098c189005d020e0048e5d001632241ed8083056e04ec1418139153a1cc4098413b9cba0e6c1c882c10e2a188c484831100620c1a09cc0091cba3224045813782ca2a72098c06903361d3a041c083056d006e0c1801a8107322400485e3054604c4041873713ce1d52041c2c10012322472e8131054a0a84005828301060c4400f83071336082a041c31d27d2082c041874e80a32d54336807700a104c618986dd00160b0400e8306814b179c5c2400980120294644411f9ac230cca0d8de4823309c43b440df826e325a00dc74f01bd002616d95050a961e542a6801b094a07240e980090bc6000c15b82a30542095c39a91372186476204dc027059d021e62a8d00807f0074187401b8a96541400d83db0012029c05280530a9a16f44278069007e2c4c57a8b251656021c597403f807e0ca46808dc91bc2379c043c3d1190900fe6728d811b0e059c60588ff183a50846a840218846103401f8c3480370024a8280a7014a4dbca2782c1056e00ac150801b010e36246808dc91ac634e40108c34810f076c54d80871a46354460e833502ce429c862837310ce1e64034408786522c345668b0300430cd40b383c32189006e2de80092a0a4b541a78715093a0d342f882790036573c9da802103b6021c6e38c2d12aa36044538d30810f0cfc42e8b1307862c0a010cb2d067e3722004d505014e0024010839107361c5409840218042541405385e31b92021c08f8c34810f541405381390042358c1ed87ad148202445968d8904d6026c69c8593023236f49b682c3283623d446e88d9128223944cf899d0fb2021c28a87610a8e374a08cd505014e04e40108d63000612cc2a58b2d0f2a0b146f04009aa0a029c09c80211ac6026c69c8d8902a605d40be817b026a30d46e486c70dc636f42dc8119012200241ed411992460462004c261086a1eb4512859300124e1c1d0855c80435414053813900420294a8280a701362c0c58981390bc652d454482b70c9a010c14b874d14022cba09cd5050267001c748411d8e8a0e6a010d505014e0084099839b02ea05f408e8135828a24aa099d505014e1d04098c74902d62422094c5411b0d026e3e782a1102e0adc18f833d013500862a58020824b4b849b640218652541405385e31b0e302c010811f814a2a22010cd871b1a35440218c1d023e077c4d1802126c64c5a090cad713d9047e2c88d86823b00b43844119800e1c2207fc0ff0175045e1db8d38821b07ec0c28109109e1d3c034410983f604245dd8a15170904260ae815f19f104160ae8a0d0bd208e403e92d3118d040635b9515017503fe36a8675000e5452075cd8b036217341bc8d2281771adc41b87390ded00160c2800480bb0a9422b402f805e439c080848921b900be855810521d2438c017904900ba50cc5e8402fa1c600bc08290e9021243847ff90ab006e040486e8005009e02ec07582d92c2603fa084c10521d21b9c0178fff0d2a42aa017c10109164372002c105000a43748558a1721d10016002848921cd001608490e3020a43a48558005006e177c017410981463ffa082c1050212028ca3b812e82130414871810909163ffa084c00700063f52082d0dd020327c485540d78006035c56f40ff88fa437a071c15d01c5016608182c900b103f6164831d06320a8c409943d108e1022078c2c90806093c02540ef9a9e0c3a073c9df0475038e1e790cc815f16140c49226802f02bc697801681bb001c18440d99206506a06bc0ab131903562698fea81a741d436a84d4818b1b5406240118e8a004205bc839016d01c6122807081a31ad406840ab8daa02aa066c5b3039d032613980d8818b02ac3c340bd879a1702041c623010502e6032836c816f1edc584401187ce004205ac6d5061e02ac18240b192a21dfa057c25d04be098455b40ab814602ac01c80af01461a3c17c82c0815f0c0c9f240ad81a21aea055c0a30c4e06dcb1040a78006052a016c6b7005a0004a3b93e5000d00b600395050186028c35c86b10f8a32940568677019a029c1ab82b7173e1d041c980ab0b9a0e6c01680432d0202ba053c007014606dc00380ad0cee54140c186b10146329406680c30d724f9407080db056e06a414b8185276a029c1808c0119ca33e45c28d03199a098411b40a78fd21f5c9a18713096e010cb1280a6815b288c00340ab840e18fc1c9834313ed02a608189088123024441888271bd102466c488231b19021e6c48de7079634e2034d0b7000601a486190f480d31224034848b200d01a60349111000611f487d8c05216d01a6091910680bb184c37392c705f9008e55e83bf01c2) (ReplayFast.packedGroup 6 0xa7209bc3352942178c3fb87fd0f4e10fc1d28d83052e07a409b86d9106e04043348452826f0a5ca518d7f1b1204ce48e852482630cd420b81df07ea4c141fc82c30fee1ff421f83a51b16361414b92e706360c6411a8d89049e4be454d93751b0d049e19a800311a6233c466891f11b623941fa930507f20b0c35687f726da10fc5d48d7f2a0a2c4c0d0945b1b11047619a841703be0d5c12e815d032626842968125119e047446d888110020fe2092c8c1074e362c3fc8cac821b0cd420b81df021a0024335801b0222044c12e815d03260f1408e83a70ffa21e208ec335082e077c46988cf110e232446d820d0aaa0dfc73183f482270cd420b81df17522f0c13083c316ae23a447288d111b20fd41fc82c30ffa260414b83a4821b0cd420b81df07820fa40868ba904c2044c08e86d91786022c5ab803911ca0abc46c890d130104761f48113282a022c53880388227178c3a1873d136202a4a0a808a821b105c1ab815d01c70fa402440a5882e077c1f683571b1a02946f580ff1a7a0f0c19a80e307d22f1c0ae8193005e14b4a598cad01221b5479988811661038e69e841707da0d5c00485f3178e52cc07140ff87c20a843b3879f2822018400d40a59b1a09841ab841703be1dd441683d1087e23a447288d111b2029469e810d01af0f7c00440a58eea0fb41ab839d066a548c4a583f5052e0294161950525ce0f6a03cc6d901fd00ce01980a713fa263415282af0072035c9f3807881af000c64185e317da010c211842b05aa316465187410e921822019c00300360204088804301fa2fb464180d7084610ac62c8ca30f7200cc014d3e7005103f608185e301f9032669c875d1bcd0316081831905464f1436e86e10bc63d7439f80c506123cec07089a913a2096a030c1030bc6522c15089f500c1022674893eb1eba0312040c01b001202040448113269201e603c82730206178c0018c9f16de32744fe8c8318d220bc14b82a30792028ca3d8f1901a603249e38c9882274f9c00d409580ee19b2044c2730206178ca4582a104b227f4030c061056d020600d93e7003600249a480fb134e00a600180fb193e2dbc6348c9d194211cc568401b814e006c166803480370024053801b050600a4041808900160f6c2f18003012a0ae450782a3054a173401a82c905960c4439b839b07222e94aad87150f120c3c30482210c562a7453c8a430fa6020204ac0890016178c00e8b7d012a1cdc3378292811309dc2f182a3054a00d416582cd0e6e1cfc1cd4035800e0c1a014c0a70266006c14180090116029c2f18029006a2c4c044819105420d9c38182b703d22c9c03e86630c3e2cba044c139006a2cb458988310012022c09e8029002e2c0c1e4843f11d221ec0de8009009b022c0af8a9c806b0024045802900360a0c053804d1b12022407b83c9006902262f1819105420d9c38182b703d2374c03e86630c3e379a026c01b0506029c02682a1067a0bbc15b404d82720ca46a881df0012022c01480f7006a02240e18887009903de69183291a71022609c81df086e0024045802911be00d40e1801b0506029c1e48d89024a022404883db0f5a506c59982c307424db44b386cd1afd00d609c80090116099400d8283014e00d46c48d39032603dc47693b71bd213ac0148d631e922c644408de702a6047207bc0090116362409c80a7110e001c74880291ac6077c02680f5948e379a026c0a7000e006c1418009011600441ed88d5153900d6004808b00360a0c1948d23006a01f415b82c1052e19349ef909d1b1500d6004808b032610e41948a570272099400d8003006a402c72880f511a621f402681b903fa406207ac01b05060adc14b800901160ca4a7b93df1b15027629f8d86809b099443e8243037203d407b815b02aa09fa01ac0090116064c21c8a5702720994053801b050601340dc815302b6055400f80291aa2077c01a82c30596353c089812711ba237c468809d0485049e0ef83f506660e42089c003022603d407b827f20ad02762dc8805013a35fa01ac1df04ca029c9b684331afe16e407c885310d63c5c01a401f85920b4c00f404d8012022c0c9843902720994053887710f6233446c812702620b24169804c8263064c21c80291aa2077c092887f01e64f2c18f87fd27f104962dc8801024a35fa093c8130dc635fc2dc80f910fe07740ef94c71aa1045e16186ad26da03760d08d7e80a30ccc26f404d814e007e6a780dc80370d5c004808b014e006c09c815d003e01340c49427008501360048049830a00ba00fc0a7027604c41ab8817003e0a84a4583b9169a051c16481a50092013200fc6e30012022c00d813902ba029c09d813100fa09941ab8051003e35fc69185b901f210e40c994c503be07846a888af1b09007e004835700a2022c00d813902ba04ec0538329084634e40718f4903262134440943d1ac5006e004808b024e0f3c053800b07b604ec132953111d221ec194801f02620d5c09b8009001601f40a98049037259b400d818d0326045a093c01f014e0024005813b02620d5c0458145009205240938135027e050c00d80f123620edc6a883351a4505261ab8817102635f46a881471a4652cc2ac41478542522c1658860828b007c004808b026f04dc01741278012060c049866c803f029c004800b07b6024409d813106ae)))) (q (q (ReplayFast.packedGroup 6 0x17346908c0d1a462e5c69d81df04c22c644768887041a057c6984017802e034409c87c5007a0a0c2758043005a0c3c5be93ed009a00ba00bc0d10272006c1ed809101c6005c1418189003e097c07b803f00920fa407380711b1611c46a882c900ba1f0c1848d85018e01ba024c03f01a2038c00f80f7002e0624141801b078204e404583eb02ba064c02488091026014c6a883b3066a3ccc440405390261f0c9f484151b0a03cc2da888c807f0344071801f01ee04e400b81890506024400d803f07d2022c0ae81930d4500fe068813900360f041ed93b711ce25fc00f832901c603dc00b828300e2379c2d684711bb600fc6b1401f81a2005c14180e307b6006c1e0813916062c4c9db88e712fe007c04583e900e22cbc2d6847116522c3401fc7c300b9007e068813916262cb40718b03002e0624141815d0326032a00bc03f01c6034404883db0272006c1f283e70116005c5818b2f16263914215875d11ca0a5ca5182bb003e01ea00bc0d100360f94045801707ce038c09c80f700a636243af80f480a7006c1f2808b032610e41f3809107b60f041948d8b0eb600c47488d5103be1eb43088d7f26da528c161829701b100fe07180d101220f6c09c801b0562528c0f4801d007e0f941f38e91002e022c021805301d235446c58d89162635fc69181df0f5a01d2074c01b07824edc472807b065203dc6de8c6f1ac501ee5818b0d165e2cb4591875b00f5037606e8b0c80a700fc026c0d10272006c1f2804c807f034400d82b103d2038c14180e9007e573c7c6834d27da156c3cd805281d3034409c801b05920c6c409805d07d20122071c0d10272006c1f082a101ae0f6407381e901160a0c0c4815d01c600fcae78181005d038e150856101c60c6418481071a9d038e16580ee81a319d402240bb8bc61d8c339946d10761b643d2824b0422274a04cc00728d9021e01e8c3880d351b435a85e30ec61b6441d805f0592115c15292e68093178c02486d910761d8c02f4049807a10c41ab808b02ba012202ec03d0f8a01741ab801b009e01a4043805380a60faa043c2c9054212f458d85d327660c3c02382ba80d300f400d87c506ae525403440718f8a0d5c42c8729010e0ca4597406986ae213c54e816700d101761ab801b009e0b249f4831b049e0a8420583092b9e19040da83eb0a962102027c0e701a208ec67082dc807b01c404c803d284e0b4ca1e86d901d2006c02780011d2100f604c807106ae0174086803d0bc6010c6a88d65161a09844168b19065223a46b189930db2040405d864d0eae1dfc3978d5c81330d5c02e810d007a541407e8d511aca02645d040a5a7ce358204cc82d020901c61ab805d021a00f40c48d8d1ace37ac13082c9163223a4468807107b6260405282a11a7901c61648d8d0bc64b9c9bf829705420a941278d3d0eba41145e383330012102c19282b1101250fa02ec03d06ae178c04c80710312359c16480a507b61b6441d946d0ec64b9c02f86b500b902961648d8d0786098436a950527d626046f48091178e204c14b8b5702ba064c474887b11a211441d1807d0666102c0ee93d3018e231a038d44500e203f4a828d511ac62e84418817080e3511407f801b014a01c46a880dd8652358a038c2c9284e1ee4a2784050dc21b74038823b02590296a22801b07d2022c0ae83571626108c071409981fe348469e944501fa01e607b8b02807b029406e803d01fe511407b8b0300e654145cb4073807a03fca2280f71606348c69c883103be0d5c0d8815d012a231c0638072807b077c1ab85e3021a02640d8815d007a348c69d83eb105a231c063811b00f2006a08dcd23105a01ce69180730bd100f60ae825d06ae043420b81df011a0a840928023007a2a44199811d105a2c6446385e911d2239408d88cb11b20e0c1bf83f50e5a3cf208ec15d06ae04346f3832910622cbc46385e9018e01ce03e812e807b057420b803d1bce01cc6ea403d84ba105c3038b191ba636dc476832912b62c9c06a93e71ba1008e150815d04ba0d5c08685e30006362c6c4811d16260cac4c08ad111720b0c1658817112e008c20b81df07ea237446f88cb110e0e0c1bf820d0e5a00f208ec08d1afe16e4150815d04ba105c0ef83ed06ae22040c681951b061dc454892d50a761184292891b123221ec4418120813302645d480d71a4502660888357021a105c0ef85e3023a2e5c5e282a11632239446c81250116260456882c30596205c1fa80238666008c04c8abc824b0a840f485e30db2040405d866905e104762f1950501ae2c0c69d80f70db2040405d864d0eae1b7a086c3c10012060a06ec357073a043408e811101ba0f0c433411184be098408840dd823a044c19a841703be000c09380dd02222cbc3ad88c11632548c713823f11da239414b87ff0f62247c46c94a316520fd459182c30d5a1304973831b0f2a08d426641138daa541408941119752541458940dd83be105c08e8127066a000c088812511da2394296891f11b208fc1fa930507f20b0c35687fd0ffe4db41d2829725ce0c6c18c8235049e04a419480dc8253376c6de92f90f2a1302092c111066a077c20b811d024e52840928241033204c446f891f026e04a42938b191bc62f142a08dd482532ea46c58d832a460a5ca518d7f0276201c415812882771b34368832d114a) (q (ReplayFast.packedGroup 6 0xca4586402d96ae23c46f0402380260f0400583e7002e03fc36a944500d202e4478802d04ce10fc4ce87f91a7a34146b38de503260cd4a388022805b2ae402b8bc68027001405d80808017002c0168017000a4d24045400b802623a44658005001600b404083e726922a74141842502ca1cc400f8382805b1b5404c401f86660cd407880dc8017004c005826703263734474887b2556007a011c1931b9a517400fc00501020f6c1f381030256341403e81650371002e47288d9002e001400593d92992030c41a83e72622007c6b08cff0182376200fc8e910f6007c67e80851b89007e47288d911da256c4b080b31aba4c1467c401787d20022009c0ff00262c0c04c80f680274d24002c01f000a008c07f8c0d1a4634f4009802d276d004e01180ff0026005ca8280a1012900b60098005004603fc606825d003e34f4691803d002e23a447688cb110e00b469082c9011201dc666815d1a621cc499f838300a234d2016c887003e001401180ff1a7a3034009803d03be235469840238026001401e80170daa007c0488023005a10dc017825d03be00ec6918d3d1a76538469987ad1c8a16dc3ac88ed11ca090ca9788d9294900ee00980170daa007c01e8005004600b4017825d012202341508ad10d8e00ec46c88db11ca010c6c5843f07821e7c0304043886e00fc6c68d7f1b061eb42dc875912d100fe1ea8b188077005c1508ad1102e2604161802d0daa007c01e80050026008c01781df28360fd404383331a0a0f641dc402f812230d460e8c39181a30dc6178267011a0f5458c85b70eb230aca7988e4805b001400b802d18220164606402d8046004c01e8017005a0a844c08ad1059235446b28d5f0c0e187c66d807d07b2138a016c005002e03f469040238026001400b803b004603f40168c111aa2359469093b705420d9c54888e907b20ccc4658cdb02ba1eea011c03b002600b4002803d002e1b5400f809100463074133843f181a23941508a9111b239244c040238076004c0168005007a005c01780228077001400f80871a7a033c68240238026001400b86d51a460d9c01183d919c900be0ef93b711da239444388d911aa506c1618981054234c2016c3c106ce070a009c005002e1b5400f80912a0a2d7c5e18ba9172e2f1c21a808d054203fc5dc8981178a16e436682c305922e843d6941b11b2236c4728969276e1d641e083671779001601e80170daa007c0489505000a2d7c5d48bc70222004c5c283c3195a044c47488ed1742232c44382c9170a04245dd8731267e0e0c0288bbe8027005ca82800516be044400f8bc717521b5401e809101fa2e8400980a11789004e36a950517860e743ad901b002623945ab401391b25414a0d82c326da4f145dc86c70709001621c80170daa007c0488013183a3634002802d0092362c14b875b294626045688d7f05860b2436385b926a63542016c0a1002d0016009803d002e001460e4013832600f400b86d5003e024413383c9087e23a447288d111b200fc00982c3005e00b45068cdb28363412002d50502120012017c013059a005c1e486d5003e0244133803d087e23a4468887b0076064c2f183e7005e2b4414b82a507461cfc199839702a617f2017c0a309c5004e18283c9002e1b5400f809104ce00f421f88e911a2260414b83a306660a8c9e286dd0dc200fc01d85e301c2036c4d4804300261cfc3484013a6da4f1436e9313018e0f2436a809104ce10fc47488d113020a5ca858813020654142f1802d002609ec6288be3015e161410a89d880270e34009802f0d8a057467d40438792005c36a801f0122099c01e843f11d2234401f803b2a0a09140a0802f00860424016404387ce031201fc5e305924fac4c08813052e0a8c1d18333081627240f789a927a500f600b80fd008500ee1e48267002e1b5400f8091087e23b4472895b11b200eca51898115a20b0c16486c7007a1d6c01f804b18220e14615404b8f02506c052403f8daa37046f480d527ce047a01ecc371bd6506c6b2403b8792005c0c986d5003e0244133843f11d22344473897f11da221c47282970eba0e8c1d48c371bd60ccc4018a770206012c6b280cd27ce378a00fc0172a0a178c07e8043003e00ec70b8e6b016a0b0c05582970546031c4d48011007a2d7c60e875d186d00f6a82839d0b9a1b5401f8bc317522f145d0811116ae1d6c0ef88e911da239401e88d1110e23640c6819d074a08349f08bbd0666054c5df84fb09b500fea82839d0b9a1b5412e819300921d7401f8d6503be00f2024c6d51b12362c10084be807f2d5c064403d91d2239446888d91f560ea201dc01f002e03f402187c5005a00f4672839d2a0a2e1403b803b0daa3404418843f11d221ec0c9816119f100b61ce80432a0a1b545af8c35183a3044600826700ee064c5ab833511d2239446888d907460e9c14b87fd125e260200fc01701fa010ca8286d5003e00b404682a101fe260456884d1021a0b0c0558817007e2d7c61a8c1d186e3044615826716ae23b4472895b11b203549f08c3318624be405b859d16c234b201fc017005a007c07f810d011a03f402187c52a0a1b5401e8d011a062e146728cf700762d5c476895b01aa4f9c67f402d803e005c07e95051a4230345cb80731999007e00b80fd0086541470b8e6b016a02ac15080c70022) (ReplayFast.packedGroup 6 0x1600080030cea00145078c68800b00040018ca100122dbc64183d50daa2b7ca2e8c9d08ca034c09194d727b611843614001800a000400580070cea0202005c0010ce60032003c3c10016001ca518d7f0b7207a40028001005636343268d8b1042003c69184390eb600446c480ad0d9a3a446a887ad116e02c2008c6750001003e000867500160014000802b07b2339406b8ba91b1a362c00394a31afe07a49a48b1314ae294c6c480ad08661b347488d51086e01fc6c187c70359003600280810f460002003c001000a0ac415980828003002c002800d000e362c00980011626040c538812a8003002c0038d8b00260f9c67280ff1a46003c7488d51066a000405c946d1b12005c5d483c1001a363400887a907460a5ca51831b1afe0b0c9e488df123e04ca008c00b000e362c00983e719ca03fc691800f1d22354419a80011b1a1eb405c946d1b12000c46988cf123e236c471811707ed003e00580071b16004c1f38001004a02b460b868b009d001e002800f01021b54003800f000a1be4040400f8002003c2f785ff01520b3418386af0061003e1e0800b000236344108775001a0014008800f1b124d240568b13003a348c3ad8e911aa200642388d8719ca0f941878ba901ca099409a817708d2360445b8d85142203ac2da81e313320454494401d801a002c0008d8d14ae294c04682a101ae06446bf831b1752339436680f905860b240328d51086e01fc6c181ad06664b549e494f11f5e237a00cc47119ca0f940368ba8802300149a48045001600149a48b13024600046c480ad0866095452d400d8002002c00286d90dc61b7404080ad0022362c9a484330019004600580011b1a00144098d7d1aa21eb436c80810782024436380ff002e0f9c6918ba919ca064ca568d831b022dac04e400d8016001436c808126922c4c0008d8d102635f46a887ad086e1b8c6bf85b901221b1c0068d230eb611c44b28ce507ca022c13281a2801b0004005800d1b0e001436c93491626204c6be8d51086e1b8c6bf86c71b1a295c52980d70322022c672807f1c29003600286d901024d240058d89102635f40008a5d01720f941ec808b00da348a000c00b000a4f64a64800d1b0e35442d98437003a02046c4800107824d244178b13055609b400888170d8e203440986e10dc61b743849273262204b46bf87230afe36146c580f916424ce444481e31b06254c4af8461111625140c68cb90ac5004600e800b000a4f646c3808126920aac1e0800d0002362400f8d23003200846c58017106a0044045931119ca360407685ca8033006401381348043002c00293d91b0e4d24589826d0bc6008414b82a3061e2e5418380e517520c440cf811880431d6c005800527b2361c41794c91aa210dc2d985e329462e6c18f8d7f1ea203cc08586cd1b0a078c3d8896311de254c5d485cf136e15fc0cb401f803a002c00293d91b0e4d241558b131b1220bca648d51086e023415080d701fe35fc0178b9b0636022c6c580f91ea20b0c06a8d8512a6078c3d888d900d60ff46c18333035900762f186d90201002e00586750016003e36a80448017002c002808107824d2400f808b04ce023c416801d00420f6403c94f703261d7405e81a30dfe234c466815312ae193443e898f0382148403e87230576003c1cc830f1d220c1c07281b304ea08843f98a4114661bb44d74021803a002c00280812692023c00f808b04ce0fac141808d054200840178b9b007e23a443d802307b601c42b38a490dd2193454e874f005a086c34a918a80474f643ca9180803b00140058081269200d41ec807900460a5c0f494a3011e20b400f808b04ce0f0478f8a1b124a263c015801d07b63a4403d8329148100d6011800b000a02049a4808f003e022c13383c10506008401f88e913261e0c3978a9c8047002c00280812692023c416801f0116099c1e08003006a008c020803725864acc44a87cd00424eec01f40358c9a0a5c0029349005a2a72017c019013500b600580052692023c00f808b04ce00b414180210ff6275c01f402d800a002c0409349003e022c047882d04ce0f041ec82bb00fa01e40c9875b03824b2443b887d0e461c9c4668997001e0f6c016830f0fe62df453d402d9296540429040238c6e0014040934901160f042f180030076587402a806300b62254959829b073a0fac01a82cb0e6e1d6c0e092c910ee1c8c46683990666252a00fc005001602049a483c10006035c1f282830042008c47488cb11a2264c01683db00e200bc07b8329003e379c46087bb208a0e043ad819900821fc401dc61315b100be005800501024d241f28283005a0f6c0388021004623a44c988d11196035c1e08003165e2cb4581875b003e1fc41d383a50f760e0432786510332010423f402d800a02049a483e505060084015800d000200b452e8b2c805b0014040800d00025324005934907ca0a0c010802311ca236447488d101ae0f0407b8329003e379c6b19045260a0a5c6ed94a303d216847a892730e3500860029349081a10941ed94c90041008e002808126920f04478802327b200b41358b2a8047001404083e501ae002c9a483c1012210fc1358b2f07b62cb40ed8b0301ce11c47488b0c801700149a4802300260f0400583e7002e0014045828304ce536c1ed93d9299200b420680218042))) (q (ReplayFast.packedGroup 4 0xb741d187a7066a08cc63d9303017d00260008003000e31a400283c101f61b5456f8009052e0a94641826b0016005c1f3883b28da0f4c5b78c590d3a328c0c98827084a54c447488e711a225fc1d483a30eae1ff419a805f0fb631ec3e180be8017517400080031942002c6418009054a0a5c33a8007000a03ec2f18c9d00ce0f9462c800d194620dc9d386b3192e287c64c400d8002000c00283e518b2001c634875b00161b5456f8c8304d60f042ab400b80120a9433a800300021b540028bcd0df207b46dc80d3021e0da400a4009800203ec499800100061b54a2e8c9d15be320c13580fb063600146518009194251b434785c5002900260008003000a0f0400380df18d1001e00082a113fa029c33a800101f60a8418f8253000e0efc199831b0586092400289fd014e000c06b8b6f1906099c1ec8c5907c232841e0800919461094a9888e911ca232c46c87bb2792054c0ae8c7b17da15841a3939f008e2982004c31b106e08245a993a6800f0004002800307c23284641882d01ae2dbc13383d918b21dc464c83f3192d001600080fb000a024c00292ab000600040048b6f18d2064c00280fb0102006c64f803317da2b4412e8c83052e20c41e48b5711d22344a858c990a7e32749d78c96800b000400480fb000a006c56882a10051) (q (ReplayFast.packedGroup 2 0x320c053826716ae040c56888e9052e0a9415788d10eba00e497a809f1941003600480012a0a029a005c0010006002c6508009000e31a407d8b6f0066320c05380970eb9002e0018001194600240038c69000a0f0407d801707ce320c0538b6f006631645688267133a0a5c15788e900722344391878d0f2e) (ReplayFast.packedGroup 0 0x10006001c634800d16de064c00580090066327c00283c101f6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37868 : (runProg 6 (evenMask 217) (s37868,get4 s37868 0) p37868).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1_H3_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z970 := (m.sepC 19 (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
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
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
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
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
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
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4269 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4305 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [25, 44] [16] 0 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4637 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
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
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6189 := (m.poolC false [17, 29] [30] 0 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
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
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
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
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [20, 39, 40] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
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
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  intro h24 h38 h82 h84 h87 h88 h94 h96 h100 h102 h104 h106 h108
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u23 := (R u87 Z1129 87)
  have u36 := (R u100 Z1818 100)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u87 (R u79 Z1599 79) 87) 127)
  have good : Claims4 f s37868 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u63 Z3239 63),Z6738,(R u1 Z3 1)⟩,⟨Z680,(R Z4164 u106 106),Z7684,Z680⟩,⟨Z1491,(R (R Z5106 u38 38) u102 102),Z1491,Z1491⟩,⟨(R u113 Z2535 113),Z5828,(R u113 Z2535 113),(R u113 Z2535 113)⟩⟩,⟨⟨(R Z162 u20 20),Z3451,Z6979,(R Z162 u20 20)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4628,(R Z7820 u104 104),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u100 Z1848 100),Z5362,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u49 Z2712 49),Z6040,(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨(R u79 Z331 79),Z3644,(R Z7152 u104 104),(R u79 Z331 79)⟩,⟨Z1101,(R Z4827 u96 96),Z1101,Z1101⟩,⟨(R Z2130 u106 106),(R (R Z5556 u38 38) u102 102),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z2912,(R Z6227 u82 82),Z2912,Z2912⟩⟩,⟨⟨Z506,Z3829,(R (R Z7346 u94 94) u104 104),Z506⟩,⟨Z1310,Z4966,Z1310,Z1310⟩,⟨Z2349,(R (R (R (R Z5718 u38 38) u96 96) u102 102) u106 106),Z2349,Z2349⟩,⟨(R Z3094 u44 44),(R Z6544 u104 104),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u63 Z3265 63),(R (R Z6832 u94 94) u104 104),(R u65 Z25 65)⟩,⟨Z712,Z4298,(R Z7710 u94 94),Z712⟩,⟨Z1511,(R (R Z5141 u96 96) u106 106),Z1511,Z1511⟩,⟨(R u113 Z2568 113),Z5854,(R u113 Z2568 113),(R u113 Z2568 113)⟩⟩,⟨⟨(R u100 Z185 100),Z3498,Z7026,(R u100 Z185 100)⟩,⟨(R u87 (R u84 Z948 84) 87),Z4696,(R u87 (R u84 Z948 84) 87),(R u87 (R u84 Z948 84) 87)⟩,⟨(R Z1896 u38 38),(R (R Z5388 u38 38) u102 102),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R Z2774 u38 38),Z6091,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨Z371,Z3689,(R Z7194 u82 82),Z371⟩,⟨(R (R u87 Z1181 87) u95 95),(R Z4858 u96 96),(R (R u87 Z1181 87) u95 95),(R (R u87 Z1181 87) u95 95)⟩,⟨(R Z2159 u44 44),(R (R Z5589 u38 38) u102 102),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z2961,Z6311,Z2961,Z2961⟩⟩,⟨⟨(R u79 Z543 79),Z3874,(R Z7441 u94 94),(R u79 Z543 79)⟩,⟨Z1345,(R (R Z4993 u38 38) u102 102),Z1345,Z1345⟩,⟨Z2384,(R (R Z5737 u96 96) u106 106),Z2384,Z2384⟩,⟨(R u108 Z3116 108),Z6587,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z3316 u96 96),Z6878,(R u1 Z43 1)⟩,⟨(R u15 Z737 15),Z4440,(R Z7741 u104 104),(R u15 Z737 15)⟩,⟨Z1659,(R Z5174 u106 106),Z1659,Z1659⟩,⟨(R u113 Z2632 113),Z5955,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3555,(R Z7075 u104 104),(R u65 Z237 65)⟩,⟨(R (R u84 (R Z1022 u82 82) 84) u88 88),Z4749,(R (R u84 (R Z1022 u82 82) 84) u88 88),(R (R u84 (R Z1022 u82 82) 84) u88 88)⟩,⟨Z2001,Z5413,Z2001,Z2001⟩,⟨(R Z2803 u102 102),Z6139,(R Z2803 u102 102),(R Z2803 u102 102)⟩⟩,⟨⟨(R u65 Z437 65),Z3719,(R (R Z7238 u82 82) u94 94),(R u65 Z437 65)⟩,⟨Z1267,(R Z4885 u106 106),Z1267,Z1267⟩,⟨(R u108 Z2275 108),(R Z5635 u106 106),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z2998,Z6428,Z2998,Z2998⟩⟩,⟨⟨(R Z590 u44 44),(R Z4005 u96 96),(R Z7614 u104 104),(R Z590 u44 44)⟩,⟨Z1394,(R (R Z5025 u38 38) u102 102),Z1394,Z1394⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z5795 u38 38) u102 102),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3165 127),Z6624,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3359,(R (R Z6910 u82 82) u104 104),(R u1 Z101 1)⟩,⟨(R u15 Z761 15),(R Z4544 u96 96),(R Z7778 u104 104),(R u15 Z761 15)⟩,⟨Z1765,Z5337,Z1765,Z1765⟩,⟨(R u100 Z2681 100),Z5999,(R u100 Z2681 100),(R u100 Z2681 100)⟩⟩,⟨⟨Z285,Z3596,(R Z7120 u94 94),Z285⟩,⟨(R u24 Z1080 24),Z4791,(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨(R Z2055 u36 36),Z5529,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u127 (R u87 Z2850 87) 127),(R (R Z6189 u82 82) u94 94),(R u127 (R u87 Z2850 87) 127),(R u127 (R u87 Z2850 87) 127)⟩⟩,⟨⟨Z473,Z3765,(R Z7261 u82 82),Z473⟩,⟨Z1294,Z4916,Z1294,Z1294⟩,⟨Z2315,(R (R Z5676 u38 38) u102 102),Z2315,Z2315⟩,⟨(R u63 Z3037 63),(R Z6495 u94 94),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4080 u96 96),Z7650,(R u15 Z622 15)⟩,⟨(R u84 Z1429 84),Z5053,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u49 Z2515 49),(R (R Z5811 u38 38) u102 102),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3211,Z6692,Z3211,Z3211⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R u127 Z3248 127),(R Z6749 u82 82),(R u1 Z7 1)⟩,⟨Z690,Z4260,(R (R Z7690 u94 94) u104 104),Z690⟩,⟨(R (R Z1497 u94 94) u95 95),Z5114,(R (R Z1497 u94 94) u95 95),(R (R Z1497 u94 94) u95 95)⟩,⟨(R u113 Z2540 113),(R Z5838 u106 106),(R u113 Z2540 113),(R u113 Z2540 113)⟩⟩,⟨⟨(R (R Z166 u20 20) u36 36),Z3458,(R Z6986 u94 94),(R (R Z166 u20 20) u36 36)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4640,(R Z7830 u104 104),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u108 (R u100 Z1858 100) 108),(R Z5367 u96 96),(R u108 (R u100 Z1858 100) 108),(R u108 (R u100 Z1858 100) 108)⟩,⟨(R u113 Z2727 113),(R Z6060 u94 94),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u79 Z341 79),Z3651,Z7159,(R u79 Z341 79)⟩,⟨(R (R Z1125 u82 82) u88 88),Z4836,(R (R Z1125 u82 82) u88 88),(R (R Z1125 u82 82) u88 88)⟩,⟨Z2135,(R Z5567 u106 106),Z2135,Z2135⟩,⟨(R u49 Z2929 49),Z6236,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R Z510 u106 106),Z3847,Z7361,(R Z510 u106 106)⟩,⟨Z1317,Z4973,Z1317,Z1317⟩,⟨Z2355,(R (R (R Z5722 u38 38) u96 96) u102 102),Z2355,Z2355⟩,⟨Z3099,Z6556,Z3099,Z3099⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u63 Z3269 63),(R Z6841 u104 104),(R u65 Z30 65)⟩,⟨(R Z720 u94 94),Z4307,(R (R Z7715 u94 94) u104 104),(R Z720 u94 94)⟩,⟨Z1515,(R Z5147 u96 96),Z1515,Z1515⟩,⟨(R u113 Z2573 113),Z5859,(R u113 Z2573 113),(R u113 Z2573 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3505,(R Z7041 u82 82),(R u1 Z195 1)⟩,⟨(R u84 Z952 84),Z4712,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R Z1918 u102 102),Z5393,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R Z2778 u38 38),Z6100,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨Z390,Z3694,(R Z7201 u82 82),Z390⟩,⟨(R u24 Z1202 24),(R (R Z4871 u38 38) u102 102),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R Z2210 u44 44),(R Z5604 u96 96),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z2978,Z6339,Z2978,Z2978⟩⟩,⟨⟨(R u79 Z555 79),Z3880,(R Z7470 u104 104),(R u79 Z555 79)⟩,⟨Z1366,(R (R (R Z5003 u38 38) u96 96) u102 102),Z1366,Z1366⟩,⟨(R Z2397 u106 106),(R Z5747 u96 96),(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u63 Z3126 63),Z6595,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3320,(R Z6890 u94 94),(R u65 Z63 65)⟩,⟨(R u79 Z744 79),(R (R Z4480 u38 38) u102 102),(R Z7750 u104 104),(R u79 Z744 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5178,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2636 113),(R Z5963 u82 82),(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨Z249,Z3564,(R Z7100 u104 104),Z249⟩,⟨(R u87 Z1051 87),Z4756,(R u87 Z1051 87),(R u87 Z1051 87)⟩,⟨Z2019,Z5417,Z2019,Z2019⟩,⟨(R u63 Z2808 63),Z6148,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u65 Z447 65),Z3737,(R (R Z7242 u82 82) u94 94),(R u65 Z447 65)⟩,⟨Z1274,Z4891,Z1274,Z1274⟩,⟨(R u108 (R u100 Z2285 100) 108),Z5643,(R u108 (R u100 Z2285 100) 108),(R u108 (R u100 Z2285 100) 108)⟩,⟨Z3009,(R Z6451 u94 94),Z3009,Z3009⟩⟩,⟨⟨(R u108 Z595 108),(R (R Z4014 u38 38) u102 102),(R Z7635 u94 94),(R u108 Z595 108)⟩,⟨Z1400,(R Z5029 u106 106),Z1400,Z1400⟩,⟨(R Z2475 u44 44),(R (R (R Z5799 u38 38) u102 102) u106 106),(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨Z3184,(R Z6644 u104 104),Z3184,Z3184⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3380,(R Z6916 u82 82),(R u65 Z115 65)⟩,⟨(R u15 Z765 15),(R (R (R Z4596 u38 38) u102 102) u106 106),Z7783,(R u15 Z765 15)⟩,⟨(R Z1787 u36 36),(R (R Z5343 u38 38) u102 102),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u84 Z2686 84),Z6015,(R u84 Z2686 84),(R u84 Z2686 84)⟩⟩,⟨⟨(R Z295 u102 102),Z3616,(R Z7126 u94 94),(R Z295 u102 102)⟩,⟨Z1084,Z4796,Z1084,Z1084⟩,⟨Z2086,(R (R Z5535 u96 96) u106 106),Z2086,Z2086⟩,⟨(R u24 Z2872 24),(R Z6196 u82 82),(R u24 Z2872 24),(R u24 Z2872 24)⟩⟩,⟨⟨Z480,Z3774,(R (R Z7275 u82 82) u104 104),Z480⟩,⟨Z1298,Z4938,Z1298,Z1298⟩,⟨Z2329,Z5683,Z2329,Z2329⟩,⟨(R u127 Z3056 127),(R Z6504 u94 94),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4096 u106 106),Z7661,(R u79 Z646 79)⟩,⟨(R u84 Z1440 84),Z5075,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u49 Z2520 49),(R (R Z5815 u38 38) u102 102),(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨Z3220,Z6703,Z3220,Z3220⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u127 Z3253 127),(R Z6760 u82 82),(R u1 Z12 1)⟩,⟨Z694,(R Z4270 u96 96),(R Z7695 u94 94),Z694⟩,⟨Z1503,(R (R Z5129 u38 38) u102 102),Z1503,Z1503⟩,⟨(R u49 Z2544 49),(R Z5844 u106 106),(R u49 Z2544 49),(R u49 Z2544 49)⟩⟩,⟨⟨(R u100 Z174 100),Z3465,(R Z6991 u94 94),(R u100 Z174 100)⟩,⟨(R Z887 u20 20),(R Z4658 u106 106),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R (R u100 Z1867 100) u104 104),(R Z5371 u96 96),(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,⟨(R u113 Z2738 113),Z6068,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z353,Z3666,Z7171,Z353⟩,⟨(R u87 Z1167 87),Z4848,(R u87 Z1167 87),(R u87 Z1167 87)⟩,⟨Z2144,Z5572,Z2144,Z2144⟩,⟨(R u113 Z2943 113),Z6256,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u15 Z517 15),Z3859,Z7387,(R u15 Z517 15)⟩,⟨(R (R Z1335 u82 82) u94 94),Z4977,(R (R Z1335 u82 82) u94 94),(R (R Z1335 u82 82) u94 94)⟩,⟨Z2364,(R Z5726 u96 96),Z2364,Z2364⟩,⟨(R u108 Z3107 108),Z6564,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩⟩,⟨⟨⟨Z35,(R u63 Z3273 63),(R Z6856 u104 104),Z35⟩,⟨(R u15 Z726 15),(R (R Z4388 u38 38) u102 102),(R Z7721 u94 94),(R u15 Z726 15)⟩,⟨Z1519,(R (R Z5160 u38 38) u102 102),Z1519,Z1519⟩,⟨(R u49 Z2595 49),Z5882,(R u49 Z2595 49),(R u49 Z2595 49)⟩⟩,⟨⟨(R u1 Z212 1),Z3524,(R Z7047 u82 82),(R u1 Z212 1)⟩,⟨(R u84 Z1005 84),Z4733,(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨Z1923,(R Z5399 u106 106),Z1923,Z1923⟩,⟨Z2788,Z6112,Z2788,Z2788⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z3701,(R Z7226 u82 82),(R (R Z403 u88 88) u104 104)⟩,⟨(R u24 (R (R Z1207 u20 20) u23 23) 24),(R (R Z4875 u38 38) u102 102),(R u24 (R (R Z1207 u20 20) u23 23) 24),(R u24 (R (R Z1207 u20 20) u23 23) 24)⟩,⟨(R u108 Z2217 108),(R (R (R Z5618 u38 38) u102 102) u106 106),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z2984,Z6404,Z2984,Z2984⟩⟩,⟨⟨Z565,Z3885,(R Z7567 u94 94),Z565⟩,⟨Z1375,(R Z5008 u96 96),Z1375,Z1375⟩,⟨Z2401,(R Z5751 u96 96),Z2401,Z2401⟩,⟨(R u63 Z3140 63),(R Z6604 u104 104),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3326,Z6900,(R u65 Z70 65)⟩,⟨(R u79 Z750 79),Z4512,Z7756,(R u79 Z750 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5192,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2658,Z5983,Z2658,Z2658⟩⟩,⟨⟨(R Z270 u38 38),Z3575,(R Z7111 u104 104),(R Z270 u38 38)⟩,⟨Z1058,Z4763,Z1058,Z1058⟩,⟨Z2029,Z5515,Z2029,Z2029⟩,⟨(R u63 Z2823 63),Z6160,(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨Z455,Z3756,(R (R Z7247 u82 82) u94 94),Z455⟩,⟨Z1285,Z4898,Z1285,Z1285⟩,⟨Z2295,(R (R (R Z5654 u38 38) u96 96) u102 102),Z2295,Z2295⟩,⟨(R Z3015 u106 106),Z6464,(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨Z605,Z4028,(R Z7640 u94 94),Z605⟩,⟨Z1407,(R Z5037 u106 106),Z1407,Z1407⟩,⟨(R Z2479 u44 44),(R (R Z5803 u38 38) u102 102),(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨Z3196,Z6660,Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3417,(R Z6939 u104 104),(R u65 Z126 65)⟩,⟨(R u79 Z785 79),(R (R Z4608 u38 38) u102 102),(R Z7799 u104 104),(R u79 Z785 79)⟩,⟨(R u100 Z1797 100),Z5348,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u100 Z2690 100),Z6023,(R u100 Z2690 100),(R u100 Z2690 100)⟩⟩,⟨⟨(R Z299 u102 102),Z3620,Z7133,(R Z299 u102 102)⟩,⟨(R u24 Z1089 24),Z4814,(R u24 Z1089 24),(R u24 Z1089 24)⟩,⟨Z2104,(R Z5539 u96 96),Z2104,Z2104⟩,⟨Z2886,(R Z6204 u82 82),Z2886,Z2886⟩⟩,⟨⟨Z485,Z3800,(R Z7282 u82 82),Z485⟩,⟨Z1302,Z4944,Z1302,Z1302⟩,⟨Z2339,(R Z5692 u106 106),Z2339,Z2339⟩,⟨(R u127 Z3063 127),(R Z6524 u94 94),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4108,(R Z7669 u104 104),(R u79 Z657 79)⟩,⟨Z1454,(R Z5081 u106 106),Z1454,Z1454⟩,⟨(R u113 Z2527 113),(R Z5819 u106 106),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R Z3227 u94 94),Z6713,(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u127 Z3258 127),(R Z6818 u94 94),(R u65 Z20 65)⟩,⟨Z704,Z4282,(R Z7703 u94 94),Z704⟩,⟨Z1507,Z5136,Z1507,Z1507⟩,⟨(R u49 Z2548 49),(R Z5849 u106 106),(R u49 Z2548 49),(R u49 Z2548 49)⟩⟩,⟨⟨(R u84 Z179 84),Z3491,Z7000,(R u84 Z179 84)⟩,⟨(R (R Z938 u20 20) u23 23),Z4676,(R (R Z938 u20 20) u23 23),(R (R Z938 u20 20) u23 23)⟩,⟨Z1891,(R (R Z5384 u38 38) u102 102),Z1891,Z1891⟩,⟨(R u113 Z2745 113),Z6079,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z364,Z3682,(R Z7186 u82 82),Z364⟩,⟨(R (R (R u87 Z1176 87) u88 88) u95 95),(R Z4853 u96 96),(R (R (R u87 Z1176 87) u88 88) u95 95),(R (R (R u87 Z1176 87) u88 88) u95 95)⟩,⟨Z2154,Z5580,Z2154,Z2154⟩,⟨(R u113 Z2953 113),Z6272,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u15 Z529 15),Z3864,(R Z7434 u94 94),(R u15 Z529 15)⟩,⟨(R (R Z1339 u82 82) u94 94),(R Z4984 u106 106),(R (R Z1339 u82 82) u94 94),(R (R Z1339 u82 82) u94 94)⟩,⟨(R Z2372 u38 38),(R (R Z5733 u96 96) u106 106),(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨(R u108 Z3111 108),Z6572,(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u127 Z3293 127),(R Z6867 u104 104),(R u1 Z39 1)⟩,⟨(R u15 Z731 15),Z4408,(R Z7730 u94 94),(R u15 Z731 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5164 u38 38) u102 102),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2610 49),Z5918,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3546,Z7058,(R u65 Z226 65)⟩,⟨(R (R u84 (R Z1018 u82 82) 84) u88 88),(R (R Z4742 u38 38) u102 102),(R (R u84 (R Z1018 u82 82) 84) u88 88),(R (R u84 (R Z1018 u82 82) 84) u88 88)⟩,⟨Z1983,Z5405,Z1983,Z1983⟩,⟨Z2797,Z6131,Z2797,Z2797⟩⟩,⟨⟨(R u1 Z414 1),Z3710,(R Z7232 u82 82),(R u1 Z414 1)⟩,⟨Z1260,Z4879,Z1260,Z1260⟩,⟨Z2235,(R (R Z5622 u38 38) u102 102),Z2235,Z2235⟩,⟨Z2990,Z6412,Z2990,Z2990⟩⟩,⟨⟨Z586,Z3986,(R (R Z7581 u94 94) u104 104),Z586⟩,⟨(R Z1389 u95 95),(R (R Z5021 u38 38) u102 102),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z5791 u38 38) u102 102),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3154 127),Z6616,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3352,(R (R Z6906 u82 82) u94 94),(R u1 Z90 1)⟩,⟨(R (R u79 Z757 79) u95 95),(R (R (R Z4520 u38 38) u96 96) u102 102),Z7767,(R (R u79 Z757 79) u95 95)⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R Z5331 u38 38) u102 102),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R (R Z2672 u20 20) u36 36),Z5991,(R (R Z2672 u20 20) u36 36),(R (R Z2672 u20 20) u36 36)⟩⟩,⟨⟨Z275,Z3589,Z7116,Z275⟩,⟨Z1076,Z4786,Z1076,Z1076⟩,⟨Z2050,(R Z5521 u96 96),Z2050,Z2050⟩,⟨(R u127 (R u87 Z2841 87) 127),(R Z6172 u82 82),(R u127 (R u87 Z2841 87) 127),(R u127 (R u87 Z2841 87) 127)⟩⟩,⟨⟨Z469,Z3761,(R Z7254 u82 82),Z469⟩,⟨Z1289,Z4905,Z1289,Z1289⟩,⟨Z2303,(R Z5661 u96 96),Z2303,Z2303⟩,⟨(R u63 Z3024 63),Z6484,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u108 Z611 108),Z4040,(R Z7645 u104 104),(R u108 Z611 108)⟩,⟨(R u84 Z1422 84),Z5042,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R Z2504 u104 104),(R (R Z5807 u38 38) u102 102),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3200,Z6668,Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3433,(R Z6971 u94 94),(R u65 Z130 65)⟩,⟨(R u79 Z791 79),(R (R Z4616 u38 38) u102 102),Z7804,(R u79 Z791 79)⟩,⟨Z1808,(R Z5352 u96 96),Z1808,Z1808⟩,⟨Z2700,Z6031,Z2700,Z2700⟩⟩,⟨⟨(R u15 Z309 15),Z3637,Z7139,(R u15 Z309 15)⟩,⟨Z1093,Z4820,Z1093,Z1093⟩,⟨Z2121,(R (R (R Z5552 u38 38) u102 102) u106 106),Z2121,Z2121⟩,⟨(R (R Z2908 u88 88) u104 104),(R Z6219 u82 82),(R (R Z2908 u88 88) u104 104),(R (R Z2908 u88 88) u104 104)⟩⟩,⟨⟨Z496,Z3813,(R Z7291 u82 82),Z496⟩,⟨Z1306,Z4948,Z1306,Z1306⟩,⟨Z2344,Z5704,Z2344,Z2344⟩,⟨Z3082,Z6535,Z3082,Z3082⟩⟩,⟨⟨Z669,(R Z4145 u96 96),Z7675,Z669⟩,⟨Z1470,Z5086,Z1470,Z1470⟩,⟨(R u113 Z2531 113),Z5823,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3233 63),Z6721,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u63 Z3241 63),(R Z6741 u104 104),(R u1 Z4 1)⟩,⟨Z686,Z4172,Z7685,Z686⟩,⟨(R (R Z1494 u94 94) u95 95),(R Z5108 u106 106),(R (R Z1494 u94 94) u95 95),(R (R Z1494 u94 94) u95 95)⟩,⟨(R u113 Z2536 113),Z5833,(R u113 Z2536 113),(R u113 Z2536 113)⟩⟩,⟨⟨(R Z163 u36 36),Z3452,Z6980,(R Z163 u36 36)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4632,(R Z7822 u104 104),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u108 (R u100 Z1852 100) 108),(R (R (R Z5364 u38 38) u96 96) u102 102),(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,⟨(R u49 Z2717 49),Z6044,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R u87 (R u79 Z334 79) 87),Z3645,(R Z7154 u104 104),(R u87 (R u79 Z334 79) 87)⟩,⟨Z1112,(R (R Z4829 u38 38) u102 102),Z1112,Z1112⟩,⟨(R Z2131 u106 106),(R (R Z5557 u38 38) u102 102),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u49 Z2917 49),(R Z6228 u82 82),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R Z507 u106 106),Z3830,(R Z7351 u94 94),(R Z507 u106 106)⟩,⟨Z1311,(R Z4968 u96 96),Z1311,Z1311⟩,⟨Z2351,(R (R (R Z5719 u38 38) u96 96) u102 102),Z2351,Z2351⟩,⟨(R Z3095 u44 44),Z6547,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u63 Z3266 63),(R Z6835 u94 94),(R u65 Z26 65)⟩,⟨Z715,Z4300,(R Z7711 u94 94),Z715⟩,⟨Z1512,(R Z5144 u96 96),Z1512,Z1512⟩,⟨(R u113 Z2569 113),Z5855,(R u113 Z2569 113),(R u113 Z2569 113)⟩⟩,⟨⟨(R u100 (R u84 Z186 84) 100),Z3500,Z7033,(R u100 (R u84 Z186 84) 100)⟩,⟨(R u87 (R u84 Z949 84) 87),Z4700,(R u87 (R u84 Z949 84) 87),(R u87 (R u84 Z949 84) 87)⟩,⟨Z1897,(R (R Z5389 u38 38) u102 102),Z1897,Z1897⟩,⟨Z2775,Z6092,Z2775,Z2775⟩⟩,⟨⟨(R u24 Z372 24),Z3690,(R (R Z7195 u82 82) u104 104),(R u24 Z372 24)⟩,⟨(R u24 Z1196 24),(R (R Z4868 u38 38) u102 102),(R u24 Z1196 24),(R u24 Z1196 24)⟩,⟨Z2189,(R (R (R Z5599 u38 38) u96 96) u102 102),Z2189,Z2189⟩,⟨Z2965,Z6312,Z2965,Z2965⟩⟩,⟨⟨(R u79 Z544 79),Z3875,(R Z7442 u94 94),(R u79 Z544 79)⟩,⟨Z1362,(R Z4995 u106 106),Z1362,Z1362⟩,⟨Z2390,(R Z5738 u96 96),Z2390,Z2390⟩,⟨(R u108 Z3117 108),Z6588,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3317,Z6880,(R u1 Z44 1)⟩,⟨(R u15 Z741 15),(R Z4444 u106 106),Z7744,(R u15 Z741 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5175 u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2633 113),Z5956,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3557,Z7081,(R u65 Z238 65)⟩,⟨Z1023,Z4750,Z1023,Z1023⟩,⟨Z2002,Z5414,Z2002,Z2002⟩,⟨(R Z2804 u102 102),Z6140,(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨(R u65 Z440 65),Z3722,(R (R Z7239 u82 82) u94 94),(R u65 Z440 65)⟩,⟨Z1268,(R Z4886 u106 106),Z1268,Z1268⟩,⟨(R u108 (R u100 Z2276 100) 108),(R Z5636 u106 106),(R u108 (R u100 Z2276 100) 108),(R u108 (R u100 Z2276 100) 108)⟩,⟨Z3002,Z6436,Z3002,Z3002⟩⟩,⟨⟨(R Z591 u44 44),(R Z4006 u96 96),(R Z7615 u104 104),(R Z591 u44 44)⟩,⟨Z1395,(R (R Z5026 u38 38) u102 102),Z1395,Z1395⟩,⟨Z2454,(R (R (R Z5796 u38 38) u102 102) u106 106),Z2454,Z2454⟩,⟨(R u127 Z3166 127),Z6628,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3375,(R Z6911 u82 82),(R u1 Z102 1)⟩,⟨(R u15 Z762 15),(R Z4548 u96 96),(R Z7779 u104 104),(R u15 Z762 15)⟩,⟨Z1782,Z5339,Z1782,Z1782⟩,⟨(R u84 Z2682 84),Z6000,(R u84 Z2682 84),(R u84 Z2682 84)⟩⟩,⟨⟨Z287,Z3613,(R (R Z7121 u94 94) u104 104),Z287⟩,⟨Z1081,(R Z4792 u106 106),Z1081,Z1081⟩,⟨(R (R Z2056 u36 36) u38 38),Z5531,(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,⟨(R u127 (R u87 Z2852 87) 127),(R (R Z6191 u82 82) u94 94),(R u127 (R u87 Z2852 87) 127),(R u127 (R u87 Z2852 87) 127)⟩⟩,⟨⟨Z474,Z3767,(R (R Z7265 u82 82) u104 104),Z474⟩,⟨Z1295,Z4917,Z1295,Z1295⟩,⟨Z2318,(R (R Z5677 u38 38) u102 102),Z2318,Z2318⟩,⟨(R u127 Z3045 127),(R Z6496 u94 94),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4086 u38 38) u102 102),Z7651,(R u15 Z634 15)⟩,⟨Z1430,Z5054,Z1430,Z1430⟩,⟨(R u49 Z2516 49),(R (R Z5812 u38 38) u102 102),(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨Z3214,Z6695,Z3214,Z3214⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R u127 Z3249 127),(R Z6752 u82 82),(R u1 Z8 1)⟩,⟨Z691,Z4262,(R Z7691 u94 94),Z691⟩,⟨(R Z1499 u95 95),(R Z5116 u96 96),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨Z2541,(R Z5839 u106 106),Z2541,Z2541⟩⟩,⟨⟨(R (R Z167 u20 20) u36 36),Z3460,(R Z6988 u94 94),(R (R Z167 u20 20) u36 36)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4648,(R Z7831 u104 104),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u108 (R u100 Z1859 100) 108),(R Z5368 u96 96),(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,⟨(R u113 Z2731 113),Z6063,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u87 (R u79 Z343 79) 87),Z3661,Z7160,(R u87 (R u79 Z343 79) 87)⟩,⟨(R (R Z1126 u88 88) u94 94),(R Z4838 u96 96),(R (R Z1126 u88 88) u94 94),(R (R Z1126 u88 88) u94 94)⟩,⟨Z2141,(R Z5568 u106 106),Z2141,Z2141⟩,⟨(R u49 Z2930 49),Z6244,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R Z511 u106 106),Z3848,Z7376,(R Z511 u106 106)⟩,⟨Z1318,Z4974,Z1318,Z1318⟩,⟨Z2358,(R (R (R Z5723 u38 38) u96 96) u102 102),Z2358,Z2358⟩,⟨(R u108 Z3100 108),Z6559,(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u63 Z3270 63),Z6842,(R u65 Z31 65)⟩,⟨(R Z721 u94 94),Z4308,(R (R Z7716 u94 94) u104 104),(R Z721 u94 94)⟩,⟨Z1516,(R (R Z5157 u38 38) u102 102),Z1516,Z1516⟩,⟨(R u113 Z2575 113),Z5864,(R u113 Z2575 113),(R u113 Z2575 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3506,(R (R Z7042 u82 82) u94 94),(R u1 Z200 1)⟩,⟨(R u87 Z960 87),Z4716,(R u87 Z960 87),(R u87 Z960 87)⟩,⟨(R Z1919 u102 102),Z5394,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R Z2779 u38 38),(R Z6103 u82 82),(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R Z400 u88 88),Z3696,(R Z7215 u82 82),(R Z400 u88 88)⟩,⟨(R u24 (R (R Z1203 u20 20) u23 23) 24),(R (R Z4872 u38 38) u102 102),(R u24 (R (R Z1203 u20 20) u23 23) 24),(R u24 (R (R Z1203 u20 20) u23 23) 24)⟩,⟨(R Z2211 u44 44),(R Z5605 u96 96),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z2979,Z6340,Z2979,Z2979⟩⟩,⟨⟨(R u79 Z556 79),Z3881,(R Z7471 u104 104),(R u79 Z556 79)⟩,⟨Z1369,(R Z5004 u96 96),Z1369,Z1369⟩,⟨(R Z2398 u102 102),(R Z5748 u96 96),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u63 Z3127 63),Z6596,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3321,Z6891,(R u65 Z65 65)⟩,⟨(R u79 Z746 79),Z4484,(R Z7751 u104 104),(R u79 Z746 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5189,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2645,(R Z5964 u82 82),Z2645,Z2645⟩⟩,⟨⟨Z261,Z3566,Z7106,Z261⟩,⟨(R u87 Z1052 87),(R Z4757 u96 96),(R u87 Z1052 87),(R u87 Z1052 87)⟩,⟨(R Z2024 u104 104),(R Z5510 u96 96),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u63 Z2811 63),Z6155,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u65 Z449 65),Z3739,(R (R Z7244 u82 82) u94 94),(R u65 Z449 65)⟩,⟨Z1277,Z4894,Z1277,Z1277⟩,⟨(R u108 (R u100 Z2286 100) 108),Z5647,(R u108 (R u100 Z2286 100) 108),(R u108 (R u100 Z2286 100) 108)⟩,⟨(R Z3012 u106 106),(R Z6452 u94 94),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u108 Z601 108),(R (R Z4016 u38 38) u102 102),(R (R Z7636 u94 94) u104 104),(R u108 Z601 108)⟩,⟨Z1401,Z5030,Z1401,Z1401⟩,⟨(R Z2476 u44 44),(R (R (R Z5800 u38 38) u102 102) u106 106),(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨Z3189,(R Z6648 u104 104),Z3189,Z3189⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3392,(R Z6921 u94 94),(R u65 Z116 65)⟩,⟨(R u15 Z766 15),(R (R Z4600 u38 38) u102 102),Z7786,(R u15 Z766 15)⟩,⟨(R Z1788 u36 36),Z5344,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u100 Z2687 100),Z6016,(R u100 Z2687 100),(R u100 Z2687 100)⟩⟩,⟨⟨(R Z296 u102 102),Z3617,(R Z7127 u94 94),(R Z296 u102 102)⟩,⟨Z1086,Z4797,Z1086,Z1086⟩,⟨Z2089,(R Z5536 u96 96),Z2089,Z2089⟩,⟨(R u24 Z2875 24),(R Z6199 u82 82),(R u24 Z2875 24),(R u24 Z2875 24)⟩⟩,⟨⟨Z481,Z3793,(R (R Z7276 u82 82) u104 104),Z481⟩,⟨Z1299,Z4939,Z1299,Z1299⟩,⟨Z2330,(R Z5689 u106 106),Z2330,Z2330⟩,⟨(R u127 Z3057 127),(R (R Z6508 u94 94) u104 104),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z647 79),Z4098,Z7663,(R u79 Z647 79)⟩,⟨(R Z1443 u96 96),(R Z5077 u96 96),(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨(R u49 Z2524 49),(R (R Z5816 u38 38) u102 102),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3224,Z6704,Z3224,Z3224⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u127 Z3254 127),(R Z6762 u82 82),(R u1 Z15 1)⟩,⟨Z695,(R Z4271 u96 96),(R Z7696 u94 94),Z695⟩,⟨Z1504,(R Z5131 u106 106),Z1504,Z1504⟩,⟨(R u49 Z2545 49),(R Z5846 u106 106),(R u49 Z2545 49),(R u49 Z2545 49)⟩⟩,⟨⟨(R u84 Z175 84),Z3467,(R Z6994 u104 104),(R u84 Z175 84)⟩,⟨(R Z888 u20 20),(R Z4660 u106 106),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1871,(R Z5372 u96 96),Z1871,Z1871⟩,⟨(R u113 Z2739 113),Z6071,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u24 Z356 24),Z3668,Z7172,(R u24 Z356 24)⟩,⟨(R u87 Z1168 87),(R (R (R Z4850 u38 38) u96 96) u102 102),(R u87 Z1168 87),(R u87 Z1168 87)⟩,⟨Z2145,Z5574,Z2145,Z2145⟩,⟨(R u113 Z2946 113),Z6260,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u15 Z518 15),Z3860,(R Z7423 u94 94),(R u15 Z518 15)⟩,⟨(R (R Z1336 u82 82) u94 94),Z4978,(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,⟨Z2367,(R Z5728 u96 96),Z2367,Z2367⟩,⟨Z3108,Z6567,Z3108,Z3108⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u63 Z3274 63),(R Z6863 u104 104),(R u1 Z36 1)⟩,⟨(R u15 Z727 15),(R Z4396 u106 106),(R Z7722 u94 94),(R u15 Z727 15)⟩,⟨Z1520,(R (R Z5161 u38 38) u102 102),Z1520,Z1520⟩,⟨(R u49 Z2596 49),(R Z5886 u82 82),(R u49 Z2596 49),(R u49 Z2596 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3525,(R Z7049 u82 82),(R u1 Z213 1)⟩,⟨(R u84 Z1006 84),Z4735,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z1977,(R Z5400 u106 106),Z1977,Z1977⟩,⟨Z2790,Z6120,Z2790,Z2790⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z3703,(R (R Z7227 u82 82) u94 94),(R (R Z404 u88 88) u104 104)⟩,⟨Z1235,(R Z4876 u106 106),Z1235,Z1235⟩,⟨(R u108 Z2219 108),(R (R Z5619 u38 38) u102 102),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z2986,(R Z6407 u94 94),Z2986,Z2986⟩⟩,⟨⟨Z567,Z3886,(R Z7571 u104 104),Z567⟩,⟨Z1381,(R Z5009 u96 96),Z1381,Z1381⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z5752 u96 96),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3151 127),Z6607,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3327,(R Z6901 u82 82),(R Z87 u82 82)⟩,⟨(R u79 Z751 79),(R (R (R Z4517 u38 38) u96 96) u102 102),Z7758,(R u79 Z751 79)⟩,⟨Z1712,Z5327,Z1712,Z1712⟩,⟨(R Z2668 u36 36),Z5984,(R Z2668 u36 36),(R Z2668 u36 36)⟩⟩,⟨⟨(R Z271 u38 38),Z3578,Z7112,(R Z271 u38 38)⟩,⟨(R u87 Z1063 87),Z4765,(R u87 Z1063 87),(R u87 Z1063 87)⟩,⟨Z2038,Z5517,Z2038,Z2038⟩,⟨(R u127 Z2834 127),Z6163,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z459,Z3758,(R (R Z7250 u82 82) u104 104),Z459⟩,⟨Z1286,Z4899,Z1286,Z1286⟩,⟨Z2300,(R (R Z5656 u96 96) u106 106),Z2300,Z2300⟩,⟨(R Z3016 u106 106),(R Z6468 u104 104),(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨(R u108 Z606 108),Z4032,(R Z7641 u94 94),(R u108 Z606 108)⟩,⟨Z1410,(R Z5038 u106 106),Z1410,Z1410⟩,⟨(R u108 Z2492 108),(R (R Z5804 u38 38) u102 102),(R u108 Z2492 108),(R u108 Z2492 108)⟩,⟨Z3197,Z6663,Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3418,Z6940,(R u65 Z127 65)⟩,⟨(R u79 Z786 79),(R (R Z4610 u38 38) u102 102),(R Z7800 u104 104),(R u79 Z786 79)⟩,⟨(R u100 Z1798 100),Z5349,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u84 Z2691 84),Z6024,(R u84 Z2691 84),(R u84 Z2691 84)⟩⟩,⟨⟨Z300,Z3632,Z7134,Z300⟩,⟨(R u24 Z1090 24),(R Z4815 u96 96),(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨Z2107,(R Z5540 u96 96),Z2107,Z2107⟩,⟨Z2896,(R (R Z6208 u82 82) u104 104),Z2896,Z2896⟩⟩,⟨⟨Z486,Z3805,(R Z7287 u82 82),Z486⟩,⟨Z1303,(R Z4945 u106 106),Z1303,Z1303⟩,⟨Z2341,Z5693,Z2341,Z2341⟩,⟨Z3068,(R Z6527 u94 94),Z3068,Z3068⟩⟩,⟨⟨(R u79 Z658 79),Z4112,(R Z7670 u104 104),(R u79 Z658 79)⟩,⟨Z1457,Z5082,Z1457,Z1457⟩,⟨(R u113 Z2528 113),(R Z5820 u106 106),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R Z3228 u94 94),(R Z6714 u82 82),(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u127 Z3260 127),(R Z6822 u104 104),(R u65 Z21 65)⟩,⟨Z706,Z4284,(R (R Z7705 u94 94) u104 104),Z706⟩,⟨Z1508,Z5137,Z1508,Z1508⟩,⟨(R u49 Z2549 49),(R Z5850 u106 106),(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨(R u84 Z181 84),Z3493,(R Z7018 u104 104),(R u84 Z181 84)⟩,⟨(R (R Z939 u20 20) u23 23),Z4680,(R (R Z939 u20 20) u23 23),(R (R Z939 u20 20) u23 23)⟩,⟨(R Z1892 u38 38),(R (R Z5385 u38 38) u102 102),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z2750,Z6080,Z2750,Z2750⟩⟩,⟨⟨(R u24 Z365 24),Z3683,(R (R Z7191 u82 82) u94 94),(R u24 Z365 24)⟩,⟨(R (R (R u87 Z1177 87) u88 88) u95 95),(R Z4855 u96 96),(R (R (R u87 Z1177 87) u88 88) u95 95),(R (R (R u87 Z1177 87) u88 88) u95 95)⟩,⟨Z2155,Z5581,Z2155,Z2155⟩,⟨(R u113 Z2955 113),Z6280,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u15 Z530 15),Z3866,(R Z7435 u94 94),(R u15 Z530 15)⟩,⟨(R (R Z1340 u82 82) u94 94),Z4988,(R (R Z1340 u82 82) u94 94),(R (R Z1340 u82 82) u94 94)⟩,⟨(R Z2373 u38 38),(R (R Z5734 u96 96) u106 106),(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨Z3112,(R Z6576 u104 104),Z3112,Z3112⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u127 Z3295 127),(R Z6868 u104 104),(R u1 Z40 1)⟩,⟨(R u15 Z732 15),Z4412,(R Z7732 u94 94),(R u15 Z732 15)⟩,⟨(R u24 Z1617 24),Z5166,(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u113 Z2621 113),Z5922,(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3547,(R Z7061 u104 104),(R u65 Z227 65)⟩,⟨(R (R u84 (R Z1019 u82 82) 84) u88 88),Z4743,(R (R u84 (R Z1019 u82 82) 84) u88 88),(R (R u84 (R Z1019 u82 82) 84) u88 88)⟩,⟨Z1984,Z5406,Z1984,Z1984⟩,⟨(R Z2800 u102 102),Z6132,(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨(R u1 Z415 1),Z3713,(R Z7234 u82 82),(R u1 Z415 1)⟩,⟨Z1262,Z4881,Z1262,Z1262⟩,⟨Z2241,(R (R Z5623 u38 38) u102 102),Z2241,Z2241⟩,⟨Z2991,Z6416,Z2991,Z2991⟩⟩,⟨⟨(R Z587 u44 44),Z3987,(R Z7587 u94 94),(R Z587 u44 44)⟩,⟨(R Z1390 u95 95),(R (R (R Z5022 u38 38) u102 102) u106 106),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z5792 u38 38) u102 102),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3162 127),Z6619,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3353,(R Z6907 u82 82),(R u1 Z91 1)⟩,⟨Z758,(R Z4524 u96 96),Z7768,Z758⟩,⟨(R Z1736 u36 36),(R Z5333 u106 106),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R (R Z2673 u20 20) u36 36),Z5992,(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩⟩,⟨⟨Z276,Z3591,Z7117,Z276⟩,⟨(R u24 Z1077 24),Z4787,(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨(R (R Z2051 u36 36) u38 38),(R (R Z5523 u38 38) u102 102),(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨(R u127 Z2846 127),(R Z6176 u82 82),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z470,Z3762,(R Z7255 u82 82),Z470⟩,⟨Z1290,Z4909,Z1290,Z1290⟩,⟨Z2304,(R Z5662 u96 96),Z2304,Z2304⟩,⟨(R u63 Z3025 63),Z6487,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z612,Z4058,Z7646,Z612⟩,⟨Z1423,Z5047,Z1423,Z1423⟩,⟨(R u49 Z2509 49),(R (R Z5808 u38 38) u102 102),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3201,Z6669,Z3201,Z3201⟩⟩⟩,⟨⟨⟨Z139,Z3434,Z6973,Z139⟩,⟨(R u79 Z793 79),(R (R Z4620 u38 38) u102 102),Z7807,(R u79 Z793 79)⟩,⟨Z1817,(R (R Z5354 u38 38) u102 102),Z1817,Z1817⟩,⟨(R u49 Z2701 49),Z6032,(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R u15 Z315 15),Z3639,Z7144,(R u15 Z315 15)⟩,⟨Z1094,Z4822,Z1094,Z1094⟩,⟨Z2122,(R (R Z5553 u38 38) u102 102),Z2122,Z2122⟩,⟨(R (R Z2909 u88 88) u104 104),(R Z6220 u82 82),(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨Z497,Z3816,(R Z7292 u82 82),Z497⟩,⟨Z1307,Z4949,Z1307,Z1307⟩,⟨Z2345,Z5706,Z2345,Z2345⟩,⟨Z3086,Z6536,Z3086,Z3086⟩⟩,⟨⟨Z671,(R Z4147 u96 96),Z7676,Z671⟩,⟨Z1471,Z5087,Z1471,Z1471⟩,⟨(R u113 Z2532 113),Z5824,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3235 63),Z6727,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u63 Z3242 63),Z6742,(R u1 Z5 1)⟩,⟨Z688,Z4176,(R Z7688 u94 94),Z688⟩,⟨(R (R Z1495 u94 94) u95 95),Z5111,(R (R Z1495 u94 94) u95 95),(R (R Z1495 u94 94) u95 95)⟩,⟨(R u113 Z2537 113),Z5834,(R u113 Z2537 113),(R u113 Z2537 113)⟩⟩,⟨⟨(R (R Z164 u20 20) u36 36),Z3454,(R Z6982 u94 94),(R (R Z164 u20 20) u36 36)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4636,(R Z7827 u104 104),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u108 (R u100 Z1853 100) 108),(R Z5365 u96 96),(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,⟨(R u49 Z2719 49),Z6052,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u79 Z335 79),Z3647,(R Z7155 u104 104),(R u79 Z335 79)⟩,⟨(R (R (R Z1123 u82 82) u88 88) u94 94),(R Z4831 u106 106),(R (R (R Z1123 u82 82) u88 88) u94 94),(R (R (R Z1123 u82 82) u88 88) u94 94)⟩,⟨(R Z2133 u106 106),(R (R Z5558 u38 38) u102 102),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u49 Z2920 49),(R Z6231 u82 82),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R Z508 u106 106),Z3842,(R Z7355 u104 104),(R Z508 u106 106)⟩,⟨Z1312,(R (R Z4970 u38 38) u102 102),Z1312,Z1312⟩,⟨Z2352,(R (R (R Z5720 u38 38) u96 96) u102 102),Z2352,Z2352⟩,⟨(R Z3096 u44 44),Z6548,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u63 Z3267 63),(R Z6836 u94 94),(R u65 Z27 65)⟩,⟨(R Z718 u94 94),Z4305,(R (R Z7712 u94 94) u104 104),(R Z718 u94 94)⟩,⟨Z1513,(R Z5145 u96 96),Z1513,Z1513⟩,⟨(R u113 Z2570 113),Z5856,(R u113 Z2570 113),(R u113 Z2570 113)⟩⟩,⟨⟨(R u100 (R u84 Z187 84) 100),Z3501,Z7034,(R u100 (R u84 Z187 84) 100)⟩,⟨(R u87 (R u84 Z950 84) 87),Z4708,(R u87 (R u84 Z950 84) 87),(R u87 (R u84 Z950 84) 87)⟩,⟨Z1911,(R Z5390 u106 106),Z1911,Z1911⟩,⟨(R Z2776 u38 38),Z6095,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨Z375,Z3691,(R Z7196 u82 82),Z375⟩,⟨(R u24 Z1197 24),(R (R (R Z4869 u38 38) u102 102) u106 106),(R u24 Z1197 24),(R u24 Z1197 24)⟩,⟨Z2203,(R Z5600 u96 96),Z2203,Z2203⟩,⟨Z2968,Z6316,Z2968,Z2968⟩⟩,⟨⟨(R u79 Z550 79),Z3878,(R Z7446 u104 104),(R u79 Z550 79)⟩,⟨Z1363,Z4997,Z1363,Z1363⟩,⟨(R (R Z2395 u102 102) u106 106),(R Z5740 u96 96),(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,⟨Z3119,Z6591,Z3119,Z3119⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3318,Z6881,(R u1 Z45 1)⟩,⟨(R u79 Z742 79),Z4460,Z7747,(R u79 Z742 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5176 u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2634 113),Z5959,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3559,Z7095,(R u65 Z239 65)⟩,⟨(R Z1046 u23 23),Z4752,(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨Z2003,Z5415,Z2003,Z2003⟩,⟨(R Z2805 u102 102),(R Z6144 u104 104),(R Z2805 u102 102),(R Z2805 u102 102)⟩⟩,⟨⟨(R u65 Z441 65),Z3733,(R (R Z7240 u82 82) u94 94),(R u65 Z441 65)⟩,⟨Z1271,(R Z4887 u106 106),Z1271,Z1271⟩,⟨(R u108 (R u100 Z2277 100) 108),Z5638,(R u108 (R u100 Z2277 100) 108),(R u108 (R u100 Z2277 100) 108)⟩,⟨Z3004,Z6440,Z3004,Z3004⟩⟩,⟨⟨Z593,(R Z4007 u96 96),(R Z7617 u104 104),Z593⟩,⟨Z1397,(R (R Z5027 u38 38) u102 102),Z1397,Z1397⟩,⟨Z2468,(R (R (R Z5797 u38 38) u102 102) u106 106),Z2468,Z2468⟩,⟨Z3177,(R Z6632 u104 104),Z3177,Z3177⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3376,(R Z6914 u82 82),(R u1 Z103 1)⟩,⟨(R u15 Z763 15),(R (R Z4592 u38 38) u102 102),(R Z7780 u104 104),(R u15 Z763 15)⟩,⟨Z1783,Z5340,Z1783,Z1783⟩,⟨(R u100 (R u84 Z2683 84) 100),Z6007,(R u100 (R u84 Z2683 84) 100),(R u100 (R u84 Z2683 84) 100)⟩⟩,⟨⟨Z290,Z3614,(R Z7124 u94 94),Z290⟩,⟨Z1082,Z4793,Z1082,Z1082⟩,⟨Z2083,(R (R (R Z5533 u38 38) u96 96) u102 102),Z2083,Z2083⟩,⟨Z2859,(R (R Z6192 u82 82) u94 94),Z2859,Z2859⟩⟩,⟨⟨Z475,Z3769,(R (R Z7272 u82 82) u104 104),Z475⟩,⟨Z1296,Z4918,Z1296,Z1296⟩,⟨Z2319,(R (R Z5678 u38 38) u102 102),Z2319,Z2319⟩,⟨(R u127 Z3049 127),(R Z6500 u94 94),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z643,(R (R Z4088 u38 38) u102 102),Z7657,Z643⟩,⟨(R u84 Z1434 84),Z5055,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u49 Z2517 49),(R (R Z5813 u38 38) u102 102),(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨Z3215,Z6696,Z3215,Z3215⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u127 Z3250 127),(R (R Z6753 u82 82) u94 94),(R u1 Z9 1)⟩,⟨Z692,Z4264,(R Z7693 u94 94),Z692⟩,⟨Z1501,(R (R Z5118 u38 38) u102 102),Z1501,Z1501⟩,⟨(R u49 Z2542 49),(R Z5840 u106 106),(R u49 Z2542 49),(R u49 Z2542 49)⟩⟩,⟨⟨Z172,Z3462,(R Z6989 u94 94),Z172⟩,⟨(R Z885 u20 20),(R Z4652 u106 106),Z7839,(R Z885 u20 20)⟩,⟨(R u100 Z1860 100),(R Z5369 u96 96),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u113 Z2732 113),Z6064,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u79 Z344 79),Z3663,Z7162,(R u79 Z344 79)⟩,⟨(R (R Z1127 u82 82) u94 94),(R (R Z4840 u38 38) u102 102),(R (R Z1127 u82 82) u94 94),(R (R Z1127 u82 82) u94 94)⟩,⟨Z2142,(R Z5569 u106 106),Z2142,Z2142⟩,⟨(R u49 Z2932 49),Z6248,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z512,Z3854,(R Z7379 u104 104),Z512⟩,⟨Z1324,Z4975,Z1324,Z1324⟩,⟨Z2360,(R (R (R Z5724 u38 38) u96 96) u102 102),Z2360,Z2360⟩,⟨Z3101,Z6560,Z3101,Z3101⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u63 Z3271 63),Z6844,(R u65 Z32 65)⟩,⟨(R Z722 u94 94),Z4312,(R (R Z7717 u94 94) u104 104),(R Z722 u94 94)⟩,⟨Z1517,(R (R (R Z5158 u38 38) u102 102) u106 106),Z1517,Z1517⟩,⟨(R Z2593 u82 82),Z5869,(R Z2593 u82 82),(R Z2593 u82 82)⟩⟩,⟨⟨(R u1 Z201 1),Z3517,(R Z7043 u82 82),(R u1 Z201 1)⟩,⟨(R u87 Z961 87),Z4720,(R u87 Z961 87),(R u87 Z961 87)⟩,⟨(R Z1920 u102 102),Z5395,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2781,(R Z6104 u82 82),Z2781,Z2781⟩⟩,⟨⟨(R Z401 u104 104),Z3697,(R (R Z7216 u82 82) u94 94),(R Z401 u104 104)⟩,⟨(R u24 (R (R Z1204 u20 20) u23 23) 24),(R (R Z4873 u38 38) u102 102),(R u24 (R (R Z1204 u20 20) u23 23) 24),(R u24 (R (R Z1204 u20 20) u23 23) 24)⟩,⟨(R Z2212 u44 44),(R Z5606 u96 96),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z2980,Z6343,Z2980,Z2980⟩⟩,⟨⟨(R u79 Z557 79),Z3882,(R Z7472 u104 104),(R u79 Z557 79)⟩,⟨Z1370,(R (R Z5005 u96 96) u106 106),Z1370,Z1370⟩,⟨(R (R Z2399 u102 102) u106 106),(R Z5749 u96 96),(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨(R u63 Z3128 63),Z6599,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3324,Z6895,(R u65 Z66 65)⟩,⟨(R u79 Z747 79),Z4492,(R Z7753 u104 104),(R u79 Z747 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5190,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2647,Z5968,Z2647,Z2647⟩⟩,⟨⟨Z268,Z3572,(R Z7107 u94 94),Z268⟩,⟨(R u87 Z1053 87),(R (R Z4759 u38 38) u102 102),(R u87 Z1053 87),(R u87 Z1053 87)⟩,⟨(R Z2027 u104 104),(R (R Z5512 u38 38) u102 102),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u63 Z2814 63),Z6156,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u65 Z450 65),Z3741,(R (R Z7245 u82 82) u94 94),(R u65 Z450 65)⟩,⟨Z1282,Z4895,Z1282,Z1282⟩,⟨(R u108 (R u100 Z2288 100) 108),Z5648,(R u108 (R u100 Z2288 100) 108),(R u108 (R u100 Z2288 100) 108)⟩,⟨Z3013,Z6456,Z3013,Z3013⟩⟩,⟨⟨Z602,Z4020,(R Z7637 u94 94),Z602⟩,⟨Z1404,Z5032,Z1404,Z1404⟩,⟨(R Z2477 u44 44),(R (R (R Z5801 u38 38) u102 102) u106 106),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3194,(R Z6652 u104 104),Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3395,(R Z6935 u94 94),(R u65 Z117 65)⟩,⟨(R u15 Z767 15),(R (R Z4604 u38 38) u102 102),Z7791,(R u15 Z767 15)⟩,⟨(R Z1789 u36 36),(R Z5345 u106 106),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u84 Z2688 84),Z6019,(R u84 Z2688 84),(R u84 Z2688 84)⟩⟩,⟨⟨(R Z297 u102 102),Z3618,(R Z7130 u104 104),(R Z297 u102 102)⟩,⟨(R u24 Z1087 24),Z4798,(R u24 Z1087 24),(R u24 Z1087 24)⟩,⟨Z2095,(R Z5537 u96 96),Z2095,Z2095⟩,⟨(R u24 Z2878 24),(R Z6200 u82 82),(R u24 Z2878 24),(R u24 Z2878 24)⟩⟩,⟨⟨Z483,Z3794,(R (R Z7277 u82 82) u104 104),Z483⟩,⟨Z1300,(R Z4941 u96 96),Z1300,Z1300⟩,⟨Z2331,(R Z5690 u106 106),Z2331,Z2331⟩,⟨(R u127 Z3061 127),(R Z6512 u94 94),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4100,Z7664,(R u79 Z648 79)⟩,⟨Z1447,(R (R Z5079 u38 38) u102 102),Z1447,Z1447⟩,⟨(R u113 Z2525 113),(R Z5817 u106 106),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R Z3225 u94 94),Z6707,(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u127 Z3255 127),(R Z6782 u94 94),(R u1 Z18 1)⟩,⟨Z697,(R Z4272 u96 96),(R Z7701 u94 94),Z697⟩,⟨Z1505,Z5134,Z1505,Z1505⟩,⟨(R u49 Z2546 49),(R Z5847 u106 106),(R u49 Z2546 49),(R u49 Z2546 49)⟩⟩,⟨⟨(R u100 (R u84 Z177 84) 100),Z3488,Z6995,(R u100 (R u84 Z177 84) 100)⟩,⟨Z889,(R Z4664 u106 106),Z889,Z889⟩,⟨Z1885,(R (R Z5382 u38 38) u102 102),Z1885,Z1885⟩,⟨(R u113 Z2743 113),Z6072,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u24 Z359 24),Z3670,(R (R Z7177 u82 82) u94 94),(R u24 Z359 24)⟩,⟨(R u87 Z1171 87),(R Z4851 u96 96),(R u87 Z1171 87),(R u87 Z1171 87)⟩,⟨Z2146,Z5577,Z2146,Z2146⟩,⟨(R u113 Z2947 113),Z6264,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u15 Z519 15),Z3861,(R Z7427 u104 104),(R u15 Z519 15)⟩,⟨(R Z1337 u94 94),(R Z4980 u96 96),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R Z2369 u38 38),(R Z5729 u96 96),(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R u108 Z3109 108),Z6568,(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u127 Z3291 127),(R Z6865 u104 104),(R u1 Z37 1)⟩,⟨(R u15 Z728 15),Z4400,(R Z7727 u94 94),(R u15 Z728 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5162 u38 38) u102 102),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2597 49),Z5890,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3531,(R Z7051 u82 82),(R u65 Z221 65)⟩,⟨(R u84 Z1016 84),Z4737,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1978,(R Z5401 u106 106),Z1978,Z1978⟩,⟨Z2792,Z6124,Z2792,Z2792⟩⟩,⟨⟨Z406,Z3706,(R Z7228 u82 82),Z406⟩,⟨Z1236,Z4877,Z1236,Z1236⟩,⟨(R u108 Z2223 108),(R (R Z5620 u38 38) u102 102),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z2987,(R Z6408 u94 94),Z2987,Z2987⟩⟩,⟨⟨Z576,(R (R Z3938 u38 38) u102 102),Z7577,Z576⟩,⟨Z1382,(R Z5010 u96 96),Z1382,Z1382⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R (R Z5789 u38 38) u102 102) u106 106),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3152 127),Z6608,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩⟩,⟨⟨⟨Z88,Z3328,(R Z6902 u82 82),Z88⟩,⟨(R u79 Z753 79),(R (R (R Z4518 u38 38) u96 96) u102 102),Z7765,(R u79 Z753 79)⟩,⟨(R (R Z1733 u36 36) u38 38),Z5328,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R (R Z2670 u20 20) u36 36),(R Z5987 u94 94),(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩⟩,⟨⟨(R Z272 u38 38),Z3579,Z7114,(R Z272 u38 38)⟩,⟨(R u87 Z1064 87),Z4767,(R u87 Z1064 87),(R u87 Z1064 87)⟩,⟨Z2039,Z5518,Z2039,Z2039⟩,⟨(R u127 Z2837 127),Z6164,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z460,Z3759,(R Z7251 u82 82),Z460⟩,⟨Z1287,Z4901,Z1287,Z1287⟩,⟨Z2301,(R Z5659 u96 96),Z2301,Z2301⟩,⟨(R Z3017 u106 106),Z6472,(R Z3017 u106 106),(R Z3017 u106 106)⟩⟩,⟨⟨(R u108 Z607 108),Z4036,(R Z7642 u94 94),(R u108 Z607 108)⟩,⟨Z1413,(R Z5039 u106 106),Z1413,Z1413⟩,⟨(R u108 Z2493 108),(R (R Z5805 u38 38) u102 102),(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨Z3198,Z6664,Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3420,Z6945,(R u65 Z128 65)⟩,⟨(R u79 Z788 79),(R (R Z4612 u38 38) u102 102),(R Z7801 u104 104),(R u79 Z788 79)⟩,⟨(R u100 Z1799 100),Z5350,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u100 (R u84 Z2692 84) 100),Z6027,(R u100 (R u84 Z2692 84) 100),(R u100 (R u84 Z2692 84) 100)⟩⟩,⟨⟨(R u15 Z302 15),Z3633,Z7136,(R u15 Z302 15)⟩,⟨(R u24 Z1091 24),(R (R Z4817 u38 38) u102 102),(R u24 Z1091 24),(R u24 Z1091 24)⟩,⟨Z2108,(R Z5541 u96 96),Z2108,Z2108⟩,⟨(R Z2906 u104 104),(R Z6211 u82 82),(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨Z488,Z3810,(R Z7289 u82 82),Z488⟩,⟨Z1304,Z4946,Z1304,Z1304⟩,⟨Z2342,Z5694,Z2342,Z2342⟩,⟨Z3071,(R Z6528 u94 94),Z3071,Z3071⟩⟩,⟨⟨(R u79 Z659 79),Z4120,(R Z7671 u104 104),(R u79 Z659 79)⟩,⟨Z1468,Z5084,Z1468,Z1468⟩,⟨(R u113 Z2529 113),(R Z5821 u106 106),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R Z3229 u94 94),Z6719,(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u127 (R Z3263 u95 95) 127),Z6827,(R u65 Z23 65)⟩,⟨Z708,Z4292,(R Z7708 u94 94),Z708⟩,⟨Z1509,(R (R (R Z5139 u38 38) u96 96) u102 102),Z1509,Z1509⟩,⟨(R u49 Z2550 49),(R Z5851 u106 106),(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨(R u100 (R u84 Z183 84) 100),Z3495,(R Z7020 u104 104),(R u100 (R u84 Z183 84) 100)⟩,⟨(R (R Z940 u20 20) u23 23),Z4684,(R (R Z940 u20 20) u23 23),(R (R Z940 u20 20) u23 23)⟩,⟨(R Z1893 u38 38),(R (R Z5386 u38 38) u102 102),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2753,Z6087,Z2753,Z2753⟩⟩,⟨⟨Z366,Z3684,(R Z7192 u82 82),Z366⟩,⟨(R (R (R u87 Z1179 87) u88 88) u95 95),(R Z4856 u96 96),(R (R (R u87 Z1179 87) u88 88) u95 95),(R (R (R u87 Z1179 87) u88 88) u95 95)⟩,⟨Z2156,Z5583,Z2156,Z2156⟩,⟨(R u113 Z2956 113),Z6288,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u15 Z531 15),Z3868,(R Z7436 u94 94),(R u15 Z531 15)⟩,⟨Z1341,Z4989,Z1341,Z1341⟩,⟨Z2377,(R (R Z5735 u96 96) u106 106),Z2377,Z2377⟩,⟨(R u108 Z3113 108),Z6579,(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u127 Z3296 127),Z6870,(R u1 Z41 1)⟩,⟨(R u15 Z734 15),(R Z4428 u96 96),(R Z7734 u104 104),(R u15 Z734 15)⟩,⟨(R u24 Z1620 24),Z5168,(R u24 Z1620 24),(R u24 Z1620 24)⟩,⟨(R u113 Z2622 113),Z5930,(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3551,Z7062,(R u65 Z232 65)⟩,⟨(R u84 (R Z1020 u82 82) 84),(R Z4744 u106 106),(R u84 (R Z1020 u82 82) 84),(R u84 (R Z1020 u82 82) 84)⟩,⟨Z1989,Z5407,Z1989,Z1989⟩,⟨Z2801,Z6135,Z2801,Z2801⟩⟩,⟨⟨(R u1 Z426 1),Z3716,(R Z7235 u82 82),(R u1 Z426 1)⟩,⟨Z1264,(R Z4883 u106 106),Z1264,Z1264⟩,⟨(R u108 (R u100 Z2273 100) 108),(R (R Z5624 u38 38) u102 102),(R u108 (R u100 Z2273 100) 108),(R u108 (R u100 Z2273 100) 108)⟩,⟨Z2992,Z6420,Z2992,Z2992⟩⟩,⟨⟨(R Z588 u44 44),Z3988,Z7596,(R Z588 u44 44)⟩,⟨(R Z1392 u95 95),(R (R Z5023 u38 38) u102 102),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z5793 u38 38) u102 102),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3163 127),Z6620,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3355,(R Z6908 u82 82),(R u1 Z92 1)⟩,⟨(R u15 Z759 15),(R Z4532 u96 96),(R Z7769 u104 104),(R u15 Z759 15)⟩,⟨(R Z1737 u38 38),Z5334,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u100 Z2679 100),Z5995,(R u100 Z2679 100),(R u100 Z2679 100)⟩⟩,⟨⟨Z281,Z3593,(R Z7118 u94 94),Z281⟩,⟨(R u24 Z1078 24),(R Z4788 u96 96),(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨(R (R Z2052 u36 36) u38 38),(R Z5525 u106 106),(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R u127 (R u87 Z2847 87) 127),(R Z6184 u82 82),(R u127 (R u87 Z2847 87) 127),(R u127 (R u87 Z2847 87) 127)⟩⟩,⟨⟨Z471,Z3763,(R Z7256 u82 82),Z471⟩,⟨Z1292,(R Z4910 u96 96),Z1292,Z1292⟩,⟨Z2312,(R (R (R Z5673 u38 38) u102 102) u106 106),Z2312,Z2312⟩,⟨(R u63 Z3031 63),Z6488,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨Z618,Z4060,Z7648,Z618⟩,⟨Z1424,Z5050,Z1424,Z1424⟩,⟨(R u49 Z2510 49),(R (R Z5809 u38 38) u102 102),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3208,Z6672,Z3208,Z3208⟩⟩⟩,⟨⟨⟨Z141,Z3437,Z6974,Z141⟩,⟨(R Z810 u96 96),(R Z4621 u106 106),Z7814,(R Z810 u96 96)⟩,⟨(R u108 (R u100 Z1846 100) 108),Z5360,(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,⟨(R u49 Z2706 49),(R Z6035 u82 82),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u15 Z318 15),Z3641,(R Z7145 u104 104),(R u15 Z318 15)⟩,⟨Z1095,Z4823,Z1095,Z1095⟩,⟨Z2125,(R (R Z5554 u38 38) u102 102),Z2125,Z2125⟩,⟨(R (R Z2910 u88 88) u104 104),(R Z6223 u82 82),(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩⟩,⟨⟨Z499,Z3817,(R Z7296 u94 94),Z499⟩,⟨Z1308,Z4950,Z1308,Z1308⟩,⟨Z2347,Z5707,Z2347,Z2347⟩,⟨(R Z3092 u44 44),Z6539,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨Z677,(R (R Z4156 u38 38) u102 102),Z7677,Z677⟩,⟨Z1473,Z5103,Z1473,Z1473⟩,⟨(R u113 Z2533 113),Z5826,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3237 63),(R Z6731 u82 82),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u63 Z3247 63),Z6747,(R u1 Z6 1)⟩,⟨Z689,Z4188,(R Z7689 u94 94),Z689⟩,⟨(R (R Z1496 u94 94) u95 95),Z5112,(R (R Z1496 u94 94) u95 95),(R (R Z1496 u94 94) u95 95)⟩,⟨(R u113 Z2538 113),Z5835,(R u113 Z2538 113),(R u113 Z2538 113)⟩⟩,⟨⟨(R (R Z165 u20 20) u36 36),Z3456,(R (R Z6985 u94 94) u104 104),(R (R Z165 u20 20) u36 36)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4637,(R Z7829 u104 104),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u100 Z1854 100),(R (R Z5366 u96 96) u106 106),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨Z2724,Z6056,Z2724,Z2724⟩⟩,⟨⟨(R u87 (R u79 Z340 79) 87),Z3649,(R Z7157 u104 104),(R u87 (R u79 Z340 79) 87)⟩,⟨(R (R (R Z1124 u82 82) u88 88) u94 94),Z4835,(R (R (R Z1124 u82 82) u88 88) u94 94),(R (R (R Z1124 u82 82) u88 88) u94 94)⟩,⟨(R Z2134 u106 106),Z5563,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u49 Z2921 49),(R Z6232 u82 82),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R Z509 u106 106),Z3843,Z7356,(R Z509 u106 106)⟩,⟨Z1314,(R Z4972 u106 106),Z1314,Z1314⟩,⟨Z2354,(R (R (R Z5721 u38 38) u96 96) u102 102),Z2354,Z2354⟩,⟨(R Z3097 u44 44),Z6555,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u63 Z3268 63),(R Z6837 u94 94),(R u65 Z28 65)⟩,⟨Z719,Z4306,(R (R Z7714 u94 94) u104 104),Z719⟩,⟨Z1514,(R Z5146 u96 96),Z1514,Z1514⟩,⟨(R u113 Z2572 113),Z5857,(R u113 Z2572 113),(R u113 Z2572 113)⟩⟩,⟨⟨Z194,Z3503,(R Z7040 u82 82),Z194⟩,⟨(R u84 Z951 84),Z4710,(R u84 Z951 84),(R u84 Z951 84)⟩,⟨Z1912,Z5391,Z1912,Z1912⟩,⟨(R Z2777 u38 38),Z6096,(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨Z380,Z3692,(R Z7200 u82 82),Z380⟩,⟨(R u24 Z1198 24),(R (R Z4870 u38 38) u102 102),(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨Z2204,(R (R Z5601 u96 96) u106 106),Z2204,Z2204⟩,⟨Z2977,Z6336,Z2977,Z2977⟩⟩,⟨⟨(R u79 Z551 79),Z3879,(R Z7468 u104 104),(R u79 Z551 79)⟩,⟨Z1364,Z5001,Z1364,Z1364⟩,⟨(R (R Z2396 u102 102) u106 106),(R Z5744 u96 96),(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,⟨Z3124,Z6592,Z3124,Z3124⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3319,(R Z6884 u82 82),(R u65 Z62 65)⟩,⟨(R u79 Z743 79),Z4468,(R Z7748 u104 104),(R u79 Z743 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5177 u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2635 113),Z5960,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨Z247,Z3561,(R Z7096 u94 94),Z247⟩,⟨Z1048,Z4754,Z1048,Z1048⟩,⟨Z2016,Z5416,Z2016,Z2016⟩,⟨Z2806,Z6147,Z2806,Z2806⟩⟩,⟨⟨(R u65 Z446 65),Z3735,(R (R (R Z7241 u82 82) u94 94) u104 104),(R u65 Z446 65)⟩,⟨Z1273,(R Z4888 u106 106),Z1273,Z1273⟩,⟨(R u108 Z2278 108),Z5640,(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨Z3006,Z6448,Z3006,Z3006⟩⟩,⟨⟨Z594,(R Z4008 u96 96),(R Z7633 u94 94),Z594⟩,⟨Z1398,(R (R Z5028 u38 38) u102 102),Z1398,Z1398⟩,⟨Z2469,(R (R (R Z5798 u38 38) u102 102) u106 106),Z2469,Z2469⟩,⟨Z3183,(R Z6640 u104 104),Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3378,(R Z6915 u82 82),(R u1 Z104 1)⟩,⟨(R u15 Z764 15),(R (R (R Z4593 u38 38) u102 102) u106 106),(R Z7781 u104 104),(R u15 Z764 15)⟩,⟨(R Z1786 u36 36),(R Z5341 u96 96),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u100 Z2685 100),Z6008,(R u100 Z2685 100),(R u100 Z2685 100)⟩⟩,⟨⟨Z294,Z3615,(R Z7125 u94 94),Z294⟩,⟨Z1083,Z4795,Z1083,Z1083⟩,⟨Z2084,(R Z5534 u96 96),Z2084,Z2084⟩,⟨Z2871,(R Z6195 u82 82),Z2871,Z2871⟩⟩,⟨⟨Z478,Z3773,(R (R Z7274 u82 82) u104 104),Z478⟩,⟨Z1297,Z4920,Z1297,Z1297⟩,⟨Z2326,(R (R Z5679 u38 38) u102 102),Z2326,Z2326⟩,⟨(R u127 Z3051 127),(R Z6503 u94 94),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4092,(R Z7660 u104 104),(R u79 Z645 79)⟩,⟨(R u84 Z1435 84),Z5074,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u49 Z2518 49),(R (R Z5814 u38 38) u102 102),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3217,Z6700,Z3217,Z3217⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R u127 Z3251 127),(R (R Z6757 u82 82) u104 104),(R u1 Z10 1)⟩,⟨Z693,(R Z4269 u96 96),(R Z7694 u94 94),Z693⟩,⟨Z1502,(R Z5127 u96 96),Z1502,Z1502⟩,⟨(R u49 Z2543 49),(R Z5843 u106 106),(R u49 Z2543 49),(R u49 Z2543 49)⟩⟩,⟨⟨(R u84 Z173 84),Z3463,(R Z6990 u94 94),(R u84 Z173 84)⟩,⟨(R Z886 u20 20),(R Z4656 u106 106),Z7841,(R Z886 u20 20)⟩,⟨(R u108 (R u100 Z1864 100) 108),(R Z5370 u96 96),(R u108 (R u100 Z1864 100) 108),(R u108 (R u100 Z1864 100) 108)⟩,⟨(R u113 Z2733 113),Z6067,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u87 (R u79 Z346 79) 87),Z3665,Z7169,(R u87 (R u79 Z346 79) 87)⟩,⟨(R (R (R Z1128 u82 82) u88 88) u94 94),(R Z4842 u106 106),(R (R (R Z1128 u82 82) u88 88) u94 94),(R (R (R Z1128 u82 82) u88 88) u94 94)⟩,⟨Z2143,(R Z5571 u106 106),Z2143,Z2143⟩,⟨(R u113 Z2940 113),(R Z6252 u94 94),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u15 Z513 15),Z3858,(R Z7382 u104 104),(R u15 Z513 15)⟩,⟨Z1330,Z4976,Z1330,Z1330⟩,⟨Z2361,(R (R Z5725 u96 96) u106 106),Z2361,Z2361⟩,⟨(R u108 Z3105 108),Z6563,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u63 Z3272 63),Z6847,(R u65 Z34 65)⟩,⟨(R Z723 u94 94),Z4372,(R Z7719 u94 94),(R Z723 u94 94)⟩,⟨Z1518,(R (R Z5159 u38 38) u102 102),Z1518,Z1518⟩,⟨Z2594,Z5870,Z2594,Z2594⟩⟩,⟨⟨(R u1 Z206 1),Z3521,(R (R Z7046 u82 82) u104 104),(R u1 Z206 1)⟩,⟨(R u84 Z1004 84),Z4724,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R Z1922 u102 102),(R Z5397 u106 106),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2783,Z6108,Z2783,Z2783⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z3699,(R (R Z7220 u82 82) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R u24 (R (R Z1205 u20 20) u23 23) 24),(R (R Z4874 u38 38) u102 102),(R u24 (R (R Z1205 u20 20) u23 23) 24),(R u24 (R (R Z1205 u20 20) u23 23) 24)⟩,⟨(R Z2214 u44 44),(R Z5607 u96 96),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z2981,Z6344,Z2981,Z2981⟩⟩,⟨⟨Z562,Z3883,(R Z7473 u104 104),Z562⟩,⟨Z1371,(R Z5007 u96 96),Z1371,Z1371⟩,⟨(R (R Z2400 u102 102) u106 106),(R Z5750 u96 96),(R (R Z2400 u102 102) u106 106),(R (R Z2400 u102 102) u106 106)⟩,⟨(R u63 Z3138 63),Z6600,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3325,Z6897,(R u65 Z68 65)⟩,⟨(R u79 Z748 79),Z4500,Z7755,(R u79 Z748 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5191,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2652,Z5980,Z2652,Z2652⟩⟩,⟨⟨(R Z269 u38 38),Z3574,Z7108,(R Z269 u38 38)⟩,⟨Z1057,(R Z4761 u106 106),Z1057,Z1057⟩,⟨(R Z2028 u104 104),(R Z5514 u106 106),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u63 Z2820 63),Z6159,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u65 Z452 65),Z3746,(R (R Z7246 u82 82) u94 94),(R u65 Z452 65)⟩,⟨Z1283,Z4897,Z1283,Z1283⟩,⟨(R u108 (R Z2291 u106 106) 108),Z5650,(R u108 (R Z2291 u106 106) 108),(R u108 (R Z2291 u106 106) 108)⟩,⟨(R Z3014 u106 106),Z6460,(R Z3014 u106 106),(R Z3014 u106 106)⟩⟩,⟨⟨(R u108 Z604 108),(R Z4024 u106 106),(R Z7639 u94 94),(R u108 Z604 108)⟩,⟨Z1406,(R Z5036 u106 106),Z1406,Z1406⟩,⟨Z2478,(R (R Z5802 u38 38) u102 102),Z2478,Z2478⟩,⟨Z3195,Z6659,Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3412,Z6936,(R u65 Z118 65)⟩,⟨(R u15 Z768 15),(R (R Z4606 u38 38) u102 102),Z7793,(R u15 Z768 15)⟩,⟨(R u100 Z1796 100),Z5346,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u100 (R u84 Z2689 84) 100),Z6020,(R u100 (R u84 Z2689 84) 100),(R u100 (R u84 Z2689 84) 100)⟩⟩,⟨⟨(R Z298 u102 102),Z3619,Z7131,(R Z298 u102 102)⟩,⟨(R u24 Z1088 24),Z4813,(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨Z2096,(R Z5538 u96 96),Z2096,Z2096⟩,⟨Z2880,(R Z6203 u82 82),Z2880,Z2880⟩⟩,⟨⟨Z484,Z3799,(R Z7279 u82 82),Z484⟩,⟨Z1301,(R (R Z4943 u38 38) u102 102),Z1301,Z1301⟩,⟨Z2338,(R Z5691 u106 106),Z2338,Z2338⟩,⟨(R u127 Z3062 127),(R Z6520 u94 94),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4104,(R Z7667 u104 104),(R u79 Z656 79)⟩,⟨Z1452,Z5080,Z1452,Z1452⟩,⟨(R u113 Z2526 113),(R Z5818 u106 106),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R Z3226 u94 94),Z6708,(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u127 Z3257 127),(R Z6811 u104 104),(R u65 Z19 65)⟩,⟨Z702,(R (R Z4280 u38 38) u102 102),(R Z7702 u94 94),Z702⟩,⟨Z1506,Z5135,Z1506,Z1506⟩,⟨(R u49 Z2547 49),(R Z5848 u106 106),(R u49 Z2547 49),(R u49 Z2547 49)⟩⟩,⟨⟨Z178,Z3489,Z6997,Z178⟩,⟨Z917,(R Z4672 u106 106),Z917,Z917⟩,⟨Z1887,(R (R (R Z5383 u38 38) u102 102) u106 106),Z1887,Z1887⟩,⟨(R u113 Z2744 113),(R Z6076 u104 104),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z360,Z3680,(R (R Z7181 u82 82) u104 104),Z360⟩,⟨(R u87 Z1174 87),(R (R Z4852 u96 96) u106 106),(R u87 Z1174 87),(R u87 Z1174 87)⟩,⟨Z2153,Z5578,Z2153,Z2153⟩,⟨(R u113 Z2952 113),(R Z6268 u104 104),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u15 Z525 15),Z3863,Z7431,(R u15 Z525 15)⟩,⟨(R Z1338 u82 82),(R (R Z4982 u38 38) u102 102),(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨(R Z2370 u38 38),(R Z5730 u96 96),(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨Z3110,Z6571,Z3110,Z3110⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u127 Z3292 127),(R Z6866 u104 104),(R u1 Z38 1)⟩,⟨(R u15 Z730 15),Z4401,(R Z7729 u94 94),(R u15 Z730 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5163 u38 38) u102 102),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2598 49),Z5914,(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3545,(R Z7052 u82 82),(R u65 Z225 65)⟩,⟨(R (R u84 (R Z1017 u82 82) 84) u88 88),(R Z4740 u96 96),(R (R u84 (R Z1017 u82 82) 84) u88 88),(R (R u84 (R Z1017 u82 82) 84) u88 88)⟩,⟨Z1980,Z5404,Z1980,Z1980⟩,⟨Z2794,(R Z6128 u94 94),Z2794,Z2794⟩⟩,⟨⟨(R u1 Z411 1),Z3708,(R (R Z7231 u82 82) u104 104),(R u1 Z411 1)⟩,⟨Z1259,Z4878,Z1259,Z1259⟩,⟨(R u108 Z2224 108),(R (R Z5621 u38 38) u102 102),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z2989,Z6411,Z2989,Z2989⟩⟩,⟨⟨Z579,Z3976,(R Z7578 u94 94),Z579⟩,⟨(R Z1388 u95 95),(R Z5011 u96 96),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z5790 u38 38) u102 102),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3153 127),Z6615,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3351,(R Z6905 u82 82),(R u1 Z89 1)⟩,⟨(R u79 Z755 79),(R (R (R Z4519 u38 38) u96 96) u102 102),Z7766,(R u79 Z755 79)⟩,⟨(R (R Z1734 u36 36) u38 38),(R Z5329 u96 96),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R (R Z2671 u20 20) u36 36),(R Z5988 u94 94),(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩⟩,⟨⟨(R Z273 u38 38),Z3585,Z7115,(R Z273 u38 38)⟩,⟨Z1074,Z4785,Z1074,Z1074⟩,⟨Z2040,Z5519,Z2040,Z2040⟩,⟨(R u127 Z2840 127),Z6168,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z463,Z3760,(R Z7253 u82 82),Z463⟩,⟨Z1288,Z4902,Z1288,Z1288⟩,⟨Z2302,(R Z5660 u96 96),Z2302,Z2302⟩,⟨Z3018,Z6480,Z3018,Z3018⟩⟩,⟨⟨(R u108 Z610 108),Z4038,Z7643,(R u108 Z610 108)⟩,⟨(R Z1420 u20 20),(R Z5041 u106 106),(R Z1420 u20 20),(R Z1420 u20 20)⟩,⟨(R u108 Z2499 108),(R (R Z5806 u38 38) u102 102),(R u108 Z2499 108),(R u108 Z2499 108)⟩,⟨Z3199,Z6667,Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3432,(R Z6960 u94 94),(R u65 Z129 65)⟩,⟨(R u79 Z789 79),(R (R Z4615 u38 38) u102 102),(R Z7802 u104 104),(R u79 Z789 79)⟩,⟨(R u100 Z1800 100),Z5351,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u100 (R u84 Z2693 84) 100),Z6028,(R u100 (R u84 Z2693 84) 100),(R u100 (R u84 Z2693 84) 100)⟩⟩,⟨⟨(R u15 Z305 15),Z3635,(R Z7138 u104 104),(R u15 Z305 15)⟩,⟨(R u24 Z1092 24),(R Z4819 u106 106),(R u24 Z1092 24),(R u24 Z1092 24)⟩,⟨Z2109,(R (R Z5551 u38 38) u102 102),Z2109,Z2109⟩,⟨(R Z2907 u88 88),(R Z6212 u82 82),(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨Z491,Z3811,(R Z7290 u82 82),Z491⟩,⟨Z1305,Z4947,Z1305,Z1305⟩,⟨Z2343,Z5703,Z2343,Z2343⟩,⟨Z3073,(R Z6532 u94 94),Z3073,Z3073⟩⟩,⟨⟨(R u79 Z660 79),Z4136,(R Z7672 u104 104),(R u79 Z660 79)⟩,⟨Z1469,Z5085,Z1469,Z1469⟩,⟨(R u113 Z2530 113),(R Z5822 u106 106),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3232 63),(R Z6720 u94 94),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3264,(R Z6829 u94 94),(R u65 Z24 65)⟩,⟨Z710,Z4296,(R Z7709 u94 94),Z710⟩,⟨Z1510,(R Z5140 u96 96),Z1510,Z1510⟩,⟨(R u49 Z2551 49),Z5853,(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨(R u84 Z184 84),Z3496,Z7023,(R u84 Z184 84)⟩,⟨(R Z941 u20 20),Z4692,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R Z1894 u38 38),(R (R Z5387 u38 38) u102 102),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2768,Z6088,Z2768,Z2768⟩⟩,⟨⟨(R u24 Z369 24),Z3686,(R Z7193 u82 82),(R u24 Z369 24)⟩,⟨(R (R (R u87 Z1180 87) u88 88) u95 95),(R Z4857 u96 96),(R (R (R u87 Z1180 87) u88 88) u95 95),(R (R (R u87 Z1180 87) u88 88) u95 95)⟩,⟨(R Z2157 u44 44),Z5585,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u113 Z2958 113),Z6292,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z539 79),Z3873,(R (R Z7437 u94 94) u104 104),(R u79 Z539 79)⟩,⟨Z1343,(R Z4991 u96 96),Z1343,Z1343⟩,⟨Z2378,(R (R Z5736 u96 96) u106 106),Z2378,Z2378⟩,⟨(R u108 Z3114 108),Z6580,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u127 Z3298 127),Z6873,(R u1 Z42 1)⟩,⟨(R u15 Z735 15),(R (R Z4436 u38 38) u102 102),Z7740,(R u15 Z735 15)⟩,⟨Z1629,(R Z5173 u106 106),Z1629,Z1629⟩,⟨(R u113 Z2624 113),Z5942,(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3553,Z7067,(R u65 Z233 65)⟩,⟨(R (R u84 Z1021 84) u88 88),Z4748,(R (R u84 Z1021 84) u88 88),(R (R u84 Z1021 84) u88 88)⟩,⟨Z1998,Z5412,Z1998,Z1998⟩,⟨(R Z2802 u102 102),Z6136,(R Z2802 u102 102),(R Z2802 u102 102)⟩⟩,⟨⟨(R u65 Z434 65),Z3718,(R Z7237 u82 82),(R u65 Z434 65)⟩,⟨Z1265,(R Z4884 u106 106),Z1265,Z1265⟩,⟨(R u108 Z2274 108),(R Z5625 u106 106),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z2995,(R Z6424 u104 104),Z2995,Z2995⟩⟩,⟨⟨(R Z589 u44 44),Z3996,(R Z7598 u104 104),(R Z589 u44 44)⟩,⟨(R Z1393 u95 95),(R (R Z5024 u38 38) u102 102),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z5794 u38 38) u102 102),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3164 127),Z6623,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3357,(R Z6909 u82 82),(R u1 Z100 1)⟩,⟨(R u15 Z760 15),(R Z4542 u96 96),(R Z7776 u104 104),(R u15 Z760 15)⟩,⟨(R (R Z1763 u102 102) u106 106),Z5336,(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R u84 Z2680 84),Z5996,(R u84 Z2680 84),(R u84 Z2680 84)⟩⟩,⟨⟨Z284,Z3595,(R Z7119 u94 94),Z284⟩,⟨(R u24 Z1079 24),(R (R Z4790 u38 38) u102 102),(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨(R (R Z2053 u36 36) u38 38),Z5528,(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R u127 Z2849 127),(R Z6188 u82 82),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z472,Z3764,(R (R Z7258 u82 82) u104 104),Z472⟩,⟨Z1293,(R (R Z4912 u38 38) u102 102),Z1293,Z1293⟩,⟨Z2314,(R (R Z5674 u38 38) u102 102),Z2314,Z2314⟩,⟨(R u63 Z3036 63),Z6492,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u15 Z621 15),Z4068,Z7649,(R u15 Z621 15)⟩,⟨(R u84 Z1428 84),Z5051,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u49 Z2514 49),(R (R Z5810 u38 38) u102 102),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3209,Z6691,Z3209,Z3209⟩⟩⟩,⟨⟨⟨Z146,Z3445,(R Z6975 u104 104),Z146⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4624 u106 106),(R Z7819 u104 104),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u100 Z1847 100),Z5361,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u49 Z2707 49),(R Z6036 u82 82),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u79 Z328 79),Z3642,Z7146,(R u79 Z328 79)⟩,⟨Z1096,Z4825,Z1096,Z1096⟩,⟨Z2128,(R (R Z5555 u38 38) u102 102),Z2128,Z2128⟩,⟨(R (R Z2911 u88 88) u104 104),(R Z6224 u82 82),(R (R Z2911 u88 88) u104 104),(R (R Z2911 u88 88) u104 104)⟩⟩,⟨⟨Z502,Z3823,(R Z7343 u94 94),Z502⟩,⟨Z1309,Z4951,Z1309,Z1309⟩,⟨Z2348,(R (R (R Z5717 u38 38) u96 96) u102 102),Z2348,Z2348⟩,⟨Z3093,Z6540,Z3093,Z3093⟩⟩,⟨⟨Z678,Z4160,Z7682,Z678⟩,⟨Z1490,(R Z5104 u96 96),Z1490,Z1490⟩,⟨(R u113 Z2534 113),Z5827,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3238 63),(R Z6737 u94 94),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37868 ok37868)
