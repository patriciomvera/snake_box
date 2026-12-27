import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s29732 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178821) (lf 57349) (lf 57349)) (node (lf 6509830173) (lf 7822284257551779889168) (lf 6509830173) (lf 6509830173)) (node (lf 100949364644900102929465358) (lf 7822257251347178405932) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7584211023) (lf 13557555274) (lf 7584211023) (lf 7584211023))) (node (node (lf 2885787659) (lf 3309941) (lf 2885787659) (lf 2885787659)) (node (lf 102815948431499) (lf 954858784151683096) (lf 102815948431499) (lf 102815948431499)) (node (lf 5839151175) (lf 9298122879135705120814) (lf 5839151175) (lf 5839151175)) (node (lf 139104664461525) (lf 1099000919389798492) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 88520417976457) (lf 927848736896958504) (lf 88520417976457) (lf 88520417976457)) (node (lf 93696104730989123407855654) (lf 7084324429206577840156) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 16980386013) (lf 8043744292016778559552) (lf 16980386013) (lf 16980386013)) (node (lf 1153060609606975708) (lf 8707691946493453205524) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 3959644179) (lf 119859854639194) (lf 3959644179) (lf 3959644179)) (node (lf 11806492703664705601592) (lf 6715398561528040243240) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 16577798375) (lf 14966390792) (lf 16577798375) (lf 16577798375)) (node (lf 3326221) (lf 15570108484) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1597579) (lf 3162451) (lf 1597579) (lf 1597579)) (node (lf 417827) (lf 963849493148254224) (lf 417827) (lf 417827)) (node (lf 50033618231379) (lf 8265096202707324796972) (lf 50033618231379) (lf 50033618231379)) (node (lf 62129856946281) (lf 16376127604) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 24740957921293) (lf 3359103) (lf 24740957921293) (lf 24740957921293)) (node (lf 1351112876580225036) (lf 1135007169977434136) (lf 1351112876580225036) (lf 1351112876580225036)) (node (lf 8120885273) (lf 8043645207327418089526) (lf 8120885273) (lf 8120885273)) (node (lf 16577880247) (lf 129751499767816) (lf 16577880247) (lf 16577880247))) (node (node (lf 12013723795) (lf 878307492130979886) (lf 12013723795) (lf 12013723795)) (node (lf 31339772715033) (lf 7084369465202851627036) (lf 31339772715033) (lf 31339772715033)) (node (lf 1827023) (lf 9298113889528636407886) (lf 1827023) (lf 1827023)) (node (lf 2105567) (lf 11140562982) (lf 2105567) (lf 2105567))) (node (node (lf 51129237020685) (lf 1008885487810838544) (lf 51129237020685) (lf 51129237020685)) (node (lf 1459221260487139394) (lf 837761897721184296) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 13282196226605860028456) (lf 12819005460) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3490077) (lf 134154512400466) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1105927) (lf 3473761) (lf 1105927) (lf 1105927)) (node (lf 100617059360903) (lf 1008892084880637976) (lf 100617059360903) (lf 100617059360903)) (node (lf 8929206032956583854226) (lf 7084369475098456277038) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 140753663541484) (lf 1004413779926663224) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 10537279629) (lf 107213658325016) (lf 10537279629) (lf 10537279629)) (node (lf 1071961176664260750) (lf 981897974504865816) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 9224371956933029675210) (lf 7822284280641524072506) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8389615675) (lf 9395798028) (lf 8389615675) (lf 8389615675))) (node (node (lf 117108525670547) (lf 981891933633462330) (lf 117108525670547) (lf 117108525670547)) (node (lf 67624059232307) (lf 7822347314543632957468) (lf 67624059232307) (lf 67624059232307)) (node (lf 106994141370981130044981282) (lf 8265105231896812109908) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8658067521) (lf 101167015591986) (lf 8658067521) (lf 8658067521))) (node (node (lf 990879889489084564) (lf 6715371526736136437776) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 15637995657) (lf 8265096200508301541416) (lf 15637995657) (lf 15637995657)) (node (lf 16040943819) (lf 14966636582) (lf 16040943819) (lf 16040943819)) (node (lf 3375405) (lf 9002956965054864048184) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1122313) (lf 3244397) (lf 1122313) (lf 1122313)) (node (lf 11342766217) (lf 1134999473395925016) (lf 11342766217) (lf 11342766217)) (node (lf 5704818709) (lf 7896134300734210031662) (lf 5704818709) (lf 5704818709)) (node (lf 16309182643) (lf 120952655151172) (lf 16309182643) (lf 16309182643))) (node (node (lf 13892722831) (lf 138551552344088) (lf 13892722831) (lf 13892722831)) (node (lf 1089973376620322962) (lf 1080987063388209176) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 12839492374438441861204) (lf 9298167921729048674362) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 68727329235005) (lf 97866467393556) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 14429642899) (lf 1080977167783411747) (lf 14429642899) (lf 14429642899)) (node (lf 68723570860061) (lf 9298140883638609985564) (lf 68723570860061) (lf 68723570860061)) (node (lf 7852630117) (lf 8855446079352376918102) (lf 7852630117) (lf 7852630117)) (node (lf 3219847) (lf 129754720993336) (lf 3219847) (lf 3219847))) (node (node (lf 1564833) (lf 8855211853688846254096) (lf 1564833) (lf 1564833)) (node (lf 129207314800843) (lf 9298239969427482083368) (lf 129207314800843) (lf 129207314800843)) (node (lf 16175177963) (lf 945860936517435434) (lf 16175177963) (lf 16175177963)) (lf 3178809)))) (node (node (node (node (lf 90119) (lf 3293509) (lf 90119) (lf 90119)) (node (lf 4362346513) (lf 8855301925681393827856) (lf 4362346513) (lf 4362346513)) (node (lf 131405532684431) (lf 9297996777246626889772) (lf 131405532684431) (lf 131405532684431)) (node (lf 7449731119) (lf 1826896) (lf 7449731119) (lf 7449731119))) (node (node (lf 9597722763) (lf 3424633) (lf 9597722763) (lf 9597722763)) (node (lf 129204361715851) (lf 1080959575597105176) (lf 129204361715851) (lf 129204361715851)) (node (lf 118211661586583) (lf 8855446057362144362542) (lf 118211661586583) (lf 118211661586583)) (node (lf 1135041812513980628) (lf 81372987424776) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 87970662170764) (lf 92367030345768) (lf 87970662170764) (lf 87970662170764)) (node (lf 101717107859607) (lf 8264916049926136627228) (lf 101717107859607) (lf 101717107859607)) (node (lf 14832803997) (lf 981890279936835648) (lf 14832803997) (lf 14832803997)) (node (lf 1056891) (lf 909808493555908628) (lf 1056891) (lf 1056891))) (node (node (lf 12550643867) (lf 1135030264486920288) (lf 12550643867) (lf 12550643867)) (node (lf 106115624272032) (lf 8043564134837543878696) (lf 106115624272032) (lf 106115624272032)) (node (lf 16040911015) (lf 1004384090159480844) (lf 16040911015) (lf 16040911015)) (node (lf 3490065) (lf 127556637229126) (lf 3490065) (lf 3490065)))) (node (node (node (lf 872488965) (lf 3277145) (lf 872488965) (lf 872488965)) (node (lf 1417349) (lf 9298167898639304491024) (lf 1417349) (lf 1417349)) (node (lf 120410953392339) (lf 8265105209906579554348) (lf 120410953392339) (lf 120410953392339)) (node (lf 70926084186193) (lf 122607492366386) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 9887652997285959254020) (lf 3473791) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 15906218155) (lf 102262634922008) (lf 15906218155) (lf 15906218155)) (node (lf 8120967193) (lf 9298023804341949300790) (lf 8120967193) (lf 8120967193)) (node (lf 1112522164304265398) (lf 9002812823478508863496) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 14161436819) (lf 95665565229102) (lf 14161436819) (lf 14161436819)) (node (lf 66524816023593) (lf 7600896313666168111132) (lf 66524816023593) (lf 66524816023593)) (node (lf 140752589668572) (lf 963883578008715342) (lf 140752589668572) (lf 140752589668572)) (node (lf 2056415) (lf 134151559610406) (lf 2056415) (lf 2056415))) (node (node (lf 85837127537679366701088780) (lf 6198808649475800924176) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 11953940565910645915652) (lf 8265006128515753967656) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16175145189) (lf 122605479100436) (lf 16175145189) (lf 16175145189)) (node (lf 3473695) (lf 134155988795496) (lf 3473695) (lf 3473695)))) (node (node (node (lf 2617368583) (lf 3162467) (lf 2617368583) (lf 2617368583)) (node (lf 1035927981531660455) (lf 774711497837576216) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 5704933445) (lf 7084387489496965791790) (lf 5704933445) (lf 5704933445)) (node (lf 7852679251) (lf 1099000916973879352) (lf 7852679251) (lf 7852679251))) (node (node (lf 11610988677) (lf 107214597963800) (lf 11610988677) (lf 11610988677)) (node (lf 63225878437907) (lf 963886874261880856) (lf 63225878437907) (lf 63225878437907)) (node (lf 9224371956382669815962) (lf 9298023806540972556346) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16980599019) (lf 129751768203276) (lf 16980599019) (lf 16980599019))) (node (node (lf 14295474325) (lf 927847081589628992) (lf 14295474325) (lf 14295474325)) (node (lf 138001260109995) (lf 8855364982673246896156) (lf 138001260109995) (lf 138001260109995)) (node (lf 1876163) (lf 8855419056655101018196) (lf 1876163) (lf 1876163)) (node (lf 8657969249) (lf 120958225186866) (lf 8657969249) (lf 8657969249))) (node (node (lf 270363) (lf 7822176171160722800656) (lf 270363) (lf 270363)) (node (lf 15570878600) (lf 8043744278822639026216) (lf 15570878600) (lf 15570878600)) (node (lf 9224444023324234301610) (lf 1004413778718703654) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3359023) (lf 1062958370958917692) (lf 3359023) (lf 3359023)))) (node (node (node (lf 9740061023700435124228) (lf 3285391) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 12416524425) (lf 864785690750451736) (lf 12416524425) (lf 12416524425)) (node (lf 64327672045589) (lf 927837188803641390) (lf 64327672045589) (lf 64327672045589)) (node (lf 66528306159701) (lf 1004413780866187334) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 13892706439) (lf 927848736091652124) (lf 13892706439) (lf 13892706439)) (node (lf 1466517) (lf 138546787581976) (lf 1466517) (lf 1466517)) (node (lf 15101305051) (lf 7896134310629814681664) (lf 15101305051) (lf 15101305051)) (node (lf 114852675792889672658288700) (lf 9932767252) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 963870385950048390) (lf 963886881576763476) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 68723570745373) (lf 1080949680529866780) (lf 68723570745373) (lf 68723570745373)) (node (lf 16443580645) (lf 8855446081551400173658) (lf 16443580645) (lf 16443580645)) (node (lf 3318163) (lf 13556596796) (lf 3318163) (lf 3318163))) (node (node (lf 1564827) (lf 7822203192758487072784) (lf 1564827) (lf 1564827)) (node (lf 15906611403) (lf 7600842279266732589100) (lf 15906611403) (lf 15906611403)) (node (lf 16175177957) (lf 1099000916034355242) (lf 16175177957) (lf 16175177957)) (lf 3391803)))) (node (node (node (node (lf 1106053) (lf 3162443) (lf 1106053) (lf 1106053)) (node (lf 12953329821) (lf 9298086833846011674640) (lf 12953329821) (lf 12953329821)) (node (lf 1071978770998018190) (lf 8265006130714777223212) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16175194287) (lf 14764728412) (lf 16175194287) (lf 16175194287))) (node (node (lf 11476787339) (lf 3187075) (lf 11476787339) (lf 11476787339)) (node (lf 1053937981860438154) (lf 864791188308672536) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 1108007568553951382) (lf 9298239972726016966702) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8121147479) (lf 91268592222216) (lf 8121147479) (lf 8121147479))) (node (node (lf 1543675923) (lf 878304193461829676) (lf 1543675923) (lf 1543675923)) (node (lf 9076653869361651925158) (lf 7600842270470639566876) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1826911) (lf 1080969471739166784) (lf 1826911) (lf 1826911)) (node (lf 1007727) (lf 1044916484390289428) (lf 1007727) (lf 1007727))) (node (node (lf 12550627467) (lf 702640708586242064) (lf 12550627467) (lf 12550627467)) (node (lf 1153027620231119008) (lf 6863008542915004121128) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1908841) (lf 1004403881369075724) (lf 1908841) (lf 1908841)) (node (lf 3277077) (lf 129755928952906) (lf 3277077) (lf 3277077)))) (node (node (node (lf 4630618117) (lf 3473755) (lf 4630618117) (lf 4630618117)) (node (lf 30239724216359) (lf 774704900767711256) (lf 30239724216359) (lf 30239724216359)) (node (lf 120410819158163) (lf 8855419034664868462636) (lf 120410819158163) (lf 120410819158163)) (node (lf 13577380161132323242064) (lf 122607492530226) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 9731940491) (lf 864770297587589136) (lf 9731940491) (lf 9731940491)) (node (lf 1433647) (lf 963875879145439256) (lf 1433647) (lf 1433647)) (node (lf 51133398278219) (lf 8265096208204882935862) (lf 51133398278219) (lf 51133398278219)) (node (lf 8121131113) (lf 8117513223126915891208) (lf 8121131113) (lf 8121131113))) (node (node (lf 15944596496389) (lf 927848737836482614) (lf 15944596496389) (lf 15944596496389)) (node (lf 11511308769138242289688) (lf 837755300651417628) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 843877) (lf 981897976518230094) (lf 843877) (lf 843877)) (node (lf 2023615) (lf 11409162282) (lf 2023615) (lf 2023615))) (node (node (lf 85837127663781805736230924) (lf 7084252365015470014480) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 14430101703) (lf 7822347321140702724136) (lf 14430101703) (lf 14430101703)) (node (lf 1925227) (lf 81370236452884) (lf 1925227) (lf 1925227)) (node (lf 3227943) (lf 1062950674377441336) (lf 3227943) (lf 3227943)))) (node (node (node (lf 11208302727) (lf 3309923) (lf 11208302727) (lf 11208302727)) (node (lf 1384489) (lf 864783491727163416) (lf 1384489) (lf 1384489)) (node (lf 51132995624981) (lf 8855274920576303972398) (lf 51132995624981) (lf 51132995624981)) (node (lf 16577896691) (lf 129757338239036) (lf 16577896691) (lf 16577896691))) (node (node (lf 3154255887) (lf 116553869975576) (lf 3154255887) (lf 3154255887)) (node (lf 11289920815357025861650) (lf 116556286296088) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 53332555816989) (lf 8265096210403906191418) (lf 53332555816989) (lf 53332555816989)) (node (lf 16846315707) (lf 9002956940865608237068) (lf 16846315707) (lf 16846315707))) (node (node (lf 1677910035) (lf 981891934036115520) (lf 1677910035) (lf 1677910035)) (node (lf 1126004372998078618) (lf 8855392004271011168284) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1990891) (lf 9298167936022699835476) (lf 1990891) (lf 1990891)) (node (lf 17249050849) (lf 12348522552) (lf 17249050849) (lf 17249050849))) (node (node (lf 778267) (lf 8855193839290336739344) (lf 778267) (lf 778267)) (node (lf 12175256455500754599946) (lf 9298122875837170237480) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 68727060930661) (lf 1099000915765919782) (lf 68727060930661) (lf 68727060930661)) (node (lf 3162419) (lf 115454224498756) (lf 3162419) (lf 3162419)))) (node (node (node (lf 11342520455) (lf 3457393) (lf 11342520455) (lf 11342520455)) (node (lf 1400875) (lf 1008900880973791256) (lf 1400875) (lf 1400875)) (node (lf 134704470319253) (lf 8265096203806836424750) (lf 134704470319253) (lf 134704470319253)) (node (lf 13724936103172250681444) (lf 1004418179181199434) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 9346855575561) (lf 1008913529384468508) (lf 9346855575561) (lf 9346855575561)) (node (lf 2007225) (lf 6862945485923151052828) (lf 2007225) (lf 2007225)) (node (lf 139103053766869) (lf 927847084408291392) (lf 139103053766869) (lf 139103053766869)) (node (lf 139105067245805) (lf 134150351650836) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 31337759285257) (lf 116561319755860) (lf 31337759285257) (lf 31337759285257)) (node (lf 516143) (lf 7084324435803647606824) (lf 516143) (lf 516143)) (node (lf 2007269) (lf 1080987063925211232) (lf 2007269) (lf 2007269)) (node (lf 3211529) (lf 15570108476) (lf 3211529) (lf 3211529))) (node (node (lf 1826967) (lf 8855220860888101011472) (lf 1826967) (lf 1826967)) (node (lf 15839494346) (lf 783720901215895596) (lf 15839494346) (lf 15839494346)) (node (lf 16980484325) (lf 14966784056) (lf 16980484325) (lf 16980484325)) (lf 3350935)))) (node (node (node (node (lf 1138823) (lf 3359055) (lf 1138823) (lf 1138823)) (node (lf 15101075617) (lf 8855391997673941401616) (lf 15101075617) (lf 15101075617)) (node (lf 62127843434513) (lf 7822347323339725979692) (lf 62127843434513) (lf 62127843434513)) (node (lf 16040911023) (lf 15571083368) (lf 16040911023) (lf 16040911023))) (node (node (lf 7453250302387237781643) (lf 3416479) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 33538124898317) (lf 981884780365135896) (lf 33538124898317) (lf 33538124898317)) (node (lf 8120885333) (lf 837769594302578742) (lf 8120885333) (lf 8120885333)) (node (lf 7986798679) (lf 9127297032) (lf 7986798679) (lf 7986798679))) (node (node (lf 10134659219) (lf 1008913530458210348) (lf 10134659219) (lf 10134659219)) (node (lf 1515577) (lf 8264925057125391384604) (lf 1515577) (lf 1515577)) (node (lf 778319) (lf 8043735292514105196622) (lf 778319) (lf 778319)) (node (lf 115457138689183988937637950) (lf 8117513229723985657876) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1286173) (lf 864770297587499024) (lf 1286173) (lf 1286173)) (node (lf 680003) (lf 819747499211669544) (lf 680003) (lf 680003)) (node (lf 13282196226605860044900) (lf 1099000914021089292) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3490073) (lf 15570108496) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1122437) (lf 3277149) (lf 1122437) (lf 1122437)) (node (lf 96218610196615) (lf 864776894657298456) (lf 96218610196615) (lf 96218610196615)) (node (lf 133605092909203) (lf 9298167914032467279916) (lf 133605092909203) (lf 133605092909203)) (node (lf 141303419347177) (lf 101161445589048) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 86321394720901) (lf 107212048367632) (lf 86321394720901) (lf 86321394720901)) (node (lf 11142328850567594819598) (lf 105561169854488) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 121510733439179) (lf 1008906380142968886) (lf 121510733439179) (lf 121510733439179)) (node (lf 113643749955258445950943288) (lf 93467883945996) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 10182981044251920580612) (lf 107214598504502) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 12953526441) (lf 8265006121918684200988) (lf 12953526441) (lf 12953526441)) (node (lf 876647) (lf 9298167932724164952142) (lf 876647) (lf 876647)) (node (lf 2105473) (lf 134151828045866) (lf 2105473) (lf 2105473))) (node (node (lf 121506840682645) (lf 8855139796094808195088) (lf 121506840682645) (lf 121506840682645)) (node (lf 14430036103) (lf 8855364989270316662824) (lf 14430036103) (lf 14430036103)) (node (lf 16040960235) (lf 1062972117538930708) (lf 16040960235) (lf 16040960235)) (node (lf 3506473) (lf 990893079265837112) (lf 3506473) (lf 3506473)))) (node (node (node (lf 11208417415) (lf 3309929) (lf 11208417415) (lf 11208417415)) (node (lf 57728185999369) (lf 981877083783626776) (lf 57728185999369) (lf 57728185999369)) (node (lf 6241820741) (lf 8265006131814288850990) (lf 6241820741) (lf 6241820741)) (node (lf 16577880275) (lf 122609103093828) (lf 16577880275) (lf 16577880275))) (node (node (lf 5301985295) (lf 119859854393368) (lf 5301985295) (lf 5301985295)) (node (lf 12550824083) (lf 1080981565829988376) (lf 12550824083) (lf 12550824083)) (node (lf 68725987057749) (lf 8265123232001670463546) (lf 68725987057749) (lf 68725987057749)) (node (lf 2072701) (lf 765693305077186580) (lf 2072701) (lf 2072701))) (node (node (lf 3691175955) (lf 1135014321366990912) (lf 3691175955) (lf 3691175955)) (node (lf 35738222026781) (lf 8265105201110486532124) (lf 35738222026781) (lf 35738222026781)) (node (lf 1876069) (lf 8265123247394833252438) (lf 1876069) (lf 1876069)) (node (lf 17248821441) (lf 12348686392) (lf 17248821441) (lf 17248821441))) (node (node (lf 86441664369572614215221262) (lf 7084324422609508073488) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 15772278987) (lf 8855446054063609479208) (lf 15772278987) (lf 15772278987)) (node (lf 13429788193594314407980) (lf 860288695306485802) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3359031) (lf 1099008059235991620) (lf 3359031) (lf 3359031)))) (node (node (node (lf 11342585993) (lf 3178869) (lf 11342585993) (lf 11342585993)) (node (lf 90068884532266470469812234) (lf 819750793317302296) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 134154714497172) (lf 8043744282121173909550) (lf 134154714497172) (lf 134154714497172)) (node (lf 13724936103172250566740) (lf 134155384815696) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 10035172900632860393480) (lf 878296496611885096) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 31339772796967) (lf 8264898035527627112476) (lf 31339772796967) (lf 31339772796967)) (node (lf 139103053766813) (lf 8265096213702441074752) (lf 139103053766813) (lf 139103053766813)) (node (lf 141304224653533) (lf 8560090972305744085012) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 84626873552489231146975240) (lf 1080981571400237142) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 1564847) (lf 8264916056523206393896) (lf 1564847) (lf 1564847)) (node (lf 7047274567) (lf 120959097626716) (lf 7047274567) (lf 7047274567)) (node (lf 3178765) (lf 13556596804) (lf 3178765) (lf 3178765))) (node (node (lf 1318945) (lf 819734305072136208) (lf 1318945) (lf 1318945)) (node (lf 129757137682572) (lf 7822239236948668891180) (lf 129757137682572) (lf 129757137682572)) (node (lf 9298240007368016167084) (lf 1564740) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3473729))))) (node (node (node (node (node (lf 90117) (lf 3195205) (lf 90117) (lf 90117)) (node (lf 2214797329) (lf 7896071233846752313360) (lf 2214797329) (lf 2214797329)) (node (lf 100949364644900102929432590) (lf 8264979109117012951084) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7584210991) (lf 14966931530) (lf 7584210991) (lf 7584210991))) (node (node (lf 5033271307) (lf 3252619) (lf 5033271307) (lf 5033271307)) (node (lf 129205167038635) (lf 963865983540641816) (lf 129205167038635) (lf 129205167038635)) (node (lf 5839151127) (lf 8265123225404600696878) (lf 5839151127) (lf 5839151127)) (node (lf 16980549861) (lf 1099008066416705644) (lf 16980549861) (lf 16980549861))) (node (node (lf 720655664502898824) (lf 963877533915988008) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 93696104730989123407855638) (lf 7600833263271384809500) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 15101304989) (lf 8265105220901695832128) (lf 15101304989) (lf 15101304989)) (node (lf 1153060609606910172) (lf 81368424349716) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 6107389979) (lf 1135026965952036954) (lf 6107389979) (lf 6107389979)) (node (lf 96718788228421268288241696) (lf 7600842277067709333544) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 15638257863) (lf 1004403881100640264) (lf 15638257863) (lf 15638257863)) (node (lf 3375377) (lf 15838576708) (lf 3375377) (lf 3375377)))) (node (node (node (lf 1597587) (lf 3227987) (lf 1597587) (lf 1597587)) (node (lf 1417385) (lf 8265123208911926280208) (lf 1417385) (lf 1417385)) (node (lf 102158438002440724053245970) (lf 8855392013067104190508) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 62129856946257) (lf 16375513183) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 24740957888517) (lf 3383707) (lf 24740957888517) (lf 24740957888517)) (node (lf 11068532865973856059404) (lf 864793387331960856) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 8120967253) (lf 8265006136212335362102) (lf 8120967253) (lf 8120967253)) (node (lf 16577781975) (lf 134149546344456) (lf 16577781975) (lf 16577781975))) (node (node (lf 14161207443) (lf 954858784151683107) (lf 14161207443) (lf 14161207443)) (node (lf 66524279136297) (lf 7822239228152575868956) (lf 66524279136297) (lf 66524279136297)) (node (lf 1843297) (lf 8043744299713359953998) (lf 1843297) (lf 1843297)) (node (lf 2105535) (lf 11140726822) (lf 2105535) (lf 2105535))) (node (node (lf 51131384569877) (lf 1080943082922508304) (lf 51131384569877) (lf 51131384569877)) (node (lf 1459212463387459588) (lf 9297996775047603634216) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 16175145191) (lf 14966489108) (lf 16175145191) (lf 16175145191)) (node (lf 3522845) (lf 129757136912476) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1543577607) (lf 3490145) (lf 1543577607) (lf 1543577607)) (node (lf 127005875364007) (lf 1080949679992307736) (lf 127005875364007) (lf 127005875364007)) (node (lf 8929206034056095482002) (lf 7822239238048180518958) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 140753663541480) (lf 1004418177973239864) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 11611021453) (lf 94560953065496) (lf 11611021453) (lf 11611021453)) (node (lf 1071961176664227982) (lf 1008919572671741976) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 8191345281055680184474) (lf 8265006138411358617658) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 8255332411) (lf 9395896332) (lf 8255332411) (lf 8255332411))) (node (node (lf 14295408787) (lf 1008913531397734458) (lf 14295408787) (lf 14295408787)) (node (lf 94905178124558541550665754) (lf 7896134290838605381660) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1892581) (lf 8855401042256591503444) (lf 1892581) (lf 1892581)) (node (lf 8658034801) (lf 11945869362) (lf 8658034801) (lf 8658034801))) (node (node (lf 990879889489084556) (lf 6862945479326081286160) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1900742) (lf 8855392010868080934952) (lf 1900742) (lf 1900742)) (node (lf 16040943787) (lf 1004400584578973734) (lf 16040943787) (lf 16040943787)) (node (lf 3391789) (lf 9003056044246666379320) (lf 3391789) (lf 3391789)))) (node (node (node (lf 13745036271623) (lf 3260781) (lf 13745036271623) (lf 13745036271623)) (node (lf 15637749927) (lf 783720896249823256) (lf 15637749927) (lf 15637749927)) (node (lf 7852433429) (lf 8043708253324154880046) (lf 7852433429) (lf 7852433429)) (node (lf 9224480056519836713138) (lf 122610311200836) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 11745222795) (lf 878294296783290396) (lf 11745222795) (lf 11745222795)) (node (lf 1515699) (lf 123153356161048) (lf 1515699) (lf 1515699)) (node (lf 12839366271999406669852) (lf 9298239979323086733370) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 68726792364093) (lf 101165002326036) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 12282159239) (lf 1080977173353726030) (lf 12282159239) (lf 12282159239)) (node (lf 35738221912093) (lf 8855446047466539712540) (lf 35738221912093) (lf 35738221912093)) (node (lf 7315693637) (lf 1008923972329013334) (lf 7315693637) (lf 7315693637)) (node (lf 3227907) (lf 134152767569976) (lf 3227907) (lf 3227907))) (node (node (lf 1826977) (lf 774698308798349328) (lf 1826977) (lf 1826977)) (node (lf 120410416439435) (lf 1134999473396580392) (lf 120410416439435) (lf 120410416439435)) (node (lf 16980484331) (lf 1004418177033715754) (lf 16980484331) (lf 16980484331)) (lf 3309881)))) (node (node (node (node (lf 155655) (lf 3342661) (lf 155655) (lf 155655)) (node (lf 6509830161) (lf 864770301345923088) (lf 6509830161) (lf 6509830161)) (node (lf 1071978770998051014) (lf 7600923344060025405484) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16175194347) (lf 14094426194) (lf 16175194347) (lf 16175194347))) (node (node (lf 10403029131) (lf 3449251) (lf 10403029131) (lf 10403029131)) (node (lf 129205167022219) (lf 95665565057048) (lf 129205167022219) (lf 129205167022219)) (node (lf 135804116066455) (lf 1008901982096457774) (lf 135804116066455) (lf 135804116066455)) (node (lf 2023543) (lf 6789068426640514777096) (lf 2023543) (lf 2023543))) (node (node (lf 87970662170760) (lf 107213658980392) (lf 87970662170760) (lf 87970662170760)) (node (lf 135802102669479) (lf 8855211860285916020764) (lf 135802102669479) (lf 135802102669479)) (node (lf 139103053717661) (lf 8855446067257749012544) (lf 139103053717661) (lf 139103053717661)) (node (lf 1056879) (lf 81369229721620) (lf 1056879) (lf 1056879))) (node (node (lf 14698127515) (lf 131949449314339) (lf 14698127515) (lf 14698127515)) (node (lf 140750441922744) (lf 8264925063722461151272) (lf 140750441922744) (lf 140750441922744)) (node (lf 16577781959) (lf 12818939916) (lf 16577781959) (lf 16577781959)) (node (lf 3522833) (lf 129755660517446) (lf 3522833) (lf 3522833)))) (node (node (node (lf 1409359877) (lf 3359067) (lf 1409359877) (lf 1409359877)) (node (lf 1876141) (lf 1080943083460100112) (lf 1876141) (lf 1876141)) (node (lf 133605092925651) (lf 8855401020266358947884) (lf 133605092925651) (lf 133605092925651)) (node (lf 111225898279995991999184976) (lf 122607492431922) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 9887652997286160605188) (lf 3506559) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 130303739125901) (lf 1135009369000722456) (lf 130303739125901) (lf 130303739125901)) (node (lf 1549304248956272724) (lf 7822347328837284118582) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 66528440393833) (lf 8707691939896383438856) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 7748434236364146507923) (lf 107214061633582) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 66524816023577) (lf 7822257242551085383708) (lf 66524816023577) (lf 66524816023577)) (node (lf 123709958095008) (lf 9298122896727891165262) (lf 123709958095008) (lf 123709958095008)) (node (lf 2056383) (lf 101166478721066) (lf 2056383) (lf 2056383))) (node (node (lf 85837127663781805736280084) (lf 6346382602065745772560) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1630279) (lf 8855301938875533361192) (lf 1630279) (lf 1630279)) (node (lf 15638241449) (lf 122605479165972) (lf 15638241449) (lf 15638241449)) (node (lf 3490079) (lf 134156257230956) (lf 3490079) (lf 3490079)))) (node (node (node (lf 4765048839) (lf 3195235) (lf 4765048839) (lf 4765048839)) (node (lf 1035923583082487942) (lf 783718697226534936) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 7852433491) (lf 7600896323561772761134) (lf 7852433491) (lf 7852433491)) (node (lf 7852679219) (lf 14965833788) (lf 7852679219) (lf 7852679219))) (node (node (lf 11611119757) (lf 107214866432024) (lf 11611119757) (lf 11611119757)) (node (lf 11289668611578869858322) (lf 981901273039798296) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 1810525) (lf 8265069188806141919290) (lf 1810525) (lf 1810525)) (node (lf 16980599003) (lf 134149814779916) (lf 16980599003) (lf 16980599003))) (node (node (lf 14295408773) (lf 927848738507571264) (lf 14295408773) (lf 14295408773)) (node (lf 138001260044443) (lf 927827293198991388) (lf 138001260044443) (lf 138001260044443)) (node (lf 1925351) (lf 9298140914424935563348) (lf 1925351) (lf 1925351)) (node (lf 8657969217) (lf 127555295051826) (lf 8657969217) (lf 8657969217))) (node (node (lf 270351) (lf 7895963147455695224848) (lf 270351) (lf 270351)) (node (lf 15570878600) (lf 8265105207707556298792) (lf 15570878600) (lf 15570878600)) (node (lf 1941613) (lf 1004418176765280294) (lf 1941613) (lf 1941613)) (node (lf 3408175) (lf 1062960569982206012) (lf 3408175) (lf 3408175)))) (node (node (node (lf 9740061028098481635332) (lf 3375473) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 15637881001) (lf 954857684640038936) (lf 15637881001) (lf 15637881001)) (node (lf 64327135043605) (lf 9298086850338686091310) (lf 64327135043605) (lf 64327135043605)) (node (lf 68727597867109) (lf 1004418178912763974) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 13892968591) (lf 954870333855924252) (lf 13892968591) (lf 13892968591)) (node (lf 2007219) (lf 6346436651858344083484) (lf 2007219) (lf 2007219)) (node (lf 139103322218715) (lf 8043708263219759530048) (lf 139103322218715) (lf 139103322218715)) (node (lf 114852675792889672121417788) (lf 120956211920916) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 13745439023113) (lf 1008922877850550356) (lf 13745439023113) (lf 13745439023113)) (node (lf 532543) (lf 9298239962830412316700) (lf 532543) (lf 532543)) (node (lf 1908965) (lf 1008926171352268890) (lf 1908965) (lf 1908965)) (node (lf 3326211) (lf 655420) (lf 3326211) (lf 3326211))) (node (node (lf 1826971) (lf 7895990169053459496976) (lf 1826971) (lf 1826971)) (node (lf 14832722061) (lf 7822203208151649861676) (lf 14832722061) (lf 14832722061)) (node (lf 16980517101) (lf 12819251250) (lf 16980517101) (lf 16980517101)) (lf 3473723)))) (node (node (node (node (lf 1138821) (lf 3195211) (lf 1138821) (lf 1138821)) (node (lf 15100813469) (lf 7896161305839299887120) (lf 15100813469) (lf 15100813469)) (node (lf 8781650092016033906830) (lf 8855301941074556616748) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16040943823) (lf 14967079004) (lf 16040943823) (lf 16040943823))) (node (node (lf 11476885643) (lf 3219847) (lf 11476885643) (lf 11476885643)) (node (lf 1053944578930204810) (lf 927841584031383576) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 1108007568553853078) (lf 1135002771931463726) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 8121147447) (lf 93467615510536) (lf 8121147447) (lf 8121147447))) (node (node (lf 3422724115) (lf 878307491996762156) (lf 3422724115) (lf 3422724115)) (node (lf 9076653869361651925142) (lf 7822203199355556839452) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 794719) (lf 9298239982621621616704) (lf 794719) (lf 794719)) (node (lf 1007711) (lf 909808493958610964) (lf 1007711) (lf 1007711))) (node (node (lf 14698111115) (lf 756683904919994384) (lf 14698111115) (lf 14698111115)) (node (lf 565315) (lf 7084369471799921393704) (lf 565315) (lf 565315)) (node (lf 66528037642343) (lf 76972189843468) (lf 66528037642343) (lf 66528037642343)) (node (lf 3293461) (lf 134153975529546) (lf 3293461) (lf 3293461)))) (node (node (node (lf 4630683653) (lf 3490139) (lf 4630683653) (lf 4630683653)) (node (lf 30239321546759) (lf 783712100156669976) (lf 30239321546759) (lf 30239321546759)) (node (lf 133604958691475) (lf 981879284820557868) (lf 133604958691475) (lf 133604958691475)) (node (lf 13577380161132323209296) (lf 1004418177570586674) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 95118293049483) (lf 864770297789153296) (lf 95118293049483) (lf 95118293049483)) (node (lf 25841409253391) (lf 981890277923356696) (lf 25841409253391) (lf 25841409253391)) (node (lf 50033349713947) (lf 8855392018564662329398) (lf 50033349713947) (lf 50033349713947)) (node (lf 66528306077753) (lf 9003001974662858768392) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 46731190542357) (lf 954870335600754742) (lf 46731190542357) (lf 46731190542357)) (node (lf 12953526455) (lf 9297996768450533867548) (lf 12953526455) (lf 12953526455)) (node (lf 876645) (lf 9298140911126400680014) (lf 876645) (lf 876645)) (node (lf 1958111) (lf 120957688315946) (lf 1958111) (lf 1958111))) (node (node (lf 86322065875085) (lf 7600761199080276983824) (lf 86322065875085) (lf 86322065875085)) (node (lf 15503843527) (lf 7896134297435675148328) (lf 15503843527) (lf 15503843527)) (node (lf 7315742795) (lf 122605479264276) (lf 7315742795) (lf 7315742795)) (node (lf 3309863) (lf 1098979471933276216) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13355786375) (lf 3342691) (lf 13355786375) (lf 13355786375)) (node (lf 31338833174537) (lf 927833887449874456) (lf 31338833174537) (lf 31338833174537)) (node (lf 64327135158341) (lf 837765196256067630) (lf 64327135158341) (lf 64327135158341)) (node (lf 16846332147) (lf 134155384815676) (lf 16846332147) (lf 16846332147))) (node (node (lf 5301739535) (lf 116553870237720) (lf 5301739535) (lf 5301739535)) (node (lf 12550856883) (lf 1135023662652096536) (lf 12550856883) (lf 12550856883)) (node (lf 68725718605909) (lf 8855392020763685584954) (lf 68725718605909) (lf 68725718605909)) (node (lf 16846250203) (lf 91269397528596) (lf 16846250203) (lf 16846250203))) (node (node (lf 1677910023) (lf 1008913531800387648) (lf 1677910023) (lf 1677910023)) (node (lf 1126004372998013082) (lf 954848890963263516) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1925315) (lf 1080980466855444564) (lf 1925315) (lf 1925315)) (node (lf 17249050817) (lf 12348588088) (lf 17249050817) (lf 17249050817))) (node (node (lf 188431) (lf 756683910288834576) (lf 188431) (lf 188431)) (node (lf 12175328513094792527882) (lf 8265123222106065813544) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 68727060930605) (lf 12819185706) (lf 68727060930605) (lf 68727060930605)) (node (lf 3227955) (lf 120952453726276) (lf 3227955) (lf 3227955)))) (node (node (node (lf 92918464454789) (lf 3482023) (lf 92918464454789) (lf 92918464454789)) (node (lf 32438747504683) (lf 1080958476085461016) (lf 32438747504683) (lf 32438747504683)) (node (lf 134705007206549) (lf 8855392014166615818286) (lf 134705007206549) (lf 134705007206549)) (node (lf 13724936103172250681428) (lf 1004423676739420234) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 44531361898509) (lf 1080971123422527516) (lf 44531361898509) (lf 44531361898509)) (node (lf 2007189) (lf 7084306414808068325404) (lf 2007189) (lf 2007189)) (node (lf 121510733455517) (lf 9298086860234290741312) (lf 121510733455517) (lf 121510733455517)) (node (lf 139105067180253) (lf 801722102096216084) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 1677893641) (lf 1135023667417153620) (lf 1677893641) (lf 1677893641)) (node (lf 1581247) (lf 7600833269868454576168) (lf 1581247) (lf 1581247)) (node (lf 1892455) (lf 9298240000213807661152) (lf 1892455) (lf 1892455)) (node (lf 3227913) (lf 15838576700) (lf 3227913) (lf 3227913))) (node (node (lf 1564815) (lf 783705508053106704) (lf 1564815) (lf 1564815)) (node (lf 14765605004) (lf 9297942734051098345516) (lf 14765605004) (lf 14765605004)) (node (lf 139104127590573) (lf 516156) (lf 139104127590573) (lf 139104127590573)) (lf 3375425)))) (node (node (node (node (lf 1204359) (lf 3457359) (lf 1204359) (lf 1204359)) (node (lf 1008911880453062800) (lf 954842293893496848) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 62128917192721) (lf 8265069181109560524844) (lf 62128917192721) (lf 62128917192721)) (node (lf 16040714415) (lf 15839256684) (lf 16040714415) (lf 16040714415))) (node (node (lf 1155085) (lf 3473789) (lf 1155085) (lf 1155085)) (node (lf 59927477723179) (lf 1008906378532012056) (lf 59927477723179) (lf 59927477723179)) (node (lf 5839167513) (lf 9297996782744185028662) (lf 5839167513) (lf 5839167513)) (node (lf 7986798647) (lf 9127362568) (lf 7986798647) (lf 7986798647))) (node (node (lf 10403094675) (lf 1135001672419213347) (lf 10403094675) (lf 10403094675)) (node (lf 35737953558569) (lf 8855220867485170778140) (lf 35737953558569) (lf 35737953558569)) (node (lf 1843423) (lf 8265096221399022469198) (lf 1843423) (lf 1843423)) (node (lf 2105595) (lf 8560280123490093989908) (lf 2105595) (lf 2105595))) (node (node (lf 15944730714125) (lf 927820693310210064) (lf 15944730714125) (lf 15944730714125)) (node (lf 1630403) (lf 9297978760649094119464) (lf 1630403) (lf 1630403)) (node (lf 13282160193960349040680) (lf 1004393986301149204) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3375389) (lf 15838576720) (lf 3375389) (lf 3375389)))) (node (node (node (lf 10000375941) (lf 3318163) (lf 10000375941) (lf 10000375941)) (node (lf 127005338443943) (lf 927827290380009496) (lf 127005338443943) (lf 127005338443943)) (node (lf 8929206034056162730178) (lf 1080958476622889004) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 1153054011731837160) (lf 122607895019576) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 95117487743109) (lf 107212852920344) (lf 95117487743109) (lf 95117487743109)) (node (lf 131403384971407) (lf 1135012667535654936) (lf 131403384971407) (lf 131403384971407)) (node (lf 138003542139091) (lf 1080963974181027894) (lf 138003542139091) (lf 138003542139091)) (node (lf 2056315) (lf 97865930522636) (lf 2056315) (lf 2056315))) (node (node (lf 10182981046450943836164) (lf 1135014320695902262) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 105565532897448) (lf 8855301932278463594524) (lf 105565532897448) (lf 105565532897448)) (node (lf 942183) (lf 1080977168320561230) (lf 942183) (lf 942183)) (node (lf 8658067577) (lf 828755793951522858) (lf 8658067577) (lf 8658067577))) (node (node (lf 121506572181645) (lf 9297861653864642740240) (lf 121506572181645) (lf 121506572181645)) (node (lf 15503777927) (lf 927833890268758056) (lf 15503777927) (lf 15503777927)) (node (lf 16846266603) (lf 1099000914557960212) (lf 16846266603) (lf 16846266603)) (node (lf 3162411) (lf 1098979471933341752) (lf 3162411) (lf 3162411)))) (node (node (node (lf 13355901063) (lf 3342697) (lf 13355901063) (lf 13355901063)) (node (lf 10920940896786378440712) (lf 1008898681950502936) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 7852499029) (lf 864786794020339758) (lf 7852499029) (lf 7852499029)) (node (lf 16577880243) (lf 14965932100) (lf 16577880243) (lf 16577880243))) (node (node (lf 9731956875) (lf 123158389325848) (lf 9731956875) (lf 9731956875)) (node (lf 16308986035) (lf 117655797940248) (lf 16308986035) (lf 16308986035)) (node (lf 53332555767837) (lf 981886981401952314) (lf 53332555767837) (lf 53332555767837)) (node (lf 68727732084845) (lf 7453250299084138692628) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 5838659591) (lf 954876383787122766) (lf 5838659591) (lf 5838659591)) (node (lf 68723839311931) (lf 963856090218020892) (lf 68723839311931) (lf 68723839311931)) (node (lf 7315726437) (lf 8855419057754612645974) (lf 7315726437) (lf 7315726437)) (node (lf 1157563658807279808) (lf 115461069619256) (lf 1157563658807279808) (lf 1157563658807279808))) (node (node (lf 1319067) (lf 7600833256674315042832) (lf 1319067) (lf 1319067)) (node (lf 13893197963) (lf 1008898683561574440) (lf 13893197963) (lf 13893197963)) (node (lf 13429788191944845590572) (lf 1004403883382341674) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3424567) (lf 990907372917112912) (lf 3424567) (lf 3424567)))) (node (node (node (lf 756683911430455428) (lf 3195253) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 102816082665643) (lf 837765192095219736) (lf 102816082665643) (lf 102816082665643)) (node (lf 1098999269653364884) (lf 8265105211006091182126) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 139104664576213) (lf 1062972121699680338) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 10035389081661512728588) (lf 878301994170105896) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 30239992635415) (lf 8855193845887406506012) (lf 30239992635415) (lf 30239992635415)) (node (lf 15101305045) (lf 8855392024062220468288) (lf 15101305045) (lf 15101305045)) (node (lf 139104664527069) (lf 828743699860488212) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1269787) (lf 117660831383638) (lf 1269787) (lf 1269787)) (node (lf 1581121) (lf 8855211866882985787432) (lf 1581121) (lf 1581121)) (node (lf 7047274535) (lf 1004384089891045384) (lf 7047274535) (lf 7047274535)) (node (lf 3195149) (lf 655428) (lf 3195149) (lf 3195149))) (node (node (lf 2214830105) (lf 7084387473004291375120) (lf 2214830105) (lf 2214830105)) (node (lf 15839494284) (lf 819749698234925100) (lf 15839494284) (lf 15839494284)) (node (lf 1957999) (lf 778308) (lf 1957999) (lf 1957999)) (lf 3506497))))) (node (node (node (node (node (lf 155653) (lf 3227973) (lf 155653) (lf 155653)) (node (lf 4362346521) (lf 8043645186436697161744) (lf 4362346521) (lf 4362346521)) (node (lf 100949364644899552838074382) (lf 8855274919476792344620) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7449927759) (lf 1564752) (lf 7449927759) (lf 7449927759))) (node (node (lf 2885804043) (lf 3375481) (lf 2885804043) (lf 2885804043)) (node (lf 102816082649227) (lf 981880382318559256) (lf 102816082649227) (lf 102816082649227)) (node (lf 65426781003799) (lf 8855419035764380090414) (lf 65426781003799) (lf 65426781003799)) (node (lf 16980549845) (lf 76974940848136) (lf 16980549845) (lf 16980549845))) (node (node (lf 720655664502898824) (lf 1008913530189774888) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 93696104730989123407757334) (lf 7822194192156302082076) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 139103322218653) (lf 963875881427320896) (lf 139103322218653) (lf 139103322218653)) (node (lf 1139548161054703836) (lf 945837291111677972) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 10537361555) (lf 1080987068958376032) (lf 10537361555) (lf 10537361555)) (node (lf 11806492703664705601568) (lf 7822203205952626606120) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 15638257831) (lf 122604673859592) (lf 15638257831) (lf 15638257831)) (node (lf 3408145) (lf 16375513156) (lf 3408145) (lf 3408145)))) (node (node (node (lf 873778601320824964) (lf 3277139) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 1384581) (lf 9298140877041540218896) (lf 1384581) (lf 1384581)) (node (lf 102158438020455122562727954) (lf 954857687056285740) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 62129856913489) (lf 16376389748) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 9887652990688889487364) (lf 3408255) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1351139265865949196) (lf 954865381221548056) (lf 1351139265865949196) (lf 1351139265865949196)) (node (lf 6510256153) (lf 8855301946572114755638) (lf 6510256153) (lf 6510256153)) (node (lf 16577781943) (lf 801715504489578504) (lf 16577781943) (lf 16577781943))) (node (node (lf 12013756563) (lf 1008913530592428078) (lf 12013756563) (lf 12013756563)) (node (lf 66524279136281) (lf 819740902141902876) (lf 66524279136281) (lf 66524279136281)) (node (lf 6510321745) (lf 8265105228598277226574) (lf 6510321745) (lf 6510321745)) (node (lf 2056439) (lf 127554489745446) (lf 2056439) (lf 2056439))) (node (node (lf 51131384569869) (lf 79172890460176) (lf 51131384569869) (lf 51131384569869)) (node (lf 1459221259480481796) (lf 7822284270745919422504) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 132506789404841) (lf 1004400583371014164) (lf 132506789404841) (lf 132506789404841)) (node (lf 3359007) (lf 134155183489116) (lf 3359007) (lf 3359007)))) (node (node (node (lf 2617319431) (lf 3514795) (lf 2617319431) (lf 2617319431)) (node (lf 127005875298439) (lf 85769960259608) (lf 127005875298439) (lf 127005875298439)) (node (lf 1744981) (lf 8855256906177794457646) (lf 1744981) (lf 1744981)) (node (lf 140753663525096) (lf 1004423675531460664) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 95118293049477) (lf 94562496643096) (lf 95118293049477) (lf 95118293049477)) (node (lf 8781505959233624260750) (lf 1080977167783411736) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 9224371956933029675162) (lf 8855301948771138011194) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8255135803) (lf 120955675049996) (lf 8255135803) (lf 8255135803))) (node (node (lf 10537312389) (lf 1135014320964337722) (lf 10537312389) (lf 10537312389)) (node (lf 94905178124558541550600218) (lf 8043708243428550230044) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1925349) (lf 963886876543598676) (lf 1925349) (lf 1925349)) (node (lf 8658034785) (lf 11945934898) (lf 8658034785) (lf 8658034785))) (node (node (lf 990878240020267148) (lf 7084306408210998558736) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1622152) (lf 954855488033030184) (lf 1622152) (lf 1622152)) (node (lf 16846250155) (lf 1004403883113906214) (lf 16846250155) (lf 16846250155)) (node (lf 3457325) (lf 115454224400444) (lf 3457325) (lf 3457325)))) (node (node (node (lf 22541666230281) (lf 3309933) (lf 22541666230281) (lf 22541666230281)) (node (lf 128105521160359) (lf 819749693805658136) (lf 128105521160359) (lf 128105521160359)) (node (lf 64327672045637) (lf 8265069182209072152622) (lf 64327672045637) (lf 64327672045637)) (node (lf 2007157) (lf 129757338239044) (lf 2007157) (lf 2007157))) (node (node (lf 13892706443) (lf 878301993364799516) (lf 13892706443) (lf 13892706443)) (node (lf 12416606357) (lf 1135030259721961496) (lf 12416606357) (lf 12416606357)) (node (lf 12839492374438441811996) (lf 1135009369001230394) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 114852675792889672658419804) (lf 9932603412) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 14429642887) (lf 113262784872526) (lf 14429642887) (lf 14429642887)) (node (lf 68723839311917) (lf 1008892086491807772) (lf 68723839311917) (lf 68723839311917)) (node (lf 7852564549) (lf 9298167937122211463254) (lf 7852564549) (lf 7852564549)) (node (lf 3285391) (lf 557116) (lf 3285391) (lf 3285391))) (node (node (lf 1269911) (lf 6862972500923845558288) (lf 1269911) (lf 1269911)) (node (lf 129206509461643) (lf 6862972516317008347180) (lf 129206509461643) (lf 129206509461643)) (node (lf 139104127639725) (lf 1004423674591936554) (lf 139104127639725) (lf 139104127639725)) (lf 3326265)))) (node (node (node (node (lf 155659) (lf 3162439) (lf 155659) (lf 155659)) (node (lf 6510092321) (lf 9298023783451228373008) (lf 6510092321) (lf 6510092321)) (node (lf 999912930287337614) (lf 7822284272944942678060) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16175194343) (lf 14966997074) (lf 16175194343) (lf 16175194343))) (node (node (lf 11476770955) (lf 3506553) (lf 11476770955) (lf 11476770955)) (node (lf 837765199746654346) (lf 1135002771930857496) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 1108007568553951430) (lf 9298167915131978907694) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 8121147507) (lf 8559955857719852957704) (lf 8121147507) (lf 8121147507))) (node (node (lf 87970662154376) (lf 1135014319756378152) (lf 87970662154376) (lf 87970662154376)) (node (lf 135801968418983) (lf 774704905868115996) (lf 135801968418983) (lf 135801968418983)) (node (lf 16980353181) (lf 1008911877701107776) (lf 16980353181) (lf 16980353181)) (node (lf 1056863) (lf 945837291111743508) (lf 1056863) (lf 1056863))) (node (node (lf 12550627475) (lf 131954482544752) (lf 12550627475) (lf 12550627475)) (node (lf 1153027620231119008) (lf 783718702192640040) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16577781927) (lf 14966423564) (lf 16577781927) (lf 16577781927)) (node (lf 3178773) (lf 134153707094086) (lf 3178773) (lf 3178773)))) (node (node (node (lf 4630585349) (lf 3391835) (lf 4630585349) (lf 4630585349)) (node (lf 125355869667460) (lf 9298239956233342550032) (lf 125355869667460) (lf 125355869667460)) (node (lf 118211795902611) (lf 963864886311043116) (lf 118211795902611) (lf 118211795902611)) (node (lf 13577380161132323242088) (lf 1004411580500721714) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 86321394720907) (lf 3539327) (lf 86321394720907) (lf 86321394720907)) (node (lf 15906218125) (lf 927847081589604376) (lf 15906218125) (lf 15906218125)) (node (lf 1549291054145634328) (lf 8265069186607118663734) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 8121147509) (lf 990866690986770440) (lf 8121147509) (lf 8121147509))) (node (node (lf 1220629) (lf 878304194132918326) (lf 1220629) (lf 1220629)) (node (lf 66524279021593) (lf 8264979100320919928860) (lf 66524279021593) (lf 66524279021593)) (node (lf 1153045214564941984) (lf 8265123242996786741326) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 2023663) (lf 11408998442) (lf 2023663) (lf 2023663))) (node (node (lf 85837127663781805736280076) (lf 6420169578360718196752) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12027736546106338197510) (lf 864783495485456424) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16175145129) (lf 1004411578487455764) (lf 16175145129) (lf 16175145129)) (node (lf 3522847) (lf 828760193340211250) (lf 3522847) (lf 3522847)))) (node (node (node (lf 9597689991) (lf 3228003) (lf 9597689991) (lf 9597689991)) (node (lf 1035927981128999046) (lf 819747494782369816) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 5704933397) (lf 8043618181331607306286) (lf 5704933397) (lf 5704933397)) (node (lf 8255332403) (lf 122609640030268) (lf 8255332403) (lf 8255332403))) (node (node (lf 6346382602072256233604) (lf 107215269134360) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11289920815357227327522) (lf 1008922871206674456) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 53332555817045) (lf 9298086856935755857978) (lf 53332555817045) (lf 53332555817045)) (node (lf 16980598971) (lf 945832893065232396) (lf 16980598971) (lf 16980598971))) (node (node (lf 954848892909928580) (lf 954870336271843392) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 855786745484361882) (lf 8043735265026314502172) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1990887) (lf 8855446078252865290324) (lf 1990887) (lf 1990887)) (node (lf 8657838145) (lf 129754318340146) (lf 8657838145) (lf 8657838145))) (node (node (lf 778273) (lf 8043537100045640073232) (lf 778273) (lf 778273)) (node (lf 1900680) (lf 8855401018067335692328) (lf 1900680) (lf 1900680)) (node (lf 68727060930667) (lf 1004423674323501094) (lf 68727060930667) (lf 68727060930667)) (node (lf 3457327) (lf 129749620490300) (lf 3457327) (lf 3457327)))) (node (node (node (lf 92918464454791) (lf 3408241) (lf 92918464454791) (lf 92918464454791)) (node (lf 15637749897) (lf 963864884028997656) (lf 15637749897) (lf 15637749897)) (node (lf 134705007206611) (lf 7896161322331974303790) (lf 134705007206611) (lf 134705007206611)) (node (lf 68727597867093) (lf 1004423676470984774) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 7600842263877932630150) (lf 963877533110681628) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 16443138197) (lf 6420223628153316507676) (lf 16443138197) (lf 16443138197)) (node (lf 123709890977949) (lf 8265069192104676802624) (lf 123709890977949) (lf 123709890977949)) (node (lf 114852565098911132447113276) (lf 127553281785876) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1677910037) (lf 1080980466318344227) (lf 1677910037) (lf 1677910037)) (node (lf 516155) (lf 1134992876326813724) (lf 516155) (lf 516155)) (node (lf 16443613413) (lf 9298167939321234718810) (lf 16443613413) (lf 16443613413)) (node (lf 3350935) (lf 14093533244) (lf 3350935) (lf 3350935))) (node (node (lf 1237135) (lf 8043564121643404345360) (lf 1237135) (lf 1237135)) (node (lf 15906463885) (lf 8043564137036567134252) (lf 15906463885) (lf 15906463885)) (node (lf 139104396091565) (lf 14966734898) (lf 139104396091565) (lf 139104396091565)) (lf 3506491)))) (node (node (node (node (lf 1204357) (lf 3244363) (lf 1204357) (lf 1204357)) (node (lf 12953329809) (lf 8043735258429244735504) (lf 12953329809) (lf 12953329809)) (node (lf 62128917192783) (lf 864785694508711980) (lf 62128917192783) (lf 62128917192783)) (node (lf 16040943791) (lf 15570821224) (lf 16040943791) (lf 16040943791))) (node (node (lf 13624369291) (lf 3375485) (lf 13624369291) (lf 13624369291)) (node (lf 1053944579064422538) (lf 954863182198259736) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 9076798001593970114710) (lf 7084387493895012302902) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 7986896983) (lf 97865662087176) (lf 7986896983) (lf 7986896983))) (node (node (lf 5570207763) (lf 927848737165393964) (lf 5570207763) (lf 5570207763)) (node (lf 9076653869361651826838) (lf 7895990175650529263644) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 778331) (lf 1135012667536113728) (lf 778331) (lf 778331)) (node (lf 974943) (lf 8560199058696801173524) (lf 974943) (lf 974943))) (node (node (lf 14698373275) (lf 774698303697911824) (lf 14698373275) (lf 14698373275)) (node (lf 581699) (lf 8264961092519480180776) (lf 581699) (lf 581699)) (node (lf 66527500754985) (lf 1004411577950584844) (lf 66527500754985) (lf 66527500754985)) (node (lf 3326229) (lf 14093533264) (lf 3326229) (lf 3326229)))) (node (node (node (lf 9463472261) (lf 3539291) (lf 9463472261) (lf 9463472261)) (node (lf 88859811120682653817520134) (lf 819740897712504856) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 133605361377491) (lf 8855446056262632734764) (lf 133605361377491) (lf 133605361377491)) (node (lf 13577380161132188991568) (lf 1004423675128807474) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 10537246859) (lf 878307490117713936) (lf 10537246859) (lf 10537246859)) (node (lf 11142328850567594852390) (lf 1008911876090232856) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 104576584825608357357961242) (lf 954863184614424630) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8121131065) (lf 81373255860236) (lf 8121131065) (lf 8121131065))) (node (node (lf 10182728842672787832836) (lf 1008913531129298998) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 12416639145) (lf 7600923335263932383260) (lf 12416639145) (lf 12416639145)) (node (lf 942181) (lf 8855446074954330406990) (lf 942181) (lf 942181)) (node (lf 1958079) (lf 127554758180906) (lf 1958079) (lf 1958079))) (node (node (lf 121506572230805) (lf 7822122127965194256400) (lf 121506572230805) (lf 121506572230805)) (node (lf 13893165191) (lf 8043708250025619996712) (lf 13893165191) (lf 13893165191)) (node (lf 7315742763) (lf 1004418175557320724) (lf 7315742763) (lf 7315742763)) (node (lf 3424553) (lf 101160439021624) (lf 3424553) (lf 3424553)))) (node (node (node (lf 11208351879) (lf 3178857) (lf 11208351879) (lf 11208351879)) (node (lf 57728185999399) (lf 954855485616750616) (lf 57728185999399) (lf 57728185999399)) (node (lf 46734814781461) (lf 9297996778346138517550) (lf 46734814781461) (lf 46734814781461)) (node (lf 16443662547) (lf 122608834625604) (lf 16443662547) (lf 16443662547))) (node (node (lf 5301723147) (lf 116561319460888) (lf 5301723147) (lf 5301723147)) (node (lf 12282388627) (lf 981902372551442456) (lf 12282388627) (lf 12282388627)) (node (lf 51133398294557) (lf 9298113878533520130106) (lf 51133398294557) (lf 51133398294557)) (node (lf 16846250171) (lf 747678906567671828) (lf 16846250171) (lf 16846250171))) (node (node (lf 3691192343) (lf 1080971125838446656) (lf 3691192343) (lf 3691192343)) (node (lf 9224227823600260169882) (lf 9298113862040845713436) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1990851) (lf 9298239993616737894484) (lf 1990851) (lf 1990851)) (node (lf 17248952545) (lf 108863999754296) (lf 17248952545) (lf 17248952545))) (node (node (lf 778263) (lf 9297915697060171284496) (lf 778263) (lf 778263)) (node (lf 12175328519691862294538) (lf 8855419032465845207080) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 13429788193594314408036) (lf 14966669354) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3277107) (lf 134148203872324) (lf 3277107) (lf 3277107)))) (node (node (node (lf 9731907717) (lf 3506545) (lf 9731907717) (lf 9731907717)) (node (lf 25841543503883) (lf 94566053412888) (lf 25841543503883) (lf 25841543503883)) (node (lf 134155184283858) (lf 954858786567913518) (lf 134155184283858) (lf 134155184283858)) (node (lf 13724918087124272316500) (lf 1099000918181838922) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 18143082815497) (lf 107212853674012) (lf 18143082815497) (lf 18143082815497)) (node (lf 134152768077972) (lf 7822176177757792567324) (lf 134152768077972) (lf 134152768077972)) (node (lf 16980353243) (lf 7896161332227578953792) (lf 16980353243) (lf 16980353243)) (node (lf 141304224719085) (lf 7453286327881157722132) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 3825410069) (lf 981902379597906006) (lf 3825410069) (lf 3825410069)) (node (lf 1564859) (lf 7822194198753371848744) (lf 1564859) (lf 1564859)) (node (lf 7449944167) (lf 1135030259722158176) (lf 7449944167) (lf 7449944167)) (node (lf 3293449) (lf 16375513148) (lf 3293449) (lf 3293449))) (node (node (lf 1826959) (lf 9297942718657935556624) (lf 1826959) (lf 1826959)) (node (lf 15839346828) (lf 6863008545114027376684) (lf 15839346828) (lf 15839346828)) (node (lf 15906676909) (lf 1564732) (lf 15906676909) (lf 15906676909)) (lf 3408193)))) (node (node (node (node (lf 1597575) (lf 3490127) (lf 1597575) (lf 1597575)) (node (lf 319523) (lf 9298113855443775946768) (lf 319523) (lf 319523)) (node (lf 1513271052884099088) (lf 8855364991469339918380) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 8855513644349823500462) (lf 15838576735) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 15944059559947) (lf 3506557) (lf 15944059559947) (lf 15944059559947)) (node (lf 59926403964941) (lf 1080963973643681816) (lf 59926403964941) (lf 59926403964941)) (node (lf 8120967255) (lf 7600923349557583544374) (lf 8120967255) (lf 8120967255)) (node (lf 7986667575) (lf 9127460872) (lf 7986667575) (lf 7986667575))) (node (node (lf 12013707411) (lf 1135001672419401772) (lf 12013707411) (lf 12013707411)) (node (lf 35737953558553) (lf 783712105122873372) (lf 35737953558553) (lf 35737953558553)) (node (lf 1827035) (lf 8855392031758801862734) (lf 1827035) (lf 1827035)) (node (lf 2105591) (lf 9003056024455457079316) (lf 2105591) (lf 2105591))) (node (node (lf 18143888187405) (lf 954842291477086224) (lf 18143888187405) (lf 18143888187405)) (node (lf 1663171) (lf 7084387486198430908456) (lf 1663171) (lf 1663171)) (node (lf 13282196222757368004648) (lf 860280997248581652) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3391773) (lf 16375513168) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1155205) (lf 3375457) (lf 1155205) (lf 1155205)) (node (lf 100616656707719) (lf 954848888546885656) (lf 100616656707719) (lf 100616656707719)) (node (lf 8043744303020015894674) (lf 9298239971626505338924) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1153054011731837160) (lf 122607895085112) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 9731940485) (lf 92361661374488) (lf 9731940485) (lf 9731940485)) (node (lf 855780147877691534) (lf 954876376337989656) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 121510733439131) (lf 1135007169977974838) (lf 121510733439131) (lf 121510733439131)) (node (lf 8389615731) (lf 101164465455116) (lf 8389615731) (lf 8389615731))) (node (node (lf 10182981046451145187332) (lf 878307492936286266) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 1531963) (lf 864776898415689756) (lf 1531963) (lf 1531963)) (node (lf 942187) (lf 9298239990318203011150) (lf 942187) (lf 942187)) (node (lf 8658067569) (lf 828755795293700138) (lf 8658067569) (lf 8658067569))) (node (node (lf 720662262378037388) (lf 6346436645261274316816) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 127008023109831) (lf 7896161319033439420456) (lf 127008023109831) (lf 127008023109831)) (node (lf 15906726091) (lf 1004396186532397094) (lf 15906726091) (lf 15906726091)) (node (lf 3244331) (lf 1062950674377605176) (lf 3244331) (lf 3244331)))) (node (node (node (lf 13356032135) (lf 3178861) (lf 13356032135) (lf 13356032135)) (node (lf 1333122668064743432) (lf 1080956277062172696) (lf 1333122668064743432) (lf 1333122668064743432)) (node (lf 6241820693) (lf 9298023799943902789678) (lf 6241820693) (lf 6241820693)) (node (lf 16846315731) (lf 115455096930372) (lf 16846315731) (lf 16846315731))) (node (node (lf 9731956871) (lf 131954482479128) (lf 9731956871) (lf 9731956871)) (node (lf 133602945163411) (lf 1135024762163740696) (lf 133602945163411) (lf 133602945163411)) (node (lf 68725987057693) (lf 9298140900131284402234) (lf 68725987057693) (lf 68725987057693)) (node (lf 68727329366109) (lf 765693305882492948) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 5838921751) (lf 963883583041880142) (lf 5838921751) (lf 5838921751)) (node (lf 33539064438813) (lf 8265123215508996046876) (lf 33539064438813) (lf 33539064438813)) (node (lf 7852597349) (lf 981902374564741206) (lf 7852597349) (lf 7852597349)) (node (lf 3162371) (lf 120958627840056) (lf 3162371) (lf 3162371))) (node (node (lf 1319063) (lf 7822194185559232315408) (lf 1319063) (lf 1319063)) (node (lf 15772377291) (lf 9298167911833444024360) (lf 15772377291) (lf 15772377291)) (node (lf 13429788193594314358828) (lf 105014769451050) (lf 13429788193594314358828) (lf 13429788193594314358828)) (lf 3473719))) (node (node (node (lf 1138699) (lf 3228021) (lf 1138699) (lf 1138699)) (node (lf 96218878664843) (lf 864786790262095896) (lf 96218878664843) (lf 96218878664843)) (node (lf 134155184283796) (lf 8855401021365870575662) (lf 134155184283796) (lf 134155184283796)) (node (lf 16980549875) (lf 1099000918718709842) (lf 16980549875) (lf 16980549875))) (node (node (lf 10035389081661512728584) (lf 878304193193394216) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 65424633159703) (lf 756690507358601244) (lf 65424633159703) (lf 65424633159703)) (node (lf 139103322218709) (lf 954868682172563520) (lf 139103322218709) (lf 139103322218709)) (node (lf 9445872513900345131228) (lf 7748461254658811691028) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 3959660571) (lf 1135024766928781398) (lf 3959660571) (lf 3959660571)) (node (lf 35738222010401) (lf 774711502937882664) (lf 35738222010401) (lf 35738222010401)) (node (lf 6912794663) (lf 860280996443275272) (lf 6912794663) (lf 6912794663)) (node (lf 3244301) (lf 14093533252) (lf 3244301) (lf 3244301))) (node (node (lf 2214830097) (lf 9297996761853464100880) (lf 2214830097) (lf 2214830097)) (node (lf 1695823) (lf 7084387488397454164012) (lf 1695823) (lf 1695823)) (node (lf 7584211051) (lf 1826884) (lf 7584211051) (lf 7584211051)) (lf 3522881))))) (node (node (node (node (node (lf 286725) (lf 3260741) (lf 286725) (lf 286725)) (node (lf 6509830169) (lf 8265006115321614434320) (lf 6509830169) (lf 6509830169)) (node (lf 113813078204559) (lf 837764096744439852) (lf 113813078204559) (lf 113813078204559)) (node (lf 7449927727) (lf 778320) (lf 7449927727) (lf 7449927727))) (node (node (lf 5033517067) (lf 3408249) (lf 5033517067) (lf 5033517067)) (node (lf 129205167055019) (lf 1008901980485435416) (lf 129205167055019) (lf 129205167055019)) (node (lf 135804116164807) (lf 981880384332185646) (lf 135804116164807) (lf 135804116164807)) (node (lf 16443547861) (lf 630578719186059272) (lf 16443547861) (lf 16443547861))) (node (node (lf 79724123619464) (lf 92367030124579) (lf 79724123619464) (lf 79724123619464)) (node (lf 101717107957927) (lf 7895981168451274506268) (lf 101717107957927) (lf 101717107957927)) (node (lf 16980353237) (lf 9298122889031309770816) (lf 16980353237) (lf 16980353237)) (node (lf 1153060609204256988) (lf 1098959680723976212) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 10537361547) (lf 123158389522528) (lf 10537361547) (lf 10537361547)) (node (lf 11806492703664705568800) (lf 7895990182247599030312) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16040911047) (lf 1004418174752014344) (lf 16040911047) (lf 16040911047)) (node (lf 3457297) (lf 115462009143366) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1089541) (lf 3211609) (lf 1089541) (lf 1089541)) (node (lf 1876137) (lf 1008885489422041104) (lf 1876137) (lf 1876137)) (node (lf 102158438020456222074355730) (lf 9298113870836938735660) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 62129722695761) (lf 1004403883919212594) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 9887652997286160605194) (lf 3441023) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 11611234445) (lf 1008908577555300376) (lf 11611234445) (lf 11611234445)) (node (lf 8120868889) (lf 864791192066850870) (lf 8120868889) (lf 8120868889)) (node (lf 16577650871) (lf 8707664918298619166728) (lf 16577650871) (lf 16577650871))) (node (node (lf 14161240211) (lf 95665565057059) (lf 14161240211) (lf 14161240211)) (node (lf 35737953443865) (lf 7084387479601361141788) (lf 35737953443865) (lf 35737953443865)) (node (lf 106390194929471084095471648) (lf 8855401038958056620110) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 2056431) (lf 129753513033766) (lf 2056431) (lf 2056431))) (node (node (lf 85835946946058649289785356) (lf 1134986279256260624) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 11953940565910645915652) (lf 7896071247040891846696) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15638257833) (lf 1004403881905946644) (lf 15638257833) (lf 15638257833)) (node (lf 3408159) (lf 129757942218856) (lf 3408159) (lf 3408159)))) (node (node (node (lf 4764803079) (lf 3539297) (lf 4764803079) (lf 4764803079)) (node (lf 819750800968704134) (lf 1134992876326060056) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 6241820755) (lf 819750797746552878) (lf 6241820755) (lf 6241820755)) (node (lf 1990771) (lf 1062972119954849848) (lf 1990771) (lf 1990771))) (node (node (lf 10537246853) (lf 107213926793240) (lf 10537246853) (lf 10537246853)) (node (lf 1466419) (lf 113257751363608) (lf 1466419) (lf 1466419)) (node (lf 9224371956933029609626) (lf 864793391090106426) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16980599027) (lf 127552744914956) (lf 16980599027) (lf 16980599027))) (node (node (lf 117108525670533) (lf 927847081589604387) (lf 117108525670533) (lf 117108525670533)) (node (lf 102816351084699) (lf 8265069172313467502620) (lf 102816351084699) (lf 102816351084699)) (node (lf 1990885) (lf 8265123246295321624660) (lf 1990885) (lf 1990885)) (node (lf 8658034753) (lf 11946033202) (lf 8658034753) (lf 8658034753))) (node (node (lf 990879889489035404) (lf 7600815242275805528080) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 15570878600) (lf 9298113868637915480104) (lf 15570878600) (lf 15570878600)) (node (lf 15772246187) (lf 122606687125542) (lf 15772246187) (lf 15772246187)) (node (lf 3506477) (lf 134148203774012) (lf 3506477) (lf 3506477)))) (node (node (node (lf 9739988966106397196292) (lf 3342701) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 128104447402121) (lf 837764092583575576) (lf 128104447402121) (lf 128104447402121)) (node (lf 51132995510293) (lf 8855364992568851546158) (lf 51132995510293) (lf 51132995510293)) (node (lf 68727597867123) (lf 134155384815684) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 11745222791) (lf 878307490923020316) (lf 11745222791) (lf 11745222791)) (node (lf 16443187379) (lf 131949449314328) (lf 16443187379) (lf 16443187379)) (node (lf 123709890978005) (lf 7822347334334842257472) (lf 123709890978005) (lf 123709890978005)) (node (lf 114852675792889672658419772) (lf 9932668948) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 14429905047) (lf 1135020368882270286) (lf 14429905047) (lf 14429905047)) (node (lf 68723839311901) (lf 9298167905236374257692) (lf 68723839311901) (lf 68723839311901)) (node (lf 15906709733) (lf 1080981566367072342) (lf 15906709733) (lf 15906709733)) (node (lf 3293443) (lf 13288128572) (lf 3293443) (lf 3293443))) (node (node (lf 1269903) (lf 7084333429808762830864) (lf 1269903) (lf 1269903)) (node (lf 8634058124478159274122) (lf 7084333445201925619756) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 15906726061) (lf 1044940128319766570) (lf 15906726061) (lf 15906726061)) (lf 3359035)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211591) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10805813393) (lf 927820696129224720) (lf 10805813393) (lf 10805813393)) (node (lf 1071978770998050958) (lf 7896071249239915102252) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16175194319) (lf 14765514844) (lf 16175194319) (lf 16175194319))) (node (node (lf 13624254603) (lf 3539321) (lf 13624254603) (lf 13624254603)) (node (lf 1053944579064430763) (lf 837769590141796376) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 999917328870719638) (lf 1080959576134516782) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 8121147495) (lf 8707529810309797806088) (lf 8121147495) (lf 8121147495))) (node (node (lf 1204243) (lf 878301994438541356) (lf 1204243) (lf 1204243)) (node (lf 7010591510958326464662) (lf 6862972507520915324956) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9298167940976811344028) (lf 9298167925027583557696) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 1056831) (lf 990873288056537108) (lf 1056831) (lf 1056831))) (node (node (lf 14698111123) (lf 138551552344184) (lf 14698111123) (lf 14698111123)) (node (lf 140750441922720) (lf 9297942731852075089960) (lf 140750441922720) (lf 140750441922720)) (node (lf 15503777959) (lf 1004400582834143244) (lf 15503777959) (lf 15503777959)) (node (lf 3195157) (lf 127556905664586) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1409392645) (lf 3440987) (lf 1409392645) (lf 1409392645)) (node (lf 1368103) (lf 756690501989793816) (lf 1368103) (lf 1368103)) (node (lf 133605361361107) (lf 9298122878036193493036) (lf 133605361361107) (lf 133605361361107)) (node (lf 13577312605488510992464) (lf 1004413779524010034) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 95117487743115) (lf 107212047581200) (lf 95117487743115) (lf 95117487743115)) (node (lf 129753983303820) (lf 954868679756480536) (lf 129753983303820) (lf 129753983303820)) (node (lf 1794139) (lf 927841586850152502) (lf 1794139) (lf 1794139)) (node (lf 70926621122665) (lf 1098953083654275080) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 15944596496403) (lf 878307492667850806) (lf 15944596496403) (lf 15944596496403)) (node (lf 11511308765289750265880) (lf 8855274910680699322396) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 140752589668512) (lf 8855419053356566134862) (lf 140752589668512) (lf 140752589668512)) (node (lf 2023647) (lf 11409063978) (lf 2023647) (lf 2023647))) (node (node (lf 85837127663780156267462668) (lf 6862891436130552741904) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12027736550504384708614) (lf 9298023796645367906344) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1080992019110461608) (lf 1004413777510744084) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3162407) (lf 1044936275599523896) (lf 3162407) (lf 3162407)))) (node (node (node (lf 10134560903) (lf 3260771) (lf 10134560903) (lf 10134560903)) (node (lf 1035927981531652230) (lf 837761893560287256) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 51132995625029) (lf 8264979110216524578862) (lf 51132995625029) (lf 51132995625029)) (node (lf 7718199347) (lf 122610311200828) (lf 7718199347) (lf 7718199347))) (node (node (lf 1171471) (lf 113262784528408) (lf 1171471) (lf 1171471)) (node (lf 11289920813158002606098) (lf 1080980466318344216) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 68725987057755) (lf 8043735281518988918842) (lf 68725987057755) (lf 68725987057755)) (node (lf 16846315739) (lf 1098955282677530636) (lf 16846315739) (lf 16846315739))) (node (node (lf 1237015) (lf 963877535526600768) (lf 1237015) (lf 1237015)) (node (lf 1126004372998078634) (lf 8265096193911231774748) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1892547) (lf 1008922872817385556) (lf 1892547) (lf 1892547)) (node (lf 17249050865) (lf 134152364916786) (lf 17249050865) (lf 17249050865))) (node (node (lf 221199) (lf 8264898028930557345808) (lf 221199) (lf 221199)) (node (lf 1663051) (lf 963862687287787560) (lf 1663051) (lf 1663051)) (node (lf 62129722712109) (lf 1044957720237375526) (lf 62129722712109) (lf 62129722712109)) (node (lf 3506479) (lf 1099005860212703292) (lf 3506479) (lf 3506479)))) (node (node (node (lf 9731907719) (lf 3441009) (lf 9731907719) (lf 9731907719)) (node (lf 1044936279962468488) (lf 981879282806915096) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 121510330785941) (lf 8043735274921919152174) (lf 121510330785941) (lf 121510330785941)) (node (lf 112434676557187077582389332) (lf 1099000917913403462) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 1187857) (lf 981891931620196380) (lf 1187857) (lf 1187857)) (node (lf 1515669) (lf 6715371533333206204444) (lf 1515669) (lf 1515669)) (node (lf 14832853205) (lf 8855365002464456196160) (lf 14832853205) (lf 14832853205)) (node (lf 114852675792886373586534460) (lf 129752305074196) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 31337759301641) (lf 1080980466318344259) (lf 31337759301641) (lf 31337759301641)) (node (lf 516151) (lf 6420241649148895789096) (lf 516151) (lf 516151)) (node (lf 1941733) (lf 1135026961187274842) (lf 1941733) (lf 1941733)) (node (lf 3178761) (lf 14764703804) (lf 3178761) (lf 3178761))) (node (node (lf 1564823) (lf 8264925050528321617936) (lf 1564823) (lf 1564823)) (node (lf 15906611341) (lf 8264925065921484406828) (lf 15906611341) (lf 15906611341)) (node (lf 16175177901) (lf 12819300408) (lf 16175177901) (lf 16175177901)) (lf 3522875)))) (node (node (node (node (lf 1597573) (lf 3293515) (lf 1597573) (lf 1597573)) (node (lf 15100813457) (lf 8265096187314162008080) (lf 15100813457) (lf 15100813457)) (node (lf 53331750412305) (lf 9298023798844391161900) (lf 53331750412305) (lf 53331750412305)) (node (lf 16040911055) (lf 15570108511) (lf 16040911055) (lf 16040911055))) (node (node (lf 13624500363) (lf 3391869) (lf 13624500363) (lf 13624500363)) (node (lf 1417261) (lf 963870381587218456) (lf 1417261) (lf 1417261)) (node (lf 6510272597) (lf 8264979114614571089974) (lf 6510272597) (lf 6510272597)) (node (lf 7986896951) (lf 101164197019656) (lf 7986896951) (lf 7986896951))) (node (node (lf 5570453523) (lf 981891932693938220) (lf 5570453523) (lf 5570453523)) (node (lf 9076653868811560468630) (lf 8043564128240474112028) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 778327) (lf 7896161339924160348238) (lf 778327) (lf 778327)) (node (lf 909407) (lf 990873288056635412) (lf 909407) (lf 909407))) (node (node (lf 8043618171440365453450) (lf 819734300642705424) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 614467) (lf 8855256902879259574312) (lf 614467) (lf 614467)) (node (lf 66528037642281) (lf 1004418175020449804) (lf 66528037642281) (lf 66528037642281)) (node (lf 3424537) (lf 14764703824) (lf 3424537) (lf 3424537)))) (node (node (node (lf 10000343173) (lf 3244381) (lf 10000343173) (lf 10000343173)) (node (lf 100617059377319) (lf 837755296490422296) (lf 100617059377319) (lf 100617059377319)) (node (lf 120410953375891) (lf 1008900882584829996) (lf 120410953375891) (lf 120410953375891)) (node (lf 132507192107241) (lf 1062972119552196658) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 11610988683) (lf 1008913528579162128) (lf 11610988683) (lf 11610988683)) (node (lf 11142328850567594852366) (lf 1080969471201902616) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 104576584825608357357895706) (lf 8265123229802647207990) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8121032761) (lf 666609715228344332) (lf 8121032761) (lf 8121032761))) (node (node (lf 10182981046451145187346) (lf 1080971125167358006) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 106115288719529) (lf 7822284264148849655836) (lf 106115288719529) (lf 106115288719529)) (node (lf 827459) (lf 1008919574282502222) (lf 827459) (lf 827459)) (node (lf 9445859000902036996286) (lf 129753781469226) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 88521223348365) (lf 8264843985735028801552) (lf 88521223348365) (lf 88521223348365)) (node (lf 15503909063) (lf 8265069178910537269288) (lf 15503909063) (lf 15503909063)) (node (lf 7181262891) (lf 1004423673115541524) (lf 7181262891) (lf 7181262891)) (node (lf 3457321) (lf 945857082321043512) (lf 3457321) (lf 3457321)))) (node (node (node (lf 13355835527) (lf 3211625) (lf 13355835527) (lf 13355835527)) (node (lf 57727112241161) (lf 963862685005709336) (lf 57727112241161) (lf 57727112241161)) (node (lf 64327135158293) (lf 7822284274044454305838) (lf 64327135158293) (lf 64327135158293)) (node (lf 16443662515) (lf 111057050353732) (lf 16443662515) (lf 16443662515))) (node (node (lf 3154239495) (lf 117660831105048) (lf 3154239495) (lf 3154239495)) (node (lf 16308953267) (lf 1008923970718318616) (lf 16308953267) (lf 16308953267)) (node (lf 68725718605853) (lf 8265105217603160948794) (lf 68725718605853) (lf 68725718605853)) (node (lf 16846119099) (lf 93468420816916) (lf 16846119099) (lf 16846119099))) (node (node (lf 5838675991) (lf 107215269593152) (lf 5838675991) (lf 5838675991)) (node (lf 35738222026797) (lf 8043744272225569259548) (lf 35738222026797) (lf 35738222026797)) (node (lf 1089999768121016514) (lf 1135023662652391508) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 17248952513) (lf 111063023042616) (lf 17248952513) (lf 17248952513))) (node (node (lf 516111) (lf 6420241635954756255760) (lf 516111) (lf 516111)) (node (lf 14698537163) (lf 981877085797302312) (lf 14698537163) (lf 14698537163)) (node (lf 13429734148749317144620) (lf 1004400584847409194) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3326259) (lf 1098993765584617540) (lf 3326259) (lf 3326259)))) (node (node (node (lf 11342520453) (lf 3539313) (lf 11342520453) (lf 11342520453)) (node (lf 90068884478223274941366282) (lf 1135001672419213336) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 120960574963860) (lf 9298113871936450363438) (lf 120960574963860) (lf 120960574963860)) (node (lf 13724936101522781798484) (lf 122609640030288) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 44531361882121) (lf 1135014318951071772) (lf 44531361882121) (lf 44531361882121)) (node (lf 1499191) (lf 7895963154052764991516) (lf 1499191) (lf 1499191)) (node (lf 14832853149) (lf 8043735284817523802176) (lf 14832853149) (lf 14832853149)) (node (lf 141304224719069) (lf 801722102901522452) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 3825410057) (lf 1008923977362178134) (lf 3825410057) (lf 3825410057)) (node (lf 1564855) (lf 8043555127638289121320) (lf 1564855) (lf 1564855)) (node (lf 7986815079) (lf 122608834625599) (lf 7986815079) (lf 7986815079)) (node (lf 3326217) (lf 13288128580) (lf 3326217) (lf 3326217))) (node (node (lf 8191210140627507527822) (lf 7084369458605781860368) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 129757137682572) (lf 7084369473998944649260) (lf 129757137682572) (lf 129757137682572)) (node (lf 16980484269) (lf 1826876) (lf 16980484269) (lf 16980484269)) (lf 3440961)))) (node (node (node (node (lf 1204363) (lf 3211601) (lf 1204363) (lf 1204363)) (node (lf 352291) (lf 8265105194513416765456) (lf 352291) (lf 352291)) (node (lf 1728595) (lf 9298086849239174463532) (lf 1728595) (lf 1728595)) (node (lf 1974385) (lf 15839518828) (lf 1974385) (lf 1974385))) (node (node (lf 15944059559941) (lf 3539325) (lf 15944059559941) (lf 15944059559941)) (node (lf 59927477723149) (lf 100063611633688) (lf 59927477723149) (lf 59927477723149)) (node (lf 6510272537) (lf 7822284278442500816950) (lf 6510272537) (lf 6510272537)) (node (lf 16577880279) (lf 127552476479496) (lf 16577880279) (lf 16577880279))) (node (node (lf 14161191059) (lf 1135014320024813612) (lf 14161191059) (lf 14161191059)) (node (lf 66524816023607) (lf 6863008536317934354460) (lf 66524816023607) (lf 66524816023607)) (node (lf 1827031) (lf 954876378753957966) (lf 1827031) (lf 1827031)) (node (lf 2105583) (lf 101166210285606) (lf 2105583) (lf 2105583))) (node (node (lf 33537050976269) (lf 963849490866044944) (lf 33537050976269) (lf 33537050976269)) (node (lf 1728707) (lf 8264979106917989695528) (lf 1728707) (lf 1728707)) (node (lf 13282196226605860044840) (lf 1004396185324437524) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3473693) (lf 120960372670546) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1220741) (lf 3408225) (lf 1220741) (lf 1220741)) (node (lf 127005875314855) (lf 981870486713761816) (lf 127005875314855) (lf 127005875314855)) (node (lf 8929188018558074372242) (lf 1135001672419835948) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 132507124990184) (lf 1004411580903374904) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 95118293082253) (lf 92363473354776) (lf 95118293082253) (lf 95118293082253)) (node (lf 1071961176664260774) (lf 963883575726948376) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 120410684874907) (lf 7600923351756606799930) (lf 120410684874907) (lf 120410684874907)) (node (lf 8389615707) (lf 9395732492) (lf 8389615707) (lf 8389615707))) (node (node (lf 10537312403) (lf 927848738104918074) (lf 10537312403) (lf 10537312403)) (node (lf 33539064487979) (lf 9298023790048298139676) (lf 33539064487979) (lf 33539064487979)) (node (lf 876611) (lf 8043744303011894837332) (lf 876611) (lf 876611)) (node (lf 8658067553) (lf 990885382684442666) (lf 8658067553) (lf 8658067553))) (node (node (lf 8117288054694580748428) (lf 6420223621556246741008) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 8486466157489704943750) (lf 8043735271623384268840) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15906726059) (lf 12819152934) (lf 15906726059) (lf 15906726059)) (node (lf 3309867) (lf 1098979471933440056) (lf 3309867) (lf 3309867)))) (node (node (node (lf 7305658333200028598407) (lf 3195245) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 12416524455) (lf 92367030124568) (lf 12416524455) (lf 12416524455)) (node (lf 7852433477) (lf 7822347324439237607470) (lf 7852433477) (lf 7852433477)) (node (lf 16846315699) (lf 122609640030276) (lf 16846315699) (lf 16846315699))) (node (node (lf 11745239183) (lf 13087211544) (lf 11745239183) (lf 11745239183)) (node (lf 133603213598867) (lf 1008926169741606936) (lf 133603213598867) (lf 133603213598867)) (node (lf 68725718556701) (lf 1008908579166224442) (lf 68725718556701) (lf 68725718556701)) (node (lf 68727329366077) (lf 8560054943508725055508) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 12282159251) (lf 1008919579315667022) (lf 12282159251) (lf 12282159251)) (node (lf 68723570860077) (lf 981870488727535644) (lf 68723570860077) (lf 68723570860077)) (node (lf 7047258181) (lf 9298140915524447191126) (lf 7047258181) (lf 7047258181)) (node (lf 3187075) (lf 127555697705016) (lf 3187075) (lf 3187075))) (node (node (lf 1319055) (lf 8264916043329066860560) (lf 1319055) (lf 1319055)) (node (lf 14698504331) (lf 1080956277599633448) (lf 14698504331) (lf 14698504331)) (node (lf 139104396091627) (lf 122606955561002) (lf 139104396091627) (lf 139104396091627)) (lf 3522871))) (node (node (node (lf 1006739467) (lf 3277173) (lf 1006739467) (lf 1006739467)) (node (lf 129204361732267) (lf 927837185984806936) (lf 129204361732267) (lf 129204361732267)) (node (lf 1761367) (lf 963865985822670894) (lf 1761367) (lf 1761367)) (node (lf 16443662549) (lf 1062972122370768988) (lf 16443662549) (lf 16443662549))) (node (node (lf 79724190736521) (lf 878307491728326696) (lf 79724190736521) (lf 79724190736521)) (node (lf 93694038668630720082395158) (lf 9297915703657241051164) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 123709890928797) (lf 9298113881832055013440) (lf 123709890928797) (lf 123709890928797)) (node (lf 1153060609606975724) (lf 8560117993903508357140) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 6107144219) (lf 1008926176385433690) (lf 6107144219) (lf 6107144219)) (node (lf 11806208975238779568160) (lf 9297933724652820332584) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 16040927463) (lf 12818907144) (lf 16040927463) (lf 16040927463)) (node (lf 3260685) (lf 14764703812) (lf 3260685) (lf 3260685))) (node (node (lf 4362346525) (lf 7600923328666862616592) (lf 4362346525) (lf 4362346525)) (node (lf 44535523139655) (lf 7600896322462261133356) (lf 44535523139655) (lf 44535523139655)) (node (lf 7584211047) (lf 14966898758) (lf 7584211047) (lf 7584211047)) (lf 3547567))))))
set_option maxRecDepth 524288 in
private def p29732 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x445e01983a6a22b04ec889ceb3074d1ed644587b48fb7222c3ed51118e0e0b3a887cf610dbe3d8a886c6110c79442e0328e96a213019474c51078cea0e9c882c8091101440e08990caa20308441c750ff8f26220287ec05d0b1e0efa87dc0e701c600921d3c393074d43e600b854904593b167758f6f033e3b1287bc44b08c6117c786443f873e10fa76ac46308be3b5287ac37901be21ea879c543045943c62c2907700220932877c17d035543b6100884703561e8e3ff87a2a1d706ac14f81a8a1d31b341a750e7850e0d3a872c4a70946126456b4a918c1a182c2ab488991162222526ca9121ca294418f8a4ca1cb0cac1928b9295230cb41918329152123fe87288c1065623fa872c32d06522332871c5850b5d412e2ab85af0d8e412a865c393006604e475983a6887f198421f4ca7994e432a870d0bb167a2cc41ab8b0c8167061c05981bca1bf1d3c2f686fea1bb147c35183b70925436e7c28ef108aa3e8221fc129087d43665e28ad100ca286a86bc90b12ae0c9c46f50d5873a171c2ab50bba17630541ac8c06a1a700f4156822ca1a32b8c5ed8065144d433e2a7801d04990d461ba8350a19b00e4028807a994f329c193831d1731329e5d68321194d432e54f8a5f06362ae2864c11f0881431e00b801d00f5431601b814d2187006c03d50c180a2093285fc51d0a3e10ea85ec58d0b121cda167c221059d42ee1ae8363198d42e63668350a16f16d410f829b207d412e3a7904a871b1d4c1c650b5873e10fa859c579008e167403588590eeb20ec3ba4f8d9f1a3e4c1ff8f9ca02b161412447c9a02a1f22858c0d105710d4e1ba8352a15f0dd43668352a15b06240e150ab8b8e025c14950a9841e02fc08442c386f20b0a853c37304220e2275cceb91d7e0a6c76450a58abe1672851c2bf2143186430a855687470e4c1d1509f843e020413c452f8eaa14ba3ddc29d0f75427674b80f71d79426e77181731d2d426639e86e8902f0e5c2db88172091425e01883a8a093087c04382788753158c1d447bb8ac616d41c9821f010200c413c87bb0751202641d88088f2720ec3c94ff98726068481790471d67202c3cac7f10f293ac67588eb308a63ab23dec58f1ff11ec61b9875920911e1e3ac852c8d2f1d4c38141598836082c3a485130c060dc4068833d107a210445188730f4a1f24450878710e2425415c80fb01fa18c431982710af6011404080290b6a156c13c87bf0f7a20ec4418767109a1ec40078541046a056434b81d90e3205ec35d8352a12b180c1b880d1056d424e06f8108a1231d4c1c7508f8c06174c318508d8e820e0a845c5130e92106c2935089842a0e3a843c3930ac60e923f2c5610fc94216086878ca1070e6c290851f077d420610b905e8fa31d64840410d91221f42083c10d03be041a840c51b043214ba83fc0e1020941f6094844286070dbc181507b805a0e9403390798ee2200a83bc56b0459413e1b5904ea0eb00b41d250738736015c07583be85bb00947fe82dd062541c62b5906f854e41b601e822ca0d71fcc834c8a30f91419e0f081f30209419641f879d91321e72831c7490a26180420186330d93405440c46c78d921b1c2ab5061842a417e06f810aa0bb170430e439186e60e4282dc5690b5d41660bf84b6a0af180c31950558c0608c415c440f8a4203ac20750538d9e10bc26250518ff6210e4228842a09f08341c341d386de08c430182b903a60c12826c6c503060d0a825c60b0e6d412610c8390838f037c10a8102838b07140ed81c6a07f150481f85daa08f11ac089813aa08b15f402583ae8ee3224c3b850438c221902820c541207f21744488848a07b189c81dc5b30bad40e62da829d0bad40de1d285db206b2014430c88310c140c636f86768f7740c43dd47658eca21fc33b50338d4e059c1894811902240c64488800a05f1594019846b075140b631c86370e6d40ae22b8115027540a6353816709211e464348790a04f068405550258c1e1902811c1df03ba0b0c3968314a04316fc2ab8021052521ee30882c28c8b1b2c26245dd811a03322ecc51b0a5d14ce2ee85330bb118fe31f871f0c891da62d985da8ec315743b887750ec21da443d8859203f19d429d859ca03b05dc35a89a4a0371b541a75019800e001480c4119823604640fb47078fa2224443c440f8c36103a160c37905811c16382871b0e0d406632582cea02f1484207500da01a1eea80ac8a310d5203644888108ebf1d7c406501391221eea407c80f10251f9636f85da8edb1db43f248258eca2092808c59d10af1d8442b466f8b3a14ec33747d58eca1f52407c761101d208e40a88831045205e1e988170f7d403e408900d91222172805c73d0c650af61bc82bc902f1da440b47af91221eba804c7d3200f220c3de50058af61672801c841200321cc3c34fff82c205940124ffd82c6057c012438f86e60e3a7fdc0d101f93fe602e824c9fef14741eb840e9feb08441c74ff383ae073c36083450dd60e163f388a3112901ce1b5838480db01b403980249fe3028407c4fef894a128c24b8ada9427286c50b849d14253fb60ee81e503853fae3918721036a06e40fb4fe983be079c0e14fe78e461c6c0c483509fcb3dcc3138f709fc73d343138f4a9e33112422c8f189fc30e4c23083a29fbf0a7c14d8eb89fbb155403880770049) (ReplayFast.packedGroup 6 0x10028dec0a1237947063a88501228946fe15e82c30c2a0a4a8bbc5010ea245da8dec0d104e603ec84a90690f0546ee7fe8314a37313748d951b78dae13228dac07920c146ce100841b0142422c8328841039e400407d40bb817602bc012469b8bde18fa303c6c102fa0db426e873f0402144c41e883f0fce1e7443f8345068606ac0d686eb0dd23fc404085b50c96044c2eb885d202604344248277059e1a6c303884ea363106c82851538c02454a8d7c3cf07ed46b606891ab80e6457407d51a78da2469a8d4c0dd0215469e0c682df06a9469606f91a384f60b028d0c8770c61467e0ca84c68f4f1e743d3519d8b5a18fa8cdc3e707e9466637591978f46227a8cac079020d464e070810aa323060c3628344a31f060c25b518d81be42a28c5c3b30aad4626028824aa30f0f040855185a266149a8c1c5850495141610985050a59435e3c487a121ad4606280852ca1af435c07c517f8316131a8bec1e7020945ee0bf84d70d7e12da8bcc3d7098d41961009064a2ef0864296515f8182083c8af517587b602628b9c3d7081d450636088ff0c0609cc43590690fce450415b5171818204227f9c6c10dd63fcc44a9069056d44ae109912aa2df0f5c8b6c1950dae131a8b5c3b1081945a609981aaa2cf0ec4208872d092518d606181088c5f18d4385862ea2cb0804293516383fe45863a58072a2bf0384084515d8f121fea8adc0df05810a9603982a50f8a1fe28acc74d00e5455e2f886810df941968459065035945562f59024a277037c89d50518e9a01cc8288526a2a7034c200515190e218ca8a7d105074145368828678a2972a44320514981860fea43bc7fd10ed451e3ae8800a28b085c296514388be3d4a8a0c1cf068910860bf86bf084212d289fc527227b210c43a513b8c220b0287bc61b0581206640c8402a1b743dc86d51399d36117c751478b81fa1e2c3195137a0021e7a412c825100d44d635f84b4a2671bac43f883ea263422c897d00301f944b606081bea257140c296512990121eaa893c21107214496026804f03ed448e2b385aea2430764429511f81f618c43c5c78b10ed439e3078410a1af073c0d650b1806a0334851c01900f5423e2b29106a11b159c871507b8c1e18ea83ac3b10925418e06980fca0b317bc82150478066441a81bc8710c61409e30882bea0471fbc4234ff98136041a7f8c6e90ac21baa0acc37502b10b761bb82dc9fc30e4c81b466f8aba19ba653c379214529361c9907a91ff1cf484748ad805e409a455c41520c522a60fe8ff0914f0de48734817810e205a451c8ff21ad22661b890b0912f293465347878a361e1a449c36b21190ea61c983a891230e4c83a488380663fe2439c7570c81211628a90589077078481148338066411a165c22105950e1e1b58386856f0dc415b4279843e09e213bc21f04ed149e2898526875f0e541d7430586de0c1211ac21d04690ae61b882b887a70e5c1e9430186de0c0217fc36f05fd0ad61b882b485a3088416842cd84420b321c1c36b07050e061b5838086ff0dac1bf43a587260e923ffc0331fc10e861c983a088470e6421143ad872a0eb2213c399084d12de28a84b68803146420047a58ffe1e923fec7ff0ff91fbe3ff87ee8fbf1ffc3ef478b8ffe1e2a0ecc84503b11e8642287a0903b211440e47f1908a20ca3c4c8450f111e664228798801f1fc400747818fe21e023bbc7f10eed1f5e3f887d68ecf20ec3b3487190e621c240dc87310351f3643987cc8f8b21cc3e247b790e61eda43fc899112d20b644c882c8fd322643f447c391321f0a427c8a3109d1dae451876a9057228c4154819914620623f3c8a30fcd1f6645187d890d321a443f483990d220e2414c869105120de4418836902b220c40a477d91061df2413c893104d207e449881e90932244424475d91221d72410c89110411c664548718914b22b438c48a1914a1c62429c8ab0e3121464538718909f228438c4541909e1502426c84d0a81212e4258540909321242a047ad90a615023d5c8510a8107663d581d88f531ea40ec47a58f5a07623b5c7a503b1003e3b5800e8ecf1d9c00747638ec6003a3aec75d001d0d0e1b68342868b0db41a244b58a2a12d2202c5190809100e28c840287a30e5c1e843d5872e0f52212c39908493c662308f18a1e3098c87850e986ea43a2322c51d0c8914be28d852ea19b0984866438d86e60e3285cc375217143261cf90c8a117082c845504f8e9a413a824c5b72091447610a9092a0fb198483e502f872640ba826c36d209941161ca9044a0a71474829487b86f221ea80dc37520350afe1bc82be858b0de416244138a42104a260c51d09810f9e1ce83e6881b1484206440b8a42102a208c52108210c461bb8310862b0ddc18a431786ee0c5a21dc39f08750d561ba8354869f0dd41a7434d86ea0d32221c39f088510f61cf843c892b147c24a44938a3e124a248c51f09210c3e1bb830e86270ddc1894ff586ea3fd21dfc39b077d11061cf8440891b147c246448f8a3e123a1c5c37307150e261b98388a237183c7fb44c98a3a1322262c51d0989130e28e84c2898f1474263452b8a3614aa294c51b0a5114b628d852ca1fb0e6c87e50d38ade434a85fc39f217d44661089090a053147c814503386ee40ca445c113059e421409d479791161e5a3d3c7a703b1)) (q (ReplayFast.packedGroup 6 0x36fc1bc826320294c6e01683a720f201a298cc77700d54c5e192832b17ed43ce1bb8379048e00441bb837921e60922972c2a925c94b4e13092d2a62b15b437d8688a62712e421d531188d6440a987c04700d54c360b8806aa617020405253098b8e025c14a5307a4961672982c5b510914c0e2db83d2a60312a46ac4c418aba310297fc4a10952287a97eca21134a127c51352fb932e0c7c4cc4c418c96310297cc37706f24bde2c7805d049d4bd690e81aaa5e705dc0354c418d62118c33a4a7d98820c9453e52f18caa1a22977c37506ee4bb6094866105c14bae43085da994b34441928ca4a5d30dd41bc8373154629f41398a68a5cf0dd41bc92de97f7305418e8bfaa5cb0dd41bc91d8a5c70c7c18e813921fe19d2970c33f0b6a427a96fc08d05194b7602383aea5b715e485252d98c9e045c21152d78c9619d296ac65521914b4e1bb837900a2091a968c6030c614b3e1b686c1109d46ae3a582092355197e21c84948cb7197c32d52cd8d821baa929c02521f6494a965c75522894b2638e8492a58f085c29752c583be405a961c71d0e5a18f2960c0c1041e070a95fc045005a01ac83c83a2a57b065436b84c4a303036c06e8024a2bb1d448c048a9915245741c3434382fa1b041a1478784321e1a95dc5f70e054ae63528316a56f1cfc2678526a56b085c2ec529d8416105c40b43058d3a05741824ff5858646fc38f8ff4a23b0da413991dea0c3085406f911d253a4182959c4dd03594ac626e8bc6a2f305f41b09178a3330d848cc5179a2f2477a88ec215223a4abe1998388a5573ff401282d5062546d6161871f071d44768da911d011a037c10a838f0e361c7c16190cf20c200d402890c1004a152c9558293031a4ab616c8350a557030c88e4f018d260c9435c4eab9d5605cc78052a989ae13546a8518b8402462a953c32502aa1a4c18252a58942129c6a052a382ce1252950c6bf23094a7e093812303ed4a7616082bd0e3e18641c883390666430294dc6bf09a6426227fc21309fe14aa94cc375031207da914c0e90c1e48a294bc18906a54a560c5923187ba131a0a0c509028e05040124d3b8522184c9184a2b8182041a507ca0f1ae228ac20b8d3a941f283c20d84191a6d283e5138415141d4a4e30d80eb0821490e9218c3a830f061c8bac0e522e94a460638145038946461ab827323214a3e1a280730fd21fd2946c08d22b1490e61b841b13c5463e92183a4a2b316fc14847c5841a45623e0c6c5231d1c2e139835705461f043e290690ff20adc3858072a51714343815289831242e292dd26b032a467c1a9518b82fa1b14268834522f3496c0d651578a0e1b2c1eb917922ae13041f881e7085e178c8c5840ca50f034c0fe841723ce400e80180faa4371d24105921a8483039c12082c2a41b483407d5285806a0332941c42909214a060228234a4e3186c938527f8d7e1baa93ed25b035549ee40d8840a15b032c8564141830a05040df527982ce124a3efc7df114949de06980d118d13fce1398ff2a30b1cfc8c25275a1f60b0a937d26f08521c942625273873e0e74261527181d60b0a937c429098612441ef8ffea4db103c85590f6a4d70f7c0c984c6a4d313ec295526387ae498a933c15d0d3a4482932c7a10355498e38d871f24c3131c92fc1e7202d44de07e91370355492619b83910e3a1c7c924525da32e06b292dc7a10fd946660be86c1233206b281bc5d308361cfc845913310821c4481b52598abe0e9292bd1970dd1495601d80cca25f0194897525384fa0b02928c36d0fce1dac1a1814f058e0c4a927c17f096949360f384c6a497215c4255249846e0b0c0f68314830306041a150f781d643da923c7811015491640583a4a4871674920c857100548fe2f78872a3b7084c8ed523d8762104291dc6d505060d4a900c3752401449601b9125004948e61d8840aa46f449403d523583ce042a919c363243d48c62e39016a2f31b2c8bc522f8bda1902241c7f102fe1afc0ec8483096948b61da840ca457062c27681c2a0a30834828519f85220a342e3919ea4530ed4208522787620f0a912d0ab07e1488e09981a8a443019407e521f80e606b490ec7a10ff5205e06980fa896f205c25b521b8c02034c88f52198eaa41628f2c74f0bda410a8f0d1e504f60e3c0ed81df23c1485e0ef838ea42b1d5c844406d830a061c03651dd82fa4772909c185030e0092908c22f04dd47761b091dca1230854848520f896a112c372520da0021ea2905c189215d482638e87250e05481e3c08866a40b09cc79652038d3e1cda900c6d106a2196e32d8736a3ff08448fec757071d47ee30482b6a3f3084485651f78e3e0b0a8fac031015147ce36a8352a3e310a42628725092147be13885cb055d47b60688603223d47ae1b3874100e5181e1b08606a3d3034407d51e789ba1cfc29351e584f61c6c38f835303ce468a8f1c84110e2400441e906901a2180c82b889904ae03f28f0d1a30e4e0d4a8efc17d23bb1b041a251db8eaa14b28ecc5bf051d473630880df0c86473408551d78eaa44aa8eac74123a1474e3ab8642a3a301cc37591cf90fe1fd28e6c26710f5472e3a79154a39309cc1a251c78b5a0f3288dd11b07ae03a407284c3086200928e2c0c1232914163a88504a387062c8bc4147818e051c0df51338e9244cc8454401879e) (ReplayFast.packedGroup 6 0x156c2af8e6483d703d46c640078e521c8400387031b46001c0f582f310323a0c74086e31ca5206640c86dd0dc2394240cce7f0dbe393a0f5cda31c32146c28e82f305de384c7128df10d6635d46b784cd09a2355c0a48b6c800f03d40038d89055a20646ef8cdd1b763864394872103c607ac17181c11b520d4c6d383911af933766dd8d9f1b6e1ca40f58da506aa36a439487210a36078c0f5851d0dc20cfc0e0870119b9377e07a8d8910320ab470c87290e42078c0f582eb05e20d540e08da91b4e0e4435b90e0999f12c46674819855a434c01e856f0e5207ac2df808d05260d44175808d22b216fc394872103c607ac0e087010bba47342fc40078ade1ccc3948721000e16fc15482f30e02190c2fc40079bbe38641c9855f1b1a20641f690d3000e001417982e905de39147398de51b9a393c7408e350b6e192c19f8c089c8b39241288e250abe11941d08807100621a442b901e9bbf07ac39483531c321c846ef8e631c960bcc17482ef1cce1c047158e3d0dc20cfc3598ce49033386492c8d8d1006434c42b82f305de094440c8dcd1c8a3a0435990a4903339242af90a525b614ec2bd8dd108ca441a07ac0f52712206428e85210b7a0f9c03e83e926de38646fe925910161e049c680a91bee06947095391853206940545389a712368a9c7c46d217d4e26179809b1c324e2439087330c7a07d428d81e30a4204245078e08a7130bbc724530b85de19d43598e46a043202c3c0930a81eb03d440cc0311bf903d607a8e1f103219949ba8da327024e2414b872903d61cbc01f856f045a0ba41a8866320424e366fb82991ba9408639981f50b7e0a3c810823b05854e269ba8da3103237f49c08e190aba4e229c5c3ff00954e267018e0d0106114c1d388011016201c086878110d202a46fb864905d237b433b811706c20b4240cc8191b4544de1798e8281eb368c07a881985e6389207ad37501ea44dc70186650b6620643c088670fca37da40cc0830e42172c394851b0a3a02a40cc86ff0a1d03d640c80f5226f0a7c6fb48198b66380a259d2a5100503d670193751b46111470c855b2702132c0418dfd074a4c9489b880110162014313862100c220343c088611c1a4ce41ea933d01521f9425980d301ea0f240d583ab10321e6a89bc0830ab60e94992880110162014313880d0f022184706933907aa4cf405487e50966034c0fe9136a70f066436c850ea16f192436f90b6a70b39f43598e42a70716fc149538188de4d4a9bfc51f0a4215ec2bc8d9b26fb43f46d64e498d621adc724537b8a3e14842bd857926ab371c87e8e549ba3147c2908dd121fa39ba736c51f0a3a4d526e6c51f0a4215ec2bc8dcd21fa39b2922c78124894bae2df85f8a54b215c2cc413b874604ec4054851911221428efc4a92549012e025857d075920562548d288ec71d8c40a93388c9b16d4975887c801f192c3ca8565072620cc08986770cea07ec0bf864d05a20b3c26b84b506c2055441788350fb61fbc3d292a7001e477a980c51b0a3e14742509300a6f3192c33b537780a6420a3b2c765100d4dd604d83f2a6e715442214fe18ac63f829b8c2f30dfd4dbe28e852126db025c2e383e6a6d700640665369a39e1b9a9b3c51f0a3a4d429b2c313062a0b5c9b1c23f0aad4d862b290caa6bf0454997c7ff265e202a8fdc0d923f54d669ac8526904f209c401535d8e961804104841922a345441c3535b8e92106c8459359a27a18ca9abc74b070145468a887f8a6ab047c22153538a3e147421e50bf8caa42fa21ec11f087904ee3ca813a9b2f365c6c79351873e41f29a7c5bd07e52d365aa84cf16994d3636b819506a54d2e1b3836115454d262b28879110204344049019074d47463a086bf23a14c962d985632649193632686c105a14216089864b027242141685347a482166a9a2c55f25ff1adc12a859ca2fb076c8be52fda5fe4bf29a1c33d05250c1e2c28306a6831b2c260407f80fe076299fc0f701554cf604180a4a677062c2645339810616cc1e95337a062067c440879320554cd62da829d213d0c1e183824ca6671b3437f53318af64a02997c79502714cae392871d26531a0c37f52a38d4e4a8a991c3bf00a60f32140c28103220d32971d1eb243f1dac3f950ff83fe487a85dc17300d5003600682d09bcf16d42ed488f8ffa223a66eccdd19c213445994de1a14a216440483a098130b443eb87ac810b1d1c1c3404986ce3022007c21d010a01240074ddd8aa21a22212c4b10849376629d82ce84eb4ca413a82e926564bbc6fc8da11c1637d48189323110109d61758e211bf209d470d4d9d854e4b9a13ad32b04ea362a6bec6b321c109d697292ef06ea0dcc86982ad05d20b8c13a8d9d1bc237646ee803308d6045487f902b027205c46be826d1bce1acc85d50ff8f22201c81742759bde37d415690d307260dd41b98da11c1600cc2358649022a09d41368e150d6642ec33a90ff027509d66d08dbf043a0ddc1bc8d7f008a05c409c92e90f1a4b8c3ae8a6504ea29e2996c17121954cae99485651bf14ca61758e20a5f3113497c53278b6a175a992c3a7206a175a991c809205d40c622b864920614c8618f832b14f14c7e3598674a63b15e4313859aa5f305d409c480f901e0f4a969c8971bdd36fe6df92d31b7e4c7497c83c6a61b1dd4986531d86ee))) (q (q (ReplayFast.packedGroup 6 0x273a34ec49f179d0c161b7869d0fbe0c128b8c20f22e14fde2748528a7eb076c2624cbb86560c7465d53f389f614a29f8c16108814fbe16990b88607055418153ed898e13040c790b4a7d7127c6a153e9823205a29f3c0bd1ff94f9625284a918494f8e09281f6a7c31b6c42753df832a063422053dd82ce0c529edc1dd09254f660ee85d8985330a4616489383fe0d9c44953d7905a1fd29eac20f021106c60bf925d24fd06be0d781c903614f4e87e90730579359e6b88ae7093e359a4e8c0b12555271e4e889c727a310544e753cf865a2ada9e6c05904994f2e2168024a7874f0c5738d53094a35c29e4cab91a1a129467e53c7832a0d529e2c05d04950c2602c8308a76b038c9da4cef99de105c68553c3a7862b842518acea78712a42538d4ca78313bc2148474a77f12a461a51218d26055489053bd80a2013c18b536b80224daa536ca71093a29b2614c4a9094230a2616ca75186e127c61647bf8eea1efa9ddc6bf109d0c26184824ca77330941958c0c94cb0c7c53253b789f61e1a9dac08d05794ece284847c820707b408153b1842a0e428c7c0310af6463a37ec01f019902ae28386fc814f02ac00180a6a75f0b940de4069805a01a2894d129205d307620b8c1c80d301a483cd07911214eb60c483508c572104438862aa757083c0de5347a68e0e929d4cbaf06d22bca9d3c1131c692bae5bf8aeb06ce2dc29d2c09305214ca6393871f2651463e2af918ea65b157c99648a9841222a216ec55505b94e4e34f9392a63f157498f539181024e429d1c03107494cde2b09336a67f00a499f52a1899e4a8290dc41924354ace10092b2a4b71b5c92d514186be45028d6c20923594b6e22f9396a03f15fc96d4fefa1ca3fba727c20b203d11462688e4e884b114421251178abe445a9a2c57b26894e8601883a6a63b156c98e47698ac61da281ec55b20794b8614d92e0a553134495441478a12051a8dcc369237146c610591b088431354210505586e241529ccc29d27314e7e3ab8390a54b058c952516386c6458a998c2572661197e34f865e86870d841a1529589ee4a528f5c1ff23d548ae109922aa3cf08048f351c389ee470a453c6d5114d425e1c9909683a70c8c34981d2a6fb00e49be528d85564a32394c12d0e514b5623892d49b9f37346e7539d83b6079c084539b8abe22429ccc0810b6a09da9cbc565074d4e568df828ca72715547ff80250772124a9c6c3db01ca103293cc6a724f14e262bf85810e6d44ce26e913286071a4c18153858ad609ba9bfc08d01120b0293dc52724f6100a9bec26d20ed4dee0c584c4a6ab084c29553538e5a1c9c3318a90a6870f9c1f852f98d9e4be2985c1e503ba06fa97cc18b086a13dc26245c18b820f9a96dc5b90ace155a96cc50909ee110202bc05703ed4a9611e8314a49703643048404a0d741ac44c5233841e03740fb51cd85ca0702888c52101c207da46bc8d70aad26460ff8209040a2642883c5130a2e358a7f7cfef15c63fbc24d8d62a17f184c2ab507d89d20f5c931852d03b6077c2638727202d407e068841b2006422a740c2010e9a48ca73fc0d3083218042014e798cae1a2273bc08d052539ce10b81089ccb038410a86349cc718049ad4e4f82fe393a72cc201035539461058417256d393e10081ac9c970c7c18e8ae29c8b07d40f181089bd339d49b78de89c6b192c1674425822a10926f2c48125b1377e32a8442969b2d345a74dd19a3a353420b8a189b9b36cc1d58dc58b220f0a620c1130c9644446204dc188c211146e090bf089a397a6e0c46108c6399a6dbc3130722225a6dac51f0a424d526d9cdff0a42147c87e8dc09b13045497c484b821a088442482d10b624d0a3ebc5790af6164442587d71ba24dec00386b10a6214ec8234d7d8ee21e3a3ebc2f10fad262e40288610ba9212e2bc857b088a35f46e890bf1316212a6bec5790af6112c22d8463109637349c08da2931711249bd47d78b22001c2bd85790fae1adc28f851d0a4205d446f898b022a044c425907d1c5a43f46e1498b8af215ec3eb81750d6e146c571851f15b6125c29890cb26f5212e28f85211b9643f473547d78a3e148471f90fd1b891eb6046829083d711c49a940079c32001c0f5872926fe212c9c78db51b56157c1f78db907d636bc2d983990ae20bac1788da91b4a369c110864f022e30243d687ab067e1f5c4048d9f059e224483782f91af609846cd484b8e5236ec394898b1c3215749bf81eb000e1ccc39083eb07de36bc6d58db90c7636cc1cb85b30c4e36244258d7d2549362628f8521043a25846cd83ff26f935f642687ab10c220242ea866d0741262e28f851d0c92192c40ccdb526a23692394c1eb000e0fbc70c800703d61ca4177938110320bcc4c58e7b1d06114c32483a1100e21a4985498b9c3207ac003872905de206439987210c760fac9c08d7d131636240f5803d1c32146c28f85211c920f0c1e693230a86283c06180790459362673b86491cf135f628f85210ae6337699183c293170e4c6be8e791cea189c2d9898b19ba212a4c5ce49131535f66be86271c1135f61c993811afa114c9c28e71131616642d9924a9afb0e844018cdd90ae39242cc48198e661c8431d83eb1c321ca49c08e6526f638f472f8e591cb6189c1cc85b305e6399c35986491316212442a85988e53) (ReplayFast.packedGroup 6 0x187603c861d147f098c1e6461d844653ac30e91bf270a518230ec61d29ba467430e8223287e1c7c9d880bd0162030404d80ab23820944393872d099613d491a944906a653949b892a527ca4f24a768a3f05360d8ca368f2a947f4f245208b690ff61fcc3d087e7147e426c19594c128d928fe5538a3f298211442518acaa9db3a847c18f611e4e3bbc0bb8461257d53aea72826ea9cf00cc235908ea37f037c058861d0e4e1c7c13291bf246a42e417386fea95f1984a5753718e4e1c7c9b84cc399862ce2055c7270e3e1a1405554759e5a0a747b94fdf85323f7c79b4a41948251d2a62c7270e3e1bfc99494c497f72fec53454dd8e4e1c7c38154c58cfa42fa661ccc306ba3042a50c2250049523e1928c9c94cb2fec5328a74a8db5284a6247eb8fd61f348fd53c9a79251b4a6e5475a91e51d2a69d4d316160d5c59754a186565282a5ec27323f52da65208b690e8e01ca725ce4b297a0cac54d4e5982fe134472c461d8c3a17c403c810728c3533ca3090a08c3b17ac03c944929ce187480f83cca9cf17aca2485f100f2539c08354e98d0a11d2a73d461217d5396178945ea9c71d2c1c354dda9ba2ad2a70cec70d663b2a89ec74b0c6118be89e862ea9bf04740a654dd89462abaa6dc1fb2445300e438862c965b300c5968357161153663a5862c9a8b351424f8ad0a9af0f5c20654d58e9618b443b9160a9a70d8c1ac8c0498070d8c1ac8c02a8fb525c33150e5a3be43948c8d47d15992a9e5438a7115be464455353e781624f9a9b2c33526c94d8e19a816727ba507c9b1544da1d2513485c4b6994822da418c94d328f643843e291611ae1534ea6294bd0f8a0d8c5fd8a7496d30dfc1c3874b16d153461b1835914cd28fe51f8a37146246445194b6996d20d8c61d43c987360f22a67c39b07892906a47820503fe2902a66d4cd06b60d9c59654cd99c20d645b354cb81860fd2a64c12908f1465e360817d232d531e35f817f09ae12d28cbd1970dd55316592831d1489530e0618e72a983336c0d654bf8e4e1c7c37f93290cfa4282811d1e720464772a5ece4b19712aa6554831d19312cc6a5e835b06ce2cc2a5ecb6d06b23392a5dc9af1419024e39a87330b860a54049809103ed52e6928883ca96f05240e254b5829251028b4c4df22d126be4d789b106c227ea4d7c35b06ce26baa59c20503f626c22f9c5f30aad4f8e9f180248d2f17dc34b54b18bee141c34b54898e4e52242f69329152152be0948440a8f30b4ca3c8350a7b74f6c2ec52fba95e4bec195832513ed52be50589a5063a27e293dc73f24f552b627d83f0a95713bc2218478a86f1cb4a1b90be98ff127c63f54a98952128463d54a7823e11d2a52c1dd0629528e09f81bca80f1c9c3969406a94328e418f8a34a93f2a8c18f8a8ea93b0b4c14053af83124ebc1a853e38e6a1ccc09093e2a91b09a413083148127024ca46549b8e8e0e0aa24c39b2891526659c8cc306c2343aa4bc11f02990bfe0aa82fe9acf359ca4c949715c1526625484a11ac1525e24e8ad8a92b161c1df5449873a5124a49c0e10819342e3a287471a15524606e805e99772a7418f8ab6994b32ec652548f841a08041038a38a54b4a94955548d8b860a52081c1dd0205522e6898b3b06c23312a44c67d21bd0b7695282dca82f4c5ca0b544b83ba512aa3acab503f62ce232bc65728e9521e0618106a90b0abc1a88294860b1cec1824cdb82fe05f466d40698ac601a2182c517060951262a79448a8ff1cd439387330e3e51faa41c08b011207daa40c5c3052151fe85e824ea8fb1274564547b85a642e4a3cc1e5062551de1cf8474a8eb492423c53cb873e4f2aa39c16724920c5aa38c013052151be00f814ca46b076c91a546d8952129c67c546b89de1302a10c1dd284151a61f58106a8cf13bc95e53b186724ec2a32c5c3051d039e00c80e7237d518e01e85dca8c319f4a2fc7270e3e1bfc1f78700a8bb13bc262545b893a2a5a9d6c2db275951661f5847c8c3b15342a8861ca8af13a4262545583ba1242a29d06d045a00e4083545186260c440b1824aa89f0d3c9d2d3a506a151360c88290a84307b4084541588561242829c18b20a54f96a0a8a7527ca30daa0ad41528423082a25c1ed021551262a9861ca5171c9c38f928aa88f10bc1eb84c0a88b16e42fc544383120b4c1a854418a120712a1fc5c30f5950f6393871f0dfd4b3e96786c106c22254374543b905a2282a1cc57f0b5d50de1d89412a17f185c85f543585b60d42a19cb0b06ce30f2a18c7350e6604640a6542f80f24202a12c335284950b619c87b0a8570bc437f5425846e5092a14c7270e5a10ac33f8662a84f00ec0a6542585ae0c4298bc39f073612325fdd31717f549261cf86610aad0cde19b9249046e20eaa11c33907155086a0a93e514d5246648c8556a83f0b5c189541d877e016c18b541b8d8a060c25a54198cc211e2a0bcfff0925505625384a314e1504e215848ca82310ac814540f83161102a06c66d0dd103b607681f6a81713d426353f189264fc4246540981220a42a03c4c903ca1252a02c6bf02fe1ba48cbd1970355500e1b38b08860b1afc18253fb8b524feaa00c5a90c7d4ffe09981ae89f313e48bf53fd843214ba9fdc5e90c7d4fe60b38316a76b4ed48df50eda1da149a4edc41b082a276a3efc2070406)) (q (ReplayFast.packedGroup 6 0x32dc09195198ea2140429452659c46048ca3f83b10a3214549328d332a271d44a8c52658a32388c255812328fe0ec428a8ac109fe2d143e88ceb0e2e07440e6836709f64fcc3aa847d1a6234bc096832b293653543fd86dd24c951fea1b926903ba124c38e93f2a86f146428a943703ba077c249872d0822346469884a7158150de2ec871d0e3e1d442499513196d4e3628c85150a2e07740ef90dd1a463f761d9861708213b5601b9496996f146428a95531a31048e28985150a3234b428b8d59073e209caa681231a8e50dc20881ed2ad5048e4138e23088a144c28a85191a5a55349498c830a2e356493c8cb7073e4e34ab581ed02463ffc0b28411088251fc1e28fdd006e2f4c1188ed4aad754bc83a872d0d3e102cab4c3d90aad559e205840d0e5a55960f68494aac713d4926c40b081a1c9c92655618982130c393925ea36f06548db555f89ea1302aaed07d1a55554e28c85152aa5501ea03840a8d9f1b3c3698556aab7183c80b555981c21042aabd5550e6d51be009946eaaab160434f8556aaa734c43368d329bf700f406644ab9c4615742558dfaaaa3146428b8d28aa9f16f42ab554d8a32145428b85131ab20ec469640ad815a4f52409c81f1025552e00d814caa930ec41e248279bf6388caa485590957145c289845f0d620e8441384aa87a3146428a83d0aa9315ac70b554780a60f0aaa2c08f0049550e044808f202d0f4604183d0aa834e4c864553f8eaa14a2a9ec64f059d504e2869412aa771d4c1c5515985524562a9cc5b307a946c626e8367236154de3a48526aa6b51949849016aa674b1429555318e3e1042a97c6a30925038e07182bea4fb05f493e91dcaa5b093443d552b8cba196439b40e381c60a4aa94c58504990e1639d86c123ba0e1437455278ca6194439b552583fa0da405081aca88f1b3ca2355238d7e134c37255218412547e1b28072aa3b04fc0a290fa8be71c4437345e58bca17caa8dc601083218c2a8cc4fd0a51545e1d89515a0ea544e0f68410aa23183ca81c7550c8553f61d89292a0ab165c3a180d120ae1f2482a54f386ce43faa66cfa508b23e12a62c5bd07cd52fe2c58736a967009487d80510585377e23e8ddf08ed528e10480729bbb15b46ee85f8a9330e742a985490bf20fc2a18cf7b1f2e119c774542b8a064d52a12d4fd1efe3e942358eeaa83f150c2a585f8a35710648d554159efe3e7c22a8eeaa82717dc38253dd83fa0da405081b0a78b077c0f380bf2756528c0a29180a75b16ec2fc528f8b4616a436351a18d0a373628387048f973f947b543458e4e1c6c32041cb86ae09cc3a58603068a0adc0e581cf251d0d163e590690fd21fcc1a281c922c10e066e68e18827b1d2c8d08380826f04f40028136a70b159c2a585aea6b31d24100935895e30d6c57841a183420694772514d87364532956c09726124ab40124b9d95e62ebc1b08b9c96d70d6c5b55379a99a5262818c56120614cde0179336a37f06ec8df5329840652ca992c69f2829342e3a18d0aa5b71d4ca1152958d42507a937c6a128490c0e1928302a2371a7ca095093805a4b6a82ec6d1275913e636584f8a0971a9c9ee4c2d8b1e4f1232fc1610cbd30a63699294890714542414c0984423022536d27324dd2746939911a914700cc992461d985a30a4536457f8c4e359a055d38528561874a7580ab112e540c037872d0afe53cc188831303ba424a2bfd42b29d64e14055861d00de01d4451872d13a2225a055c71f2a06187439a87270e661cb405593290dfe19f482e857f20960e74a65505daa061c9c38f80ab0dfe0f0c1cd8587297e2a9ca62905d299545362c3855681574e14a1580750c3a02ac36c9077045a1a0c8a640aba70a50aca8180750c3a1b6407f81011ec23d4c2b180ab018250c477184610ffe201c43494f3045a1a0c9bc5035a06a0e828a6cf631ebe3d4c75e855d0d62117c018914ca04300c481083a4aa1f1ad435b8fa8aa1b00e4a7f4d459a8a353a8efc4a9093a235a8c8d1df23214dc69b8845f08c23bc25fccbf904622faaa15d503285531067778fa71e9a31047d55473a8e640a2a85cbdb1796128452d5509882a347c2548abcaa074e1403a861d2a05541e1d89278aa0b128469b53eba7d63532a81c5f729fd50c601b9430a9830144a60483783ca1312270c4e1106e20120cbc095097e065a849d093298154062b2803308d64532a7fc56f045953f6a7e8ef108ca3b9aa7ec46908ce3e12a7dc32915c516262c48248a7d74fac5678ad9892e2b629f5c4a527d544fe3a4913f0c612e465c8835915dd1a7634e8a5f093a295a34ec4a90d3944f689e94e2a9f30b4c874462b8e9218ac29342579d2e3d7c12b8f1ea9ef2dc4524832b16f953d62b59438a9e71c9c38f82eb0dfd50ae393871f2855330e5bc8a4909522df2596cb2d198553c68b0913d90ee44f2981c087260553b601894eca9df534c60954ed88be423a600cc0d160a0d646005385a70a041aa75c215071945368a683a4a803308c610841518314e16061938529d61874a00906ca9d717ac9c254e5822a115486554c18b12092a9c2d3850c3a50e41e654618aca2932a24c4890991019e0058066a6f33d8c9bc8f40a70b17c499453719f0a118c77351bf807611bca4b4b698c9219da553c6830cfa2a4230ec0790c3a041a549c31f1525) (ReplayFast.packedGroup 6 0x1c6c332926307ae470c26586f709de0fd45ac8d65013648f46b0875729e6340a4bad07d07a11c5638a93692935223e1b3882287a30e0c4ba8759111e2b5425583d0956708541c4497587061454289851712e9223e1c185150a2e144c447897589563562447cad50a2e0e0c3aa85151566356c3ac8d010e2a048c447856d1c39223e28b851512ea0e0c3a883bd0e3e048c344926909f64e34ab495328e2b048c3328715039a1c34313888e95ab2acc28a85171ab92ace2558382953313ec38bc2170a551a7e34f832b063e2a6234fcab3064a32821dec69f077a1c5a411c6e9239e526a38bc5170a2a357456a85170a2a048c253867f1a7d0ef61c181230caa1c7c38e83b107791a7e091865507061c7c38d83e187ae0f82203d1cf00e50f862058407202d0ef6ab284108707048c6a083bd0caa0e0c1d895668707048c1de8d5f0706145428983d70cfe351a1decd4102460ef42b49226877b350434f83e10a220ef21f0c39f073a0e6ca0343bda17e0ef465b86cf0aae0f8480b81f310461cda34fc69f1a82357c1c181230a2a144c38b8d468d3f35041d885150706144c6af907b1a8e350488d8d5f1a8241ec28a85131cae388c4bf90bf082207b41ec869e9caf395c0914e239abe144c28a907b12fe35040918e23220e559c2058655217d441e1d88d409c47388c091507b9a820f5c1d8924c9c4715b41f84e1787ae49826a0ce170706357c28985171a8225dc28a8d59024641eca2383d707e215b485f925f1c4541ee28a85130a2e35641eb85150a26145c6ac83b32499388e367855707c2131a70bcd5f0a2e144c1c18d410a2a13bc6ac4d5f8a5213ec6af83830a2a145c83e8d3e9abf17640ee81df22cd1c5e236882687a3145428b8d0106562b521c1cd5f0706111409185150a2e144c6ac910707a21c5c5ac8cd70d1215b46bcc3d707e1335e329865526f51c5e28b85131aca111428884df1af21c5c30795271c461a2238bc5170a2614546ac871303a207346b08d650cca0f5c8b78cd706c24dd491c43d18706145c28991071aca14546ac84450246199438981cd0e1a132c38b85cb262a1b943238655112a1f9c70b8b5907ae0fbc8db8cd706c2465c1a1846107a1385e32985150a26145c70b47178706145c28991071aca14546ac84450246199438981d1039a1c5c2b4907b1ac248f626583d709ee0fd45ac809b24720d8466b8e5d832a46dc21f8e5ca473497484c4717888a048c88383830a2e144c6b285151ab2199438981d1039a1c34344865507ae13dc8db8b5919ae0d8438b8ad6a20f145428985170706356409184f50a2a144c28b8d590d9611141eb93ed0caa5582730c1951cbb1b5c1a84e17a38635626c9c6271c2d357e1c185150a2e14a483e947f0a02357a204c3670e2d0e0e204838303da048c28a85131b2625fc1d8956b1caf15a41e14e238ada15a431d4d93870634a60ef85d8911f0e1c44786b890471c942438406881310241eb923888130e0c0f6872d0812124a38bc4df24ae45a2213c5690d110f4628a85171cae39746c98117084e208c1e8438382460e0c91e87170caa209e1d88b568e2f1cb422283b127e112fe1ce956887c70e742b6954e87073fdc393838303ca0f5ca24840c87071cb483a412382460f8c9fb838307c6048c413871d0e364c5c25f852b03b6077426384c521ba10d4a1b44bf824613a41f144ab8e3e1c74a8b43bd8a9a0ef465b438387c6048c28c8517070641f4694438387c6048c71185190a2e12fc1c1866d095614a42ec84eb03be3fdc69544ab9c460e0c33683e30246146428b87512ab90e0e1f187d1024612ac71187170a3207440e6870d0a2e398468b8ce909ce544c29493551a562afc3aa8b430656349c1b383830ff653543d086dd035604b423e4e6187c641f409144bf87c6048c38f93f687c74f0428b8513097e0ec456b9107094e0f8a25fd3c11c46048c1f18e610a2e144c205840d0e5a07b483a95631aca19b488343e3a782048c28b851307c612fc1d8946b1a8112fe1f193c10a2e144c5ab8d4128d6048a1f1d3c10246209c28885170a260e7cab683c52aa63504218842f217e102c20883e3097e12e40ef81f3224a11f2ab6c39f2782048c41385170a260ec41d98d410d9e10bc85f855707c2405c0f384ef098d554e21a8cb6aa9b063c012543787ba155a730c45f08b6112c73084b91cb94f0628c85130a2e349409193c1286d51ae2778474a86f146428992659a362b0c2538d369c230f74a354cb7a17e102c20883e103da1a7ea978556880f079c20384c88247146428a85170a26048c34f8d591a5a55345abc48f091a07b439684108d3f145428b869f1aba145c28a95190d3e357c0918e230cda34fc27d84748d3f5464711869f088a50dc1d895528d3f1a7c091849103ba14ac24695191c4613ec1d88cb68d3f146428a871d0e5a14a42ec81df0d3e405c27d8d188d3f048c38e85d903ba123c1cd85290d461a7ca8c88271c4613ecab48cb68247145428b812324ca2d5ca8c8d5e96af048c3e885170a2a499468084ab1c461c5c0e6947f0eaa35746ad866d1a7e13fc5ab83671c221b74a6a4e118a2e499428a8e23024635743368d3f09f63842a3fc7d10a2e1454680912b16ae0d9ca3f879d0fea47aaa3fc5150a2e2b540e881cd22d24fcc69f52658246388ca3f83b124ca)))) (q (q (q (ReplayFast.packedGroup 6 0x28f45408273154a48549a68acf15961d0c301830115a61f241b485d3195a49fc52a889b0b2e300a180d215159e180c568874303a609c410a875329f21b34874838d27622a5416382e70632295411886930dfe165c18085cb18061f7265bd41f2245074e0e98215255d1f668fd8abc856b0ec4a4941d383a6424456941d3a42a2b3c15a8a6b017e28f40e98aa50fa22b3473295092045074e3e88acd15a202fc51e81d3107a32dc8f341d3a3c22a0454a90690fb2074c52a8cd780f2521a65bce652a111f2605f8a3d09ba32dc3ac8acc856b2a5490a8acf195a29542e9873d20c22b4454085970462180c15a87c90c5932de26584dd228a2b32656c21519430ce41c445898b12405432140bf817e2b425fdd21b22e62af2317c09b243502fe88c8ad3017e29ac3178aa506be08441c491ff06722b3c52a85d31ee6165ca0f91231ee118be108838923fe0ce452a8189017e29ac88c8ad304222b3c2e9859722021f4438d8fe7159a4ebc8e684cb018a03044ce40c5883618bc84540bf8fa20844062899d017e23549e28108818b2b3410891fd159e4464569910107121c7438f8ca106722fec20d820b093a2b2417b88d5018a033c0f381ed2a3a03ac24981c1157a0eac265860124f5031616082c304fa1ef4a0b8493018a05140f281bc994308441c48339042247f45678a81159a0e2420d8a5520aa2fee1998a9496b3143438247b78952132c3ab91e709a22b4c56585eb0d961c0a12dcb4b17822b346588a1718e201942cb8231254e096c3db87dc969712a44ce8a9514aa2a0420d9054968b0ccc8254b4383fa46f2560c1172a7929969f481f694770fcca6283fa8be717cc5fd411fa62e12440fb811f2301223e224845f1da1029e0189245014d223619493ce910f2b9c1938d10910b152c2a285ae8f33153c2a485ae8e2b40a43de4713a4f230b4825470d86f21d5430887368def0b54187469f8e4e0d42322c02f033e02a22f9c37b14c913c61028209134113b618d82311e3d06860d08eb503463afa275c3a1220a4c7a167c57b05f209542ce88550f5e043411a800b059d102692383a287a300fc83b4383855253fa10fc21f01021d72181c29726f9075622993a1220a2da209ec7410ba617cc09e41d189aa493a0e6c1dd0721072e548864283874fec8a54195a78a42a2091c1950fa20e0c09186650e26146428a81d1039a1c3428b81c31a4633ac0e581d51a6634c41818d190a062d142048ac08607132c3e88ceb0cca13fc2369029168a1a7c44741d58a0206520e5c519070614540ca87d119d6048c3328713039a1c349aa852915822d143aa87511a6234bc699832b06ce1c520e1c1950246070c2a4856d0ad2072c1e881db03ba13ac29483030e3a1c6c26381d5086e124c1fd83cd07721e62275c4e903290f461e88194839706540e583d189d214aa0e5c3830a32065427681db1476072c1818b4b09ce129c5a041cb8a2e065427683830a322d0c21b84e90246070c2b4819507860f34029856d0a9214a438d84c70f320fea0e1c19509da0e0c09185190a2e070c2a681cb03ba0f4486e8b4287a343740eac19507a21f441c181230cca1c4c28c81d1039a1c3428b8ce91a562afc1b384091a2e139c29495510eaa0cac38a8d268387065427683d10fa20e0c09187130a3207440e6870d0a2e070c329865503aa33a45a184eb09ce4fd429544ed89da4d52275cd2b1a2e19942048abe83ab048c32886550ca6065424881e528ad070e091819503860e7c0e581db07a21b3c2ab81d509ce48c21e8c75109d614a20eac6890245070e0e581db03aa070c181c4c50e3614a20eac4eb0c89072e2ec852b0dee070e2738688832b0e0c09185190a2e144c69283d103862d1c0ea83b9076e22340ca81cb1585065628c8513158619fc289851912be145c69285151a5a10a48148cad0b221994389870d1a6e3c0444288870fb221fc18182c709e206540c98ccb0d0a052c69c847706c2132c37444f192be1b3c26484c521aa132c27883551a72332c1b086e88397146428981ca911b14642898383111a49924bac4f524d5064e0c9954c911b145c28985190706349428a8d2d085207541dc895f079a22340c9818f004a00dc5ac488d8a2e144c28c83831a4a1454696842907a2257c0ea83b70d9e51723ccc0352a8907561c185190a2a144c69683c3078a018428b8d2524f232b42c881230cca07340ea870d158625d469b8f01111a129c3cc8d1b02f210a40968b5989de11da4bac3251a6d072e69b84a71a35070e1c185190a2a144c69684f712ea048c1c185190a2a144c69683fb0386332c0e286d703160bb41a841c38a2e144c28c83831a4a048c28a8d2d19ae0f444af8c290aae1a8c2e5818b0e2614440e181e1042233b45ac8d390dea1b2c2f585f70e6e34d460d90a1039631925acc1230cca1c4c0e6870d06b61b9e20386e692eb048c1c183d10a2e144c28c8d250a2a34b466b895f1852155c35180b5018e3ffc065818b12ea1b5c56ac2eb06a125d628c8513199614642898c1b0a2a34b40c582f305d607041788313042232b45618ced063a0d5c71c43d1824615b470e81230ad2364c1c181230ada15a428c85130c7e34d21ded25d0dd10e0e1c184ab07a20ef41c1812312ea498c37b84ef0d1125d64ba83d10706048c38981d1039a1c3428b85130ada) (ReplayFast.packedGroup 6 0x21048458e5123ce132c932c95124b6239a930c39b073a03ac209525f83ca07740e0525d8c1e102a92dc18b24e5495e8eb80cb2931493e2548970a49b172c1f85247818249120eac56503a949161ce83f2a47f061409f81c0a47b08440e04bf986660e125bacbf916e948e626e8201230929b62778a6c8b7316e42dd873681db520c07651b583ba07b48da43b7876e1a9ca3952318bea179c2ab4b6b89462daa671c4b90a1d2dae52a84a917892cbea458b6b165e0d9c6714b6b86b22daa60ec1bb26a927864f08c1d18692ee65dc841717b1489e0ef871f058135862528d60a42b195422043e581ca0f92901c71d28453f1e9df8a729e0f0f641df4f039f8e3c0c22f8f069f8f11842318fc6a3d310b423c469d8d3a542a8e7c4372335470e0b08490a37b1d4c9994fbb9f6e112c7dd51ab85220a342e28350a33309f41575197877e152c1f35191a06a14ca7e1c6df2a013c76283847c9dff3f0c22f8f1d05e2118477f4f1d88c23c727e1c2ef05e63f0a8bbcab300f539962df8e64a2df15949884d358aa234d28aac39b076e50442ab514b83be0b0a88ac039044601ea21cc39b076e058421c4fc388be3f0a889c2610459441e32582d08873124421c8556a1ff00c4873c55f0af64d1a854c74f0c8541eea55847ca0af1c74a2a50558caa0f8a80ac9c5063e2702806c2a70f593f7e13090d29e0300cc089846102ea4cba557c0bf155d3b4638e872d0c85003619f800d04f139969c1828f01220b0a731c3ef03810f961f290168813020401884090149395e61687bd21ee40cc87e4e398066119c88a4ac5882e2b12711c60f292938767ce845f1ef5364e06f82c29abf43f41e24d5d8402134429342ab8b7e0aac73b42cf8c960b3a6add113026d35667ef8eb89a831a9c9fc4d3f8762556269ac27f194d34ce2bd92fe9a6305dc9874d2f808a34ba38ac71521f934be12992f29a5715c41164d27849a405402a82c09a47034c28c87f70ff61e5c3c481d902f2345e0cd80f89a230a6c2ed900d209134060be8361035932b626b81b098070a34072953488031fec40e84190c02034c20080d308321fec3fc878910e203eca8d809b0b960fda5fdc51f24052d2e199824c9687037c8b84acb8852519a564c7550bde19024cec0df1ce61d5496583ef0c81234e20c94f091a3037ca61463d8e9e16b431e44c3831e10c4261448b89160efa44dcf2b1e820cfc7a847d9994a2b9a3dbc36f02aa1e922c4cd4d1a36106450b43e18cd61744372438d83ca0d42180c74102fe135c87f41d381a646aa0e1c6a105ae0c5a05fcad103a626741c68acf07c22b34180858914aa165c05f8e63157a53f48c840bf871a2b3c18081d3133a070c53580bf147a0f8456691b915a61d4c05084cb09a22b2c5fd86cb0b961c0a180c1d3133a0e3456781c314d602fc51e83e1159a0c040508a811686393c55284cb09a2496c565458983a626741c68acf038629ac05f8a3d07c22b348dc92db15a50f8610c838d159e1d0c0e18a6b03a6267405f8a3d0f0e457426584e915a62b2c2e993dc871b0c040e9899d017e28f40e18a6b014207f42c48abd01a603ec18081c314d602fc51e81d3133a07f43c290010f3a21041c683e115990e360e9899d017e28f410c878722ba132c274838d15a516263e887570602074c4ce80bf147a070c53580a103fa2b343a283e1108240048f48a8122e6409456585cb0bd64aa49ee8ad287c31d143db8526871b2b2c0bf95248603074c4ce80bf147a070c53580a103fa0dcc46a830115a61cec1c68acf0eae1f4456684dd082e2af4290860f204a4fec32185cb0bc2168c8cc93dd0aae2a9456586d12a560f821c6c1d3133a02fc51e85d3083610645668abd20fa0e349ee8aca8603074c4ce8589159e106c18045898ea616248aa8abc8b13074c4ce8417060345dc56641c383a626740e18ad30ea60c0456785ed0fa22b342c48417204a2af22c4c0bf147a070c569875306022b3c3e88acd0b121d148fe81e303be17b40e9899d03fa0dcc46a8527107a210483490010fb22a0424e889b15911f6605f8a3d03a626740fe80d101f6026c1578271204a1f6244dc5ed0c224434160827f251e16a4aab430183862b4c3a9822314aa02fc51e81d3133a165c3e88acd0602127456485891cc653f455e45898996134456586cb25750c060e9899d159a106c52a85970e862a0482b9191169621d4353816724f2207483a83ab1cfe2af20e1c301044629540e9899d03862b3c3ab91fd070a077c1998a9511362a0411885ef204a162455e84171e45226e567829703a6267405f8a3d11a623448f0887b154a1ef430390e71805070e0e180bf147a13741118a5503a6267420d8597018a1b7c7b543858eae0e2a0e1c523044629541c28a8103860c8c54a889b23210e1605f8a3d09ba1cec0e9899d23c22a943608361070a1ba4138889d21ee210c601cabd04b7105c8f341c383a6088c15885232322226c12d81c3159e17ec91f489b86661c4a0e1c1d3044602fc51e82b109ba148c289873b11aa2a5412d8693159e4b3c3ab91fd0bde2a940ed81c30fbb1b44a1a47c98d224eea1c6c4cb0f0d074e10a83890672074c90a8ace83a72954568859703a60c063e88acc83a74184540860303a629ac8488ad30f9202fc51e9359082a399455e41d3a0c22b440e98271017e)) (q (ReplayFast.packedGroup 6 0x96c19b926106662fe410c8390913f0e6c1cf889f25460cdc19990c717f222dc4bc84a1131922de93088b712ba12844b248b7916e0f2485388e28793080c03283c8916f1ce439e912711ed0f2620c80d301fa1e2443a86010c6616441e442198406084410c88e911c623c447980d300ca258c898489f8406498447289311276084449c873b214e0ce447d80650f1647f449b478b81a6106430085970f151b1636288c8902f165c9ad46c582ba22ec65086ba84b74464472415d8d761a5c3cf84cb0d8a205c0ae825b07360e7c3e8889f12762624951849f12f9227e930889f06c222dc4988337218e442448048b7913e05f41b687d103fa146406988b7126a3fd419b8bf90ed624144c2878300ca106407e48b786c21b040fe84172472479c81185cb107e09c43ce82af0136340244fc7d123c207f4930893f125a250c0698337082e23f489791e684b7057440b91e10f3e07f4930801d0a9e0e741cf82f706de05543e8825b113e24fc4a1851901a6105c8f3883d0ed605ec0bf894109921c6c3939423071e09348a5489f8996498444f895f0952259244fc36102fa05541b782f703fa00742a7851901a61edc3b581d9113e1e6c3f68d0123ba026c13882af0446172c12692cd204e1cf439f898484b72624254898e82bb1e7c930815d01a6233a0aed26104b6205c8f0879f03fa132c0ae88e11192232c360836102fa1f445fc83330716236c46e871d2972422a0aed26104b647840ae817d1195096e28c88ce82bb49840ae8847119e23843e8825b11b505761b782f723c207f42aa801d0a92154c2a7839b073e1fbc3d2814f02ba22dc12688e11196235c8ee849504e21cb415f48c787360e7c24748b78aaa15242a9854f07360e7c46b92030929205e3cf81fd24c215542a485530a9e205c48a891f0a32034c45b8337121e50b448c841723ce211c46c87b7118d23661ce839f02fe05f448b91b7122122de3cf8817123e15542a485530a9e22dc47c9261122a034c0fe841723ce210480080fd00ca231a45bc7d11231205e0cc8021002e03343cf926101421f4440b88b71311205e05081990042005c066881712ce22de1b48ebe902f028420b8ec28f4f0e741fa46c58d761b1496d90f88d8b1aec40b86bb0ea60e3c0ee91e10d2e14043cf84cb24c215542a485530a9e0e6c1cf9059013613d428387a70a2622dc8e688d911ba02fc46584970d8a1d24300908b06da256a8e6c4a5249d1e9e0fe895f1286236c4b5851901a60db40be8ff50f4e488a82cc39d0bee0fd27fac39b073e05540ab8935254625da4adc8d7107a1254345884e916f257c46784a512b51e7e3cf87d1116d1e7e3cf88b89d63076c1c84ca184224aba34bc6bb0d2e22e43c388b70f3f12a445746978d761e7c34b47458e8a261c3a4898c8e8b1d0c3a289849697261c46d84a112ed25ce1cf814908ed1e7e4868211003a153c3cf92af04991e7e10883890f3e00847fa81e70422154c88091cd0e3e3f9c14982be921b0844650479f84220e2419c80cb22021c7c1088389003a153c7f48b4a8d2f1aec9308021002e491404d80cd23c2486c1118787249a479482c879f0d2e49cc4c18973121a0e7c86388e100ca3ac2939c5550a921a2234bc01d0a9e1d4c34b953b071e1c9c0ef8b4b96960b0a82cc6bb248a008400b80cd23ca1e1c90d809b20b249cca3b86851307260c4c452738d7649140108017019a1e1c930924d1f2d49963428704a0b3498492691e10f3f23bc3cf48178eae41623cfc1fd0f3e34044a19287127d1e7e0fe879f0f3a400441f91e7102e257a926c39d07e217bc4b189850832257a4b1c4170836258a90dd26111d2008400b9245019a0e741f8809b0b9617bc3c388f3243623c28f2c39d073e49cc26081db1fb71c6c1c7498389a2260a7e9c39d073e4d02303c60723cd39464bf894306c25012477c8ef09ae13744bf48ef91e2133c4774dc58bee0fc2497c75d113b1dbc035469187360e7c3498691125e4a8c4a746bb9b8a22d4930894b073a22744a984171ca20fc4105839f0b9617bc2f5891312b21cfc8f2883f10fe1aec473925b12a2133c35f86e50cca3f4c7ed8453129a052423d46bb89ba1aea8f2d1e7256e499275bd25b12a13946930894b116a371444e8953082e082c2658e510b9617bc2f5891312b21cfc293883f10fe1aec4738eb712ad1aee105873f0a4e20fc3ce839d073e0da4a9293dd247205ec4a886bb09913ade27b850912a2253433695229ca339446e2850d12b222744a988b524c2252c20b8509129a15542a489570d124bca728d261129622d46e2889d12a60e744738e5107ea479404d928712b139460108017073a03341fa489d916a1d5472890430a02256427489510d7e475c473817f09f625342658023002e172c2f783ef12260da405095250f361e84415889d096a1bb40a6845708a63ada728d1d70042005c1ce83f107e617bc0664dc59b8a0184a674dc592aa37143a4873d12a654644ac4dc5a4c2252c4aa8601116a1064069839b249a25647288953257603f43c488751b8a18ca979c66d1f39493645a895524c2252c300841901a60e7496789532576140407e878910ea493431852cf919a12a44ab527fa4fe254295dc1fd2856239a93fc39d073e1b2caaf52618c36498293dc93d0d7e46dc4a84e5181a6106410580fd2002) (ReplayFast.packedGroup 6 0x261c25388da8c5723044c345138a26126425084fb11a913261cd84c88a27237c24d84fb12e1132696383c5078616b48634219803a086443688c68433086420988db1176128c28488d48827129c25488cb0a1223c210cc98711be227c47a401d87364c5c396839d073e123c0f6841303ca1c94264881106de1a2c26587e9102e18ac4668745003a261c4c08965131e263410c85130d7e105442988431ab900760fd839b073a104c1b784a9064a25fc4af8985131214540bf86010d7e448442780d90fe6007449248cd87360e7c24783c5119a0f0a315c39b073a236c4678201078a0f0c1fa85910b9618ac46e88cd8b5a5084863462b882a180431547e98a021fa446d88df0a0e128c46a47e98a0e1fa4465d24f12d5232625188de8f1725ec2aa85490aa6153c3c588d6918f140c47a48c18942236a45bd24f11a922d697a94a289070dac24187fb23d5227e2528509249d21b698b871d113e13ec436489f8a0622ea436c4a7225623aa40bd3170e3a0e6c1cf93d9091d007600e889329360d8c1ac891f23462512408c39b073e4a8c4648939094e12a449984fb12691fa625384a50a02261a3d3c1ff02fe06aa374c6bf0e821ba23c5c4a909f625da3c1c4a112e11bae4b486e5a62e123c38e93d88d8b05d486546bb822e0cfc168900920911a5e1ff93a310224ce2348d14f0ce912d60ac841b23c50f26055915a871b098c126425b85a60c44187872507190866301860112ca498449541c9a0f201aa0d8c2f30389057639286fe80431aec01081b123822562010c1b112b2008400b839d0792096c0ae8dc5019905760ae8953036214144ac415d8362256412d8fd312a20f2404d801d0392255449088b501a200842a9820b02ba393c07d84d10f06239c83480cb212a0a4448982730431096e1e4809b0392255445a801d1242132c12d8e4f12a50f260d88959259e254c280924484b706c428089588433482c49e41c98362256412d850112a6072410c894c84b706c44ac85eb0dd507260d889590bd60e741e441b1836212d43c5895304b6239c26584cf1d6d06c60d885cb0f16254c1ce815d039222d20aec41b082e25540ae894a896b1e2c4a9873f003a248425a88b501a2082c293884120021a4404d80fa8d2306c42e587a6896b06c42e5839d03930fd412d80c111cd06c63c5895304b6239c362801d12420dc434b881724b6254426781b1129a1a4439f8513073e213c44a86e50cca11d20d8c78b12a6096c473881724b6254426781b10d2e1cfc28986c5003a24841b887e910a6213c42187f1112a149c37281c9089612d23f4c78b0fd2254a40bc4cb0d8a1e2c4a9873f102e1b9412d88e70a1225340d8839f08be112c7e8481784b6239c284894d0d2e1e2c4a9873f0a261b1400e892106e2225442787e98d16125c98b894e836306c44aa878b12a6096c473839d02ba252c20b88b5238a03041fa85ef21f11a4634889568c630d7c7f941b18f16254c40b84cb0fd206c400e89210c061cfc12d88e70d8a13dc2848951129a18c489f887510da07243f8887f241d205e3c5895304b6239c92d8951099e1fa412d924711cd06c61cd839d082a06c23f4c01d1242180c45a879f8416106c89f478b84b6239c36c839d0a06495c1f946eb873a0fc212dc6c5003a24841b8839d12ae1a4439d8697259e254c3c583610f3e213c45088950fd24474489825b03fa22d406194cb07e6172c26586ea84b71e2c4ab873b0d8a1a5c00e892106e21a4496789530f3e22940be825a8f3f145428c895120fa252a3c5c79f0d8a0e7c1ce893d236e25440bf89570e761a4400e892106e21a5c28a88a504b7096c3d2878b129e055c466478b829e231a362c39d073e1b0493d4697803a24841cd839d0bf61824205894a84b70074490839b073a034406c88b50363524c4a5415d87360e7492e401d84b600740ae906112b206c449e86c111ce1b1434b895524c2252c3c588d10186254c20a902323de48e23c5c25b003a41844ac86c50d2e2554930894b0a92154c1cd839d122617e42e98fc91f960ffc7e641b18d8a096c00e815d20c2256434b89550e7a239c2a48553073a0e7c8db895109ae1e2c48985f90ba60fd404d81b10f3f07ec466478b803a057412d90610d8a256434b895511ce49844a5839f073a46dc4a8827b11a2030c4a982af040210542e592a08d8b00740ae825b20c2256447380df06c20da449e8913234a09ec15e8727069e0b4c11190ce8d2f007483086970d774b3c4a946978c22267224ac8ef130623da12dc01d212249fc0ae88e7092a254c268820104b649844a585cb0bd625543008415227d12568e0801c84b700748e0839d04b625341e4c50707e1096e4a982198946255a0aecb43003b1aec34b815d04b600743e891ff11e2125445d401d85ee08643cf92610d8a007447488f711e61cf43c590c70792238a3c5c3390f6223c424ac4a911e900763cf84cb04060bdc930801d0a9e0e6c1cf87d1214e44043a283390e3a1c7c12691b5058612540678b4b12c6149c42090010f16240c24e890a8f17080c91046c58f3e132c93088bb119e237446f86010fa2429c46d8339102e230210cc6c52232086445d46c58ea600742a7838f25b6077ca9642198f3e132c9308218866f1d0c3c542198ea60e3c96d821884b7057435d86970f3e132c362889f0ea6))) (q (q (ReplayFast.packedGroup 6 0x14742908019003636c69b983e69ab700cc6ad413b806604ea6b6c48120893516265851d0a42160c8418019147534de0a180249a6b16d481f4d018a3e147471793511ce1329e28f851d1c6e4d4473d4ca18cee14f43f24c0985de0bc440bc817157d2fe62d3855696d70044aa54b4b82e605d46c14abf8a36147c4a84aa79c5e38c41ff8e2c9523010c4974a4d81a618042e9911e944b0dac06988b90412487a4e8ce33090238b24cec4cb07e1263e50a84d9144926369a88e0c9317052491e49898e42078c1c84047808a011c6d9498781c2461c2084985a69628dc1ad8a388fd308dc9378225044e1bdc47a8932839b0ccc3f4947906261c6c0e649838bc217a42ab49818026428a4bfc035246d242e3a785ed121619024bec97d150212a463a497d89461294545497792ee2dac4bdcbc512f3129452f497794b62f6c4b9c4a7178125c6616927892d7129c2528d3689db31a46788bbb09da32ba4b3c967102b2054563849d157d205624f881492d3141c4a849679a4a5414561496580660e8a4b1c64b0ac21b7c2da867710f2404c086800c8ecb045422a84228753159423286dd0eca0ea24afc6b1074219be403880310d2215c337495d856e1c448e449599fe225624adc8d50ed5256699c900f2075255e27d847c92ab082c07d493d81a224f249fc4d7127d1fae13987eb2239253627b818b1299254e2b385f892a343947f78d4480af016c02b494f89ae4f72492c74922c906fe49281be8b8f025c2e38290929b083c896494b845e42f42c28380928b03a4012494386c641424a0d26311e502e605c93aa8bcb1794141932b0aad24fe0bf913527ae224a49ec41b041644c209cc41927a10006000800b0271017e2c2858300be009249dc565208d24e6273852d03ba4a0a2d0c0b10209167e2d085310b3d24de01590ba8b0f161ca5f48cf8a12062c46783d7018e0fca00bc017255924d600b92308bcb005c2f24933802e49d2498c0171a691b3e00b86ce925b005caaa4193802e064a0e5c017039524ae00b94b2924b005c9094921802e46ea48fc017251d246600b93e2922f005c5534915802e4f9a489c01726c9244600b9362921f005ca50490b802e5222036c01700d9241600b92a49207005c85f4901802e4d4a47ec017203d23ee00b925291f3005c8c048f7802e4aaa0a0c017028123d600b90a091e7005c8ab48f1802e449205dc017017523be00b8a9091db005c65346c7802e1b1a475c0171ff923a600b8ffe804b005c0124557802e155a25dc65d0976110a473c393274600c48a348e58ac62932471c1130c963022470c50907f5237e39386428caf151c32b470986ce1c2234bc5630d2d237601883a28917162c24548db8d96502a278c20d09e1236610494e28e1b146c38646f782be1bda309c4ef288d0f9630983e491af048c6d848d58246381a469c01721f5003e28a800e91a3080487646578a9a195a467c4ef13a123361bd946c919707ec8b442dd8d420b72464d0f727a5231e07090168d171d24345484589a22112460d0030a4d22ee38f921691731d04a9048b7882e414243bd4d910ee4d5a457c41520a100861048020913f1424436c14908f9205e265847c9023032c915470989ae1ba20bcc20300ca05e2377c34d03b63f6c1a746ed8dde1c2437647e98e4a1c747588350832b005c0ca47ad8b0a099c86046758c964d2433a479986a20d342e287ac8f17083420a86010dc91e0e29c898a8e8b116c22c84471fad135626a84df09b635b20d0c1a11d891bae10081ff03fa281a372c74b22a11a2e105841b23d919ae39387008c570dac0bf92e28aab48d49f74553805a07222a7c66b0cce44a22a4cfa51f3e114c7bf45138e4a1c02260c32b092b0814a7144138156364a1cfc74f245d0e763ab912687371d54320401d86c243ba00bc39f003a005c1cd84c9116d0e6e209801787360e7c00b848f03ba007498b871d0a5a236c4c384a7119611d41ce868513110e7600e839f002e0e6c24781dd262e1c7429688db130e129c465847508ee0bb40968665073a1c9426081e50db21cec4b9849511e207ec1a88e50804318044694017803a15542a485530a9e144c01088d7002e25cc4bd84a712d1005e00e839f002e132623a802385e611da00bc513004223b42a9854f0a92155446b801d0046005c1cf8969029a04cc78c8f0f088e3c32010c6e5003a0e7c31580210992237c24c94e911a9132600e839f29d21a2a010c01d0f0e00841cd839d0e8a1284102868b131e23d426486eb0e820d9c4c688b900e64fcc200871f081625923a2c01d0f0e00841cd839d11be238445d84990e8e07fc1b388d509921bac46e88af00e64fcc200871f0816233a372c01d12e61a2c46a849911bd1a2e24d87828a271a2c2aa85490aa6153c46b84a912f50076289801d0dca18ac345c49d0d151bae1cd83c3078a01e43cc4513803a144c372430186ce0c0200ec39b262e1cb438e801d07de0f0c1e286eb04da431a375c0790c821e62372c5530a9e15242aa88d712f6129c3c589688d773eec22f84491f81086632786ba803b15542a485530a9e007410c91df043200744bd868b893e237a209c4a51191007634584fb16961a2c27d898711b60074209468b8d16144c1cd839f0dd61b944bd801d118d1b962aa85490aa6153c1cd839f094e1b9446b468b92d6) (ReplayFast.packedGroup 6 0x1fe10e8dfd0aca00cc23583a7100e21a44058795100204341c685110c9645bc0898e3510660bec168867703f60dbc119819b23ba239c03f87ec8a37012c28d454f9bfa1594019846b074e2004410864929ca1d9425094e68a3737f42b2803308d60e9c403886910161e54400810d0cca011c1c083c11c122d2c69886971a8a1eb417b93a71a024dbc0cec8171bc5012e6fe8565006611ac1d3880510c2202c3c08801021a1d7c80986650a42011c1c083c10b2204b4704810f1c26146c28f85110a3a16d404087bb20720a749cc8fe106da1b0431186290152029415880d10db206640ce819b26b6106455f850f1a4a499c6988479274e012c9b38dc287030e346fe8033021e384c70c855f24b2202c40388050f2a21a4430854f079e4dbc1f4898d0702095431a866508d62d2c2cd46359bfa157c704863b0c8a18d474182f11c8d19166c882f11b3118ee6f482f11bb518d631390388b371ac40878e130a9e0fa47048dfd0066386492c880310ae157c3eb85991276189c3258ca68a9f380c2cd804700721ccc3908e090c7637f40198e1924b22014430880310ae157c3eb838d04a20e4c2908e1f0c4e40f42d985d50b320a5c11685430ae24ddc7128dff0a9e0ffc4b0459b9bfa00cc70c925910161e041c68251008e380c869950d1b1a0a5c04186451bed15ce0878e131d060fa473a438d871a1ffc6fe438d808e15cc6af838d1006215c400810d1bfa38643eb855f0b363864023810f1c2618d413482611c4a37c46e7938f05d638343488dec8c6b011c01c8e090c4e18d4a86822d0ae23a0a31ac5210a3638240fa81e31aee2edc31a81389aef1484704851f082a12745d94d5f9006215c6fe8d5f1c321f5c8524d5f9c12011c28d852126fa09b45ed8bbb082e274c0618e44871b0e34023857384da15ca6a2cdc926de36f22b9c51b0a3e1a721c6c80310ae0e346ff8dfd1c1238643eb90a5263a1acc400880d1c3e011c01c8e09021e384c1f48e031be20ffc1349303070637521c6cdfd0aca011c9bb8053071a15cc70c86b10b3934c66bb8dfd08d61594332880710d2202c3ca8801021a00cc5a58e6b26ce38b4325916f001e4c04a734b6984da434a5a5cdfd08d600cc096810f1c26146c28e841f20562da423c938695b700c48474abf80a2099c8c14a3b88362eda4cfcaaf15a60d6c552498d821e0fac7094989878a22be2c185ae9033151c2d7478f8a3e147440c47619c9a4d9c71444c9821e384c6e081eb1cce36ec22493811cf907ae6e0810f1c26117c2258dab2702397a023c0471be213240f587078d6a3892264c72f008e1c846c084c903e2147c0f1851d02ee2b6c52f8253072236cc44b8481131a0c4a285c1f10e42078c39782e91b6d13266c081770992088c023872f03e21c1c13183150be62afc3b0810f1c26146c28f85210d6a2ae45638ae30b5a142c4578d668f1b04544ce476183d63892383c1eb008e3864724800703d613241118abf021e384c6c08171157229d43838e530a170d8c1b28a450a162ba2383c047000e36040b8802b1c3209442ae90b3242236ca298c64b05f24e9c383931e8993011c4c441eb957e043c709938f008e111423981eb1b0635ec6c2878d1b0d07ae0878e1308e607ac222938f008e13247218e3d1b4e2d2c9af44c9821e384c9c78e0d021e384c23981eb088a1d842648047021e384c23981eb0ec2111428f8521133e1e3c3b787771b361d7c40590fd074e36b4298848125b9267e0878e1308e61d8428f852102ee1e3c6cd90fd1b5a34c42408adb0e42147c0f1832907222ac23c7c4450f1b045472d4761821e384c23984451b5636243c6878f10421dc46978db51bca28ea023c2f1133e09ac00382511c4a38646c080470a36147c7f786b10ec224da604c7dd0aad267e0f182e30e420e3c4cf4a9f8bc219024cfc1f10a3e1cbc290833b1abe0c5a40bd3671bad0c1e0288265060d1ca64d0899f093a2692087c817021e1ca240bce311b4605d440b4a3b85d638aa40bcdfd102e00cc0878006902f043c70c855f157e11141d3880310ae1ca451d8817153e4d1460482eb1c4d2a7e08780071c32157c55f8445220528ee0878380933b05c49b041eb83d600cc0168d7a83d736ac0158d84821f043c17981ea8d230be456041eb83d60e3400c8d450782043c55f84cb03ea078c23a8dc5133a0ab4085814924a913260bb8253257d07ae0878abf0996147c28e8e3703d62afc72a810f1c62111471682f31cde1ad42b2864b0d21043e0f58e31157e1114265851f0a3a377c087801b071a395472d8dac871b147c2908e3283d738c455f8c09099607c428f872f0a3a13249b3831303d6377c00d8a3b1b5638ac0ba8a9f05f20e346e34a3b8a3e2afc265851d03d6377c08784c926ce38c42228a3b1cb6369251dc51f157e132c28e81eb1bbe006c00f810f181207c439784c926ce0c4c71884450a42396c1c68d9b05f22a7c0bb8d7b26fa28ec0619114953f146c28f8a9b28b62a7a1c6c5850719396e0ba8e5180664cba0f5c4c91cda191c0f58e31157e111472d8e511c4939ee35a908e9cb713243978c0903d607c49b38313075638c47158e670d6a0f14718851b1cb61eb42928dc705f232e2728c6b50aca1a42264cabf0996132271bd35105da11d2719c583077d38c66048df09c0f4d447354dc58a3e)) (q (ReplayFast.packedGroup 6 0x26626bdc4d923090fe685583f89aef05dc0ba8e8e9abf15442884d4589ee4db2698c4b926d9338e67183f49a2333ec567831d196534066a78d5709ba2d4a662cb6d09b22d9265dc6a50d42155a394d2fd0e51329e0c984c6994b399415f4c478b7e155a604c1f70aad2ede1928ab496970da455d4add8c2a23d482e8292954f171c1fa4a9f96760d74662497f92fe1adc35a8fce94cb15944af49d1988e0c74545498d87120e2c0ef91f692ff3ecc3588fae859f1acc167496186a61b54419493b811a1e64146408b8116033248fc74f123e1bfa482cca9064a2aea478ccc706be3452473c56f25d522ae7f2865a861b08bc6df81e3061a0b442ab4287850e20ce1138c08902f006c49547ed83ce077c0e047d98fb20d941b18b548fb333fc1b48b368faf077c91f47bba7520d8c1b28afe8f2b424c358852110050b7e16f85568f1f1bd40fa466f8d62117c33790928ecb157c9a34761842a04222d2c6370b4a159c31c810f0aad1cde08e80248e674feca29472f8dba1b8c7ba43bd82fe1afc1de472186ea0b6410f80248e0f064c26246ed83c207cc08446918e3a1cb43204169824205a232dcca519761f62327ccf1063a32ba322c8e9091d18ee058802487330e541cc8f868c6b182c54f4629930a2b722dcc5b51a21166e36784c68b0f16cc1cb85610c92410481d457382124e7409588f88a9f064429ec18d0049148642b859e8a3f14ac29481dd2591057e0af812a8a3b0364455451b925a505a0e6c2d30399144686a85bf07e9142e2148e108083137c02044ed8cda137c376405980b2015402344e1882a268221ec46f0879132623391168903157480242cf8aba0b3a1a3c347008d0f4e01c8d2a875b11ac4198eb3272d0e363079017081e50221c0c3351209015e2f79148800f001c02b4307800e48da181c00712fd0bee003858681db001c07642d1800e16e2119c00714c9047e003811e843f001ca4141f7800e54aa0fac0072a4d07c6003923283d7001c9c441e3800e196a0cec0072531066e003929e8233001c478410f800e480207ac007205901fe00381188097001c39b4047800e07da020c73b281900de2078d3a801f149427083a08013171c8b64007808e002400380f5078237f4018810f1c26003c6d6938105de0bcc1748e6b1c7e13247378e2d0c9e39ea007cdfd001e01fc26484490095003e0208dfd000e00c4007908710021d7c023800901ea0f040878e13006e35b4822878f27020ba44e8407f808237f40038031001e382484388011042404c34b810f1c263794025807f270239c4726936f25c2378a03fc2211bfa001c018800f1c12421c40086970ac600241c98daf1b3636ec9b7857d0c964c146cf4041808e002400380f526fa026c0fa81e300a2042488a40378012366c1748dc2801f011c004800701ea003c01b826d05de142c7234037821e384c1f4800f2702011c004800701ea0f046fe80311c120bbc17982e9006e2a9c02083ff1cd639bc71f864f099239ea020cdfd000e00c473a8e410c9607ac73d4037808e002400380f50e66003c01b826d070607d41608abf03e20bbc39782e906260bcc39081e30722148427687071be1001e003800f021e384c9c08dfd08923832003c0071b19003e0048da2800f00246fe8047000e157c2b185651c32003c5b48db8801f011c13690d3226d001e0048007001e011c55f82670e6607d483882c0801f011c1e0800900fe01040078dac80ff00240078d9a80830024023857d26fa09b48699071052e0104025800f1b7636e46cf8da912c61e3a020c04726fa0a5c1369071131a002402082eb05e636946d78d9f043236a2020c04704da41c486980091bfa0e4c0078db91b3e36ec85b8da8801f011c0f8872103c61cbc177826d062a0e4444b8df08013003c6fe807f08aa00cc00483a31002208408a813b131a011c1c083c105d601040cf8d8f1bca3652020c00f05e201fc08a8dfd08aa396c71d400f9bfa00cc03f811508aa00241d1880b0f0220044c683cf001e0e041c980471bd215cc6cc829d043e0204052804101de44549be4009801e011c1c083c1033639d40048e6e833737f403f8455008e0e041e0803307462004405875f10421e540cd8e691b1235b46f28e411b920c1c717419b9bfa00cc03f84550746202c3ca804707020f046c4800905e238fa004cdfd00fe115401983a310022084406875f1c1212041ff80090ec901fe0078e250097043c709938f1c19002629e853b0011003e2a7804b1bfa1594019846b074e200403f800f1bd901fe406875f008e0e041e08e09021e384c28f851d058e4d446538e6b07d2159c680819b271606746e585bf0f5a161416b8556809737f42b2803308d60e9c400880d008e0e041e0851f0a3a012c2a7807f001e066c4c68d968337382428f851d1a024c0c55383ff1c0d003e6fe8565006611ac1d3880710d22004086880b0c9645bc0898e3529ce0dbc007930080ff012c6fe8565006611ac1d3880710d2202c3ca8801021a043c03f864b22de044c41982d10cee07ec8bc407f8a9e37f42b2803308d60e9c4038869100220343af804707020f04704819d26de34042d9819b0cee14ec69883ff00130f4c00483ac8097012c28d807f0466066e2a7819a846737f42b2803308d60e9c40388690702011c33b853d06063f820cdc6df0ec1) (q (ReplayFast.packedGroup 6 0x120e26b848289d71594275462b8a2a18aa09ec36502790ede1db9278814f157c05343e18e860f826c6c36124f934d62078c2c985f3e4c7c693031e71024e049950d0bde024a471c55d067e238a60ec33b1976303e19d8981007243346e18de2914740cc12192488f73389460a4399985e303a049c63f01264df216fce0d29ed024e4858092833b063416f40938c7e16a41cc82ef070a0bcc1748039052e0f042d18691002e445400c9229277a505c44b8093054e06748628c1d12a106761a2834f0d22005c30f844502920674a9f87b912ce1ca44519379082e3ef47df8f3d12c63eb2451cf3b1f6221ee2da85d68f733d943dc9378833b46fc1f586631c81024e31f85a907320ba400b9115219a013443d804f05e6168c15783fb114643140dc8feb033a024a451c46f055e1a441a286631bd9205e67186631b1a155a3dccfb90a4a3ed21ccc63f102e00e41e08691068a018400b9115003248a4a0b839906320b8c9de833b10e61f448fe860b03f2076ca42809b0c7e164400b89670d3a1ca4069825d01f21e243dc4399802e00e431f86910782445400c9417009e006c40b8abf052e16a42d1861f062a375c1538385112e38f410e86890caa2544a9f83eb073115f66dd8efb089a3eda1cccf531dc63d847ab8dbb1145087617a843f07323c7c7aa8f631ec23d6c7958f51043a15f42b086df0c9234d271ec3451c7a19fc2ab8e4107d60f746ef4e3d88f20bd4976934d26a1375e00b9115003248a46eb87552a7e19043058db48d2f3af47ac8f531eaa3d8434b8f569baf18fc00b91150d2200e41e08019282e254431f8017222a1a4401c83c10032505c91485a90b46375c33f82af1bdb14442ab4dd7a22a006c00c85c10aa241ea141c2f525da0a0c92448178072005c308881700f536ee22484611df91eb683d89508e6725442e0c3f507ce0e6e27783fa802f1ccc2f7873301861ccc00b92cb0eaa40941cd8e7301b6532c27485c0873f23ac18940579bae392a00bc73301861ccc34d8e3d1c7e50846dd8e4d002e1ccc1a28691062e4ef418985851bda46241cf87ad231a15ac01c82f10aae23ec331843319c6015a726c73301860b8c71f80170e66508408386910c7e0c5455f8051227609f403a88f69baf375c193832d1a19392e5d48bdb0656296a411c73b104539260fb8490976f392c5db4cb1863a32c216fc2df06a538ee34e8977282e12446c1c3b9279504960928046802f005c0618732974736fc1298d7e973b0b6c1a74017802e38f23d6c73304fe44ea00bc7331c7e00e471d82af0f5a43d40378345273a005c1fa4af3a67a481c81d409381261902578caf315e104160828aba95ff360c5304af3973a0d9c1ac8ba295e32bfc5788af29c8f0b641a64d51a85223ba668cd5119a20d6c67c46818d0223ba16fc28305be0d42722d3090fba4352721c8e90921390647785c8897712ec23e4e3f8bde1cca71ed4870e6538ee34d87329c6f0b1c1a14c1194e230dc1958c108d471a8c0254e35987e0d6c6034e1f9c3e29a2381c74f0e05078e1bb86390bc2260c65d81e3062d386670c8c109c635084084831701b60b540124e2f985a0f12716ce1114d138ae26e8c3e9c530d845fe4e2785a65132712cb0d06ce30fa024c3590091387e53b835b14cd3866a018c38985f2c1c1b38c2e9c2704fc0a280249c2329dc1b38a309b2f1c946cb45d78ac640d42eb4e0d9c1a30541938a749c1b0ca41968a689a834af421f8d8e929736fc4a5497192e23502399cdbb0e6538267968f6b1e423d9c4078f689c0f163c86090fd0e2a155c8aa84350a1d380e2928f6e9bff4ac457a4ca983ca02644754baf887e436a0f8c56d0d1105061bb88eb004a011c0928316820b2ebc1908ca8820703041079067020645f408281f1028108c65438231153537f626d84d915fd245648a81029bef07d43444df18abe12cc1d04daf82c236ba6f6c611298137a621c88f891073b0c7bd8f9d1dd23d1c4418f969bcb3cac7ac8f1f1eae203c7aa4b61945e2984528830114b113362668b609bc70c5417183169bb7150c2a594710459373e03f819b08f1370e475833a90274e946e741938a8615343444095812a064c1f343ff87fe10744099302967f0ee40124b33922a0cea407c5b7010e0ffc407938a964f370c5998b2706be2cfa6ebd4fb156937563538167062a0b8c6a04dcf851e0a342a280130459372e7958f6105363d426e4cebd1ec20a7c7a84d599ab251d475c44bb897611e26e3c5810d512cce1ab8365166537164c28a469b870d8c1b4835d199137066e9829b1c3536f6763829f1f4d36ee03c91c69b730cb419289c09b6f32ec1894db589d2466a2e4c5c90aad36ce34e89771b5f10b4247465fa72610e432f4dad8ace36526d5c06f235136a654394a91915369e2b5906c9b4b11e486d80be9b474f0c2168d669b3f07d40fb84788283036c0a04d9b8d4e0e026ccc5832a5d365e2e4892c9b2b0b442fc4d91a5da11ea6c7c6d7278d36361fa83fb07ba143a6c4c5f10bc632ea1edc3db202d237e38d88de9b0f4fb421d4d85a51a4652126ccbb009501561bc82bf0582015412648178032205a6c1c31d173509364a5824c994708040fe89ce97f716ec3688556902f004440b46a397f61a8c2ab4905920a34525dbcca3176e34324c7c98f099a133c50e4d81840e) (ReplayFast.packedGroup 6 0xe48bb40a58456391203ec27d284201bc03a80ef02be03f40498761052e08ac0538885103216bc1e090e30b023664aac8d931bc6225c7b08ebd1ea63d5434b8f1f0062158c1d282431002202c771875f0f0222b46b680a51eba3d6c03e85c12625029e11582970786029c44b83f51256378c47b9199185924ae35286a71e0e32ea053cebd1ea63d7c24f80a705e63b8c0cf8f508ec309f49ce806f00ea057c07e907707a608b41e1854307ea127c44b8761012e45d48ad871319b91d8644b88f7004a1c9437b82d51cae0d44855449f97723d847a98f591ebe10c424f86270a7637c22bfcf611eb2189c7af424385d2090c157427d8afe381c4c080930ec2225c01c822b222a24ac475805304fa0f0a3b0ce071302057c07e80931ec23af47a980310ac600e41159115219a0e94029804d1e3e20041e18f5508221d7c44288191ada170428d90b51eb515fe01c937d2a8e01ea2b9c57315b22b822b9c49b1ac111a677484691f390eb6610841b1845090e56d930882bf1d8417182f105de090c0af427f8e5a1c9c331890284871f441b980fd00720abc049827f273a508410a9111048509fe11580391302381c88a80530786221440c851b0f59090e4c3857282bf03f43b0833b05ee0bbc178822b00720abc171809307062a5c037942102be25c413e8e4b048509f64428abf1976378a121c3ad0afe31020afd421273a037c13f827d1ce632ec0128de302be090c2ab865f0866254254bc33b0456303c88a8c1d0e5a1a943538053009a22142088cdc8ec32a5c07e803905de41dc171822d0a8615143b04813902635623b0c3730786014c03d939d284208543b091110ae6036c47c91cf26452d5644283e6952f0cec01c83d305de41dc17183ad01fa0bdc62080930786014c54b807a95b739849b64a979c960e0c9ce862707ea238c6ac8097004a368c0af4a3b94e61284615498787ea34c41fd486f9b6a0fea40cc54d10311ed6527835b14c1179e7b18ee308d63d4a24fcebd1ec63d4c56d8431a2863d8a199d4cd08be116c7bf425d96562d541ad8b36834b07840de41098a8e17e207ec0fd034a2acc0d280fd042a41840498061063200e417882ef05c61f4484487390e3a1c7c19985910782261ca108109092623e42e583831b66359c12e8a3b0f6a36a443786030c590cce0d2950d01fa422438e87390126424447382e30dde1f4417782f10ade00e48308333042a0dcc9ce9421032a04242b991110bce50841d68383078623e406d80cf012637a4218438387063daa218ce3b12a2359c2188a3b1b520dc424f43ad875a3dc224fc5970c4a127c66d8d6b1ac635d45718cb90d7e07ec28b4a3b882a205224fcb5b16ca127c52240fd834a28eca86838903be07740ed81f907161c7c38d871d0e7254ec3d88e071302024c01c90cd222a239c499892100a60d4c72a8e070b9601848918d990a9a10441708e5f0d3a2a5c50780fc952f0c8c1968a97093a2a6a72fcf591136359c3948ccb8836106466540fd9ace1ca493b80fd0f1221d4a8d92d118d12ee6a878f5f0d623d8a5b1c3e307e52d261d8869c947728ec0d2950d0072445402787d11c0e26045a443ad9d8e3bb40cf83ac9693254449ad39321ba24d251dd50d222a014c17782f12a1a00e42f3856f1c0e26040498a3a875b3e047a58fa9075a3bb24dccb491372105c5b14a3b878611f423c91230a3613bc2a68442938f271c5dc89c7027228ea441c44308e9203e481841089c723d416143839d863ba40cf838288130cac5ef43839ef63d1c7ce83ad1dd1069604988831cbe399444b81a500ea0e0ca86829722461614a108d9901de160c204871707d23792204cfef1ea63af42048f2a834b399444b80931cbe448c2c28583110a159ca1c8883130200e41c1807b009a10447ac8f531e3e3af47aa8f2b1ea200c44078f5707d20f9c7ae84af034a149422c939109c620e43bf4e658126397c89185850b02220c1bb831503ca0774a108039060d397e72a80ef110600e41c1950d052e397c44b8f531d7a3d7c795855f2041397e2b7950d1caa220c2f38cbb1cbe50846f14e5f878650842c7929512693956a8695472229394e65d89209c630c4435086889107024c19d88832246159c9c2854d0b0216141db8e5300de01d4a108e312572085c17382e505aa1eb2729c88301264e142b38c1c9107220c19d8e3f1c97085c73985d9009a037c38e8e4a9c9b40a4a5789709c9701d41e18c2d1c6138fe1e18053007201ea71ecf19282a117622e8ee69c1b3e247928f991e6a203c7c74e07802a430a6f6c47d08f2139c221488385e2220a692ca0f0836106456184a11a49220ea8685e70bea307417785f50676179c65d80930bee0aa41719421032a0f0c6f18c2d0b1e4dc487b88c91c0e45540d08883278654245a74baf985a163c46448e39f8e30ea25dc4bb12a116de2228bae8967157c25983a6872b3ddc7bc8f2f1eca3d147c283950b6e238a6ebcc2113ba105c60c4dc385a60d3a512c1dd0379146628c8a248fd30cd43f4462b83fe18aa1d6c0330759259623389648b43036c2d049318a8a24c2488c6a71221195e2a8865697472e8c6f74b9d8da22e72369c2a728c5142e369850a91cf0aa44734dbb8832454a245c05b091501c603b80710049252e117894a9a47080c69145178a2e499a45ac1fd1169)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x23963208757112e3c7c75e8e971ea63d6484d8f61008a03dc4724a2585d60e1444b8f531e82426c5128ee295b316146934037a1aa0f1487e8c2d20e600da02ac6110c72015460445bb870a225a02ac6110c7216ec2df82d10d4e0152562c36506ae2aaa55fc04b05f61aa255cccbb06212ac67c18f65053e3b0254fcf851dce42147a24a9782ee05d474446798cf23bbc7a68f8322de3eaa52bc57120d928b601680331d1528960898e5094233b8c7a98f6322de3d024cdc5d315d10b160f382c4930f25a41e6433780ca080c19b49698ad6262243bc9690e0919e66bb8eaa8ce70d9443b45358cf214d433949819a6a43f249acd7d026d22b63428507115a11f2364d51b0d9239fa246c48d224522b60a59076911b174c39e894e910713bc70b47619ca2202c00593188c77052c69b458d93c612a44ca448d8b060f12124c903118d091e81487bd091a123c2c693cc82cb1c4c1238c2d04920594a97462981be50222c4c903081516065ed841b13a50a161a78351050a14f21ffcaf1165e0ffc2cb8074897311e425c847c8a37538c1c38d0b1ae1133626a84d9099901d603a8cc706c2345225ed49d0a7a0d32084c55102110f9e27d83fa84bb0f9c12e8cff06c23302213d3f32a32109a249c30716620f9c24c84a70c510ffe5788b2f0b2e2cc21f3c25d06ce0d6466a43df8dc205060a083df1452106469c43df882a106c508439987be0092183c307073212642508aae87332ae424d8cfc860f341455884a719e907be2538a56824b0b5c47a410188963b3205dc46108923c12057c7d9184e30341b38b04812712846a9407596622cf2037c6f50de2090a029c3b3097d014620b8814809b0794512400f80a60e640618125001e1cc41e081ef092607cc39a841103c21c8c2ec80930c763812007c06f05e6014c1cc80c300a600d403d804d024a01bc2b48399015e024c1e088851032146c407800f0175013e36594b0801f076c092856900a6024c2d78581006a01ec02683c11032203c1cc80af110a146c028804f1c0e2da415382f105d60d3418a800f0d1254ec44b95191cbd003e22280750fa213ec44b8ddf1ec23d4c7a88f591eba12bc2b186e3001d01d672f863b1ef63ba403a8f46817704942b48053012616bc2c0803500f60144027839907820a9c17883150712225c6f28f5907d614ac31d406f80a601bc08080bb036e0ffa10ec5f7234102ee037830700a600d4080807b00a207740928093110a0e640578297078202ec5b482a7045616bc4a885810fa22a5c6f1821c86073744a84858880df014c1cc830307ce01fc037876107ff0c1c86243e7860e014c1818125012622141cc80af052e0f0401a8b69054e08ac871851b12a21f44a618a971ca6087644b821c815f02bc4c04307824a014c0498819110a0e6414b83c1006a111418381dd03be04044c08e0707ce0ffc25e8b6905de0a9c174822b1b6e066c31d87d1111918ee6b38d250e5112f620694d707d6220a1ffd1670c8a10a449a846f26850f9e02980350202381c4c081250126206444283c1017641ea1e9c40908362b12183c445024a014c049888507320a5c01a83031b9e01bc03d804f060e2da417782a705d208ac6db838911190c1e0298035073204941818dcf00de0c1c4c08093103222141e0847d08f212f422180bb8ad6146a037c06f01750e660928da700a50c0e0f380ff06050e561b983770676221a1c7c6271ddd066e7b58f9d1e8e3cc44b18f9a831f12845e24141945a35cc20b8d3c824b063c71f806f024a0504559889700a6040407f8def00fe00d431d4141824a014c71f80ff020201bc01a818f06760dcc0a0418f824a014c71f80ff020201bc01a8377028301fc31d4125824a05045598e3e824b38fc0a0837300a603fc080806f006a1f441c7871d05e202c4012819b08f2390c4a84121824204920a0ce3f00a6030c71f806f00a6005c01a898702820f4c0c788971ebe3d647a890d31ec202c4313802505b20b56a698a9f29dd063e1e98053006a0b5431d41419c7e01bc4c3805301fe040401a833b06ee02c45998025008e066c0c682d521a640a40c7814125724e5438e872d28a60bc42ac932b21b60e541f5847b228a25421cac8c7077e38347048395164e22b20c7c33b06ee014c71f810101fe00d40378987016200940cd90291666434c023818d031e03bca2985430a8a4624149926d22b623241f380ab07fe43845938e1f09420e621ffcf6b1ece3cb47b48fe507fd0f4e1e982f4930f0304029492b864232f2456c8ad07410e567bb8ee70af20e52456c801100e20143af880d10d2218461788ad0dbe3282456cf9b1f163c9c9c58f90911b225c7a08f2b1ec63d844b18f50910f0ddc9694761806a06cc0db83068e6715b416886f10bf115ce2b993ea8d2f3d4c2308ee289c32d444da841b169d127e08e94c88813268c270899a875b546465b427d875a2772126cbb9141d090e1bb824c82bf0c9c18d8aa081fb2bfc08240a78a9615146af4097812e29742048baa812f2234443407da83241ea03ac1131cb5014e029871f02be0e2c0298075012653d203ace3f284203bc029815f0e5a03f403a806f014e0f4c24f889705be0fd447b80971ab1014e03e805302be1ec407e8093078215ac2d78ab3071222142c0898103ba077c24984110e65014e1e1805302be) (ReplayFast.packedGroup 6 0xd8464c4931813223a20f5c1eb224524b608784a700e924863638700921f2d4459b89b500422d023a2ccff1aaa34840108a1c8a931d142a4490b9bfe2f0247dc33b11ef40a44a8465da69a52bc1a7834d0cba4f7a475cb6709a62d72162cb9d069a23d41624197824e065a472c9d506c2270a470c9b9136e10645a347318e4a1cb439886a2919b1b546e148ad983e302c1ad8bfe839300b402281c8910f137c57c487b84de00da437ce1910de343c1b48b3890df0d941b18b66903330a497c8556902f3afc7b580f71d31017e140834d03ce017a37ec0150df90d261fd834907e9087e10f925480bb01741e6470d902e1c3451c481786c62d2a409c3251929201663b827319a91f664da8a1509ae287202ec5ad00ba17bc01b405da33a01723daccb5063a33f23c1c3250656327a373c7410dcd1c361b28a468dbb3dd47b986dd1edd1b8e39f89048d133af479582991ea119e64e289a906ce2752328cf531e3e43fc7af45c180324dac2e045d7814216ee4668b2114720c9459e45af83da32a22c6c36906c624122becafd064a2bba24bc9d913c60cac4ca434785ea0484487416982d20d1a21dd3b914d510c61af8365197d0e961d287830ec9109e06588e087cb07f44d043ad89ae35aa16fcac515760d7c551405d80ba18fa120c2e125da470a0c7c75527e5059636390de812b1ed4528405d80ba00dc90c809500ba1ec429781dd0d22225c7178314812b16a402e87550a5213ec01b8ac90d2218d481291d711de0f1404a946f10de00eca13865f003638ca04ac05d006e2b241e2921911de1d542ec81dd0d2218d4812829702ca1244719801910de15f430f900d0129059632a86610a2103b66cc8557125a3922059cbbd031e2952052c1f7087502567b08f5310f63caa03eca1305be287c24c8a2680bb00dc04a838500ba225c052895080bb02541c28897078a02cc2d185a9006e1a440768c2d00ba18441d6814b00f903b6188831504520b5c02d88eb0aae0f94719407d806e01f42188c2c80fb0c4437b82eb00f902ce01b80a58e261a9c3088241084d025604a80b312ee25442d185a9006e0e145d180170d220d1448583c5076203b41fa83fb05e60ba41578d45102d025601b8385016625dc5d189510b4616a400b8691078a0ee41d880ed07ea08a40b286110c16025405282ae82cb00dc059895112ee005c2d48ba3070a1a441e280ed04520ee424b8165075a54a224bc95120962392076c3b10772032406580b7043600944748e4311ee049c21c87bd126203b2059c0b3006e1a441e28c2d0f7a10c602e8611084f08a41d6c8f7003e23ea059c0b3006e168c2d482971ea20ba41798f61068a1a447a98563088a187c2eb83a10b6220142ab88610cc614cc23786e31eb90a0e33f842b08f102ce01b8229070a242c348828312420c54a4e81dd0b0a3d44059810e8507168c2d48f61068a1a4422280371ea628b42b183a7100a21842b184450c3e0a5c2eb93270b62155c32b867f0cc60a0c795434987ae143a16fc4a3092e28820e1d4af05e9057e9bc810f095201d2087c9851b8a2aec1ac8aaa80eb2cc403a4037879a043c01b83ad006e1d541a487b105be4fcc0af410f821e0f320afc34907a2161434b8a6a821f00dc1a483c5021e1ec416f858302be15ac2d7415faa321d549f98f6108623d8c7a886df184d043e3d882df0b0654642b485af0eaa14bc82193f3084e077461692f103863d4c7ad8f1f08922dd2082d0d5021e42aa07ec10502be03f22c2ca972135144684d8a108977028475f434986920f346d38106869300dca1583492a3200da1a4c3cd07a20d2401b8cb70c7214a43d884bb26e213ec28844bb869232dc31c80370a5218dc2b387b1110e13ec6fb4349879a0f4401b87b1069212ec9b885118fb23a647a88f750d6a436225dc5691cf21a242a888190ca2194c6d3870d10250d2601b834912ae15a44c44349897600dc17a8da70cae127c6ac83491bd912ee2b480370eaa19fc47786408723183c00b954324a90a4e80a89d2806f0f341c88293006e32dc45693e487230a4c01b85a30c6e18e49f28cc317460f446cf8982852725a41e28037002e091c9f2861d0762369c83b80130b8218d43ab82df15b5091e2c689de81eb07ac2ab405599760c5201bc3cd130e41dc6d383d1002a00dc02a869d17460a4c25d856b048e356407a86390c6a32ea149c5a312a219fc4c18d58848f254414984bb1ab211e407a86591b8d015601b907700220f446d3856b130e0e4487985852306091c02a8d588723412c14993711ab218dc31c8511152e225c1b98391017e07746cf90dd1305144678f8e971ea6426c7b18adb008a5182149ca25070a225c34b4037a0ee009c00a801307a2369c2b58987002e0d2434e89510e523fbc5d185a30a2243c417b8037097611e456d8a97014e155c65d82932492191c07a833d0cf22a7c2b183a7100204341668e7b1e9d00de2d189510cfe00da288c98706923fbc00b872920ee00541e88da70ad6144425d8adb0b762bfc31b86390b7e090a57fc9510d2201f41884adba13a3d62288d07700260f441758a2504b60c3c0f69394869341dc0088da70ad60d242c290f12306091c81988a30cc214421a4d07700260f446d3856b20962b6c6f78697213628946e48a110c6e18e42df938306921a8a56dd04b0b75)) (q (ReplayFast.packedGroup 6 0x1c3e882a508fa28940a582ef2a7609041c485f9275a076c2de84c700423d447ae8f5907be3d8a010c02113b60eec50781410d6a0da47ba40219f2e3e7435a8168800f001c2b78019054a088c21e83330042015403a40218ade172c29495190a561ce4a0f88e70bf2076c0ef89610b7a097480b859b1ede00843ec407580320a9400382250446172c4a8807505d20534a4b946f15c240cc37e86450a260ec4186849280eb001c00c82a52786254419982250ade088c21e85cb05ea25fc6ea8075092607cc1cc8bb70c5e4bea03ac24107620584094848e800f08942b78019054a088c21e8251088a11f451282ef05d2090400385292a3214ac4bf871d0e36239c0ed831106aa01d49be81251ea216347ac41258be60d3c0924075977201d47a88b5d1ed5001e2b78019054a088c21e8225144a0904222847d05d211d41778251043625fc49985b70b4e4df41e2800707e64dac0458799077e10ac24483ad043e178c0af8df4800f16f42e385f90aae43a42158197000d16de5dc8a0f1ef63e5c7b58f9d1f321b8453242a5921a227c1128223285615bc00c85cb0b6e026c05a805506664f944a893c3279223a4278874b054a0d9486e88190d9252bc17a813f2a811b26248848f0a260eac1d88d210d9228722dbc56f0032088c21e889f28563fa47f681c505de0ba44bf83f305860c3c2e387ac8b5f0da41dd458d964e1d1225dc0710789124e2498a0f145a0c0a249d3c3144218040f9896b158e128c56143ad8ace2fe2120caff07b507ce55e8d1b0952347a0b4c3ad16ca2db42678b5e80330fa41f7856f044625fc02a80192a761f44853838b07122784a0f810911ce17e438e81db03ba077c8f98315013208940f98e43048205a4a4b82f483e7337430e8d670e524df44dc8ccb102e0eec1b0814082d3390c120846f05e9006602a897f044615bc1f783e904a2089400c942b09f613a4280941f0212239ca2285f902d207cc1868f531eb23d8c344845f11590c362dd85f325f6163425d41f3a02e102c0f383b112c207cc2498f5083e716ec2f992fb164e12ea0b4c5af0dee3754187814d1672110466e85b7119a4df47a881259d3205dc4d0405584d609a41e64019844608944bf856f07de0fa44a7821b061a178c37c85070de6015400c812502d23d4c7ac8f6308be0c0a0b4c5bb168e17cc97d80a11d85049665d825b04860c4409291d8803307cc2079159180626ec4fe94090032389c1d8816880ab01543d6c7ad0d124f923d6cb47137217ca186c94f044608944bf856f07de0fa4265941f0212239ca22875b136a0c345a58f590d12276a186c2250ade2cdc37b830d05d21eb24dac1091672162437b83b1169d25fe13190cd0799253e111856f07de227c286941f11ce51143ad93e512a226e41868b470d1124b61dd836912fd243e496825c80ab16bc02a47458e8a12f2466c8cd0dee053454f48ad9832277420c8c228e8b2cbc20c88ac8043008412e87448043097401089b5129e243a5b3c32b291d2d7697d865b0832193c56349d193a2316a57fc3b515fd2d6e1c59227071126e64dc8f6a93c327841c54b2b8672508c4f0c3890e3e4b124edc9e113b6277c20c8c1a8afb15f451749b99d860a64798434fa75a0d3c593493183ca07b449848e186ae2caa21ec65728890eee4dc88e1083626e421e88e0873306842dd4007800e15341dd83990885001e32b86c70e021c8c00383db077d2d3e3ad8109283e1aa46ca8def169717cc2dd92fb176e196c2c691b2968f2edc97d841b0cb50eb61d684dd09a235ba5a0c5bd12a507560ea8f94966f16bc819830f04c6337219ac5af06250c3619a9033061a412a4afcbdb172a0c9452d455d8aba117c4af49fd8b7e51348ec402193ba30646068c23180200824ddd2712812103215dc2bb28111206359848084333d6c7a88f2b1eae08647a047318e3a1cc24c4c989079926be13d865c91472fec1a9471396462d4c18f8b368c2f32ec4894075977201d224dc329064627da24cc7131baa228c81441ef83de2f3c24d8a5e83df12640f744bda97626bc4fe8359137507ce0f98735202d0ece1d98617081509165ce84bd048a155a59cc0e51667240c80b4a15883e24fa49ac1731269263e4c78a1496633d3c7d08f3904323e4a592c55f1bc12bfe072841095df0f6c9b64ae1a8de525c72143db804a03941ed4985930a282256dc269001d2b2616c807094434f0c51093c880f301e40074ac58ea24512551c475144a110a469c8ed234e234a54fd0db04b92a0e23692f09177077c29642bf857a22ec15f449d9b522a0c24e8a8a950736a4a548c7e945b128c25388e4930b26145034a29891a289e13583cc944b529c23e4a2189e244f249ac93500d5285e6fe890a91a7234c15e4a15942a285a1d6c3ad1ae9287e5f18bdb09ba2bf250aca2909a6288a509cd01198a136c26f8d74893b12742548a829423084c28190ac808f011c5b549b783ce077c0de4447888e3df24dacd19142a33dc0108d489367234c16049a19e423a6495f8f64930b105420d89fe92d31ef48aa90fc928b106467648e588122b0c20c8ae080bf0d340f2805e8cd7180c42940e581ca251232bc71f0cd50b9617286568a271c74289466391ca26a221ec415136506e63988490836b10f43314047837206d4023448d891a0f324abcb25197a) (ReplayFast.packedGroup 6 0x20c3b4920723e90e66111800e8617505c162c30b167d057638e815c834b07a40d242c38196504c17985c4850b082407c41e58c1e0ec41e1840b223616a42d184be83ab073c07981ac81eb3a9c75286df1d51011e3a785690de2177c31b878f01e900fe32f84aa804f005c0134013800e004c65286110ade19d447a867d0e4e1c7c380850d0a0e18642e1872d24e2052c023803f05d251f2023c6d90cfa0bd433090db06063dec7ce81d51d85004e0238225007200dc2b782e300260b12023c56f06f253fc46982c30e3e1c9c47a8675057619f416d870121720154142850703ca011c17a42c38ade234ca7f89330a6e15bc46985bf1266063485c88e700360a142d288de829715bc869803d0d92195c15585bf011a1b340a584131bf60fbc1cc82c2829708e411d814b0aad1b2601e90d30ade19d49bf86c9002e37ec1f786c5058724cc3eb82c28d9315bc869810925d61b1447646758c22511232bc3c907de15bc33a88f50cfa195a362c261147d19d601e937f058226cc3eb8dfa892b1254518462f81be18ba32cc3cf07e9125624a86588c9f003c01b4495892a193c5834495961a1254585818f094e2c12255c3b1095634a420844958fa22c041958495040a1d0c2538b0527e62a6427d84ab13561004581465f87621c7c39693da8cb32c242548b0c8c9f12845864645883e40a231cd1950c41071e00781c68c5f003c08544cd899a0f32310c00f020d09e62da82788b83030c2e04233843608ca2eac5610fa61f5408688610a8221e42ea85d98b2619c22c6c58d12150d163a783450dfd14b62738429127214b439293f48027004c00b80068027001c154805529fe004c9c182e30ade4bac85c950d21a645f22e2c50d038912ce29d84b28203223c0808ece8b871d4428085f1124112e616a84b916590a462e2829089fb13f438245c181c249c429e458b842e464a29fc93b03124b7a29ec08d1a7510be1dc842e85070a0c68a8369167914de00f82d9270513c6a198c12897310541c1c38309722ca41ab8b3489730d741b18cbe8867236ca0f859a885f23a4a48441d8dc21cbc7d543fd9f461b7c7d243e59c52305a1dbc53f0a6e176a11ac57b04690e8e243858b0cb21aa21cdc7510dfd040644781008033006457e438398162c0c1ac8bfe867b170c7504247a036091a18bc4d11d010c164fe92ea85cb364417a42cd8e4a1c6c39942839c4a0d941b18b6c848f2e742ab42318c424f820fbc4f103ed08a627882310406281a0cdc4d709ba2f4a0afc1fb07c903b67b78fa51f463d242498f3280b73e6c7b58f310536066a013c89f01da001c31f85ad0676003c1e285a90b46016c6d382ef05c6063c78e83f5004e50444b8915521aa229c0af8d59048d009e07680070c7e16b400783c5067616a402d90770022369c1fa839b05de063c01382e305ee187c2228e3304520ff4323861d1ab22ac41c190ab07460cf44008803021a207c166841d1d7603dc74a40ed8506001c3ab833901da16a40078641078a182c6a882e522990a0e8ff80070eae0ce402d800f0c8240941e2860b0b82388a118c4f103ee2ad2114c22d00a60044009919682cb12f4578405b85de016c25c80ed0b4611e4114822b000e5164157936d21aa48a4307843315dd016e11580ed0b460594177847905c608a41118445000e003c1a283c507ea0a9c7208283085e10cc02d869105de08ac11187d10eaa0cec81283b680b7003c1e285a3119226040038691052e0c6405b80252452016c18b833b10e617ec4b3869d0e52066c20b862f0a7a170c03290d115be2a6c56b82310609170e7498e991d46124c74a453d9e4e3bbc750817304610ede2a8828312d20efc0b18de281db18fc003c0ed04d2001a1a5c5c31ef50c2e00f842d1c850c266ee812485a3178c1d6410587621622003c105000d090e4c28cef08362512003c0ed05e2001a0fbc20b1b01078e1b291d4820b471c076c00f091a0bc400783cd0c6e18e42d18567020a078c2f083b706760dcc8fe81dd01d9078e2b3822f06120b446df80ec820b0f3431b86390b46159c08283c50bc2260c121833b06ee078c65d82d703ee07740f6853d0bb2556c1f4847511f5090e1e685a30c7218dc1b987d113060bbc6cf8950820b0f3431b86390b46159c010822f1b7e0b442ab81f7078a1c543de8c2d13022ebc121926d06960412168c22f1b7e16fc168830b15b118be6ba8d6509422b922fac9911471170e2308ee88b6f2a4c55641ef89de49aa059c1ef0165163650b888717b9093e4a5824e8a4b3d742928f58833b26840bb8f5080eb007c0ce8294804301d42f7856d0446008229ed029283904ae541812a80eb17bc03a4281869a0a0429e415f82be205a28bcb311ee9133671983c4897b043c03284bc896b2d9c32742a58e7a0a92240c2550901124e14d896281d303a49164187816a061a247c7412a3d120e03c94868577170c15d442b8e9212d21efc5470cbd0ef63968d9687332b74a40435589ae0ef2143c28712c10d3e23086c4854b106452641f386de145a0e1c5650ce9065e0ff848282c32d3426688ea82970b6c1424125800e003c24640758bea001c010c00f131100665eb84d117b5001e00c8007044600843e88951067215bca9d8389071604242fc93ad03b6077438e85bd0922131c86481c2804315bc00c8223087a))) (q (q (ReplayFast.packedGroup 6 0xbbc77884650dbe09a42b0864b092619dc43c887d10c20edc2ed85390a2e3c6c76f8f1107530ea415380051095145e13590711dad11961778ee484d30bbc772829704d20bc41778ef1053e3ad46d3906d08ca3bb2134c2f105de3bc436f82e304a2097c13582691dc23a247768ed30442192c2bd85171dcd150e0c487988a2f00b428b87648a373b9414d8ed68a2f0e4c2b085cf27362004403884910d2176225ec56b0799122e30182b8891301e401b44659dce156422f914f1dce117c2b78eef0d6214d436f8ee487bf15441ef429180f25522114c291233d052e156814a831b063472341f78452148c0fb415f8402057a22cc0790b410aae00b82aa8857082c21543a58ab60e92226d04f0a3500460088afe888f1c34716406f8ada01ba20ec3d7118d104e1b7873b0d261c621ffc09b235d0ff642886b8872316ac5fc433d83f607f40ff8998855701e419e8a29090600dc6c285bf090600dc314810b03b64bac209823b188e1f741559194867b159c1e6427f80f2420212dc3ef0c7108ce139835d2315087e39e844c8437094400741b79d3e03dc7cc41b38fda0fbc4db419d8a121fb208cd2710b1e4a4a073c56d004217e2044c30302821364269898f1a5a10646b4405f84da003a02dc4611b41016602f805924aa023c044936b0076022c17482ef05e618c40d980e726fa067402d847502320e441c2821b078606dc10f40e780be016417981b324aa023c073819d89f6063c08c40e780be0bbc02c80e7238e06720dbc48b091208cc87e8310833b017c02c82f324aa023c02d8119824a0fc202dc05f05de016417982e90366039c113844524aa46fc1f7850700b5039e858803680b71b4c8368251036e25fc08c805b01ce05044ed83bb26fa0da40ce833c83770e2482b838a836f09fcaa141b380be01640b2d46f24a9039e0a08a0f125a276a02cc1b300be0ba4073879912760bbc0dd82f300b21c140a490a706660a0466a8cff184e0d5c12d411988ce017202cc2ef07fa00ec869813f036e06cc318811904de01640b243fd85e60c862e1812485bf3d4c2068f6285031b7420e83fc84b73cb47b28f751ede1194402416382c60c3a125ccdf064a325a122c543044e092a08cc1b3027e06dc31880b5023108ae121814106ca276a10cc2df1c3d039e02f81b70c6206cc09f82e90076039c0b2c0b50049039e02c80e70d3e24ca02fc22300bd046e22c844681fb3d447b68f651e423dc4224857b0b4503b62b1855280bf046c01d82a705de08ac174805f01fa032c076800f1ea23a5c1228164823700ec15382ef04560ba402f80fd019603b400782f30cae0ab408d8219048a043c57884bd064e3a54749833f1991091615682f305de0ba402f803b02ba02dc1cf421981960a5c10c800f0076026c0a686f721c619d210ccf751ee615847a1864b1e5a1114326867682371b6401d82a705de08ac174805f01fa032c076800f0cae025c08d821915e20ffc25e8e9e8433195c177822b05d2017c08d82ad0f95046e8718885157103f680d824504b503b636183890a9607746db405f85d20bbc00782f30cae0a9c156809b00be429c3e8953b0dde2d6c07680fd023608641968323146a2a744cb8a9b050229e210cc219151626945738a4515c60a0626e8e4e84330c844fc89572211046e2be895f09ba086408d8bdf13a6393c5c6421994962974727899282370c946dc8b811c9e2e5a07ec0fd14c22e6c1928be281fb03f44958ae881fb0cb41918aa081db3d447b18f6111361b7c5558ce10952339202fc0cb05d208ac17782f30cae0a9c156829700be1c141f591bf0a2e225c7a88f2b1ec23d047a98f5b08a6124a02fc00f0076017c07e8f511d2e3d8c7958f611e82124c222814d0236391c0b2405f801e00ec04d80ed0502091c00d805f112e443c33a40ed852e03b41f591bf112e0862076c03b01da1114a4b854881db003c19e80ed0e5e05947b946c387162d6c174871d28a119d674c8f511ee23dd412c86b317be2eb44e98fe50e9646b40e98b8d21ee2eea32bc22305de18de007805c8c63026c31883eb1b3a09d46fc82f307de37d47108deb1ba6386c7008565067e1b7c2dc46319c1e026c13a82f30e561c8c17787011bde36746df837506ee38846f58dd31bea0be419f86e11935149626390c88a3b36fc1ba837706e637ac6fa82f917222e4a164d0e11be9060636182c9030112362418020885f1b7c2ae41a3834638e2206d37d00ba4df422f803726fa3a5c1318f1f008a09440168565272e4c6c405880701de1ddc434806b081a3d041748584881b3d44332864b0c621b7c0928f60875b1cd438f872d0c6e36b2172c46108b23baa15dc40b05761032081c10305bb01e41e641038bee01e40838079002e123403c944b246a195c38f83ed118e02f405881030bc61d443a985910a0e005c1d68a2705ba098c0a59159215e0b9431d842f29220eac2928bb70cb6205428e849c8a4b3d442928b2c8cbf11d42438aa28caf01e41e285670a0e160c49046318aca19da2efc1fb03fe29a2226c6030ba618c205dc0bb089a3f122e1c5ad002e008400385a9a6fa00da2d2c04501de01a2233d37d0c7d04d6233802b0ec22592033c02b01ee4cfc3bf877b0f221dc403381348b471adc59245378102401c3be8861266a02a41b08de6897f158c31391908957) (ReplayFast.packedGroup 6 0x12f411680550b4e047c1e2415d82ba1e0c54a831f155d05763da8ad0823f000c01e88f901ba03fc07083bf023e47a42c29371152a2abc18f8ad0823f0034001803d11f20a5c06f80db03da077c0f3813f023e46ac1a683890e3a05741de92b5164e0fac5db8e031ed5068e07f83c501fe068c1e6405580aa09ba0d1c03d11f204a406d80dd0e6e0a5c17580ff01c2037c0f681df1b4e38cc02a85851c864dc424f8721150205741468aa5133e4812054c0d112a9016e1cb80830ec5009e25a85b7158d007e19e93290be900366df837503c207a41bb83731bf200340018def003e09d46c58deb0c62367417c8da11ba60e5412e8e211bea0cfc64a822317ea37041b18365163e326c37d81c0803f016c71082f31b7e000c6f7805b1c420bac013809b001a09540f081e9037a09a400f405b9bf200c40018def001a157c6df82cf090237ac42c82e91012016c1d34027800637bc0068dbf052e02a47108027059e0ba46f540a98136000c6f78dbf06ea07840f4837706e60bac1798deb037a37d40d182f916420d5c58f40278136000c6f7800d06ea07840f483731c421acc0de82c8803f026c0f081e9044100360068df91b7e0dd40f081e906ee0de470a8df51ba64c24700802723b24b9c147828d1c36362c2a8801f053e0b846f580a905f237bc177822081530a7c1ba837706e62fd45fb835906b612aa013c37906ea4c247008df51bf236fc14b80270c62362c0188083034a066405487790f020434406886705d2000c9728deb1bde386c17c85b32a721f9456084af1c424b5470541a5804e0bbc0138def034a2e8c1748269844614720d2cdef004e003c12882e904da1472013c02700be000c6f78da11afe2e8c0b88dbf1afe01146fa8df906ea0dcc08785f701da386a013c0cb0349003600680271c2a386c13582ad04d109ae6fa8da1000637bc1ba837706e64df46bf817125d253441be826b0be636fc1598e1b1bea0dd40f081e905321c2c6c58e63146d09ae1ba837914c60d5c53d4027801a0ba43188dbf06ea0ddc6fa8d8b1bd6386c00186ed05320cfc6f782f900422fd2006c2710b96009c3188d5905e60ba46fa8e21001a37aa110c1bd092a068e1108da0804f000c6d08df51bde009c6f592ef04ea0bac70593371c41009e13885cb1bea37046fc85631b7e0dd41bb833f05f2044c5fa82cb03460abc3e98e0f200e0fac0138e0084d31bb4010425d88d614c2123c17105f20cfc54741bf805624d207bc01b027e06fa07acec901ee3e6a043c271055d019e2b181a28007000c56d83cc804f0a6c19f808704f1000e56d800305c60bc415382f108ca009c002891f0ad609ac17180670fa203d41fd8247120221ca123d1ff19c503d63e88757007a41b405b86910c8223bc1ef895080cf0e4c1788465004e001448f85830ad609ac56d800305c60bbc033906f20da091c229937104b9019e013891f07f60fd40338e61048e43543ee905d03b614bc2874067876e009c48f890f0332475c19d82f704d233444cf8067092612a40b980f51aad124e325888a876f00bc1db40679e9e044c09d80671fa909a6134846308c2019e7ec8ecf1d5e0a7c033446584d615ac457839288a7032c15743d59e8e3cc47cd800d1f39019e0b98066876f00ac0198e86854f0a9c0b98e9887532b3c55e8aaf0f162b321c9cadb07890d060ff8084854f3dd47a1916f1ec901ee03c807a84d3118c2308fd48443067c6fa400385de000c777800580aa001c869862080070bc41778ef108ca1b7c1108269000600142b08677220a425a001c2ef00063ad2134c2ef1dcd088617882ef1de20b8c28b400588be3bc2001c3a905e20bbc778846504d20b8c0018493076d000e1d4803d05e20bbc77884650dbe09a42b085cb0a722d642a4800d00063c547888edf0ed20a9c2ee886500f220244488e8c80070bc41778ef104d211941d48549001a192c11085cb0a7250f485486df0ac2000c7848ed91e160e5c2d982a7207a189c81f805510c62dec43485950ce1000e17882ef1de209a423283a9097e152400685cb0a722d6446b84cb007a000c76d82a705ba1772001c3930c96088436f85610b661da42ea903f10ba218c2ba8577101a21a433b867108a61abc2ca8593074a000c002901907aa441c1b783412876506a2a4c2f105de3bc423286df04d20b8c77c8ef308be152a29cc2f105de3bc4232826905c614e41538ed71dc2003636f85610b6a379c42e9013021a003229cc3a905e20bbc77884650dbe09a42b082e3063214e42ed886310d2152477c8f110c963bfc33b454984d20bc41778ef10ac2119436f85db10be215c17185490a76192c77b854b0c4e19a42cc45498ac2176c4318869123a246c2e5903f0ce216542c98b7f233a30f229cc5cb0b6216cc2da8f151e263b6c313808d201a39dc61e8017221a3f9c6fd45178c963b8225fc5cb07520fc2249c26b20e10ede76b86df0ac216d46f3885d2026043400683b71de90036325800c876f16e419f8ee087530bbc1718ee105e20fac17794250b960bc41f587050752023c1778ef108ca1b7c1348c270926145c1538ed9097e3b721d4c08f05e20bbc77884650dbe09a42b082e3088a0fac2a4854b0c96124c33b887910fa218429983b70bb6189c29c8edd1e2e0ea4785454b9de612fc77b454985de0b8c770851785e2)) (q (ReplayFast.packedGroup 6 0x37c09242398316262a10dc4491ed906f61099496834715b437a85e304aa155a0a1c52d0e3a1c6c123413d8abe0e9a091c565272e423c401853b202103e612890d31f3500be540802f18ae31d43e884a918e100be09e81230c3e31d403689e904121d1c4be8c710eaa2a040a18b85070e01943fd8789094231b401f8c5f2a7e44ac06984cb162603e4454951909d231dc6378367005d050e036812312fa31c40de8beb13d2475ca8c8b1318ee02841808c6f09d254fa09eca8102460c6463a832b065a0c9462b8b8518861d5c9cf863527f6077430b412398ea068c62b8239024631d46398a8100da27a40d18c5712fa31c413f821b17d623643fa887f2a3231dc358813c82472a0403689e918e6068c62b897d18e209fc46c87f3028631d43a181230832189462f9519007e41f463b8c6d0f9231ba10dc21b00da25f4638802104cb032c28183fa84370abc58982651502086ca8c8c76843731cc0d18c5700da27a446c87f510fe1fcc104814318ea1d0c8d88c7104fe086c2008274843701b44f491b118e20d9c104874309d20ab4637851504361c2213fcc730346315c03689e918ea4d7413ac4a118be00fc63642658346315c63a823986562a020d1cc7315020abc03689e918ea1ec40d18c5f066e0ce45c241a398ea00fc153416195c21332036c48300d90486372859105b9037e03c8a2a80db01b406f406980d2042a06fc0790173000c01b40af89d21c5a056c025086e1c1a036c27f052a335c03680ad015e099416e40af815a01e417380df1b261c9c8ca93b5246a0d42056c079015a02e46c98619015d02e603c80ad047602be06f9171246a3d4414382ca815b1fa4056406d8c7209fc14a8cd700f201b45a1942f015e08dc91a8a27002e04840d1803b29be02e4207926d22e60fac05690b902c23d720d1c06d285e289c5a180af046e048400b81a30172289ca7e843f1dca3d447ba8f651eda1e3474c41a380da50bc5138b43015e08dc0568510824302b47ac40b99ea20dec15d8d11082a2af418e8caa815f417c513809b06f6290406f801724e20af441d827102ba0dfc7ac87f503465002056c37b02b901b61bd806d1b260b2430c8615015e02b40c48832815b0dec05780df276a4f52036c0df045e08dc11c82cd015a083c70980b904ea01b451340b9841e384c05c816f02420092166c37b015e0b2c36682cd06c60f24155839b27c90b3600b8b51147a2c8c3a58205063a0e1c3fb87db254e2d4a165c37b18020d8c47042c981be364c15e82ab28790aee6588acc852b0a5416e42af92fa31c2156c4cb09d24744637429592fa31c48e0897d18e209fc5408c77052a005c63980790b16317c3008591290e005c639827f17d6174c3394295865631d213fc27f05290aa62e9913e84ff2abc13f9061095231c43ac92b4854f1284636427f98ae09fc9e4429599fa418463a428d8be6175c97d40e38476038a023c8bb101d0036006804683d700340f540a5801a029213ac00d068d09ae0068abe824300340904269801a365212ec00d0599096600686a284af00346fb4255801a0bea0fac00d03e901fe006807e80970034025424b82fe0c5a123d283085220da122c431199a0d5c679423183122b52116cd491aaa33ec1808b5084433dbc0b0c161255213546a584dd1a8d086e355823083db0b1c332812d02dd071e06081c681c7038c2714049964e125402483e483d30caca4d41e18cfa1a0c2ab40138552004a0dec0212339046686a81190b8d043e10d810e834b286c6a9841b1a9d014e0298b32821f0694087825904a63c920d2ce911d3e0954087c00304ad031697b902921f9014637d83e908da11cc22284cb0a120fbc27d85c3034a094431c85cb0ad2164400380e7004216fc0de83c105d6045480d8585018a26844dc810f165606ec4728051081103162c280c4837b09b41e241a5891a32da062ca7114e603144ca416f80060bd20add2930b8e0aea03ac557052a1b4403a411584c6438a041c639004100be8f587f510fe1fec3f887a10fe61d040ff836b0a2a474435f87a722f6531c3848ff1005e0e5c041903b0c920454579885d101a208499c842301a618ac242815b109e1d74304892282870dac1b88c56823b00ec1fd40ff8992209421240db86e219aa067c0c3007a23e403482f3023a037c06d81e72356033c1ea8f6a819f077c070806900060e2401e88f9027e050c06f81e7023a1e640d28123092a177c09680ff019e005c04d8f511d3237cc0de817d034e1e6c3ce876b0fea05bc539916114d106f60ef80e100d2000c1c4803d11f204fc0a180df03ce04743cc81a503da005c6028a6717fa3f9418e8da704c60c3c5fa41a5802e30041c182d5082a2cb48ae87b9094e08620d1c7c30541047e1318da680d30a5c03480df007a037407f80e101b609141168263023e08fc6cd83bf078d047e06f806925ee0a5c01e80dd048a08b413180ff079501a614b80df01b6079c0d191ab0006372c01e8297023e34ac12880ff01de06947b98f211d3201140348f64834b077c01e8297023e000c1c488f90dee037c0f381a301b646ac1a682f301fe06947508f4d1e4e3bbc1238f36834b038406085bb002e196c14b829b07062c9c870835d1e6210548e0824b293d047e14b803d01fe000c25e822d00aa0b7c14b803d01fe068c00188f90dee) (q (ReplayFast.packedGroup 6 0xbe4128806f02ea1adc19787e10fc61ebc3c980010469029615d87cd056d01be096834a80a301e486640478df601446ee4007800e54ec33e815b038a1bd437886fb0be2178c4818589008e01bc12c83ed07ae1a1405281f905e6068471e871283f33d747ac86891ea63d6c227827c80971bc4025413d9a66490409e41b585d206d20fac25b0bd61bec09241bd8776276c1b18242837300e488941b387a623920a1c4e70285002627b8d8f215a00220c7c0d312b5049e093940e826b097437a81f50345007e09a8007052654fc1f4801f051e0a4c2978213026a0084a818bb90f625464141953f07de077c0ee81db03f2132c306860b0e5a54443aa85e9031e0f341e18cdd00c2003c0dc843900ee06f4038937101322d4c50d8c2504e206ca149c135024a0a3ea15856d003e546414795032a7e14bc3aa95110c6a183454181dd03723372147c1352a3200843d8856d25d6039c17982eb203601247a88ee51eca3c047a1428385061ee200fc01f026b096c38b401faa32170c010801f09f60c2200fd51928561f44294852b0e721c740ed81dd03be001c01085670b864baca2285f90b7a405c65b801f0b960b0409a826707820fcc6f2831501364bec32d802705c210648f641358042159c2e192eb288a17e42de9017283e166c65b8251051e4dac2668491024a228c96a80490b0a3b947b78e99026a3d92147c5c30042159c9a785f8818b43f424380c483e31eec57541b18526126c0d8419383e2064a145c7dd23e60e4212bc7af021a3764940423f8b5a18da101d07b216906ce05082a121ae1f1a0d8c9d314160c6c4fc404b8dea012a0c8c1252379061e2e186428307192ca764163809206443ee8557051647ca08cc57104ad004e00982f50d3502ee104820314d1004e05d82f52a1e0bec2e5801706320e740b18497047e0bd400981c502321fa453a8c3f182a2fc46038e3504061d04a5180d10d821fcc8ea84cb1da2237c8ed82bd1822060c2528c33087645fc0a485e10bd20fb4985861682c7061c05d8f7505ea061c0b186b31ee1061e05d82f502c608fc00981190fd2061c176829929c2089418b4187a3b24b7ca708dbd053e1acc7d5416382320c641ce81c502c6086418988f082c7058c11f82f500260bdc128861f1ee23b942cf885b0eda05d41974163847e0bd418c8119044e089400987e9002e052417480592066058c477950312a1058e2a886a1252a0a3c7f68d5907d20cd208cc01305ea237ca214013847e0bd400b88df0c7e04640b1905d252e260c11d801282c704640d98319073a475c5db801703ee0bd431f85cb0be64bec05d823f038a49b465280270476105c4c18f9d1f321acc0c98163120a0d7c36092a11af64614684815d0996414a0b1c319073a475c5db801725f6105c1ab90510996116c436815c82330c641ce91d7176e005c0fb82f50c7e17a42f088df0be64bec05d823f04a20b840b18027023247640c392291c260c7c0d8861f1e6a3ce476b859f10b220248178f2e863f07c413982ed9e6a1acc79c41f1a93e0cac4094119a0ba4a5c08c838c82c70b8406881c502c6105c3048f9d1f321acc0f89297289e09c494682b7296a1f3c0ae82e9108611a429341f185c217cc8ec81b11e6106ce18c839d23ae2edc17a863f0bd217cc00b92fb0176184430788ef05c2009c82e841728ca3e747cc8f310d6606c613981939552331a0b1c74d0dc502ee17a863f01760c641ce91d7176e005c97d82f511be0bcc0b180270366556c1f683e90361058e0e284171dd208c47b58175043104fe20b8026817702ec11f82f5038a0c640f88149027e051417681932066058c1ed8cdc862f02d4768838083e307c417a92c30d4a1a844c1431386ca0d5c1958ce483e30c6411f82eb044a0c4c1cf80b5009902ee05d824523b607c2122c67f0d0e23ba0f8c2f303e202ec18c839d038a05742b892f11c7907c617a823f0c16071418b81f10c7d02ee8eb82f3063e1834305860f0c2208fc18c839d05ea005c0e283250aae2a0c33f905d062e057414785f325f618fc1f789b9082e091405d8ee4864b0bd42b6863e863f182c11f8319073a2edc18b857111dd0c5e2a3867f1222254217dc63f05eb16b411fc3190c6d08f611f831082c708f40b142e193a24c8453e42c382fa09cc4ae417980ca07ec3fb87fb0f2e1e240ec8d1702f1078e2e981e2836f03bc010861f04a203bc0db8cb7001a04920dbc59704a2003c0db90d31d8d09d6172845c825704ac0b7424f811a4a12123d26d1805003637886f5001a07aa0e2c1c50586091c1798a570b89071612380df2232141413a86fb0de20bcc0e2925f029619f4342823100060bac1f684f905c21bec37a86f10bd64a3417392150036093c0d18de5168e50c40ae42e79c7a05747ae889b1eae333c7ad42e18ada178c30b4275848e1a1413a40db91aa036a16fc8d508250b3646a83fc859723543db42c991aa483215ec8d524a10aee46a87a883b323540ec42af91aa1e92156c8d511490a9e46a88a0852b2354429427f91aa213a0e9cdbb07fe074a13ad28b0c7a141416193e50a1a4824123911904ea000c12382eb0a1a4824161824701be4464282928904fe2d1c18982f324bd09fe9128dca84eb0bcc00182eb24be50c47ac831302b9095633e8683120500b6313802d0749091e5ac85eb16b2) (ReplayFast.packedGroup 6 0x1fc00c808300322f8c03f8afd006e021c5ef801713a62df40509287018d021e00c8be300fe2bf401b8b7d06d21cfc2918a1f040206fc2e98581082a08545dd84590c5e01e4070907f0a7a2e3404d80bd043e32b45d08bd7083a0f5c6c780e9123100de03f8afd00322f8c2918a1f006e2e840758bdf04261b040be836120ca44cc20d809b0b96021c81140eb81d601fc57e8037174200645f182971212241c30f87570bde061430340eb803201fc041cbad04a601fc2918019143e2f8c0418afc806f01fc2918019143e2f8c57e8037175a094c041c19705262f5a01bc907121201fc2918019143e0a5c01b8b8d0906274c0ac8bdf23fa076c01093fb10e61f74477403780322f8c03f8523143e2bf48f0827b175a094c1b3801713a643dc147401982da006429180eb17bd006600c8b7d21222eb40b6807f15fa0804291803701f611343f99069015646945c68191015646945c687f70fb61fec07d9091175a0dac52f8271215e43a4a7c817b058e2e6417f81550105064605591fb177634fc34e40fba1220c6444b947b29f21a9435085e4803300dc291807f15fa03ec26d8019178a2b2c34e40fb806e05b45ef807f15fa080429181a913a61604050908b128620fc4208bad0f3a400407d8a5f039e536c5e28685032106a6291816d17be01fc57e81a9108e08d449241a98ffa458c8488bac8243000ca9d403792f601fc57e8ba1043a2df41ae816d17be080428381c1175a1f140d487fb13a61fc403c81c703ca2eec20a860102420c6401b41e58a0e25020e3c07f15fa148c5eb801904961f0404d83cf07e507065d0821d16fa05b45ef807f15fa148c3a980010b02105410a8bbb0c5e01e44798b8d20fe2f5c04d8232835305b45ef8187883600020b6c16d0bda148c4bb874f068a190433d8680830b005c4e98417204a2eea0b6c01713a601fc57e8b7d0142080429191cb1776034c20b929d0f0a40043ce884105222f5c00c8d5d02fe1c3c164816d035101fe0c28bdf002e274c03f84171776148c15181e50d3901fe0c28bdf002e274c001807f175a083415e8b7d038a2f8c24783650ff641443c484cf05462f5c01b88cf0565061629180df01d71604000407f8a4601fc15d89d30b02105c5ef80c797761d5c0c3407f80fe0a645ef407f85520b0c5c681c713a6082c10882bd16fa0b3c04d80c7054a2eec30d80eb0482103c03f818507d60702167c2c3171a071c4e982cf099613642678bc504722f5a167c211057a2df481b835f2202429c5d0871b275d0b0e15e8b7d0ba6450447f8ba110ea062442182c313a64b0452f84cb040e54da161c6030d161e7c04d84cb23f104860908bac857b0af400042c18006429a15ec523057616045ef8021084e0a8a15dc01717be10548af8bba856701848318bba8533005c4e9875705320002154c1c517c50a8e15181f9a3ae07e2151cbc512f22f6a150c0cb296a25da14cc417030e2eea0b6c16d14bd065e0bf874d002e274c105830106ce414407c88b5082e03cc2318bbb032e2f140f28bce85272f6c00b89d305222f8c1b39051082e2eec30783d71692102a148c5eb09ea1b2c381428f916e2eea0fcc75503f24fdc5eb41f983f254645f141f995fa297c0fc93fd175907e68f587fb0fe20d9c0ff817f09ae47448bd830103f2172c1e7809b178a096627d83f684a7094c5f18afd17be00045d691eb0ff61e8452f836703fe09644e98419177600fc83e8bcf17ae055c26b81d50c55096610b8259099614aa12ccbad06ce47ac03c87fb0f42297c54c8bc51ff24ffa129cbdf17c62eb457e836717b6287c8d889d320a208d634e841505222eea109c48313a507e68f58367243a232a0dfc369040213742e982a90e2248e2034c069020d067e1b180a10545061e3078187204904f62af813c8307089401c80368237046c7cf84491efd05660ac908a82e3137c6c6415ba0d21f9c1614137841203e2013cbb7004e105432d4123874611da086c7470e86304a07cc741080e1ba2041c2b303b101be0ef953080bf3d4435b8f7080170eec09981b2800300047ce800b05d63d1a005c1231ef601bc7808ee880033dec0378ee900023a7401580031eb205d435a84630aca424c6ad9501133a202c005877700d63dac36f819f01f23b0a000c00100a23c8a000c06f1dd200040198f7a8003020c74e822f0002017c087400180de3ba40018f5902ea1ad47b580831d3a118c0868137033e3b0c7bd80011f322da47e18f9a821b01bc7748791100e40bc7bd408380de3ba40018f5902ea1ad4231804504a63dac04187e311020cc429a8367037d020e0378ee90056000c9868f5880df020c7cd82f31f3a15840868e9d1ef63874849880710d20bbc7ac86b525ae01ba086c2f305de01e47ce8f5900b20ba47bd86b51d86060c7a3408385e63e7404182ef1eb21ad40ad825104c609b47918e9d02ee0ba47a382f9065e1f843f1810d0eea4064697408385e63e742b78f9905d2000c7a38f59059e3c8c0b8808303720f320b8cfdf0799056e1e890d30105048e0018f5880df0ba47a340019ef601bc77480031eb2048c7ce82eb1e8e044c9968e9d001e01440008f2282471acc091406f9ef6157c1d3880710d20ba41798f471f3a192c001931f1eb100067a3811304a20be40008e9d005605c40228257113900061368f991e8e))))) (q (q (q (ReplayFast.packedGroup 6 0x842d3804703520fb40cd80e702120eb46ee802302924a4405a819d185211dc80b80830886006c13684cc8107360c0cb4023809600842d381a90336007c2d68ddd0212039c1f6809b04ba011c2e585690dfa008c23880831bbe04140afc15f0001020e9b5808303de142c94284cc8047012c01085a7033616b46ee80470045057e4ed81410b5e05040d98a0f07761cec0af8cad095235a451182a51a5906a62d6804b0042011c2d3804b0042021c9a781e08337178c0f0413194ba04c45e184a70031060e3d087f108a245ec0b0c09b0cb1032e28480cb296d04c652e813102462f62098d513026205845e6413197c204c4265814317aa4d5426b8afa82c329742508018826313ec3c3809700063d72091c4a9003104660988ff115e5040e2a285510b7a162207dc7270e36046203fc21b1ec9012e16e800301f617dc07d801700961c7439281eb00fe19f4168407f81f6012c12d8512809718e407d80ab0096048c12d8ac529d6164403c83ed0206231c0e2807f16d6060c0b0412381f601e400b8123211a24546c48314824703ec2b3807902461c742f189151225048e2d3812301f6096c2b38920824703ec0558d89009503ee31c80fb002e120c06083ef1682159c03c82ab21a648d4559828b08660124091801f0441048e00b8b410ace01e491a843302121c5c3ad82690cbe0f1207dc017090602c41f7941f0ace01e46ee91230e2e047c17982eb28962acc187875b04d203ec091819680ff005c03f93710b0a05741d4418d9876063451d405380a6203a0c6c18d14e5065e6d784ba831b06340cb8c34831b50ac24a81fb033630f40d48c1309e2063461184a7187506360c68c35035a47ac3fd87f10602135c8e8917b013606342e583cf04b230d20d6c143186106a64718c3b094e4edc611419b832e546461a4197895230ea0c6c52311c505a60b485bd0042254c1e14169881600840b488fd078505a62a3810903ea10f20a5c56f04d1043e573899b14e903eea0f81090ade1aa413440758c3e008408787d1138e058c03a8bd30836273203ac21d0042109c08787d102962be40bf8ca3139e187c4e38bdd0e7a1afc03a8361173e47840e68b8b172a0dc430180d103e62f2c1d88b57083e531c41888350fe21f340b440758fa22f7439e86bf084e2be40b1819b02fe01d41e7917b106220d441587f10f9a1e8c3f78895035603ec84c812d0cca05bc163904d173e47840e68b8b172a0dc40b4c0db09160bf41574075884e2be40b1819b02fe0fd420780e9013602dc06480750c7606b41aa8b9f0f3619943f38e3702dd052e30f810f0fa2271c0108427083626a410e89d502960fd41e7917b106a20ac3f887a30fde22544ea86bf135213443a481690cc6270c72c909903da0d0a0b4d1e1039a26fc0b489c08297008421389a9043a275435f87d119461d2404d80b70192052c33191e1039a26fc4e08075079e45ec3f8816981b61a4c00c407581d20ecc012863b0a9e063416c923b00ea1a1c0b7414b8d7e05fc1aa92b30cca1e6c4158845298e0f3c20f80e90c7611e2087c14b043a043a0a5c021084e106c0a583cf295a0fc45d48af909de05a45e9414b88360084213861f0296271c5d48af902c62f4c0c8821d17b906468f593d722f505a61fa83f10136141c1808bdc82c713bc6bc414b88320084213861f24d24fcca8983e7295a077c38e871f0032026c05b80c90296058c0b482c516c212845e88af706022e9a0b4c41116aa0f0a0b1ca59176a00fc2508bc88297006420c907d0286294c2508bb2821f008421389a9138a275433c814b079e058c4c98019021e1fec3f8917b139a050c25089ca82c70f3c4e289a903fe187c4e383d7139a27144d489d50cf245ec41a87fd22c1052e4e28021084e26a41fa83f10136141c27789d50602273209fc3d70569045e32485610b0e40ec302885d04fe208434c842281ff523400740eb8c3a0c2c9f240cd82260be412b405f81d604fc01e80170c7e474c46f864302961d543a78003251a03fc066808b07de0d4c93580491ede017c0b440ff827e18fc0a5800321a60944768803d002e016430f80b50702004c7718f531ebe00cc3b290e70af23c7c97b8f5481d71844a1f860f0e4e04fc00b805901fe47fc0e29297022e18fc000856f11de000c0b791d707de198416b942508f603ac6eb8f511ec63cac7ae86e11009045e07f91ff0c2250fc393872d027e00f400b80590ae2295c17588ef0006091432a863f252e0fb499d80b507de0e0417340ff8c1a1c7c09f803d002e0164066808f032215c452b82eb11de000c48b94230c8e19540b18f6d1e863da47728f711eca3d4408b80ff08aa4cb47b78e9907de119a0c8c01728be1c9c308943f007a022c1a9871f027e016430f8003071601247728f711eea3d947818f510d6600cc25984ea827f16b46d340f7800604fa054c41b0151005600a80f68307000c0c14185800616a2067c0cf00b104562b58114821f08140f440118036004207ec10f01f905b6001840c82b30a6c29b413f9222126207dc1fd03a903ae97d813f176d031e0698d1c817b194475e40878212507c5b1408387ae130c30989031672220c36783f107e60324a0f407f944e0cea01bd0170e4e45fa00cc01917b61f4401b807f003250ac5ed407f84a60064a8c8bda806f00640fc8bda8033) (ReplayFast.packedGroup 6 0xb424180790be6031c1318107246a170479692710516031417040c795660004025801711550316139819281630154057c2dd017e16ac05f8079122a4a54057861680ab030c0638049809202fc0258f7304c601e474c80bf04a23c842d28f64809301e405f87e9020e01540588049018a0f2a063cab3005a02f40008017004d030e5598483088e02f443784a9050501a624180bd0002005c25c402d809602fc01682631ea602fc12880791e3e3d842d28e96805b15fc2418017031a02fc559800104a201e401680691ea20da41b2820f167503067158c36817f120c24440bd80f2041c01e804b042e01e438b91c1256a0f3438e856b289648d4085858b1b5623e406784cd092204a40954095945e284404a40b5864e442a016cf531ebe3d840168e96815f0f64124408f87e20fec047847d144a11d408e8025076a36c2052c17701d9016e02d83230652327202fcca722fe4daa02ec66f0ba61e52026c0130c7d0106360804080370dc4052400d80360032024c2250701004e2e185ef000a004ca86805c802709442f7805f1da217842f585e90c3e00141e680230372012405e85ef00be17ac00b8013061901260dc80ff01ee0c4437b82e905d60b5c169804d0406012407e408981120c0c12181b301f21b9c25286c119b102b60a881530ecd029e3498294814719b494d409980063d82049c74b021a3052037c52900de14aa003c255026a001a042c0030f6204542b5838b07122acc4c6871d0e361c7c0ef808505d2016404980590ad604946ac800113b610447fb8053076206d41fd4093860a2a9a042c0030712076c1c5871b022a263455990a702de02141a982db0da6029c2b583911bb6155a042c11500060e2c38e838903ba0c540b792ed26fa16146d240838d9625d203bc5290a561c74a52405b995e0c6c6784037811e37ea00ace791c6100265678009002a04c40498cfb00b6354a00ad3c3159e01dc5a88223031a00dc1b486d91aa6002450c80a1285a33ec11688b90ff61e840418cd30132018404284a1035e350c26592bd22da10d41ee80148133002450c8cfb11721fec3c486d900ee2d4405080b4810b05cc56740838012286467d88b90ff61e243d0807716a2028436c822d06d207f40be81a7016a41f40b585191a3900de6aa92db006e33ea02dc7d100b501dea1580bf1a9901b610588c080b712a46a640379aa62b3c19580371a924f0c5678009143208246a980850fea21fc3f9874706d60dec4b684a11a8600fc68e80d32a3250ac6aa822d16a21afc05083670e12064426b893f0c5647540a88116806f4f0c0048acf012604c46a984a11a8613a49fb852b0a3e1c6c0ed83b924d6131c26280ad07ba10d403b801587220f32004c0f30012028c6aa4009801233ec5678cd702620c9c67d800901de2b3c14b80151a921d0410283870ff61e843f887f510fe00dc0ca8b50806f1afc3a0820502fe0d9c26b81910602026408c81aa802b02bc063400981860714061820f0182016c27b894d00da06345678cfb040a355424787f320d2002466994bd002a051468e80e507ae00da004c20f09ee01b41588009257a020c21f40c380b606345678cfb040a01b41588b510186355424787f30fce447466980d70b8e45b427480c681af016c036818d16a2030c6aa8cfb159e081424787f30fce44749a68cd2818733ec0c68b5106c6016c03691c10d9613d46a6926b0f8a1fcc83480d71a3a52f466980830185035e055841c818f020c2b9405b81be016c051d1c12785016e6a48b5102fe33ec0c6836300da2b3c102837112da3554116848f0322135c05187fb0fe647443d09069053a43ac8fd812f00b6054c06b81d8818701b415880c304523502061c4e90ae5020e041807928d20372041c04b0106308c06183f709d24f0a041cacf01e633ec102806d027e347406384f709ea2d446aa87eb091e334c3f99069010647ea063c29701e633ec036813f1a3a0364063871722da2d4416a8d4d19a61f140ad87f281e70854025807900d2120c61140dd8e2e4f0a063c20f22e2253422c80dd1c2502fe29193c281274f0ca158b510126026c1938a1904120dec05080c718461d041b388930ff61fd43f8887f091a02fc68e907d1a92064426b86bf12b2026205fc327112601941b58d23029e05540ab8cb31a861a9c05f4093864e024c80087f90682354a049ca1900ca0a140698d1d278600fc0498d42818f28640328cfb064e09446aa836b12da25bc050809f013a308c2fb95191a9a413c00080f302f205440a9875d10ba14cc0078ea0817f124420f893f1a9213a41fd40b599f608b4142907d018d02660c894c709624742041c271269901c620c9062808f188c36d82ac804700141c4802300960bcc1c281248047123432780470422077c0ed953b00961f442e58083004611f423b856d0036195405a941f288a4bac1f1859b017e193c03b80710482026404d815e817f1bf41f940b58eae072a041c48d2a76020c1c28ddc81071f44246953b0422193c0239371004602fc1368bb914263d740ba8eea808f012c1e6801b0641008e007838b008e07d42468757283e0fa401189e119b9008e1e187570e3a01dc1f4804b03ea1f441f783b1004616fc0738124804724c424880230ada2a0a023c7570096006c0924023849a0002010c2e504ea3dfa00dc5ad0096)) (q (ReplayFast.packedGroup 6 0x19c005829f0126002203dca470ba6049a033c00700063af40ba802b00160a5c0338ecb0d6a043a033c00700563b040018ebd0ac60bac75d805382260d3a00bc00b0142005c01bc0070055005e06385d30231002656985d30011002e0058007002e0bcc38240178006001c0058017052e35641fc80070242002c0e286cd241206846e494790b75005e00b800b000e00ac0e28297032a059402986830cfa000c52b82eb02a2054c01b953b00ce4824a6e8083015a110471e823d02b9014e003800b0e09005e005800724c9002e00b8297038a141c2808001000e054c001953b0016550c12a943c801707140b2814f02e6002c77240178a02001c6ac8001052e000ca9d8dc902b2014c00b815e80a7091ca3d93ef0d424cac0f38052809b01fc245404388361d246ae884110e2400441e87e720d2211c0bf84d104160dc430180d100f6122c84a80a9127a478c968935b008615ec040809f0ab6021c03e4017809a005a005c04d001502160268084801301340044131809a04c2087c04d021d0636026818c830301340d94173809a06c20b4c04d20b5057e02681a882b701344c44159809a066a04bc04d012d053e026815a829701340a74145809a051209ac04d026904660268118829301345444141809a319a097c04d18f902fe02680be824f01345214125809a323a034c04d00d104760268c50823701346444115809a2c6a084c04d188904160268ab68207013468940f5809a3242073c04d1909038e313802a815b1b1c2e4409984460262033cf5d1ea23b8c7a08f530226019a04cc04d001e261a049c4611ec900ce15f825f16b500ae01580991d422b6c02c8f611d923e0c01882f31f56024c2b286b50065024e7c1802b08be024a019d397100e21a40194099813200ac02c82f31f5603d408e409385e63eaa019d2d705d23d32015c00300663a847778f61005602b47938d2f0eee202c04940ad809a04541e680339dde3e0c2308032814f0134098810508362f2a019ceef0066003c56d8f6104c209b4793813d1f4d024e3ff8f82811b023456492de808f1ab402340878596256c99880ad0f6501fe022807d8b6a0204014806b125e1dbc3b99013109205640c0827880830d84020405f8c3e024a01dc0031d2d008e00283488043038c2ab401f88d6356a009c36f014d00363a1862c800f007c002c005000e004c3428124800b008c000800d091a004c00281a903663d4400bc12f0656065a006c01700261d6c2468109283e001400683b1004208940a582410d521b1437b402180261d6c246872d0295005e002848d0c9d00360b4810301cd001e24680130002001c0ad8023001a071408481b3004213dc00b9371219201fa00bc01309ee12340e281b30282172c332856d04ba4bac94b81ab002d008600981c50212507c08d83330042049c12e90550a4900360008013000e056c246800d07da0fbc0ca811b0666008490a825d0076017a006c0010026001c011815f029212340d881a9028a056c2e5808700fa004c1f98333001a2d02043c0010026008c0af8149091a06c40d48145078605cc08d833304ba19540d1808682e7004c2e5807d83ea050424787f510fe13b40974007800212340098005033e06f40038333034a2ee42b3807d021205a45a093ad0762361a03ec005091a001c0098001037a0ccc0d28bb90ace16440118009037e069c2e581c50bc605cc0a4807d06c60ec439894d50bf65452003c013000d067e0cf81bd83ea12340098ddd0249067e41380230002123400980050236069400481a7037a2ee42b381bf00fa05cc0e281090eb605a41d693ad11ee09aa03ec591002600242e5814922c60d8c3fa94d50f86180c01790f704e2067c03e41bf8186106c67c41bd80261234003c0071bb902260448eec836b194c36a8556816f02dc012407b86e20344157404d809a000c11f4035806a01ea044c38f0001005e00b808880bf005c02f400b802e002a003c017000d00de00b803682d3005c0b44075802e01d20d9c017045506c600b81bc835f005c1274165802e05920d6c0170519069600b81a480b3005c02c40e7802e039a0d5c01703ed06a600b8242834f005c13e4125802e04920cdc017168d065e00b81b2832b005c37e4193802e06c20bcc017092d050600b814082e7005c270415f802e0eea0adc0170605054e00b8dfa82a3005c369414f802e271a045c017011504e600b81388293005c3754145802e276a09fc0170fbd04d600b9242825f005c507412b802e177208ec0172039046600b89a2822f005c4f2410d802e22ca085c0171161041e00b89bc820b005c4e540ff802e26fa07ec01713bd03de00b899481e7005c4ec40ef802e278a076c01713f5039600b89ec81c3005c4d640df802e275a06ec01713e9036600b89e681af005c4f740cf802e27fa063c017134d031600b89c88187005c500407d802e01f205fc017141102f600b89ce8163005c4f540af802e27ca055c01713ed01e600b89b080d3005c4f84055802e280a025c017140d012600b8a0a805b005c5064027940a005e00180df1566015400b802728f602bc0348048804f015402580170d424cac0138055002e2acc03c80490aaa01a2013c0e100a5005e02a82dd017e2acc01680bd0002005c02585ab004e038402980ab0cfa34fc43b40558162015406180bf1566) (ReplayFast.packedGroup 6 0x16e8f583670ff6016c017818302c6039a02dc4a50291007e00f805580d20034092804900aa04bc0078149016a0cec02bc2e312e101562508148803f0004a8c800d0012026406f8bf3041210645f4907d17da2fc4018801f0929012e253802e8093012c5c5804928562bb2024c049001a012c3e88b8a809300040258b8b2a322e3c8f587fb0fe203fc098804908322e0c01f907d00ea2e1c5c48421005d014e10e802e809700642548a4a809300245b7404180ea000201dc601201500d68f587fb0fe21e841b384df0d7e03e43d3845703a100c6004942b0c9e0cec00081452a0e1872016c00901960632008c6bf298e426420f866508f100360008011001a106c024802789520142006c00d00963434029815f00ae2ad403284a10062340c009d507067500360068011817e014c082809700ca003c01d400d801a00fc0088445060d0046006803f0026003483e803f004e33f49f9926909f61c7c00381df00220fea013c00d20fa00fc02981b7004e2abc9f9926909f60f9c38f81df002301bc04780111fba00d40b483cc804f014c0db800d20fa00fc2508cf5001e13ec0ad83c50d0e023a006c00d004e33a455684a119e1009e000800d0832004e02a805109420122006c00d00920174678400d801a009c0a18012804f009c02e8cea8027016c02e80c3094e0174028400d88fe001ca15802d0d7e003459a84d70082004c8bd83cf295a016e67384a71559004e64e869300a6016c4a48947019e165c016873d0a4620bc41587f11112225400986b907c217f42ff866d0cce15043d58ce71052202427d84ad0742002c0328eac8083003401680cf28562cd44468c0b000e49e481483b900820f9c21680c9016d010626b817f2052107c89a882b112a033c4468c0b095e339c7268041135e32fa006c601005a1afc25780530b2e001ca15873d00ba043403c810b09ae018400685d30ba217340798063106220d43f8882d10361e8c3f78013015649e481483ab00ce1a3434787ab109a20248038071079e4db4202924b01aa09dc8ee80ed0cba111427d83a11e7d01c603c817f09ae0fd4a56809b0186536c02840678c020a9c06d81d706da036420280ed079e09eca56865c80c750ac03c802d0d7e014c2cb80070e7a45eca6383cf083e40a4055819306de1a4c166844b295a030a030c6bf10ea21c43f882df298e1914055402d80a6546468a95191576018401f8103005a0cdc679406195761284683405380a600640988a51000201d42538ba480bb1064000405981e2256c0b581111521014e0048b7080a3002404c80f6803b479c41f887f0f3a20f43f384dd0d820d841a1801d03da4262023c18b09e647c40ee814714d900f6355827e8073034c300874b04120dac3fd87f30ff21e2440e887100e2100ca8d80630af217442e693070b3a1af442a827f0ebe1a541d74037801609ba018c00b1d2d007e8f587fd06ce1d2c1b584d723a2011c09b400b801e088c00f8009031a0bac179937d05e2001c0158001011215fc0058fe30ac6014a00fc39900064df45dc8399006e0e64001806104c200240c680ef003e1ec461b92db121a1254060893d131a2fc200fc39926fa002400f8007006230dc6e6818d182a03bc61f91b1113e1252018c00709fe13f4004818d05061f2a00fc3990006007c01887b1001e09849b883330a06016400180391daa053435d81010dee06b201bc0030c9d00c600f8399001230dc2528a74803f0e640048c2480170004004800b0319005e004818c8017038c7c040098012016400b4009802e00f4005800900063d8c7718f53205e201c41c88690aca179c14b8f5102de001c6e5802b025640c436f81991eb6540400f81290cc24b647ae84a909c9002e004829700060bac0038dc91b9600f409581991dc63d040898f530d2e04ea004c00700620c64004816f002e00aca879371052e002c327810f0b0a01740d7808d214e227c3f4815c8063002401582eb00623b947b88f430ab6044c1a78f6480630c64004801700560a6c01b90a70062054402e4037802e0a5c01580510ae206e400582eb006e01740d782970a7e50ac9388181000101760ba851a806f002c14b82eb0ae200dc10c870d0a9a0624118879901f60674271405180560a6c14b83190012005c01e8d2b00160bac2b8858510f600c401b82190e1a08ec2a1403180160c6414b90a7021e054435b8f3480130c640158017007a0a5c0c2811f0ad64df412885a70b0a002c00482eb006200dc853898d011601ec3cc835d06d22aaa01bc29704321c340da823080633b947908e991e860114066876f126d002614b802b0632002c9be8585021e021400486b51ee9002600580090e19005e00b8297000e00dc007937d00a22b6c1288bb900623af47a98f5f231e3c7a018cab100ba3afc7ba8f711e4200c422f813c80bb00ac14f8dbd085e3b2a01bc007052e00dc001818504c6094401580171b922ac402e8e85053e3a6202ec00b052e05dc052810f008a1ad47944037852e02e412880070056005c01b8e851d3e3a6c751913911ba1ac42ae88030ba6148201bc007156200dc0038dbd1ee100de00b80070056094402e8ecb053e3dd200bc01705e63ad4003802b053e3b92004c00b26e24ecc0044017802e05d400380031b91005e01b8067025a002c00b80070056510403d4037806e))) (q (q (ReplayFast.packedGroup 6 0x45ac0748353086e024401280c90045009e8f090f7173e09c40b8401b803e06640088131000201d42c6841b178204e400b813f001a0dc4301801b11961e6c834895b057205540ab822f172a2d14053401b8262180c004813f06c22e7c0e68027172a2f4c0aa82cb0d7e006c41a84b6804f03440988603027e4d34138801b02aa07345ca40118fa20036004800d020e005c00c8029094e0312006c027001a00c42468264801b006400b8009001a125401484a715e9003600c8017001a04c426087f510fe1fec3f887a1004e08143a58009003e00b427d802903e22dfc9f984010e361c7c0088b7311062dda016c019002e003409884c1004e081401784a7005a2ec401f80b2805b1fe443881310e961064300803b080200b42748bbe805f006400b801f094e2f1a016c7f510fe1fcc1b586bf007a1c22014c0410261009e00b80090262048c5bc8019094e01045e0401f802e006425480092a322de410e8972803b12a457c40178262014400b818714b5005e3e8801702625464530873d00a20034104848d003e528c00e8a2f004e29645b081610321009e098951914c21cf402884e920fa1004529401d801a0144098951914c21cf400f94a30fea21fc00b84ff1022006400e8a54803f003400b951914c20d9c04a401d8146296200bc0091491004e00e87d1001e014400b800914e229dc46188c514ea004c0138495003e132c26c84cf14d608e4537401f8c061e7c00f8e4e804f13740148361004d00a620d874901a20dc426e91e7004e24f4036883d02fa027c04e805911a1009e30180d10f3e24f4727908b0b9a00a441e906909160adc022909f0f7e01aa00fc0d10c06422c9ad893d107a156c2c990690fce013484a401d8fa2003c1118a5b003a25dc45f88bd0262014414b804f14b2010c0e28a2e803b088c09887d114b6004c0078a6100a2106c45f88bd052e0a8451791e7003a10ac527400f801e0124013942d003e017400782230091009e0168027005a007c017805318b900be016806700dd00b600f804718b1007e00f802d00d22a1a00fc02d005e016c00f80cb1465007e0168051003e546454691eb0fea21fc3fd87f10f4200d401784fb06ce08243a5801100c500d60168a8a805f00bc01c942b005a0144104801f0e9628cc8f5803500e100e6a8c8a8d005b00b401c95191926012c01680392a32007c06e8c93098208143a593f324d213ec38e840103ba31ac83a84a1190100e6034806f00122fbc0168061043a012a016c069003e00b403784c10ff61fd43d087f1103a21fc02a8b19094e0d9c01780390022320a01cc0d7000a007c0b184ef00710156034802d00de00245f780cb009500b6102802d00f21afc02a836709ae064403d91d480ab00b4004805517e2032c58e405580ae007c260802d040a13ec03e84a100fe50ac02a407f89fe2c5203ec01f0e96100203cc02d003e015c102807d00fe130403c800917da032c58b407d805a007c02b82050e9647ac03e8c8709f6018a03ec20500ae47ac01684e700fa01e6250807880fb007c3a5907d080231a2016c01f00ae0814007802f00fa47ac25380350ff2249c4948c8710e241f46348419005901f603e802e80ff00245f88b1d1022321a03ec4a728562c7202bc0af00ae012a03dc3cf0b9652b202bc0af0656002406f801f0196038444983670ff61fd43d087f110fe1284008805680c71004031407989f6007c3a5907d028610046304071950a41f4274840114fd01be0348c8a80c30184646406980a6018202bc0b10286039201cc1d318c900b601c803a8023135c3d3812d0021007e00f80f52a32014c08d401f803e04540168057003e04540a480690412005c0178125065619b4508806f0d820d6c41184d31022039a02bc0270235007e0348199003e015c08d401f8292007c084831d11261fcc0aa806904120dac09284a7005e01c4250812e80e301a40a1803f01ce05040bf818e803f0d9c0348071000a046c26e801f20a101c60928149094e00bc19584a1025e050c0b386a709222854073406380c6318c53f814309423182031d07d150a00fc2508c7880c3018c030404780e201ec0238079191901ee033805300c101c600487d1001e0124013822317dd01be629807100c6313c037942b161d01be53d806f022e04740388c5500f631248f581fd18a6018c6278743094e00bc27d93f324d2123420083f10e3e077c62583cf1fee0644626407b98a601c40318c4f00f3003ca16804880e354640298c4e80df00245f24061804e324a029c06f1516014c030406f8952016c10e897c80a712940294063804e018a033c027008e018e2548a8c808f003c96d8048804f011c01380ae808f003c0248057121a011a030c00917e1011e291849d12fa018462d812500ae082c0238c87099e1afc0f180cb17e1018602b84a3095200bc065805a80bb00245f3405b8012298a02bc057030e045200fc05b003d015e00780490446015c09291b917e1015e00484a914c5007e20d801e801f09440074055807e2c4200fc4170281003e04c800e8027082c1038050801f002400780130fa22fba009c009031a061c06f401189ae0042007c055003e015c024800d19160ca406b859726ba31940078a87094202d40098c7a80af015400f80570002106c0134057801a01240078a8b015e02d419d80570939) (ReplayFast.packedGroup 4 0x5e04c80ee802b026453b4011813230da003c09914e10006001801d04a200047a9800b04c63a5c78f80070056158c0088f6305e616140e44011813205b47a94001813200240c6805f003a05e42f980bb004a54642d580070056009c008802914d250ac00a8e11000208bc00b80730c4641aa014c2f3152d00462d5951904ce0042013c09900120094a8c802714ea29a435a942b1c223dd2013c099001217cc17b817700163a6c7518a9722721ad417481c31d29009604c800902f206340c38c10803b0264004818d000e15fc04c8007006e08bc004818d00be05e42f9801d0c0622643e790690f121fcc43580251772009c608951900160bcc54b87cb2856111a013c09900120634301841b0d6e18ca012c099001205e40c6805f182a528c012951928560a0a012c099001229d40bc80bb026a05dc7fd40138562004a007c033001d0086010800e80472634007401f850e003a00ec7e9001d006e144800e803308ec0074017846e003a00ad519002301dc27d8014801b005c00c801b00220034160801c8037007c00d801117ba048c00b401b802e004400d81230179006e00880170012006c0918b788037005c008813f001a007c09880010296106c03a8bc10266009c007802301a2006a011c19902f605fc0be8bd3173e0f5c36b8e5d236e)) (q (ReplayFast.packedGroup 2 0x4c9400d8020800b0024000800307161c741c481dd04a254ec0058005005200ac00981bb2506161423792d505010056012801509520072016c187005900c61968e968003000c00080990c9d00be04c80ea805b02640c6402181320082015c09927c900a604c861c804f026407e4025813230e200ec099187d) (q (ReplayFast.packedGroup 1 0x14006802d0022001c0328030800b002400080032a7600540008009044a089c00183890716076c0ee871d0e3e001400780230032007c014802b005e) (ReplayFast.packedGroup 0 0x30fa20002001c0090006009c02884a9002d000e004800b0006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29732 : (runProg 6 (evenMask 217) (s29732,get4 s29732 0) p29732).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2519 := (m.upC 48 0 [52, 32] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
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
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4053 := (m.poolC true [11, 19] [16] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4057 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4059 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4093 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4247 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4309 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4311 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4363 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4637 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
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
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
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
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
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
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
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
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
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
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6357 := (m.poolC false [23, 29] [30] 0 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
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
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  intro h24 h44 h76 h82 h88 h90 h94 h98 h100 h102 h104 h108 h124
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u26 := (R u90 Z1288 90)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s29732 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3632,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u15 Z762 15),Z4852,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2001,Z5356,Z2001,Z2001⟩,⟨(R u63 Z2814 63),(R (R Z6370 u24 24) u88 88),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u1 Z200 1),Z3848,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1057,(R Z4959 u76 76),Z1057,Z1057⟩,⟨(R u44 Z2191 44),Z5498,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨Z3008,Z6700,Z3008,Z3008⟩⟩,⟨⟨Z390,Z4224,Z390,Z390⟩,⟨Z1363,Z5077,Z1363,Z1363⟩,⟨(R u102 Z2388 102),Z5738,(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨(R Z3226 u94 94),Z7116,(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R u15 Z630 15),(R Z4704 u124 124),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R Z1628 u24 24),Z5209,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2622 113),(R (R Z5976 u24 24) u88 88),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3380,(R (R (R Z7528 u24 24) u88 88) u98 98),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3697,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4892 u124 124),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2084,Z5399,Z2084,Z2084⟩,⟨Z2860,(R (R Z6398 u24 24) u88 88),Z2860,Z2860⟩⟩,⟨⟨Z261,Z3880,Z261,Z261⟩,⟨(R (R Z1097 u18 18) u24 24),(R Z4990 u76 76),(R (R Z1097 u18 18) u24 24),(R (R Z1097 u18 18) u24 24)⟩,⟨(R u44 Z2252 44),Z5603,(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨(R u127 Z3057 127),(R (R Z6804 u24 24) u88 88),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z446 65),Z4328,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1402,Z5116,Z1402,Z1402⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5822,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3251 127),(R (R (R Z7309 u24 24) u88 88) u94 94),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z689,(R Z4747 u76 76),Z689,Z689⟩,⟨(R (R Z1733 u36 36) u38 38),(R Z5256 u124 124),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R Z2673 u36 36),(R (R Z6114 u24 24) u88 88),(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3456,(R (R Z7556 u24 24) u88 88),Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z88,Z3761,Z88,Z88⟩,⟨Z960,(R Z4917 u76 76),Z960,Z960⟩,⟨Z2134,Z5432,Z2134,Z2134⟩,⟨(R (R Z2909 u88 88) u104 104),Z6464,(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨(R u102 Z288 102),(R Z4056 u76 76),(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R Z1179 u88 88),(R Z5031 u76 76),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2342,Z5656,Z2342,Z2342⟩,⟨(R u63 Z3128 63),(R (R (R Z6949 u24 24) u88 88) u98 98),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z492,Z4496,Z492,Z492⟩,⟨Z1454,Z5165,Z1454,Z1454⟩,⟨(R u49 Z2524 49),Z5839,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3268 63),(R (R Z7489 u24 24) u88 88),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R Z720 u94 94),Z4771,(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R u100 Z1854 100),Z5294,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u113 Z2738 113),(R (R Z6240 u24 24) u88 88),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3527,Z7677,Z3527,Z3527⟩⟩⟩,⟨⟨⟨Z141,Z3813,Z141,Z141⟩,⟨(R u82 Z999 82),(R Z4936 u76 76),(R u82 Z999 82),(R u82 Z999 82)⟩,⟨(R u44 Z2151 44),Z5482,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u113 Z2958 113),(R Z6555 u98 98),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4120 u76 76),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R Z1287 u81 81),(R Z5051 u76 76),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨(R Z2369 u38 38),Z5704,(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨Z3196,(R (R Z7082 u24 24) u88 88),Z3196,Z3196⟩⟩,⟨⟨(R u79 Z551 79),Z4637,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1510,Z5186,Z1510,Z1510⟩,⟨(R u49 Z2546 49),Z5857,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3320,(R (R Z7510 u24 24) u88 88),Z3320,Z3320⟩⟩,⟨⟨(R u79 Z745 79),Z4796,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1911,Z5311,Z1911,Z1911⟩,⟨(R u102 Z2782 102),Z6326,(R u102 Z2782 102),(R u102 Z2782 102)⟩,Z3581⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3639,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u15 Z766 15),Z4856,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2022,Z5362,Z2022,Z2022⟩,⟨(R u63 Z2826 63),(R (R (R Z6376 u24 24) u88 88) u104 104),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u65 Z221 65),Z3860,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1065,(R Z4963 u76 76),Z1065,Z1065⟩,⟨Z2230,Z5503,Z2230,Z2230⟩,⟨(R Z3012 u124 124),(R (R Z6734 u24 24) u88 88),(R Z3012 u124 124),(R Z3012 u124 124)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),(R Z4247 u124 124),(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨Z1375,Z5084,Z1375,Z1375⟩,⟨(R u102 Z2392 102),(R Z5745 u124 124),(R u102 Z2392 102),(R u102 Z2392 102)⟩,⟨(R u63 Z3232 63),(R Z7129 u98 98),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z647 79),Z4720,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R (R Z1653 u88 88) u94 94),Z5217,(R (R Z1653 u88 88) u94 94),(R (R Z1653 u88 88) u94 94)⟩,⟨(R u113 Z2633 113),Z6032,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3397,(R (R Z7536 u24 24) u88 88),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3729,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u90 (R u82 Z907 82) 90),Z4900,(R u90 (R u82 Z907 82) 90),(R u90 (R u82 Z907 82) 90)⟩,⟨Z2110,Z5404,Z2110,Z2110⟩,⟨Z2873,(R Z6408 u94 94),Z2873,Z2873⟩⟩,⟨⟨(R Z272 u38 38),Z3884,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u82 Z1109 82),(R (R Z5000 u76 76) u124 124),(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨(R u44 Z2261 44),Z5607,(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨(R Z3068 u124 124),Z6817,(R Z3068 u124 124),(R Z3068 u124 124)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4363 u124 124),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1412,Z5130,Z1412,Z1412⟩,⟨(R (R Z2501 u104 104) u108 108),(R Z5826 u124 124),(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,⟨(R u127 Z3255 127),(R (R Z7319 u24 24) u88 88),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z693,Z4751,Z693,Z693⟩,⟨(R Z1737 u38 38),Z5264,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u100 Z2685 100),(R Z6128 u94 94),(R u100 Z2685 100),(R u100 Z2685 100)⟩,⟨Z3464,(R (R Z7565 u24 24) u88 88),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3765,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z965 u81 81),(R Z4921 u76 76),(R Z965 u81 81),(R Z965 u81 81)⟩,⟨(R u44 Z2138 44),Z5443,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R u49 Z2920 49),Z6492,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u102 Z292 102),(R Z4072 u76 76),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1254,(R Z5036 u76 76),Z1254,Z1254⟩,⟨Z2347,Z5662,Z2347,Z2347⟩,⟨(R u127 Z3152 127),(R (R Z6957 u24 24) u88 88),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u90 Z504 90),Z4523,(R u90 Z504 90),(R u90 Z504 90)⟩,⟨Z1491,Z5169,Z1491,Z1491⟩,⟨(R u113 Z2528 113),Z5844,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3272 63),(R (R Z7497 u24 24) u88 88),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z726 15),Z4777,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R (R u100 (R Z1868 u98 98) 100) u108 108),Z5298,(R (R u100 (R Z1868 u98 98) 100) u108 108),(R (R u100 (R Z1868 u98 98) 100) u108 108)⟩,⟨Z2750,Z6264,Z2750,Z2750⟩,⟨Z3536,(R Z7703 u94 94),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3823,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R u82 Z1010 82),(R Z4941 u76 76),(R u82 Z1010 82),(R u82 Z1010 82)⟩,⟨Z2155,(R Z5486 u124 124),Z2155,Z2155⟩,⟨Z2968,Z6572,Z2968,Z2968⟩⟩,⟨⟨(R u79 Z344 79),Z4160,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u90 (R u82 Z1322 82) 90),(R (R Z5056 u76 76) u124 124),(R u90 (R u82 Z1322 82) 90),(R u90 (R u82 Z1322 82) 90)⟩,⟨(R u102 Z2376 102),Z5726,(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨Z3200,(R (R (R Z7088 u24 24) u88 88) u104 104),Z3200,Z3200⟩⟩,⟨⟨(R Z562 u76 76),Z4652,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1520,(R Z5190 u124 124),Z1520,Z1520⟩,⟨(R u113 Z2569 113),Z5863,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3326,(R (R (R Z7514 u24 24) u88 88) u94 94),Z3326,Z3326⟩⟩,⟨⟨(R u79 Z749 79),Z4806,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u102 Z1958 102),Z5319,(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u102 Z2791 102),Z6348,(R u102 Z2791 102),(R u102 Z2791 102)⟩,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3661,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u79 Z787 79),Z4882,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R Z2028 u104 104),Z5369,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u127 Z2841 127),(R (R Z6387 u24 24) u88 88),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u65 Z232 65),Z3866,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1072 u81 81),(R Z4980 u76 76),(R Z1072 u81 81),(R Z1072 u81 81)⟩,⟨(R Z2238 u108 108),Z5507,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u63 Z3024 63),(R (R Z6765 u24 24) u88 88),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u1 Z408 1),Z4268,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1389,Z5094,Z1389,Z1389⟩,⟨Z2401,(R Z5750 u124 124),Z2401,Z2401⟩,⟨(R u63 Z3238 63),(R Z7134 u98 98),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4733 u76 76),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1657 u88 88),Z5235,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨Z2647,Z6056,Z2647,Z2647⟩,⟨Z3417,(R (R Z7544 u24 24) u88 88),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3738,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z922,(R Z4905 u76 76),Z922,Z922⟩,⟨Z2116,Z5409,Z2116,Z2116⟩,⟨(R Z2883 u24 24),(R Z6424 u104 104),(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨(R u102 Z277 102),Z4005,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨Z1129,(R Z5006 u76 76),Z1129,Z1129⟩,⟨Z2300,Z5634,Z2300,Z2300⟩,⟨(R u44 Z3085 44),Z6870,(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨Z470,Z4440,Z470,Z470⟩,⟨(R Z1420 u26 26),(R Z5136 u124 124),(R Z1420 u26 26),(R Z1420 u26 26)⟩,⟨(R u49 Z2509 49),(R Z5830 u124 124),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3259 127),(R (R (R Z7404 u24 24) u88 88) u104 104),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z697,Z4757,Z697,Z697⟩,⟨(R u100 Z1796 100),Z5285,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2700,(R Z6143 u104 104),Z2700,Z2700⟩,⟨Z3501,(R Z7641 u94 94),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3773,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z970,(R Z4926 u76 76),Z970,Z970⟩,⟨Z2143,Z5451,Z2143,Z2143⟩,⟨(R u113 Z2940 113),(R Z6528 u94 94),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4093 u76 76),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R Z1260 u26 26),(R (R Z5040 u76 76) u124 124),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2352,Z5689,Z2352,Z2352⟩,⟨(R u127 Z3163 127),Z7026,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z513 15),Z4536,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R Z1496 u94 94),Z5175,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u113 Z2534 113),Z5849,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3293 127),(R (R (R Z7501 u24 24) u88 88) u94 94),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u15 Z734 15),Z4781,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R Z1893 u38 38),Z5302,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2764,Z6292,Z2764,Z2764⟩,⟨Z3553,(R (R Z7748 u98 98) u104 104),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u100 Z177 100),Z3829,(R u100 Z177 100),(R u100 Z177 100)⟩,⟨Z1023,(R Z4948 u76 76),Z1023,Z1023⟩,⟨Z2172,Z5490,Z2172,Z2172⟩,⟨(R Z2987 u26 26),Z6608,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨Z354,Z4176,Z354,Z354⟩,⟨(R u90 (R u82 Z1329 82) 90),Z5061,(R u90 (R u82 Z1329 82) 90),(R u90 (R u82 Z1329 82) 90)⟩,⟨Z2380,(R Z5730 u124 124),Z2380,Z2380⟩,⟨Z3208,(R (R Z7094 u24 24) u88 88),Z3208,Z3208⟩⟩,⟨⟨Z579,(R Z4668 u124 124),Z579,Z579⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5197,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 (R u82 Z2576 82) 113),(R Z5869 u124 124),(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,⟨Z3352,(R (R (R Z7519 u24 24) u88 88) u94 94),Z3352,Z3352⟩⟩,⟨⟨(R u79 Z753 79),Z4810,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R (R u102 (R Z1971 u98 98) 102) u104 104),(R Z5325 u124 124),(R (R u102 (R Z1971 u98 98) 102) u104 104),(R (R u102 (R Z1971 u98 98) 102) u104 104)⟩,⟨(R u102 Z2796 102),(R (R Z6356 u24 24) u88 88),(R u102 Z2796 102),(R u102 Z2796 102)⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3680,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u79 Z794 79),Z4886,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z2040,Z5390,Z2040,Z2040⟩,⟨(R u127 Z2850 127),(R (R Z6392 u24 24) u88 88),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z244,Z3875,Z244,Z244⟩,⟨Z1084,(R Z4986 u76 76),Z1084,Z1084⟩,⟨(R u44 Z2245 44),(R Z5596 u124 124),(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R u63 Z3035 63),(R (R (R Z6795 u24 24) u88 88) u94 94),(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R u65 Z434 65),Z4300,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1394,Z5098,Z1394,Z1394⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5818,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3247 63),Z7159,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z671,(R Z4740 u76 76),Z671,Z671⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5245 u124 124),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2668 u36 36),Z6100,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3437,(R (R (R Z7549 u24 24) u88 88) u104 104),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3746,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨Z949,(R Z4910 u76 76),Z949,Z949⟩,⟨Z2125,Z5414,Z2125,Z2125⟩,⟨Z2896,(R Z6451 u94 94),Z2896,Z2896⟩⟩,⟨⟨Z284,(R Z4044 u124 124),Z284,Z284⟩,⟨(R Z1154 u24 24),(R (R Z5010 u76 76) u124 124),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2326,(R Z5648 u124 124),Z2326,Z2326⟩,⟨Z3093,(R (R Z6932 u24 24) u88 88),Z3093,Z3093⟩⟩,⟨⟨(R Z483 u26 26),(R Z4464 u124 124),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R u90 Z1431 90),Z5144,(R u90 Z1431 90),(R u90 Z1431 90)⟩,⟨(R u49 Z2514 49),Z5834,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3264,(R (R Z7410 u24 24) u88 88),Z3264,Z3264⟩⟩,⟨⟨Z710,Z4765,Z710,Z710⟩,⟨(R u100 Z1800 100),Z5289,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u113 Z2727 113),Z6164,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3514,(R Z7648 u98 98),Z3514,Z3514⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3799,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z990,(R Z4932 u76 76),Z990,Z990⟩,⟨(R u44 Z2147 44),Z5460,(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R u113 Z2952 113),(R Z6540 u98 98),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4104 u76 76),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u90 Z1267 90),(R Z5044 u76 76),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2360,Z5698,Z2360,Z2360⟩,⟨Z3177,(R Z7072 u98 98),Z3177,Z3177⟩⟩,⟨⟨(R u15 Z524 15),Z4552,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1503,Z5179,Z1503,Z1503⟩,⟨Z2541,Z5853,Z2541,Z2541⟩,⟨(R u127 Z3300 127),(R (R (R Z7505 u24 24) u88 88) u104 104),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u15 Z741 15),Z4788,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u102 Z1900 102),Z5307,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R Z2777 u38 38),Z6302,(R Z2777 u38 38),(R Z2777 u38 38)⟩,⟨Z3572,(R Z7768 u98 98),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u100 Z186 100),Z3842,(R u100 Z186 100),(R u100 Z186 100)⟩,⟨Z1048,(R Z4953 u76 76),Z1048,Z1048⟩,⟨(R (R Z2186 u98 98) u108 108),Z5494,(R (R Z2186 u98 98) u108 108),(R (R Z2186 u98 98) u108 108)⟩,⟨(R Z2991 u26 26),(R Z6652 u104 104),(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R Z374 u24 24),Z4192,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1343,Z5069,Z1343,Z1343⟩,⟨Z2384,Z5734,Z2384,Z2384⟩,⟨Z3217,Z7104,Z3217,Z3217⟩⟩,⟨⟨Z586,Z4684,Z586,Z586⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5204,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2597 49),Z5939,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3372,(R (R (R Z7523 u24 24) u88 88) u98 98),Z3372,Z3372⟩⟩,⟨⟨Z758,(R Z4836 u124 124),Z758,Z758⟩,⟨(R u102 (R Z1975 u98 98) 102),Z5345,(R u102 (R Z1975 u98 98) 102),(R u102 (R Z1975 u98 98) 102)⟩,⟨Z2801,(R (R (R Z6362 u24 24) u88 88) u98 98),Z2801,Z2801⟩,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3633,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u15 Z763 15),Z4853,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2002,Z5359,Z2002,Z2002⟩,⟨(R u63 Z2815 63),(R (R Z6372 u24 24) u88 88),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u1 Z201 1),Z3854,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1058,(R Z4960 u76 76),Z1058,Z1058⟩,⟨(R u44 Z2193 44),Z5499,(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨(R u90 Z3009 90),Z6712,(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R Z400 u88 88),Z4232,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1364,Z5080,Z1364,Z1364⟩,⟨(R u102 Z2389 102),Z5739,(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨(R Z3227 u94 94),(R (R Z7118 u94 94) u98 98),(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨(R u15 Z634 15),Z4708,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1629,Z5214,Z1629,Z1629⟩,⟨(R u113 Z2623 113),Z5984,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3392,(R (R (R Z7529 u24 24) u88 88) u98 98),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3701,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u90 (R u82 Z901 82) 90),Z4894,(R u90 (R u82 Z901 82) 90),(R u90 (R u82 Z901 82) 90)⟩,⟨Z2107,Z5400,Z2107,Z2107⟩,⟨Z2862,(R (R Z6399 u24 24) u88 88),Z2862,Z2862⟩⟩,⟨⟨Z264,Z3881,Z264,Z264⟩,⟨(R Z1100 u24 24),(R Z4991 u76 76),(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨(R u44 Z2254 44),Z5604,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨(R u127 Z3061 127),(R (R Z6805 u24 24) u88 88),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u65 Z447 65),Z4341,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1403,Z5120,Z1403,Z1403⟩,⟨Z2454,Z5823,Z2454,Z2454⟩,⟨(R u127 Z3252 127),(R (R (R Z7313 u24 24) u88 88) u104 104),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z690,(R Z4748 u76 76),Z690,Z690⟩,⟨(R (R Z1734 u36 36) u38 38),Z5257,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u100 Z2679 100),(R (R Z6116 u24 24) u88 88),(R u100 Z2679 100),(R u100 Z2679 100)⟩,⟨Z3458,(R (R Z7562 u24 24) u88 88),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3762,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z961,(R Z4918 u76 76),Z961,Z961⟩,⟨Z2135,Z5436,Z2135,Z2135⟩,⟨(R (R Z2910 u88 88) u104 104),Z6472,(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩⟩,⟨⟨(R u102 Z289 102),(R Z4057 u76 76),(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R Z1180 u88 88),(R Z5032 u76 76),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2343,Z5659,Z2343,Z2343⟩,⟨(R u63 Z3137 63),(R (R (R Z6952 u24 24) u88 88) u104 104),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u90 Z495 90),Z4500,(R u90 Z495 90),(R u90 Z495 90)⟩,⟨Z1470,Z5166,Z1470,Z1470⟩,⟨(R u113 Z2525 113),Z5840,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3269 63),(R (R (R Z7490 u24 24) u88 88) u94 94),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R Z721 u94 94),Z4772,(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R (R (R u100 (R Z1865 u98 98) 100) u104 104) u108 108),Z5295,(R (R (R u100 (R Z1865 u98 98) 100) u104 104) u108 108),(R (R (R u100 (R Z1865 u98 98) 100) u104 104) u108 108)⟩,⟨(R u113 Z2739 113),Z6244,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3528,Z7686,Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z146,Z3814,Z146,Z146⟩,⟨(R u82 Z1000 82),(R Z4937 u76 76),(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨(R u44 Z2152 44),Z5483,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z2961,(R Z6556 u98 98),Z2961,Z2961⟩⟩,⟨⟨(R u79 Z340 79),Z4124,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u90 (R u82 Z1316 82) 90),(R (R Z5052 u76 76) u124 124),(R u90 (R u82 Z1316 82) 90),(R u90 (R u82 Z1316 82) 90)⟩,⟨(R Z2370 u38 38),Z5706,(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨Z3197,(R (R Z7083 u24 24) u88 88),Z3197,Z3197⟩⟩,⟨⟨(R u79 Z555 79),Z4640,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1514,Z5187,Z1514,Z1514⟩,⟨(R u49 Z2547 49),(R Z5858 u124 124),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3321,(R (R Z7511 u24 24) u88 88),Z3321,Z3321⟩⟩,⟨⟨(R u79 Z746 79),(R Z4797 u124 124),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1912,(R Z5312 u124 124),Z1912,Z1912⟩,⟨(R u102 Z2787 102),Z6328,(R u102 Z2787 102),(R u102 Z2787 102)⟩,Z3586⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3641,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u15 Z767 15),(R Z4857 u124 124),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z2024 u104 104),Z5365,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u127 Z2834 127),(R (R Z6378 u24 24) u88 88),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u65 Z225 65),Z3861,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1069,(R (R Z4964 u76 76) u124 124),Z1069,Z1069⟩,⟨Z2235,(R Z5504 u124 124),Z2235,Z2235⟩,⟨Z3018,Z6736,Z3018,Z3018⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),(R Z4248 u124 124),(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨Z1376,Z5085,Z1376,Z1376⟩,⟨Z2393,Z5747,Z2393,Z2393⟩,⟨(R u63 Z3234 63),(R (R Z7130 u98 98) u104 104),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4721 u124 124),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R (R Z1654 u88 88) u94 94),Z5218,(R (R Z1654 u88 88) u94 94),(R (R Z1654 u88 88) u94 94)⟩,⟨(R u113 Z2634 113),(R (R Z6046 u24 24) u88 88),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3399,(R (R Z7537 u24 24) u88 88),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3733,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u90 (R u82 Z908 82) 90),(R Z4901 u124 124),(R u90 (R u82 Z908 82) 90),(R u90 (R u82 Z908 82) 90)⟩,⟨Z2112,Z5405,Z2112,Z2112⟩,⟨Z2880,(R Z6412 u98 98),Z2880,Z2880⟩⟩,⟨⟨(R Z273 u38 38),Z3885,(R Z273 u38 38),(R Z273 u38 38)⟩,⟨Z1112,(R Z5001 u76 76),Z1112,Z1112⟩,⟨(R u44 (R Z2263 u36 36) 44),Z5625,(R u44 (R Z2263 u36 36) 44),(R u44 (R Z2263 u36 36) 44)⟩,⟨Z3073,Z6827,Z3073,Z3073⟩⟩,⟨⟨Z455,(R Z4364 u124 124),Z455,Z455⟩,⟨Z1413,Z5131,Z1413,Z1413⟩,⟨(R (R Z2502 u104 104) u108 108),Z5827,(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩,⟨(R u127 Z3256 127),(R (R Z7399 u24 24) u88 88),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z694,Z4752,Z694,Z694⟩,⟨Z1765,Z5265,Z1765,Z1765⟩,⟨(R u100 Z2689 100),(R Z6132 u98 98),(R u100 Z2689 100),(R u100 Z2689 100)⟩,⟨Z3465,(R (R Z7566 u24 24) u88 88),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3767,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z966 u81 81),(R Z4922 u76 76),(R Z966 u81 81),(R Z966 u81 81)⟩,⟨(R u44 Z2139 44),Z5446,(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨(R u49 Z2921 49),(R (R Z6496 u94 94) u98 98),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u102 Z293 102),(R Z4076 u76 76),(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R Z1256 u26 26),(R Z5037 u76 76),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2348,Z5683,Z2348,Z2348⟩,⟨(R u127 Z3153 127),(R (R Z6958 u24 24) u88 88),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u90 Z505 90),Z4524,(R u90 Z505 90),(R u90 Z505 90)⟩,⟨Z1493,(R Z5170 u124 124),Z1493,Z1493⟩,⟨(R u113 Z2530 113),Z5846,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3273 63),(R (R Z7498 u24 24) u88 88),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z728 15),Z4778,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R (R (R u100 Z1869 100) u104 104) u108 108),Z5299,(R (R (R u100 Z1869 100) u104 104) u108 108),(R (R (R u100 Z1869 100) u104 104) u108 108)⟩,⟨Z2753,Z6272,Z2753,Z2753⟩,⟨Z3538,(R Z7710 u94 94),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3826,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R u82 Z1011 82),(R Z4945 u76 76),(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨Z2156,Z5487,Z2156,Z2156⟩,⟨Z2976,Z6580,Z2976,Z2976⟩⟩,⟨⟨(R u79 Z346 79),Z4164,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u90 (R u82 Z1323 82) 90),Z5057,(R u90 (R u82 Z1323 82) 90),(R u90 (R u82 Z1323 82) 90)⟩,⟨Z2377,Z5727,Z2377,Z2377⟩,⟨Z3201,(R (R Z7091 u24 24) u88 88),Z3201,Z3201⟩⟩,⟨⟨Z567,Z4660,Z567,Z567⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5191,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 (R u82 Z2571 82) 113),(R Z5864 u124 124),(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩,⟨Z3327,(R (R (R (R Z7515 u24 24) u88 88) u94 94) u104 104),Z3327,Z3327⟩⟩,⟨⟨(R u79 Z750 79),Z4807,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u102 Z1959 102),Z5320,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u102 Z2793 102),(R (R Z6350 u24 24) u88 88),(R u102 Z2793 102),(R u102 Z2793 102)⟩,Z3594⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3663,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u79 Z788 79),Z4883,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z2029,Z5370,Z2029,Z2029⟩,⟨(R u127 Z2846 127),(R (R Z6388 u24 24) u88 88),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u65 Z237 65),Z3868,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1074 u81 81),(R Z4983 u76 76),(R Z1074 u81 81),(R Z1074 u81 81)⟩,⟨(R Z2240 u108 108),(R Z5508 u124 124),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u63 Z3025 63),(R (R Z6779 u24 24) u88 88),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u1 Z414 1),Z4272,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1390,Z5095,Z1390,Z1390⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5751,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3239 63),(R Z7145 u104 104),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4734 u76 76),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5236,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2652,(R Z6063 u98 98),Z2652,Z2652⟩,⟨Z3418,(R (R Z7545 u24 24) u88 88),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3739,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z925,(R Z4906 u76 76),Z925,Z925⟩,⟨Z2119,(R Z5410 u124 124),Z2119,Z2119⟩,⟨(R Z2884 u24 24),Z6428,(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨Z281,Z4007,Z281,Z281⟩,⟨Z1141,(R Z5007 u76 76),Z1141,Z1141⟩,⟨Z2313,Z5635,Z2313,Z2313⟩,⟨Z3086,Z6880,Z3086,Z3086⟩⟩,⟨⟨Z472,Z4444,Z472,Z472⟩,⟨(R u90 Z1421 90),Z5137,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u49 Z2510 49),Z5831,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3260 127),(R (R Z7407 u24 24) u88 88),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z702,Z4760,Z702,Z702⟩,⟨(R u100 Z1797 100),Z5286,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u49 Z2706 49),(R Z6144 u104 104),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3505,(R Z7642 u94 94),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3774,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z978,(R Z4929 u76 76),Z978,Z978⟩,⟨Z2144,(R Z5452 u124 124),Z2144,Z2144⟩,⟨(R u113 Z2943 113),(R Z6532 u94 94),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4095 u76 76),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u90 Z1262 90),(R Z5041 u76 76),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2354,Z5690,Z2354,Z2354⟩,⟨(R u127 Z3164 127),(R (R Z7054 u24 24) u88 88),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z517 15),Z4540,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R Z1497 u94 94),(R Z5176 u124 124),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u113 Z2535 113),(R Z5850 u124 124),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3294 127),(R (R (R Z7502 u24 24) u88 88) u98 98),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u15 Z735 15),(R Z4782 u124 124),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1894 u38 38),Z5303,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2768,(R (R Z6294 u24 24) u88 88),Z2768,Z2768⟩,⟨Z3557,(R (R Z7750 u98 98) u104 104),Z3557,Z3557⟩⟩⟩,⟨⟨⟨Z179,Z3830,Z179,Z179⟩,⟨Z1025,(R Z4949 u76 76),Z1025,Z1025⟩,⟨Z2181,Z5491,Z2181,Z2181⟩,⟨(R Z2988 u26 26),Z6616,(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨Z357,Z4180,Z357,Z357⟩,⟨(R u90 (R u82 Z1334 82) 90),Z5062,(R u90 (R u82 Z1334 82) 90),(R u90 (R u82 Z1334 82) 90)⟩,⟨Z2381,Z5731,Z2381,Z2381⟩,⟨Z3211,(R Z7097 u98 98),Z3211,Z3211⟩⟩,⟨⟨(R u44 Z580 44),Z4672,(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5200,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2594,Z5870,Z2594,Z2594⟩,⟨Z3353,(R (R (R Z7520 u24 24) u88 88) u94 94),Z3353,Z3353⟩⟩,⟨⟨(R u79 Z754 79),(R Z4811 u124 124),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R (R u102 (R Z1972 u98 98) 102) u104 104),Z5326,(R (R u102 (R Z1972 u98 98) 102) u104 104),(R (R u102 (R Z1972 u98 98) 102) u104 104)⟩,⟨Z2797,(R (R (R Z6357 u24 24) u88 88) u94 94),Z2797,Z2797⟩,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3684,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z810 u76 76),(R Z4887 u124 124),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z2050,Z5393,Z2050,Z2050⟩,⟨(R u127 Z2852 127),(R (R Z6394 u24 24) u88 88),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z247,Z3877,Z247,Z247⟩,⟨Z1085,(R Z4987 u76 76),Z1085,Z1085⟩,⟨(R u44 Z2246 44),Z5597,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R u63 Z3036 63),(R (R (R Z6796 u24 24) u88 88) u98 98),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u65 Z437 65),Z4309,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1399,Z5099,Z1399,Z1399⟩,⟨(R u127 (R u79 Z2437 79) 127),Z5819,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3248 127),Z7167,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z676,(R Z4743 u76 76),Z676,Z676⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5246,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2670 u36 36),Z6108,(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3451,(R (R (R Z7550 u24 24) u88 88) u104 104),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3756,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z950,(R Z4913 u76 76),Z950,Z950⟩,⟨Z2130,(R Z5415 u124 124),Z2130,Z2130⟩,⟨(R Z2906 u104 104),(R Z6452 u94 94),(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨Z285,(R Z4052 u76 76),Z285,Z285⟩,⟨Z1171,(R Z5011 u76 76),Z1171,Z1171⟩,⟨Z2327,(R Z5650 u124 124),Z2327,Z2327⟩,⟨Z3124,(R (R Z6946 u24 24) u88 88),Z3124,Z3124⟩⟩,⟨⟨(R Z484 u26 26),Z4468,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R (R Z1445 u76 76) u124 124),Z5145,(R (R Z1445 u76 76) u124 124),(R (R Z1445 u76 76) u124 124)⟩,⟨(R u49 Z2515 49),(R Z5835 u124 124),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3265 63),(R Z7423 u94 94),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z715,Z4767,Z715,Z715⟩,⟨(R u100 Z1801 100),(R Z5290 u124 124),(R u100 Z1801 100),(R u100 Z1801 100)⟩,⟨(R u113 Z2731 113),Z6168,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3517,(R Z7651 u98 98),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3800,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z995 u24 24),(R Z4933 u76 76),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨(R u44 Z2148 44),(R Z5462 u124 124),(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨(R u113 Z2953 113),(R (R Z6544 u98 98) u104 104),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4108 u76 76),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u90 Z1268 90),(R (R Z5045 u76 76) u124 124),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2361,(R Z5700 u124 124),Z2361,Z2361⟩,⟨Z3182,Z7074,Z3182,Z3182⟩⟩,⟨⟨(R u15 Z530 15),Z4624,(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1504,(R Z5181 u124 124),Z1504,Z1504⟩,⟨(R u49 Z2542 49),Z5854,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R Z3316 u124 124),(R (R Z7506 u24 24) u88 88),(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩,⟨⟨(R u79 Z742 79),Z4791,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u102 Z1901 102),(R Z5308 u124 124),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R Z2778 u38 38),Z6304,(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3575,(R Z7819 u104 104),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3843,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1051,(R Z4954 u76 76),Z1051,Z1051⟩,⟨(R Z2187 u98 98),Z5495,(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨Z2997,Z6668,Z2997,Z2997⟩⟩,⟨⟨(R Z377 u24 24),Z4204,(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1355,Z5070,Z1355,Z1355⟩,⟨(R u102 Z2385 102),Z5735,(R u102 Z2385 102),(R u102 Z2385 102)⟩,⟨Z3220,(R Z7108 u98 98),Z3220,Z3220⟩⟩,⟨⟨Z618,(R Z4688 u124 124),Z618,Z618⟩,⟨Z1606,Z5205,Z1606,Z1606⟩,⟨(R u49 Z2598 49),Z5960,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3373,(R (R (R (R Z7524 u24 24) u88 88) u98 98) u104 104),Z3373,Z3373⟩⟩,⟨⟨(R u15 Z759 15),Z4838,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R (R u102 (R Z1976 u98 98) 102) u104 104),(R Z5350 u124 124),(R (R u102 (R Z1976 u98 98) 102) u104 104),(R (R u102 (R Z1976 u98 98) 102) u104 104)⟩,⟨Z2806,(R (R (R Z6363 u24 24) u88 88) u98 98),Z2806,Z2806⟩,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3635,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u15 Z764 15),Z4854,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z2003,Z5360,Z2003,Z2003⟩,⟨(R u63 Z2823 63),(R (R (R Z6374 u24 24) u88 88) u104 104),(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨(R u1 Z206 1),Z3858,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1063,(R Z4961 u76 76),Z1063,Z1063⟩,⟨Z2205,Z5500,Z2205,Z2205⟩,⟨(R u90 Z3010 90),(R (R Z6717 u24 24) u88 88),(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨(R Z401 u104 104),Z4240,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1366,Z5081,Z1366,Z1366⟩,⟨Z2390,(R Z5741 u124 124),Z2390,Z2390⟩,⟨(R Z3228 u94 94),(R Z7122 u94 94),(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨(R u79 Z645 79),Z4712,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1630 u24 24),Z5215,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2624 113),(R Z5992 u98 98),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3393,(R (R (R Z7530 u24 24) u88 88) u98 98),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3703,(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨(R u90 (R u82 Z904 82) 90),Z4897,(R u90 (R u82 Z904 82) 90),(R u90 (R u82 Z904 82) 90)⟩,⟨Z2108,(R Z5401 u124 124),Z2108,Z2108⟩,⟨Z2865,(R (R Z6400 u24 24) u88 88),Z2865,Z2865⟩⟩,⟨⟨(R Z270 u38 38),Z3882,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R (R Z1102 u18 18) u24 24),(R Z4995 u76 76),(R (R Z1102 u18 18) u24 24),(R (R Z1102 u18 18) u24 24)⟩,⟨(R u44 Z2255 44),Z5605,(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨(R u127 Z3062 127),(R Z6807 u94 94),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u65 Z449 65),Z4356,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1404,(R Z5125 u124 124),Z1404,Z1404⟩,⟨(R u44 Z2465 44),Z5824,(R u44 Z2465 44),(R u44 Z2465 44)⟩,⟨(R u127 Z3253 127),(R (R Z7317 u24 24) u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z691,(R (R Z4749 u76 76) u124 124),Z691,Z691⟩,⟨(R (R Z1735 u36 36) u38 38),Z5261,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2680,Z6120,Z2680,Z2680⟩,⟨Z3460,(R (R Z7563 u24 24) u88 88),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3763,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z963,(R (R Z4919 u76 76) u124 124),Z963,Z963⟩,⟨Z2136,Z5440,Z2136,Z2136⟩,⟨(R (R Z2911 u88 88) u104 104),Z6480,(R (R Z2911 u88 88) u104 104),(R (R Z2911 u88 88) u104 104)⟩⟩,⟨⟨Z290,(R Z4059 u76 76),Z290,Z290⟩,⟨Z1181,(R Z5033 u76 76),Z1181,Z1181⟩,⟨Z2344,Z5660,Z2344,Z2344⟩,⟨(R u63 Z3140 63),(R (R Z6955 u24 24) u88 88),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u90 Z502 90),Z4512,(R u90 Z502 90),(R u90 Z502 90)⟩,⟨Z1471,Z5167,Z1471,Z1471⟩,⟨(R u113 Z2526 113),(R Z5841 u124 124),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3270 63),(R (R (R Z7491 u24 24) u88 88) u98 98),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R Z722 u94 94),Z4773,(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R (R (R u100 (R Z1866 u98 98) 100) u104 104) u108 108),(R Z5296 u124 124),(R (R (R u100 (R Z1866 u98 98) 100) u104 104) u108 108),(R (R (R u100 (R Z1866 u98 98) 100) u104 104) u108 108)⟩,⟨(R u113 Z2744 113),Z6248,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3531,(R (R Z7691 u94 94) u98 98),Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z158,Z3816,Z158,Z158⟩,⟨Z1005,(R Z4939 u76 76),Z1005,Z1005⟩,⟨Z2153,Z5484,Z2153,Z2153⟩,⟨Z2965,(R Z6564 u98 98),Z2965,Z2965⟩⟩,⟨⟨(R u79 Z341 79),Z4140,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u90 Z1317 90),(R Z5053 u76 76),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R Z2374 u38 38),(R Z5707 u124 124),(R Z2374 u38 38),(R Z2374 u38 38)⟩,⟨Z3198,(R (R (R Z7084 u24 24) u88 88) u94 94),Z3198,Z3198⟩⟩,⟨⟨(R u79 Z556 79),(R Z4644 u124 124),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1515,(R Z5188 u124 124),Z1515,Z1515⟩,⟨(R u49 Z2549 49),Z5859,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3324,(R (R (R (R Z7512 u24 24) u88 88) u94 94) u98 98),Z3324,Z3324⟩⟩,⟨⟨(R u79 Z747 79),Z4801,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1913,Z5315,Z1913,Z1913⟩,⟨Z2788,Z6336,Z2788,Z2788⟩,Z3587⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3642,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u15 Z768 15),Z4858,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z2025 u104 104),Z5366,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u127 Z2837 127),(R (R Z6380 u24 24) u88 88),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u65 Z226 65),Z3863,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1070 u81 81),(R Z4965 u76 76),(R Z1070 u81 81),(R Z1070 u81 81)⟩,⟨(R Z2236 u108 108),Z5505,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u63 Z3019 63),Z6745,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),Z4252,(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨Z1382,(R Z5086 u124 124),Z1382,Z1382⟩,⟨(R u102 Z2394 102),(R Z5748 u124 124),(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u63 Z3235 63),(R Z7131 u98 98),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4724 u124 124),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1655 u94 94),(R Z5220 u124 124),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u113 Z2635 113),(R (R Z6048 u24 24) u88 88),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3412,(R (R Z7538 u24 24) u88 88),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3735,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u82 (R Z913 u81 81) 82),Z4902,(R u82 (R Z913 u81 81) 82),(R u82 (R Z913 u81 81) 82)⟩,⟨Z2113,(R Z5406 u124 124),Z2113,Z2113⟩,⟨(R Z2881 u24 24),Z6416,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨Z275,Z3886,Z275,Z275⟩,⟨(R u82 Z1121 82),(R Z5004 u76 76),(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨(R u44 (R Z2264 u36 36) 44),Z5628,(R u44 (R Z2264 u36 36) 44),(R u44 (R Z2264 u36 36) 44)⟩,⟨(R u44 Z3074 44),(R Z6844 u98 98),(R u44 Z3074 44),(R u44 Z3074 44)⟩⟩,⟨⟨Z459,Z4424,Z459,Z459⟩,⟨Z1414,Z5134,Z1414,Z1414⟩,⟨(R Z2504 u104 104),Z5828,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u127 Z3257 127),(R (R (R Z7400 u24 24) u88 88) u94 94),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z695,Z4753,Z695,Z695⟩,⟨(R Z1788 u36 36),(R Z5266 u124 124),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u100 Z2692 100),Z6136,(R u100 Z2692 100),(R u100 Z2692 100)⟩,⟨Z3467,(R Z7571 u104 104),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3769,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z967 u81 81),(R Z4924 u76 76),(R Z967 u81 81),(R Z967 u81 81)⟩,⟨(R u44 Z2140 44),Z5449,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R u49 Z2930 49),(R Z6512 u94 94),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z294,(R Z4080 u76 76),Z294,Z294⟩,⟨(R Z1257 u26 26),(R Z5038 u76 76),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨Z2349,Z5686,Z2349,Z2349⟩,⟨(R u127 Z3154 127),(R Z6995 u98 98),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R Z507 u76 76),Z4528,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R Z1494 u94 94),Z5173,(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u113 Z2531 113),Z5847,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3274 63),(R (R Z7499 u24 24) u88 88),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u15 Z730 15),Z4779,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R (R (R u100 (R Z1870 u98 98) 100) u104 104) u108 108),Z5300,(R (R (R u100 (R Z1870 u98 98) 100) u104 104) u108 108),(R (R (R u100 (R Z1870 u98 98) 100) u104 104) u108 108)⟩,⟨Z2755,Z6280,Z2755,Z2755⟩,⟨Z3540,(R (R Z7716 u94 94) u104 104),Z3540,Z3540⟩⟩⟩,⟨⟨⟨Z173,Z3827,Z173,Z173⟩,⟨(R u82 Z1012 82),(R Z4946 u76 76),(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨Z2168,Z5488,Z2168,Z2168⟩,⟨Z2977,Z6588,Z2977,Z2977⟩⟩,⟨⟨Z349,Z4168,Z349,Z349⟩,⟨(R u90 Z1324 90),Z5058,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2378,Z5728,Z2378,Z2378⟩,⟨Z3202,(R (R Z7092 u24 24) u88 88),Z3202,Z3202⟩⟩,⟨⟨(R u44 Z569 44),Z4661,(R u44 Z569 44),(R u44 Z569 44)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5192 u124 124),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2572 113),Z5865,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3328,(R (R (R Z7516 u24 24) u88 88) u94 94),Z3328,Z3328⟩⟩,⟨⟨(R u79 Z751 79),Z4808,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u102 Z1960 102),Z5322,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨Z2794,(R (R Z6352 u24 24) u88 88),Z2794,Z2794⟩,Z3595⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3665,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u79 Z792 79),Z4884,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z2038,(R Z5371 u124 124),Z2038,Z2038⟩,⟨(R u127 Z2847 127),(R (R Z6390 u24 24) u88 88),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u65 Z238 65),Z3873,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z1075 u81 81),(R Z4984 u76 76),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2241,Z5587,Z2241,Z2241⟩,⟨(R u63 Z3030 63),(R (R Z6793 u24 24) u88 88),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u1 Z415 1),Z4284,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1392,Z5096,Z1392,Z1392⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z5752 u124 124),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3242 63),Z7149,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4735 u76 76),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5243,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2656,Z6068,Z2656,Z2656⟩,⟨Z3420,(R (R (R Z7546 u24 24) u88 88) u104 104),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3741,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z941,(R Z4908 u76 76),Z941,Z941⟩,⟨Z2121,Z5412,Z2121,Z2121⟩,⟨(R Z2885 u24 24),Z6436,(R Z2885 u24 24),(R Z2885 u24 24)⟩⟩,⟨⟨(R u102 Z282 102),Z4008,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨(R Z1151 u24 24),(R Z5008 u76 76),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2318,(R Z5636 u124 124),Z2318,Z2318⟩,⟨(R u44 Z3087 44),(R (R Z6887 u24 24) u88 88),(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨(R Z480 u26 26),Z4456,(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R u90 Z1422 90),Z5140,(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨(R u49 Z2511 49),Z5832,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3261 127),(R (R Z7408 u24 24) u88 88),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z704,Z4761,Z704,Z704⟩,⟨(R u100 Z1798 100),Z5287,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u49 Z2707 49),Z6148,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3510,(R (R Z7645 u98 98) u104 104),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3793,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z979,(R Z4930 u76 76),Z979,Z979⟩,⟨Z2145,Z5453,Z2145,Z2145⟩,⟨(R u113 Z2946 113),(R Z6536 u98 98),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u15 Z315 15),(R Z4096 u76 76),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R u90 Z1264 90),(R Z5042 u76 76),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2355,Z5692,Z2355,Z2355⟩,⟨(R u127 Z3165 127),(R Z7058 u98 98),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z518 15),Z4544,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1499,Z5177,Z1499,Z1499⟩,⟨(R u113 Z2537 113),Z5851,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3298 127),(R (R Z7503 u24 24) u88 88),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u15 Z737 15),Z4783,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R Z1896 u38 38),Z5304,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R Z2774 u38 38),(R (R Z6296 u24 24) u88 88),(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3559,(R (R Z7753 u98 98) u104 104),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u100 Z180 100),Z3831,(R u100 Z180 100),(R u100 Z180 100)⟩,⟨Z1026,(R (R Z4950 u76 76) u124 124),Z1026,Z1026⟩,⟨(R (R Z2183 u98 98) u108 108),(R Z5492 u124 124),(R (R Z2183 u98 98) u108 108),(R (R Z2183 u98 98) u108 108)⟩,⟨(R Z2989 u26 26),Z6628,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨Z364,(R Z4184 u124 124),Z364,Z364⟩,⟨(R (R u90 Z1337 90) u94 94),Z5066,(R (R u90 Z1337 90) u94 94),(R (R u90 Z1337 90) u94 94)⟩,⟨(R u102 Z2382 102),Z5732,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3214,Z7099,Z3214,Z3214⟩⟩,⟨⟨(R u44 Z581 44),Z4676,(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5201,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2595 49),(R Z5871 u124 124),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3357,(R (R (R Z7521 u24 24) u88 88) u94 94),Z3357,Z3357⟩⟩,⟨⟨(R u79 Z755 79),Z4812,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R (R u102 (R Z1973 u98 98) 102) u104 104),Z5340,(R (R u102 (R Z1973 u98 98) 102) u104 104),(R (R u102 (R Z1973 u98 98) 102) u104 104)⟩,⟨(R u102 Z2798 102),(R (R (R Z6358 u24 24) u88 88) u94 94),(R u102 Z2798 102),(R u102 Z2798 102)⟩,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3686,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4888,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R (R Z2053 u36 36) u38 38),Z5394,(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨Z2855,(R (R Z6395 u24 24) u88 88),Z2855,Z2855⟩⟩,⟨⟨Z249,Z3878,Z249,Z249⟩,⟨Z1086,(R Z4988 u76 76),Z1086,Z1086⟩,⟨(R u44 Z2248 44),Z5600,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R u63 Z3037 63),(R (R (R Z6799 u24 24) u88 88) u104 104),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z440 65),Z4311,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1400,(R Z5100 u124 124),Z1400,Z1400⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5820,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3249 127),Z7171,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z682,(R Z4744 u76 76),Z682,Z682⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5247,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2671 u36 36),Z6110,(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3452,(R (R (R Z7551 u24 24) u88 88) u104 104),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3758,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨Z951,(R Z4914 u76 76),Z951,Z951⟩,⟨Z2131,Z5416,Z2131,Z2131⟩,⟨(R Z2907 u88 88),(R Z6456 u98 98),(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R u102 Z286 102),(R Z4053 u76 76),(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R Z1176 u88 88),(R Z5029 u76 76),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2328,(R Z5652 u124 124),Z2328,Z2328⟩,⟨(R u63 Z3125 63),(R (R Z6947 u24 24) u88 88),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R Z485 u26 26),Z4472,(R Z485 u26 26),(R Z485 u26 26)⟩,⟨Z1447,(R Z5146 u124 124),Z1447,Z1447⟩,⟨(R u49 Z2518 49),Z5836,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3266 63),(R Z7427 u104 104),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R Z718 u94 94),Z4768,(R Z718 u94 94),(R Z718 u94 94)⟩,⟨Z1808,Z5292,Z1808,Z1808⟩,⟨(R u113 Z2732 113),Z6236,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3521,(R Z7671 u104 104),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3810,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z996 u18 18) u24 24),(R Z4934 u76 76),(R (R Z996 u18 18) u24 24),(R (R Z996 u18 18) u24 24)⟩,⟨(R u44 Z2149 44),Z5463,(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R u113 Z2955 113),(R Z6547 u98 98),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4112 u76 76),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1277,(R Z5046 u76 76),Z1277,Z1277⟩,⟨Z2364,Z5701,Z2364,Z2364⟩,⟨Z3194,(R Z7075 u104 104),Z3194,Z3194⟩⟩,⟨⟨(R u15 Z531 15),Z4628,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1508,Z5183,Z1508,Z1508⟩,⟨(R u49 Z2543 49),(R Z5855 u124 124),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3317,(R (R Z7508 u24 24) u88 88),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z743 79),Z4792,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u102 Z1905 102),Z5309,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R Z2779 u38 38),(R Z6306 u94 94),(R Z2779 u38 38),(R Z2779 u38 38)⟩,Z3577⟩⟩,⟨⟨⟨Z194,Z3845,Z194,Z194⟩,⟨Z1052,(R Z4955 u76 76),Z1052,Z1052⟩,⟨(R (R Z2188 u98 98) u108 108),Z5496,(R (R Z2188 u98 98) u108 108),(R (R Z2188 u98 98) u108 108)⟩,⟨(R u90 Z2998 90),Z6672,(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R Z378 u24 24),Z4208,(R Z378 u24 24),(R Z378 u24 24)⟩,⟨Z1361,(R Z5071 u124 124),Z1361,Z1361⟩,⟨Z2386,(R Z5736 u124 124),Z2386,Z2386⟩,⟨Z3224,Z7112,Z3224,Z3224⟩⟩,⟨⟨(R u15 Z621 15),Z4692,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1618,(R Z5206 u124 124),Z1618,Z1618⟩,⟨(R u49 Z2610 49),Z5970,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3375,(R (R (R Z7525 u24 24) u88 88) u98 98),Z3375,Z3375⟩⟩,⟨⟨(R u15 Z760 15),Z4848,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1977,Z5352,Z1977,Z1977⟩,⟨(R u63 Z2808 63),(R (R (R Z6364 u24 24) u88 88) u98 98),(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3637,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u15 Z765 15),Z4855,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2016,(R Z5361 u124 124),Z2016,Z2016⟩,⟨(R u63 Z2824 63),(R (R (R Z6375 u24 24) u88 88) u104 104),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u1 Z213 1),Z3859,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1064,(R Z4962 u76 76),Z1064,Z1064⟩,⟨Z2229,(R Z5501 u124 124),Z2229,Z2229⟩,⟨(R u90 Z3011 90),(R Z6721 u98 98),(R u90 Z3011 90),(R u90 Z3011 90)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R Z4245 u124 124),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1369,Z5082,Z1369,Z1369⟩,⟨(R u102 Z2391 102),Z5742,(R u102 Z2391 102),(R u102 Z2391 102)⟩,⟨(R Z3229 u94 94),(R Z7127 u94 94),(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4716 u124 124),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1631 u24 24),Z5216,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2632 113),Z6008,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3395,(R (R Z7533 u24 24) u88 88),Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z35,Z3726,Z35,Z35⟩,⟨(R u90 (R u82 Z905 82) 90),(R Z4899 u124 124),(R u90 (R u82 Z905 82) 90),(R u90 (R u82 Z905 82) 90)⟩,⟨Z2109,Z5402,Z2109,Z2109⟩,⟨Z2871,Z6404,Z2871,Z2871⟩⟩,⟨⟨(R Z271 u38 38),Z3883,(R Z271 u38 38),(R Z271 u38 38)⟩,⟨(R u82 Z1108 82),(R Z4998 u76 76),(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨(R u44 Z2258 44),(R Z5606 u124 124),(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨(R u127 Z3063 127),Z6816,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4361 u124 124),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1411,Z5127,Z1411,Z1411⟩,⟨Z2478,Z5825,Z2478,Z2478⟩,⟨(R u127 Z3254 127),(R (R Z7318 u24 24) u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z692,(R Z4750 u76 76),Z692,Z692⟩,⟨(R Z1736 u36 36),Z5262,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u100 Z2683 100),Z6124,(R u100 Z2683 100),(R u100 Z2683 100)⟩,⟨Z3462,(R (R Z7564 u24 24) u88 88),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3764,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z964 u81 81),(R Z4920 u76 76),(R Z964 u81 81),(R Z964 u81 81)⟩,⟨(R u44 Z2137 44),(R Z5441 u124 124),(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨Z2912,Z6488,Z2912,Z2912⟩⟩,⟨⟨(R u102 Z291 102),(R Z4060 u76 76),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1235,(R (R Z5034 u76 76) u124 124),Z1235,Z1235⟩,⟨Z2345,(R Z5661 u124 124),Z2345,Z2345⟩,⟨(R u127 Z3151 127),(R (R Z6956 u24 24) u88 88),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z503,Z4521,Z503,Z503⟩,⟨Z1490,Z5168,Z1490,Z1490⟩,⟨(R u113 Z2527 113),Z5843,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3271 63),(R (R (R Z7494 u24 24) u88 88) u104 104),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R Z723 u94 94),Z4776,(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R (R u100 (R Z1867 u98 98) 100) u104 104),Z5297,(R (R u100 (R Z1867 u98 98) 100) u104 104),(R (R u100 (R Z1867 u98 98) 100) u104 104)⟩,⟨(R u113 Z2745 113),(R Z6256 u98 98),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3533,(R (R Z7696 u94 94) u98 98),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3817,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1006,(R Z4940 u76 76),Z1006,Z1006⟩,⟨Z2154,Z5485,Z2154,Z2154⟩,⟨Z2966,(R Z6568 u98 98),Z2966,Z2966⟩⟩,⟨⟨(R u79 Z343 79),Z4148,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u90 Z1318 90),(R (R Z5054 u76 76) u124 124),(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨Z2375,Z5725,Z2375,Z2375⟩,⟨Z3199,(R (R (R Z7085 u24 24) u88 88) u98 98),Z3199,Z3199⟩⟩,⟨⟨(R u79 Z557 79),Z4648,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1516,Z5189,Z1516,Z1516⟩,⟨(R u113 Z2568 113),(R Z5860 u124 124),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3325,(R (R (R Z7513 u24 24) u88 88) u94 94),Z3325,Z3325⟩⟩,⟨⟨(R u79 Z748 79),Z4802,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1923,Z5316,Z1923,Z1923⟩,⟨(R u102 Z2789 102),Z6338,(R u102 Z2789 102),(R u102 Z2789 102)⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3644,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u79 Z786 79),(R Z4881 u124 124),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z2027 u104 104),Z5367,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u127 Z2840 127),(R (R Z6386 u24 24) u88 88),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u65 Z227 65),Z3864,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1071 u81 81),(R Z4979 u76 76),(R Z1071 u81 81),(R Z1071 u81 81)⟩,⟨(R Z2237 u108 108),(R Z5506 u124 124),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u63 Z3023 63),Z6746,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z406,Z4264,Z406,Z406⟩,⟨Z1388,Z5090,Z1388,Z1388⟩,⟨Z2397,Z5749,Z2397,Z2397⟩,⟨(R u63 Z3236 63),(R Z7133 u98 98),(R u63 Z3236 63),(R u63 Z3236 63)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4732 u124 124),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R (R Z1656 u88 88) u94 94),Z5221,(R (R Z1656 u88 88) u94 94),(R (R Z1656 u88 88) u94 94)⟩,⟨(R u113 Z2636 113),Z6052,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3413,(R (R Z7543 u24 24) u88 88),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3737,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z917,(R Z4904 u76 76),Z917,Z917⟩,⟨Z2115,Z5407,Z2115,Z2115⟩,⟨(R Z2882 u24 24),Z6420,(R Z2882 u24 24),(R Z2882 u24 24)⟩⟩,⟨⟨Z276,(R Z3976 u76 76),Z276,Z276⟩,⟨(R (R Z1126 u88 88) u94 94),(R Z5005 u76 76),(R (R Z1126 u88 88) u94 94),(R (R Z1126 u88 88) u94 94)⟩,⟨Z2295,(R Z5630 u124 124),Z2295,Z2295⟩,⟨Z3082,(R Z6847 u98 98),Z3082,Z3082⟩⟩,⟨⟨Z460,Z4428,Z460,Z460⟩,⟨(R Z1418 u26 26),Z5135,(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨(R (R Z2505 u104 104) u108 108),Z5829,(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,⟨(R u127 Z3258 127),(R (R (R Z7401 u24 24) u88 88) u98 98),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z696,Z4756,Z696,Z696⟩,⟨(R Z1789 u36 36),Z5267,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R Z2695 u124 124),Z6140,(R Z2695 u124 124),(R Z2695 u124 124)⟩,⟨Z3498,(R Z7640 u94 94),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3771,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z969 u81 81),(R Z4925 u76 76),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨Z2141,Z5450,Z2141,Z2141⟩,⟨(R u49 Z2932 49),(R Z6520 u94 94),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z300,(R Z4092 u76 76),Z300,Z300⟩,⟨(R Z1259 u26 26),(R Z5039 u76 76),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2351,Z5688,Z2351,Z2351⟩,⟨(R u127 Z3162 127),(R Z7000 u98 98),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z512,Z4532,Z512,Z512⟩,⟨(R Z1495 u94 94),Z5174,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u113 Z2532 113),(R Z5848 u124 124),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3292 127),(R (R Z7500 u24 24) u88 88),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u15 Z732 15),Z4780,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1871,(R Z5301 u124 124),Z1871,Z1871⟩,⟨Z2757,Z6284,Z2757,Z2757⟩,⟨Z3542,(R Z7731 u94 94),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3828,(R u100 Z174 100),(R u100 Z174 100)⟩,⟨(R Z1021 u88 88),(R Z4947 u76 76),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2169,Z5489,Z2169,Z2169⟩,⟨Z2986,Z6600,Z2986,Z2986⟩⟩,⟨⟨Z353,Z4172,Z353,Z353⟩,⟨(R u90 (R u82 Z1328 82) 90),Z5060,(R u90 (R u82 Z1328 82) 90),(R u90 (R u82 Z1328 82) 90)⟩,⟨(R u102 Z2379 102),Z5729,(R u102 Z2379 102),(R u102 Z2379 102)⟩,⟨Z3203,(R (R Z7093 u24 24) u88 88),Z3203,Z3203⟩⟩,⟨⟨Z573,Z4663,Z573,Z573⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5193,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 (R u82 Z2574 82) 113),(R Z5868 u124 124),(R u113 (R u82 Z2574 82) 113),(R u113 (R u82 Z2574 82) 113)⟩,⟨Z3351,(R (R (R Z7518 u24 24) u88 88) u94 94),Z3351,Z3351⟩⟩,⟨⟨(R u79 Z752 79),Z4809,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u102 Z1970 102),Z5323,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u102 Z2795 102),(R (R Z6354 u24 24) u88 88),(R u102 Z2795 102),(R u102 Z2795 102)⟩,Z3596⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3668,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u79 Z793 79),Z4885,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2039,Z5372,Z2039,Z2039⟩,⟨(R u127 Z2849 127),(R (R Z6391 u24 24) u88 88),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z239 65),Z3874,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1076,(R Z4985 u76 76),Z1076,Z1076⟩,⟨(R u44 Z2243 44),Z5594,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u63 Z3031 63),(R (R Z6794 u24 24) u88 88),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u1 Z426 1),Z4296,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1393,Z5097,Z1393,Z1393⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5817,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3244 63),(R Z7154 u104 104),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z669,(R Z4738 u76 76),Z669,Z669⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5244,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2665,Z6080,Z2665,Z2665⟩,⟨Z3434,(R (R (R Z7548 u24 24) u88 88) u104 104),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3745,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z948,(R Z4909 u76 76),Z948,Z948⟩,⟨Z2122,(R Z5413 u124 124),Z2122,Z2122⟩,⟨Z2886,Z6444,Z2886,Z2886⟩⟩,⟨⟨(R u102 Z283 102),Z4036,(R u102 Z283 102),(R u102 Z283 102)⟩,⟨(R Z1153 u24 24),(R Z5009 u76 76),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2319,Z5643,Z2319,Z2319⟩,⟨(R u44 Z3091 44),(R Z6891 u98 98),(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨(R Z482 u26 26),Z4460,(R Z482 u26 26),(R Z482 u26 26)⟩,⟨Z1425,Z5141,Z1425,Z1425⟩,⟨(R u49 Z2512 49),(R Z5833 u124 124),(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨(R u127 Z3263 127),(R (R Z7409 u24 24) u88 88),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z708,Z4764,Z708,Z708⟩,⟨(R u100 Z1799 100),Z5288,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u49 Z2719 49),Z6156,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3512,(R Z7646 u98 98),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3794,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z980,(R Z4931 u76 76),Z980,Z980⟩,⟨Z2146,Z5457,Z2146,Z2146⟩,⟨(R u113 Z2947 113),(R Z6539 u98 98),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u15 Z317 15),(R Z4100 u76 76),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨(R u90 Z1265 90),(R Z5043 u76 76),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2358,Z5694,Z2358,Z2358⟩,⟨(R u127 Z3166 127),(R (R Z7068 u24 24) u88 88),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4548 u124 124),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1502,Z5178,Z1502,Z1502⟩,⟨(R u113 (R Z2540 u81 81) 113),(R Z5852 u124 124),(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,⟨(R u127 Z3299 127),(R (R Z7504 u24 24) u88 88),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u15 Z738 15),Z4784,(R u15 Z738 15),(R u15 Z738 15)⟩,⟨(R u102 Z1899 102),(R Z5305 u124 124),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R Z2776 u38 38),Z6300,(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3561,(R Z7758 u98 98),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u100 Z183 100),Z3832,(R u100 Z183 100),(R u100 Z183 100)⟩,⟨Z1046,(R Z4951 u76 76),Z1046,Z1046⟩,⟨(R (R Z2184 u98 98) u108 108),Z5493,(R (R Z2184 u98 98) u108 108),(R (R Z2184 u98 98) u108 108)⟩,⟨(R Z2990 u26 26),(R Z6632 u104 104),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨Z366,Z4188,Z366,Z366⟩,⟨Z1341,Z5067,Z1341,Z1341⟩,⟨(R u102 Z2383 102),Z5733,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3215,(R Z7100 u104 104),Z3215,Z3215⟩⟩,⟨⟨(R u44 Z585 44),Z4680,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5203,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2596 49),Z5918,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3359,(R (R (R Z7522 u24 24) u88 88) u98 98),Z3359,Z3359⟩⟩,⟨⟨(R u79 Z757 79),Z4827,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R (R u102 Z1974 102) u104 104),Z5341,(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,⟨(R u102 Z2799 102),(R (R (R Z6360 u24 24) u88 88) u94 94),(R u102 Z2799 102),(R u102 Z2799 102)⟩,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3690,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4890,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2083,Z5396,Z2083,Z2083⟩,⟨Z2859,(R (R Z6396 u24 24) u88 88),Z2859,Z2859⟩⟩,⟨⟨Z258,Z3879,Z258,Z258⟩,⟨Z1096,(R (R Z4989 u76 76) u124 124),Z1096,Z1096⟩,⟨(R u44 Z2249 44),Z5601,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R u127 Z3056 127),(R (R Z6803 u24 24) u88 88),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u65 Z441 65),Z4312,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1401,Z5115,Z1401,Z1401⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z5821 u124 124),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3250 127),(R (R Z7308 u24 24) u88 88),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z688,(R Z4745 u76 76),Z688,Z688⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5254,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2672 u36 36),Z6112,(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3455,(R (R Z7553 u24 24) u88 88),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3759,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨Z952,(R Z4916 u76 76),Z952,Z952⟩,⟨Z2133,(R Z5417 u124 124),Z2133,Z2133⟩,⟨(R (R Z2908 u88 88) u104 104),Z6460,(R (R Z2908 u88 88) u104 104),(R (R Z2908 u88 88) u104 104)⟩⟩,⟨⟨Z287,(R Z4055 u76 76),Z287,Z287⟩,⟨(R Z1177 u88 88),(R Z5030 u76 76),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2339,Z5655,Z2339,Z2339⟩,⟨(R u63 Z3127 63),(R (R (R Z6948 u24 24) u88 88) u94 94),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u90 Z491 90),Z4484,(R u90 Z491 90),(R u90 Z491 90)⟩,⟨Z1452,Z5147,Z1452,Z1452⟩,⟨(R u49 Z2519 49),Z5838,(R u49 Z2519 49),(R u49 Z2519 49)⟩,⟨(R u63 Z3267 63),(R Z7449 u98 98),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z719,Z4769,Z719,Z719⟩,⟨Z1817,Z5293,Z1817,Z1817⟩,⟨(R u113 Z2733 113),(R (R Z6238 u24 24) u88 88),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3524,(R Z7672 u104 104),Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z139,Z3811,Z139,Z139⟩,⟨(R u82 Z998 82),(R (R Z4935 u76 76) u124 124),(R u82 Z998 82),(R u82 Z998 82)⟩,⟨(R u44 Z2150 44),Z5481,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u113 Z2956 113),(R Z6548 u98 98),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z4116 u76 76) u124 124),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1280,(R Z5047 u76 76),Z1280,Z1280⟩,⟨Z2367,(R Z5703 u124 124),Z2367,Z2367⟩,⟨Z3195,Z7079,Z3195,Z3195⟩⟩,⟨⟨(R u79 Z550 79),Z4636,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1509,(R Z5185 u124 124),Z1509,Z1509⟩,⟨(R u49 Z2544 49),Z5856,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3318,(R (R Z7509 u24 24) u88 88),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z744 79),Z4795,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u102 Z1906 102),(R Z5310 u124 124),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨Z2781,(R Z6312 u98 98),Z2781,Z2781⟩,Z3579⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3847,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1053,(R Z4958 u76 76),Z1053,Z1053⟩,⟨Z2189,(R Z5497 u124 124),Z2189,Z2189⟩,⟨(R u90 Z3001 90),Z6696,(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨Z380,Z4212,Z380,Z380⟩,⟨Z1362,Z5072,Z1362,Z1362⟩,⟨Z2387,Z5737,Z2387,Z2387⟩,⟨(R Z3225 u94 94),Z7115,(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨(R u15 Z622 15),Z4696,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1627 u24 24),Z5207,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2621 113),(R (R Z5974 u24 24) u88 88),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3376,(R (R (R Z7527 u24 24) u88 88) u98 98),Z3376,Z3376⟩⟩,⟨⟨(R u15 Z761 15),Z4851,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1978,Z5355,Z1978,Z1978⟩,⟨(R u63 Z2811 63),(R (R Z6368 u24 24) u88 88),(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3620⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29732 ok29732)
