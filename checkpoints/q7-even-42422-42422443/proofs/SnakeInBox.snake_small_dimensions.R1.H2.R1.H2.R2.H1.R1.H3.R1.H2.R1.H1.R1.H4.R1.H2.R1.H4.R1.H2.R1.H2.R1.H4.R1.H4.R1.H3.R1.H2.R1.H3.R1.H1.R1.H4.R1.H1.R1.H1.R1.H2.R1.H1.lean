import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1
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
private def s37673 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3440927) (lf 9002956955159259398182) (lf 90117)) (node (lf 417827) (lf 927848737299611694) (lf 417827) (lf 417827)) (node (lf 59928551710789) (lf 113263120072776) (lf 59928551710789) (lf 59928551710789)) (node (lf 16040943787) (lf 107764957872188) (lf 16040943787) (lf 16040943787))) (node (node (lf 13490004103) (lf 3244363) (lf 1098986069003108412) (lf 13490004103)) (node (lf 63225878437907) (lf 1008919579315667022) (lf 63225878437907) (lf 63225878437907)) (node (lf 12544200348022960848916) (lf 1135012671294242880) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 16846315731) (lf 801715503818375176) (lf 16846315731) (lf 16846315731))) (node (node (lf 18143082815497) (lf 3424627) (lf 127557442535506) (lf 18143082815497)) (node (lf 94905178124558541550665754) (lf 837748701165731856) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 68725718556749) (lf 1135017065582329928) (lf 68725718556749) (lf 68725718556749)) (node (lf 136905641238713) (lf 108861046964236) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 14698111123) (lf 918823944650850332) (lf 14698111123) (lf 14698111123)) (node (lf 47833655336967) (lf 1134992876326518812) (lf 47833655336967) (lf 47833655336967)) (node (lf 7852597349) (lf 1004410478438940684) (lf 7852597349) (lf 7852597349)) (node (lf 2023615) (lf 891810587452260388) (lf 2023615) (lf 2023615)))) (node (node (node (lf 1335431) (lf 3244331) (lf 11945869362) (lf 1335431)) (node (lf 100617059360903) (lf 123158390014048) (lf 100617059360903) (lf 100617059360903)) (node (lf 121509793800333) (lf 13825114190) (lf 121509793800333) (lf 121509793800333)) (node (lf 13429788193594314358860) (lf 1098986074036666436) (lf 13429788193594314358860) (lf 13429788193594314358860))) (node (node (lf 11476885643) (lf 3424597) (lf 1098993765584617532) (lf 11476885643)) (node (lf 8929061901273685835922) (lf 1008926176385433690) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 16711950551) (lf 113261777944654) (lf 16711950551) (lf 16711950551)) (node (lf 136905641320629) (lf 828737102253850632) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 5570224147) (lf 3375485) (lf 5570224147) (lf 5570224147)) (node (lf 1423205656265465914) (lf 102265050841116) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 139103053652125) (lf 8265105227498765598796) (lf 139103053652125) (lf 139103053652125)) (node (lf 8255135803) (lf 7248052244) (lf 8255135803) (lf 8255135803))) (node (node (lf 87971467575436) (lf 11677491246) (lf 87971467575436) (lf 87971467575436)) (node (lf 127008023044231) (lf 119858445107246) (lf 127008023044231) (lf 127008023044231)) (node (lf 7047274567) (lf 778260) (lf 7047274567) (lf 7047274567)) (node (lf 17249050865) (lf 891820483057057828) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 2483200005) (lf 3522871) (lf 8560280139982768406578) (lf 2483200005)) (node (lf 12550758539) (lf 927848738104918074) (lf 12550758539) (lf 12550758539)) (node (lf 1071978770998050958) (lf 131956025983066) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16040943791) (lf 14764703807) (lf 16040943791) (lf 16040943791))) (node (node (lf 10537246859) (lf 3342685) (lf 13154222148) (lf 10537246859)) (node (lf 101717107957911) (lf 7600761199080276983824) (lf 101717107957911) (lf 101717107957911)) (node (lf 104576584825608357357961242) (lf 8265042167208377647162) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8121147447) (lf 108860778528776) (lf 8121147447) (lf 8121147447))) (node (node (lf 5838659603) (lf 13086916643) (lf 5838659603) (lf 5838659603)) (node (lf 11806492703664705601568) (lf 900818891990171676) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1585337444088922204) (lf 1135030259721961556) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 68727329366077) (lf 134148203708436) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1564833) (lf 13422362691) (lf 1564833) (lf 1564833)) (node (lf 128106595147973) (lf 16644472952) (lf 128106595147973) (lf 128106595147973)) (node (lf 66528037642343) (lf 1004400584578973734) (lf 66528037642343) (lf 66528037642343)) (node (lf 3293443) (lf 15570108452) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13355786375) (lf 3547567) (lf 115461069619256) (lf 13355786375)) (node (lf 16040452239) (lf 963880284506996808) (lf 16040452239) (lf 16040452239)) (node (lf 1089990970954113218) (lf 864791196093382710) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 1990771) (lf 127556167499880) (lf 1990771) (lf 1990771))) (node (node (lf 5301739535) (lf 3211625) (lf 127556637229126) (lf 5301739535)) (node (lf 12416639157) (lf 119856431841296) (lf 12416639157) (lf 12416639157)) (node (lf 53332555817045) (lf 1008911876090396736) (lf 53332555817045) (lf 53332555817045)) (node (lf 66528440393785) (lf 76973061996556) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 1319049) (lf 107212048072720) (lf 1319049) (lf 1319049)) (node (lf 97926681115943860034904130) (lf 7600959364060951412764) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1925349) (lf 860285394489851912) (lf 1925349) (lf 1925349)) (node (lf 1056879) (lf 1044956066809085972) (lf 1056879) (lf 1056879))) (node (node (lf 6509830161) (lf 15033720928) (lf 6509830161) (lf 6509830161)) (node (lf 99740291233317385855918146) (lf 119859250413626) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 136904835899593) (lf 1044940128319766570) (lf 136904835899593) (lf 136904835899593)) (node (lf 3408145) (lf 101166210285606) (lf 3408145) (lf 3408145))))) (node (node (node (node (lf 155655) (lf 3178789) (lf 7453367404769078444074) (lf 155655)) (node (lf 160531180961796) (lf 1008913530592428078) (lf 160531180961796) (lf 160531180961796)) (node (lf 59928551710733) (lf 123158724870216) (lf 59928551710733) (lf 59928551710733)) (node (lf 1126030764498567338) (lf 1004411581708681284) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 900799099506311300) (lf 3408207) (lf 13556596796) (lf 900799099506311300)) (node (lf 102816619602099) (lf 119857706909780) (lf 102816619602099) (lf 102816619602099)) (node (lf 65426781003847) (lf 963880283500363848) (lf 65426781003847) (lf 65426781003847)) (node (lf 68727597867123) (lf 909801896485879816) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 1224996691971784712) (lf 3309941) (lf 14764834908) (lf 1224996691971784712)) (node (lf 138001260109979) (lf 864770298930003984) (lf 138001260109979) (lf 138001260109979)) (node (lf 105181121531399715726983244) (lf 9150566955237920948296) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 17249018041) (lf 115458116829196) (lf 17249018041) (lf 17249018041))) (node (node (lf 8043618171440365453450) (lf 89620667334684) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 98531217785703672605851654) (lf 9150593952646429409308) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7315693637) (lf 14966423564) (lf 7315693637) (lf 7315693637)) (node (lf 2105473) (lf 990889780730806308) (lf 2105473) (lf 2105473)))) (node (node (node (lf 1597579) (lf 3359023) (lf 107764085456946) (lf 1597579)) (node (lf 1035923583015338118) (lf 918841538581725238) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 990904631520952460) (lf 136353267253326) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 7584211023) (lf 1004418178912763974) (lf 7584211023) (lf 7584211023))) (node (node (lf 15944059559947) (lf 3490135) (lf 127550597431356) (lf 15944059559947)) (node (lf 134152768102578) (lf 1080987068958376032) (lf 134152768102578) (lf 134152768102578)) (node (lf 2040023) (lf 138550545711188) (lf 2040023) (lf 2040023)) (node (lf 136905641205941) (lf 8560117987306438590472) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 12013756563) (lf 3539325) (lf 12013756563) (lf 12013756563)) (node (lf 532543) (lf 10469670940) (lf 532543) (lf 532543)) (node (lf 9298167940976811278492) (lf 963883575726997582) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 16980598971) (lf 945847186716147732) (lf 16980598971) (lf 16980598971))) (node (node (lf 120956816408716) (lf 1474627) (lf 120956816408716) (lf 120956816408716)) (node (lf 8486466154191170060422) (lf 138550143057966) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 6912794663) (lf 120959097602068) (lf 6912794663) (lf 6912794663)) (node (lf 17249018081) (lf 1044942872669356068) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 13221568645) (lf 3359035) (lf 990893079265771576) (lf 13221568645)) (node (lf 1392780) (lf 981891933633462330) (lf 1392780) (lf 1392780)) (node (lf 50033618231379) (lf 138553498501216) (lf 50033618231379) (lf 50033618231379)) (node (lf 8855513644349823500462) (lf 15570821224) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10537279629) (lf 3440993) (lf 945863681135755332) (lf 10537279629)) (node (lf 135801968418983) (lf 9150287701274697891856) (lf 135801968418983) (lf 135801968418983)) (node (lf 138003542139091) (lf 1135009369000935482) (lf 138003542139091) (lf 138003542139091)) (node (lf 16712130803) (lf 127552476479496) (lf 16712130803) (lf 16712130803))) (node (node (lf 1237127) (lf 734172510832263184) (lf 1237127) (lf 1237127)) (node (lf 1153027620231119008) (lf 1008905283047260188) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1585337444088922144) (lf 9298167939321234718810) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 114852675792889672658288700) (lf 1044942872669356052) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1564827) (lf 13825761358) (lf 1564827) (lf 1564827)) (node (lf 128106595147913) (lf 109963377180726) (lf 128106595147913) (lf 128106595147913)) (node (lf 66527500738633) (lf 11140849702) (lf 66527500738633) (lf 66527500738633)) (node (lf 3383707) (lf 1044950569250865188) (lf 3383707) (lf 3383707)))) (node (node (node (lf 13355901063) (lf 3260741) (lf 134152767569976) (lf 13355901063)) (node (lf 1581231) (lf 1135017070347386952) (lf 1581231) (lf 1581231)) (node (lf 8929206034056095482002) (lf 900822192135667770) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 7986896979) (lf 7231754255613330292744) (lf 7986896979) (lf 7986896979))) (node (node (lf 9731956875) (lf 3195245) (lf 9002956972751445442630) (lf 9731956875)) (node (lf 16711622839) (lf 138548129792016) (lf 16711622839) (lf 16711622839)) (node (lf 51133398294605) (lf 9150548936441364922432) (lf 51133398294605) (lf 51133398294605)) (node (lf 113643749955258445950943288) (lf 7231952416195958210572) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 1269787) (lf 1008913528579162128) (lf 1269787) (lf 1269787)) (node (lf 125907840344261) (lf 9150485866255372320796) (lf 125907840344261) (lf 125907840344261)) (node (lf 1925351) (lf 909832137216704520) (lf 1925351) (lf 1925351)) (node (lf 115457138689183988937637950) (lf 91263491948580) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 12953329821) (lf 16107044931) (lf 12953329821) (lf 12953329821)) (node (lf 120410416455883) (lf 138550948364346) (lf 120410416455883) (lf 120410416455883)) (node (lf 1080992019110461640) (lf 891817741525762098) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3522833) (lf 990883183661121574) (lf 3522833) (lf 3522833))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3309861) (lf 108863060230186) (lf 77978150488493595035746308)) (node (lf 1315106069256880132) (lf 112163273736268) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 59929625468941) (lf 113263388508236) (lf 59929625468941) (lf 59929625468941)) (node (lf 68727060930661) (lf 13154902084) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 2885902347) (lf 3539279) (lf 1098989367538040892) (lf 2885902347)) (node (lf 133603213615283) (lf 131954482479188) (lf 133603213615283) (lf 133603213615283)) (node (lf 14430134471) (lf 1135017069340753992) (lf 14430134471) (lf 14430134471)) (node (lf 68727597867093) (lf 1044909887320260616) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 9731940489) (lf 3408249) (lf 16375513196) (lf 9731940489)) (node (lf 1126004372998078618) (lf 7527172381168909221904) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 139103322218715) (lf 9298276015816687157320) (lf 139103322218715) (lf 139103322218715)) (node (lf 8389615731) (lf 134149814779916) (lf 8389615731) (lf 8389615731))) (node (node (lf 51129237020685) (lf 981891931620196380) (lf 51129237020685) (lf 51129237020685)) (node (lf 127007486189767) (lf 100067235512366) (lf 127007486189767) (lf 127007486189767)) (node (lf 6778560549) (lf 91265840758804) (lf 6778560549) (lf 6778560549)) (node (lf 8658067521) (lf 12348489764) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 1089541) (lf 3522863) (lf 8117459203021131530290) (lf 1089541)) (node (lf 58827831894059) (lf 1008913531129298998) (lf 58827831894059) (lf 58827831894059)) (node (lf 12322848423038629232654) (lf 16107044948) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 7449927759) (lf 13556768842) (lf 7449927759) (lf 7449927759))) (node (node (lf 42333143965709) (lf 3440987) (lf 111063828348996) (lf 42333143965709)) (node (lf 1499191) (lf 1117024659922944112) (lf 1499191) (lf 1499191)) (node (lf 2040009) (lf 1135030263480287328) (lf 2040009) (lf 2040009)) (node (lf 1135043461982863540) (lf 990866690986704904) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 1243008891726479364) (lf 3441023) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 1581247) (lf 131951865233436) (lf 1581247) (lf 1581247)) (node (lf 778331) (lf 8265123242996786741326) (lf 778331) (lf 778331)) (node (lf 16846250171) (lf 12348489748) (lf 16846250171) (lf 16846250171))) (node (node (lf 221207) (lf 12483584058) (lf 221207) (lf 221207)) (node (lf 40136939708425) (lf 13423247432) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638257831) (lf 105015306240036) (lf 15638257831) (lf 15638257831)) (node (lf 17248821441) (lf 13288128548) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 1006706695) (lf 3277117) (lf 7748515317645549535288) (lf 1006706695)) (node (lf 11142328850567594852390) (lf 1135009371618508858) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 63228026183699) (lf 864790096179101742) (lf 63228026183699) (lf 63228026183699)) (node (lf 13577380161132323242088) (lf 1564780) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 112710479093893) (lf 3539297) (lf 9003002007648207601732) (lf 112710479093893)) (node (lf 9076653869361651826838) (lf 100065222246416) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 120410684874907) (lf 8043681241621995257920) (lf 120410684874907) (lf 120410684874907)) (node (lf 16577880279) (lf 9002956938666584981512) (lf 16577880279) (lf 16577880279))) (node (node (lf 14429642899) (lf 13087408144) (lf 14429642899) (lf 14429642899)) (node (lf 614467) (lf 7379535384781250838556) (lf 614467) (lf 614467)) (node (lf 843877) (lf 9298276037806919712880) (lf 843877) (lf 843877)) (node (lf 1153060609606975708) (lf 14093533204) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 1826967) (lf 1597524) (lf 1826967) (lf 1826967)) (node (lf 15638012041) (lf 131953610063926) (lf 15638012041) (lf 15638012041)) (node (lf 13282196222757368004680) (lf 860288695306485802) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3293449) (lf 120953527566372) (lf 3293449) (lf 3293449)))) (node (node (node (lf 40133315338247) (lf 3211591) (lf 9003002001051137835064) (lf 40133315338247)) (node (lf 1581201) (lf 981896882039767116) (lf 1581201) (lf 1581201)) (node (lf 64327135158341) (lf 1080966177230815290) (lf 64327135158341) (lf 64327135158341)) (node (lf 7718199347) (lf 882780298318872584) (lf 7718199347) (lf 7718199347))) (node (node (lf 11745222795) (lf 3342701) (lf 13556875338) (lf 11745222795)) (node (lf 16711688377) (lf 918833289694380048) (lf 16711688377) (lf 16711688377)) (node (lf 51133398229021) (lf 7896125307828606435400) (lf 51133398229021) (lf 51133398229021)) (node (lf 13872528070710125199416) (lf 882782497342455820) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 3959644179) (lf 10940022812) (lf 3959644179) (lf 3959644179)) (node (lf 1026932878649893058) (lf 8043699236229295472668) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1990891) (lf 945860934235734024) (lf 1990891) (lf 1990891)) (node (lf 2105567) (lf 91266713174052) (lf 2105567) (lf 2105567))) (node (node (lf 1843361) (lf 16644595832) (lf 1843361) (lf 1843361)) (node (lf 129207314800843) (lf 12885590080) (lf 129207314800843) (lf 129207314800843)) (node (lf 1925227) (lf 14966734898) (lf 1925227) (lf 1925227)) (node (lf 3293461) (lf 7748515307749944885286) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 1335429) (lf 3227943) (lf 127554758180906) (lf 1335429)) (node (lf 56628540137479) (lf 13087703124) (lf 56628540137479) (lf 56628540137479)) (node (lf 12249124504285601103884) (lf 123158993305676) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 13429788193594314408036) (lf 990899682979577924) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 11476770955) (lf 3277139) (lf 884796) (lf 11476770955)) (node (lf 6863008549520194945170) (lf 1008923977362178134) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 14430036119) (lf 981896881033134156) (lf 14430036119) (lf 14430036119)) (node (lf 13724918087124272316500) (lf 93467615510536) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 1543675923) (lf 3506553) (lf 9003056058540317540434) (lf 1543675923)) (node (lf 68723839311931) (lf 1008885487811330064) (lf 68723839311931) (lf 68723839311931)) (node (lf 139103053766813) (lf 1008918473160163404) (lf 139103053766813) (lf 139103053766813)) (node (lf 8255332443) (lf 107756703219732) (lf 8255332443) (lf 8255332443))) (node (node (lf 85837127663781805736280084) (lf 1134996726765027356) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 127007083520135) (lf 112161863598126) (lf 127007083520135) (lf 127007083520135)) (node (lf 134155989721284) (lf 107764957872148) (lf 134155989721284) (lf 134155989721284)) (node (lf 8657969249) (lf 491556) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 4630585349) (lf 3277107) (lf 11946262578) (lf 4630585349)) (node (lf 10994736881380117200906) (lf 900827140340645946) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 113813078204559) (lf 123159664394326) (lf 113813078204559) (lf 113813078204559)) (node (lf 16175194343) (lf 1098989372571549770) (lf 16175194343) (lf 16175194343))) (node (node (lf 9887797112474035109892) (lf 3178845) (lf 909834884116725828) (lf 9887797112474035109892)) (node (lf 65424633258023) (lf 810733704497561616) (lf 65424633258023) (lf 65424633258023)) (node (lf 51133398278171) (lf 9150449851752004452406) (lf 51133398278171) (lf 51133398278171)) (node (lf 2023543) (lf 107761266884616) (lf 2023543) (lf 2023543))) (node (node (lf 10182981046450943836164) (lf 89620667195420) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1581121) (lf 7084333436405832597532) (lf 1581121) (lf 1581121)) (node (lf 1827035) (lf 1008926169741606996) (lf 1827035) (lf 1827035)) (node (lf 68727732084845) (lf 111055640952852) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 86441664369572614215221262) (lf 12885450816) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1477220814650114056) (lf 14362771542) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 16577781927) (lf 1564708) (lf 16577781927) (lf 16577781927)) (node (lf 3195139) (lf 108858899480612) (lf 3195139) (lf 3195139)))) (node (node (node (lf 4765048839) (lf 3440961) (lf 9002893914660080746552) (lf 4765048839)) (node (lf 11745452175) (lf 1080969474624847936) (lf 11745452175) (lf 11745452175)) (node (lf 102158438020455122562727954) (lf 8855301942174068244526) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 1657395039200706664) (lf 16376389748) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 1171471) (lf 3260771) (lf 111063962566726) (lf 1171471)) (node (lf 171528109367350) (lf 112159850332176) (lf 171528109367350) (lf 171528109367350)) (node (lf 9224371956933029675162) (lf 918839882737614912) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16577650871) (lf 9395404812) (lf 16577650871) (lf 16577650871))) (node (node (lf 12416376969) (lf 837759150552727568) (lf 12416376969) (lf 12416376969)) (node (lf 1663171) (lf 864776895999770652) (lf 1663171) (lf 1663171)) (node (lf 942183) (lf 1564767) (lf 942183) (lf 942183)) (node (lf 139105000128732) (lf 16375513108) (lf 139105000128732) (lf 139105000128732))) (node (node (lf 2214830097) (lf 14362894422) (lf 2214830097) (lf 2214830097)) (node (lf 58829979623499) (lf 109963645616186) (lf 58829979623499) (lf 58829979623499)) (node (lf 132506789404873) (lf 12819185706) (lf 132506789404873) (lf 132506789404873)) (node (lf 3260685) (lf 7231889380094826070054) (lf 3260685) (lf 3260685)))) (node (node (node (lf 9740205138888510980100) (lf 3424585) (lf 945863679390810172) (lf 9740205138888510980100)) (node (lf 131954281660560) (lf 1135019269370642508) (lf 131954281660560) (lf 131954281660560)) (node (lf 51132995510293) (lf 105565196550208) (lf 51132995510293) (lf 51132995510293)) (node (lf 16443662547) (lf 74774038609928) (lf 16443662547) (lf 16443662547))) (node (node (lf 13892968591) (lf 3457393) (lf 990902975944425546) (lf 13892968591)) (node (lf 67624059232299) (lf 1080962876280012816) (lf 67624059232299) (lf 67624059232299)) (node (lf 53332555767837) (lf 9150512912042392404040) (lf 53332555767837) (lf 53332555767837)) (node (lf 136905775456441) (lf 7453367388276404027404) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 10537361547) (lf 878301993364799516) (lf 10537361547) (lf 10537361547)) (node (lf 1026932878448541828) (lf 963856087936303132) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1990819) (lf 105012755857420) (lf 1990819) (lf 1990819)) (node (lf 2056415) (lf 11408850980) (lf 2056415) (lf 2056415))) (node (node (lf 1335331) (lf 107214464729134) (lf 1335331) (lf 1335331)) (node (lf 8634058123378647646346) (lf 131954281152576) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 7315742763) (lf 12348809272) (lf 7315742763) (lf 7315742763)) (node (lf 3473693) (lf 115459861659686) (lf 3473693) (lf 3473693)))))) (node (node (node (node (node (lf 155653) (lf 3473695) (lf 101166478721066) (lf 155653)) (node (lf 1368227) (lf 107214061338670) (lf 1368227) (lf 1368227)) (node (lf 42336231399437) (lf 13422461000) (lf 42336231399437) (lf 42336231399437)) (node (lf 16846250187) (lf 1564732) (lf 16846250187) (lf 16846250187))) (node (node (lf 9731907717) (lf 3342667) (lf 909835981346619452) (lf 9731907717)) (node (lf 11289668611578869858322) (lf 1080977173353726030) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 12544308438262509879316) (lf 918844287226576968) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 16846315699) (lf 74770817515528) (lf 16846315699) (lf 16846315699))) (node (node (lf 10035172900632860393480) (lf 3178869) (lf 14093746258) (lf 10035172900632860393480)) (node (lf 94905178124558541550600218) (lf 8043618164838932889616) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 51132995575837) (lf 8855401035659521736776) (lf 51132995575837) (lf 51132995575837)) (node (lf 16712114361) (lf 111060070252556) (lf 16712114361) (lf 16712114361))) (node (node (lf 12550627467) (lf 918841536836894748) (lf 12550627467) (lf 12550627467)) (node (lf 56630687948871) (lf 8265105201110486532124) (lf 56630687948871) (lf 56630687948871)) (node (lf 7047258181) (lf 909832137485139980) (lf 7047258181) (lf 7047258181)) (node (lf 1958111) (lf 909824986230177828) (lf 1958111) (lf 1958111)))) (node (node (node (lf 1597575) (lf 3260715) (lf 990889780730888242) (lf 1597575)) (node (lf 127005875364007) (lf 131953476264048) (lf 127005875364007) (lf 127005875364007)) (node (lf 120960038027460) (lf 117661569302606) (lf 120960038027460) (lf 120960038027460)) (node (lf 1957999) (lf 13289119814) (lf 1957999) (lf 1957999))) (node (node (lf 13624369291) (lf 3359063) (lf 1044956066809086012) (lf 13624369291)) (node (lf 134702591025331) (lf 1080983770423492698) (lf 134702591025331) (lf 134702591025331)) (node (lf 1843415) (lf 119858847760468) (lf 1843415) (lf 1843415)) (node (lf 139104664576181) (lf 7231952413996934955016) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 5570453523) (lf 3391869) (lf 5570453523) (lf 5570453523)) (node (lf 1423205656064114716) (lf 105563585773596) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 1135030266232520908) (lf 8265123241897275113548) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 16980599027) (lf 134148203511828) (lf 16980599027) (lf 16980599027))) (node (node (lf 990879889489084556) (lf 13087653934) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 8486466157489772093634) (lf 123156980039726) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7047274535) (lf 1826836) (lf 7047274535) (lf 7047274535)) (node (lf 17249050849) (lf 13153894436) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 4630683653) (lf 3211577) (lf 9003001997752602951730) (lf 4630683653)) (node (lf 15772115115) (lf 107214866645050) (lf 15772115115) (lf 15772115115)) (node (lf 1071978770998018190) (lf 136354072559706) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16040911055) (lf 14765514844) (lf 16040911055) (lf 16040911055))) (node (node (lf 112710479093899) (lf 3318163) (lf 134153572876356) (lf 112710479093899)) (node (lf 135802102669491) (lf 702640712344371216) (lf 135802102669491) (lf 135802102669491)) (node (lf 104576584825608357357895706) (lf 9150485882748046737466) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 7986896951) (lf 111059801817096) (lf 7986896951) (lf 7986896951))) (node (node (lf 5838659591) (lf 117660831105059) (lf 5838659591) (lf 5838659591)) (node (lf 11806492703664705568800) (lf 98966516170780) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1585320401457348640) (lf 1117024657037197396) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 68727329235005) (lf 13153894420) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1826977) (lf 13423370312) (lf 1826977) (lf 1826977)) (node (lf 110514274869385) (lf 16912908412) (lf 110514274869385) (lf 110514274869385)) (node (lf 62129454243913) (lf 1004410480183771174) (lf 62129454243913) (lf 62129454243913)) (node (lf 3326211) (lf 884772) (lf 3326211) (lf 3326211)))) (node (node (node (lf 11208351879) (lf 3178821) (lf 120958627840056) (lf 11208351879)) (node (lf 96218744414351) (lf 981894683016511560) (lf 96218744414351) (lf 96218744414351)) (node (lf 981902380672499858) (lf 900819993112412214) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 8255348851) (lf 134153237332076) (lf 8255348851) (lf 8255348851))) (node (node (lf 3154239499) (lf 3309929) (lf 13288439878) (lf 3154239499)) (node (lf 136901614297269) (lf 123154966773776) (lf 136901614297269) (lf 136901614297269)) (node (lf 53332555817037) (lf 1116998268757901376) (lf 53332555817037) (lf 53332555817037)) (node (lf 66528440295481) (lf 91268860657676) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 1515681) (lf 963877532305375248) (lf 1515681) (lf 1515681)) (node (lf 97926681079912863791333380) (lf 900805693018800156) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1990885) (lf 882810539452432392) (lf 1990885) (lf 1990885)) (node (lf 1007735) (lf 1098999263142838292) (lf 1007735) (lf 1007735))) (node (node (lf 6510092321) (lf 15033983072) (lf 6510092321) (lf 6510092321)) (node (lf 99739700883462732043010058) (lf 123157785346106) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 136905372803273) (lf 105014769844266) (lf 136905372803273) (lf 136905372803273)) (node (lf 3440913) (lf 882796790993616934) (lf 3440913) (lf 3440913))))) (node (node (node (node (lf 155659) (lf 3195173) (lf 107763548586026) (lf 155659)) (node (lf 160535408844834) (lf 1080971124630487086) (lf 160535408844834) (lf 160535408844834)) (node (lf 59929625468997) (lf 131954818023496) (lf 59929625468997) (lf 59929625468997)) (node (lf 68727060930667) (lf 909834889686761540) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 1138699) (lf 3440975) (lf 945866977925742652) (lf 1138699)) (node (lf 100617462112403) (lf 119859854393428) (lf 100617462112403) (lf 100617462112403)) (node (lf 12618104422856248672326) (lf 981894682009878600) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 66528306159701) (lf 9127100424) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 1224996691971768328) (lf 3342709) (lf 134155183489116) (lf 1224996691971768328)) (node (lf 138001260044443) (lf 8265006115321614434320) (lf 138001260044443) (lf 138001260044443)) (node (lf 105180088500219139439820828) (lf 8855446071655795523656) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 16712016057) (lf 120955675049996) (lf 16712016057) (lf 16712016057))) (node (node (lf 1286173) (lf 107212853379100) (lf 1286173) (lf 1286173)) (node (lf 98531217821732469624815622) (lf 9298167905236374257692) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7315693605) (lf 1044940126306500620) (lf 7315693605) (lf 7315693605)) (node (lf 8658067577) (lf 1044932977064558628) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 1335443) (lf 3408175) (lf 8560172053591711318066) (lf 1335443)) (node (lf 1035927981061849222) (lf 927848737836482614) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 120960037978252) (lf 14362001492) (lf 120960037978252) (lf 120960037978252)) (node (lf 7584210991) (lf 1044943978019749958) (lf 7584210991) (lf 7584210991))) (node (node (lf 42332338626571) (lf 3539287) (lf 1099005860212703292) (lf 42332338626571)) (node (lf 134152768102578) (lf 1117015863829921888) (lf 134152768102578) (lf 134152768102578)) (node (lf 16711950537) (lf 1008926175378800730) (lf 16711950537) (lf 16711950537)) (node (lf 139104664461493) (lf 882780298319200264) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 14161240211) (lf 3359103) (lf 14161240211) (lf 14161240211)) (node (lf 516155) (lf 117658213859356) (lf 516155) (lf 516155)) (node (lf 1135028616763637916) (lf 1008919572671791182) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 16846315739) (lf 1098969576328445972) (lf 16846315739) (lf 16846315739))) (node (node (lf 120957017759884) (lf 1597620) (lf 120957017759884) (lf 120957017759884)) (node (lf 8486466157489704943750) (lf 12215287862) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040927463) (lf 12818677780) (lf 16040927463) (lf 16040927463)) (node (lf 17249018049) (lf 107759387836452) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 13221601413) (lf 3391803) (lf 1044936275599523896) (lf 13221601413)) (node (lf 1433647) (lf 1008908582051905594) (lf 1433647) (lf 1433647)) (node (lf 63227757764691) (lf 136355548954736) (lf 63227757764691) (lf 63227757764691)) (node (lf 1974385) (lf 15570108511) (lf 1974385) (lf 1974385))) (node (node (lf 112710479126669) (lf 3473761) (lf 9002956971651933814852) (lf 112710479126669)) (node (lf 7010591510958326464662) (lf 9297861653864642740240) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 121510733439131) (lf 7527172407557188288576) (lf 121510733439131) (lf 121510733439131)) (node (lf 16712130791) (lf 9127690248) (lf 16712130791) (lf 16712130791))) (node (node (lf 1499287) (lf 878287698908119056) (lf 1499287) (lf 1499287)) (node (lf 1597507) (lf 1080962877085319196) (lf 1597507) (lf 1597507)) (node (lf 17248821469) (lf 9150666047623862812768) (lf 17248821469) (lf 17248821469)) (node (lf 114852675792889672121417788) (lf 1098986069003108372) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1826971) (lf 13826023502) (lf 1826971) (lf 1826971)) (node (lf 15638012101) (lf 112162400469046) (lf 15638012101) (lf 15638012101)) (node (lf 66528037642313) (lf 14966636582) (lf 66528037642313) (lf 66528037642313)) (node (lf 3178761) (lf 115455969345572) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13356032135) (lf 3293509) (lf 8117513249515194957880) (lf 13356032135)) (node (lf 1433745) (lf 927853686511222860) (lf 1433745) (lf 1433745)) (node (lf 51132995625029) (lf 102266661666874) (lf 51132995625029) (lf 51132995625029)) (node (lf 7986896947) (lf 76974940848136) (lf 7986896947) (lf 7986896947))) (node (node (lf 9731956871) (lf 3244397) (lf 115462277578826) (lf 9731956871)) (node (lf 12953526453) (lf 819754097892048912) (lf 12953526453) (lf 12953526453)) (node (lf 68725718605909) (lf 8855446067257749012544) (lf 68725718605909) (lf 68725718605909)) (node (lf 13872528070710259515448) (lf 101164465455116) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 1946378251) (lf 1080971122617221136) (lf 1946378251) (lf 1946378251)) (node (lf 112713432342661) (lf 9298059818845317169180) (lf 112713432342661) (lf 112713432342661)) (node (lf 1990887) (lf 12818907144) (lf 1990887) (lf 1990887)) (node (lf 2105595) (lf 882796790993436708) (lf 2105595) (lf 2105595))) (node (node (lf 15100813469) (lf 16643981347) (lf 15100813469) (lf 15100813469)) (node (lf 129206509478091) (lf 109964048269376) (lf 129206509478091) (lf 129206509478091)) (node (lf 1117020816129425608) (lf 1004411580500721714) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3178773) (lf 91266713354278) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 1106053) (lf 3326245) (lf 111062083518506) (lf 1106053)) (node (lf 1368103) (lf 113262785364046) (lf 1368103) (lf 1368103)) (node (lf 12249124504285601153092) (lf 13690896460) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 68727060930637) (lf 13154115652) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 5033517067) (lf 3162451) (lf 14093533244) (lf 5033517067)) (node (lf 133602810945683) (lf 138551552344148) (lf 133602810945683) (lf 133602810945683)) (node (lf 16577650899) (lf 927853685504589900) (lf 16577650899) (lf 16577650899)) (node (lf 66528306045013) (lf 74774038741000) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 10805715085) (lf 3424633) (lf 8560280157574954451026) (lf 10805715085)) (node (lf 1126004372998013082) (lf 8855337954478412857360) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 123709890977949) (lf 927853679062138956) (lf 123709890977949) (lf 123709890977949)) (node (lf 8389615723) (lf 8117513225325939146764) (lf 8389615723) (lf 8389615723))) (node (node (lf 51131384569877) (lf 1008895937198424092) (lf 51131384569877) (lf 51131384569877)) (node (lf 113812943986823) (lf 102266258800686) (lf 113812943986823) (lf 113812943986823)) (node (lf 16443580645) (lf 122606686879764) (lf 16443580645) (lf 16443580645)) (node (lf 8658034801) (lf 945857082320945188) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 872488965) (lf 3162419) (lf 115460666966066) (lf 872488965)) (node (lf 10994520702000933650442) (lf 1080971125167358006) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 12322920488879339945998) (lf 16643981396) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 7449927727) (lf 14966931530) (lf 7449927727) (lf 7449927727))) (node (node (lf 9887580933094851559428) (lf 3473755) (lf 7748542345840383574084) (lf 9887580933094851559428)) (node (lf 31339772796967) (lf 1117024662070427760) (lf 31339772796967) (lf 31339772796967)) (node (lf 136354475983048) (lf 7527109351664846848054) (lf 136354475983048) (lf 136354475983048)) (node (lf 1117027414004498612) (lf 1044909887320457224) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 10182981046450943836164) (lf 3473791) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1564859) (lf 136349911810076) (lf 1564859) (lf 1564859)) (node (lf 778327) (lf 981902372551442516) (lf 778327) (lf 778327)) (node (lf 16846119099) (lf 945857082320945172) (lf 16846119099) (lf 16846119099))) (node (node (lf 221199) (lf 13087752250) (lf 221199) (lf 221199)) (node (lf 57729259986953) (lf 13691682892) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040911047) (lf 107764957872164) (lf 16040911047) (lf 16040911047)) (node (lf 9482761497348356702400) (lf 945864778902454308) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 1543577607) (lf 3350935) (lf 8117450199120411656248) (lf 1543577607)) (node (lf 11142328850567594852366) (lf 1135014320964337722) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 102158438020456222141603906) (lf 900818893198131246) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 1657386792662171752) (lf 884831) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 13758472325) (lf 3162467) (lf 1044942872938086468) (lf 13758472325)) (node (lf 9076653868811560468630) (lf 102264245534736) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 138003407855771) (lf 8265042170506912530496) (lf 138003407855771) (lf 138003407855771)) (node (lf 16577880247) (lf 76968230027276) (lf 16577880247) (lf 16577880247))) (node (node (lf 12282159239) (lf 878297594512916496) (lf 12282159239) (lf 12282159239)) (node (lf 680003) (lf 837755298235498524) (lf 680003) (lf 680003)) (node (lf 876645) (lf 105012756471820) (lf 876645) (lf 876645)) (node (lf 140754468946164) (lf 14764703764) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 1564815) (lf 14362001443) (lf 1564815) (lf 1564815)) (node (lf 1044945627757707400) (lf 136351656640566) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 13282196226605860044872) (lf 882810541734133802) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3326217) (lf 127550597431332) (lf 3326217) (lf 3326217)))) (node (node (node (lf 40133315338245) (lf 3227975) (lf 891820483057057852) (lf 40133315338245)) (node (lf 1974465) (lf 1008918477656555596) (lf 1974465) (lf 1974465)) (node (lf 46734814781461) (lf 1135009372759359546) (lf 46734814781461) (lf 46734814781461)) (node (lf 111830139851395719213236274) (lf 9126969352) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 13892706443) (lf 3285391) (lf 134153975529546) (lf 13892706443)) (node (lf 1116998273120780468) (lf 98965710864400) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 68725718605853) (lf 8043699260418551283784) (lf 68725718605853) (lf 68725718605853)) (node (lf 136905775554793) (lf 9395732492) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 6107127819) (lf 10469531676) (lf 6107127819) (lf 6107127819)) (node (lf 918844288368394372) (lf 8265060165114212745244) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1925315) (lf 990896930509520904) (lf 1925315) (lf 1925315)) (node (lf 2105535) (lf 93462515236900) (lf 2105535) (lf 2105535))) (node (node (lf 12953329809) (lf 16912769148) (lf 12953329809) (lf 12953329809)) (node (lf 8634058124478226456770) (lf 117660629778496) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 7449976939) (lf 1004418177570586674) (lf 7449976939) (lf 7449976939)) (node (lf 3326229) (lf 9002893904764476096550) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 1597573) (lf 3309863) (lf 134151828045866) (lf 1597573)) (node (lf 10847144912193109418018) (lf 117660831875158) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 121509793849541) (lf 131955086458956) (lf 121509793849541) (lf 121509793849541)) (node (lf 13429734148749317144652) (lf 1044942878508122180) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 13624254603) (lf 3293523) (lf 16375513148) (lf 13624254603)) (node (lf 8929061901273753084066) (lf 1080981571400237142) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 118211661586583) (lf 1008918478797406284) (lf 118211661586583) (lf 118211661586583)) (node (lf 13724936101522781798484) (lf 7231925392399170682888) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 1812111379) (lf 3539321) (lf 9003056064037875679324) (lf 1812111379)) (node (lf 68723570860061) (lf 95667980976156) (lf 68723570860061) (lf 68723570860061)) (node (lf 139103322218701) (lf 1080976068271833164) (lf 139103322218701) (lf 139103322218701)) (node (lf 8255332411) (lf 294932) (lf 8255332411) (lf 8255332411))) (node (node (lf 85837127663781805736280076) (lf 1135014318951071772) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 127008023109831) (lf 113261375242286) (lf 127008023109831) (lf 127008023109831)) (node (lf 1892455) (lf 122608834625556) (lf 1892455) (lf 1892455)) (node (lf 8657969217) (lf 120952453562404) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 1409392645) (lf 3309875) (lf 134152364916786) (lf 1409392645)) (node (lf 12550791339) (lf 918836589504331834) (lf 12550791339) (lf 12550791339)) (node (lf 131405532717199) (lf 131955757547606) (lf 131405532717199) (lf 131405532717199)) (node (lf 16175194319) (lf 14094426194) (lf 16175194319) (lf 16175194319))) (node (node (lf 9887797112474236461060) (lf 3244381) (lf 115461874925636) (lf 9887797112474236461060)) (node (lf 93696104730989123407855638) (lf 6862891436130552741904) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 67626072694859) (lf 7379562422871689527354) (lf 67626072694859) (lf 67626072694859)) (node (lf 8121147507) (lf 7748515291257270468616) (lf 8121147507) (lf 8121147507))) (node (node (lf 1243039678521843716) (lf 1597475) (lf 1243039678521843716) (lf 1243039678521843716)) (node (lf 11806208975238779568160) (lf 819754098697355292) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1827031) (lf 1135026961187029076) (lf 1827031) (lf 1827031)) (node (lf 68727732019261) (lf 491540) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 1319067) (lf 13087801408) (lf 1319067) (lf 1319067)) (node (lf 1477237857281687560) (lf 14631207002) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 15503777959) (lf 778276) (lf 15503777959) (lf 15503777959)) (node (lf 3219847) (lf 13556596772) (lf 3219847) (lf 3219847)))) (node (node (node (lf 9597689991) (lf 3473729) (lf 108863999754296) (lf 9597689991)) (node (lf 16040452267) (lf 1135012670153392192) (lf 16040452267) (lf 16040452267)) (node (lf 120410953375891) (lf 9150449847353957941294) (lf 120410953375891) (lf 120410953375891)) (node (lf 16175194345) (lf 115461539594322) (lf 16175194345) (lf 16175194345))) (node (node (lf 1140973579) (lf 3309923) (lf 7748542346939895201862) (lf 1140973579)) (node (lf 171531867463734) (lf 113259361976336) (lf 171531867463734) (lf 171531867463734)) (node (lf 9224371956933029609626) (lf 8855365002464456196160) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 9150697582724241866934) (lf 76969840771084) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1237129) (lf 878304191582781456) (lf 1237129) (lf 1237129)) (node (lf 1728707) (lf 8043645193033766928412) (lf 1728707) (lf 1728707)) (node (lf 942187) (lf 105012487553032) (lf 942187) (lf 942187)) (node (lf 140754468896988) (lf 990907372917112852) (lf 140754468896988) (lf 140754468896988))) (node (node (lf 4362346525) (lf 14631067738) (lf 4362346525) (lf 4362346525)) (node (lf 50032947060747) (lf 112162668904506) (lf 50032947060747) (lf 50032947060747)) (node (lf 136904835915977) (lf 11409285162) (lf 136904835915977) (lf 136904835915977)) (node (lf 3293453) (lf 7231925408891845099558) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1188989884648439812) (lf 3457353) (lf 990899676335603772) (lf 1188989884648439812)) (node (lf 1466419) (lf 113262784577614) (lf 1466419) (lf 1466419)) (node (lf 64327672045589) (lf 963875885453852736) (lf 64327672045589) (lf 64327672045589)) (node (lf 16443662515) (lf 1098953083653881864) (lf 16443662515) (lf 16443662515))) (node (node (lf 7600842263877932630150) (lf 3482023) (lf 9003002010946742485066) (lf 7600842263877932630150)) (node (lf 32439015923739) (lf 1135006071808557072) (lf 32439015923739) (lf 32439015923739)) (node (lf 68725987057741) (lf 981894675970031688) (lf 68725987057741) (lf 68725987057741)) (node (lf 141303956283625) (lf 107761535320076) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 12550643867) (lf 837759151358033948) (lf 12550643867) (lf 12550643867)) (node (lf 1630279) (lf 981870486714220572) (lf 1630279) (lf 1630279)) (node (lf 8929278100447367282850) (lf 860280996711710732) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 2056383) (lf 93465736462372) (lf 2056383) (lf 2056383))) (node (node (lf 303139) (lf 878301994572759086) (lf 303139) (lf 303139)) (node (lf 8634058124478159274122) (lf 136352327729216) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 8255266891) (lf 14966784056) (lf 8255266891) (lf 8255266891)) (node (lf 3490077) (lf 120957419880486) (lf 3490077) (lf 3490077)))))) (node (node (node (node (node (lf 548869) (lf 3490079) (lf 11408998442) (lf 548869)) (node (lf 1400995) (lf 963877534318641198) (lf 1400995) (lf 1400995)) (node (lf 59929625469003) (lf 117661166649416) (lf 59929625469003) (lf 59929625469003)) (node (lf 16846250155) (lf 778300) (lf 16846250155) (lf 16846250155))) (node (node (lf 13490004101) (lf 3391821) (lf 13288128572) (lf 13490004101)) (node (lf 11289920813158002606098) (lf 1135020368882270286) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 12544308438262509764628) (lf 927851486481334344) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 16309182643) (lf 882780298319003656) (lf 16309182643) (lf 16309182643))) (node (node (lf 1224988445433233416) (lf 3195253) (lf 134154512400466) (lf 1224988445433233416)) (node (lf 102816351084699) (lf 9150422809263519252496) (lf 102816351084699) (lf 102816351084699)) (node (lf 68725718556701) (lf 9298122893429356281928) (lf 68725718556701) (lf 68725718556701)) (node (lf 17249018089) (lf 8117477196528920117260) (lf 17249018089) (lf 17249018089))) (node (node (lf 14698111115) (lf 927831143905607708) (lf 14698111115) (lf 14698111115)) (node (lf 98531217821735768226848834) (lf 8265123215508996046876) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7047258149) (lf 12818939916) (lf 7047258149) (lf 7047258149)) (node (lf 1958079) (lf 11945787428) (lf 1958079) (lf 1958079)))) (node (node (node (lf 1204363) (lf 3309867) (lf 1044932977064640562) (lf 1204363)) (node (lf 819750800901554310) (lf 131954483036272) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 112713499443340) (lf 123159127523406) (lf 112713499443340) (lf 112713499443340)) (node (lf 7584211051) (lf 13288333382) (lf 7584211051) (lf 7584211051))) (node (node (lf 13624500363) (lf 3408215) (lf 120953527566396) (lf 13624500363)) (node (lf 12349513906) (lf 1135026965952036954) (lf 12349513906) (lf 12349513906)) (node (lf 16711868617) (lf 123157382692948) (lf 16711868617) (lf 16711868617)) (node (lf 139104933028069) (lf 7305739390291907379208) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 12013723795) (lf 3416479) (lf 12013723795) (lf 12013723795)) (node (lf 1423205656265465884) (lf 109961632350236) (lf 1423205656265465884) (lf 1423205656265465884)) (node (lf 1008927827197264028) (lf 9298140910026889052236) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 16980599019) (lf 882796790993436692) (lf 16980599019) (lf 16980599019))) (node (node (lf 120957017759898) (lf 1474595) (lf 120957017759898) (lf 120957017759898)) (node (lf 7896134315035445444742) (lf 131953073193006) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7449927751) (lf 115461539381268) (lf 7449927751) (lf 7449927751)) (node (lf 17249050817) (lf 945863679390810148) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 4630814725) (lf 3277113) (lf 882806686598266936) (lf 4630814725)) (node (lf 8633913991695749628042) (lf 963877535123947578) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 8781650092016033906830) (lf 131956428636256) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16040911023) (lf 14764728412) (lf 16040911023) (lf 16040911023))) (node (node (lf 13758472331) (lf 3375457) (lf 8117513256112264724548) (lf 13758472331)) (node (lf 101717107859607) (lf 7895909104260166680592) (lf 101717107859607) (lf 101717107859607)) (node (lf 104576584825607806998102042) (lf 9298059835337991585850) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 7986798647) (lf 115457848393736) (lf 7986798647) (lf 7986798647))) (node (node (lf 5838921751) (lf 119859854393379) (lf 5838921751) (lf 5838921751)) (node (lf 12953526433) (lf 963869286773473308) (lf 12953526433) (lf 12953526433)) (node (lf 12987084341976450695200) (lf 1135043453861691476) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 68726792364093) (lf 945863679390810132) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1269911) (lf 13691543628) (lf 1269911) (lf 1269911)) (node (lf 15638012103) (lf 102266795671606) (lf 15638012103) (lf 15638012103)) (node (lf 66527500755017) (lf 1004411579695415334) (lf 66527500755017) (lf 66527500755017)) (node (lf 3350935) (lf 16375513124) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13355835527) (lf 3195205) (lf 127555697705016) (lf 13355835527)) (node (lf 131403384938639) (lf 1008916280780783688) (lf 131403384938639) (lf 131403384938639)) (node (lf 1089988771729391762) (lf 918834391621926966) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 7852679251) (lf 630578715964833800) (lf 7852679251) (lf 7852679251))) (node (node (lf 3154239495) (lf 3342697) (lf 134153707094086) (lf 3154239495)) (node (lf 12953526455) (lf 131951059927056) (lf 12953526455) (lf 12953526455)) (node (lf 68725987057755) (lf 1135012667535818816) (lf 68725987057755) (lf 68725987057755)) (node (lf 66528306077753) (lf 93467883945996) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1515657) (lf 981891930814890000) (lf 1515657) (lf 1515657)) (node (lf 97926681115941660810297348) (lf 8043681221830785957916) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1876163) (lf 891817738707189768) (lf 1876163) (lf 1876163)) (node (lf 1007727) (lf 1099005860212703252) (lf 1007727) (lf 1007727))) (node (node (lf 1319069) (lf 16107044899) (lf 1319069) (lf 1319069)) (node (lf 99740291179273090748661770) (lf 131953878499386) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 9150666052579048063176) (lf 1098983323848310826) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3457297) (lf 891803990382575654) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 548875) (lf 3227941) (lf 8560172049193664806954) (lf 548875)) (node (lf 1315106069256880132) (lf 1135014320159031342) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 51132458639373) (lf 136352864600136) (lf 51132458639373) (lf 51132458639373)) (node (lf 62129722712141) (lf 1004413780731969604) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 2885787659) (lf 3457359) (lf 1044946171204288572) (lf 2885787659)) (node (lf 133602945179827) (lf 123156241842260) (lf 133602945179827) (lf 133602945179827)) (node (lf 12618104422856248672278) (lf 1008916279774150728) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 68727329415253) (lf 945830694041714696) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 9731956877) (lf 3252619) (lf 15570141288) (lf 9731956877)) (node (lf 855786745484361882) (lf 9150449830861283524624) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 105181121531399715726917660) (lf 9150593976835685220424) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (node (lf 9445854497302812360888) (lf 127552744914956) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 33537319477269) (lf 963877533110681628) (lf 33537319477269) (lf 33537319477269)) (node (lf 98531217821735768159698950) (lf 9298275991627431346204) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7852564549) (lf 105012756578316) (lf 7852564549) (lf 7852564549)) (node (lf 8658067569) (lf 97863783039012) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 1597587) (lf 3457327) (lf 882803390747803698) (lf 1597587)) (node (lf 8486322024707295297670) (lf 107214598209590) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1695823) (lf 14630469716) (lf 1695823) (lf 1695823)) (node (lf 7449960527) (lf 1099000917913403462) (lf 7449960527) (lf 7449960527))) (node (node (lf 15944059559941) (lf 3359067) (lf 7453376426261984362564) (lf 15944059559941)) (node (lf 16376045746) (lf 1117015865977405536) (lf 16376045746) (lf 16376045746)) (node (lf 1843401) (lf 1135026964945403994) (lf 1843401) (lf 1843401)) (node (lf 1135043461982863588) (lf 891787497708158984) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 14161436819) (lf 3383707) (lf 14161436819) (lf 14161436819)) (node (lf 516151) (lf 119857237147676) (lf 516151) (lf 516151)) (node (lf 1135030266232406172) (lf 1117005965339295822) (lf 1135030266232406172) (lf 1135030266232406172)) (node (lf 16846315707) (lf 11408850964) (lf 16846315707) (lf 16846315707))) (node (node (lf 270359) (lf 12215148598) (lf 270359) (lf 270359)) (node (lf 1646665) (lf 12483723322) (lf 1646665) (lf 1646665)) (node (lf 16577798375) (lf 134153237331988) (lf 16577798375) (lf 16577798375)) (node (lf 17248952545) (lf 1098986069003108388) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 107761535877253) (lf 3522875) (lf 7305793459875714990136) (lf 107761535877253)) (node (lf 25841409253391) (lf 1008913531397734458) (lf 25841409253391) (lf 25841409253391)) (node (lf 47834460741651) (lf 138554572243056) (lf 47834460741651) (lf 47834460741651)) (node (lf 62129856946281) (lf 15571083368) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 13758505101) (lf 3490145) (lf 8560280149878373056580) (lf 13758505101)) (node (lf 9076653869361651925158) (lf 95667175669776) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 138003542139083) (lf 900825484228100160) (lf 138003542139083) (lf 138003542139083)) (node (lf 16712130775) (lf 134149546344456) (lf 16712130775) (lf 16712130775))) (node (node (lf 1761431) (lf 9663963152) (lf 1761431) (lf 1761431)) (node (lf 565315) (lf 1135006072613863452) (lf 565315) (lf 565315)) (node (lf 15101304993) (lf 9298240000213807661152) (lf 15101304993) (lf 15101304993)) (node (lf 139105067245789) (lf 13288128532) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 1237135) (lf 688163) (lf 1237135) (lf 1237135)) (node (lf 13490495625) (lf 12214501430) (lf 13490495625) (lf 13490495625)) (node (lf 13282196226605860044900) (lf 1004418176765280294) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3211529) (lf 1098993765584617508) (lf 3211529) (lf 3211529)))) (node (node (node (lf 7305658333200028598407) (lf 3342661) (lf 9002956965054864048184) (lf 7305658333200028598407)) (node (lf 1974447) (lf 112163272949836) (lf 1974447) (lf 1974447)) (node (lf 64327672045651) (lf 963872586918969402) (lf 64327672045651) (lf 64327672045651)) (node (lf 8255332435) (lf 74769206771720) (lf 8255332435) (lf 8255332435))) (node (node (lf 11745239183) (lf 3260781) (lf 120959835799626) (lf 11745239183)) (node (lf 136902151184565) (lf 837768496401563664) (lf 136902151184565) (lf 136902151184565)) (node (lf 51133398294557) (lf 9298167925027583557696) (lf 51133398294557) (lf 51133398294557)) (node (lf 13872496543863466164280) (lf 8117396131735627300876) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 3959660571) (lf 1135014318145765392) (lf 3959660571) (lf 3959660571)) (node (lf 125907571875973) (lf 918820091528314908) (lf 125907571875973) (lf 125907571875973)) (node (lf 1892547) (lf 9127583752) (lf 1892547) (lf 1892547)) (node (lf 2105591) (lf 11140382756) (lf 2105591) (lf 2105591))) (node (node (lf 1319057) (lf 16644333688) (lf 1319057) (lf 1319057)) (node (lf 113813212455051) (lf 112163071557696) (lf 113813212455051) (lf 113813212455051)) (node (lf 1117024664621465800) (lf 12819251250) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3195157) (lf 7453367402570055188518) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 1138821) (lf 3162407) (lf 115460130095146) (lf 1138821)) (node (lf 30239724199943) (lf 12080283683) (lf 30239724199943) (lf 30239724199943)) (node (lf 12249052438445024641036) (lf 117661435084876) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 68726792429645) (lf 14966882372) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 9597722763) (lf 3195219) (lf 14764703804) (lf 9597722763)) (node (lf 102816619585683) (lf 981902379597906006) (lf 102816619585683) (lf 102816619585683)) (node (lf 14430134423) (lf 112162266316876) (lf 14430134423) (lf 14430134423)) (node (lf 13724936103172250681444) (lf 91268592222216) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 720655664502898824) (lf 3449251) (lf 990907373990936658) (lf 720655664502898824)) (node (lf 9224227823600260169882) (lf 9150485859658302554128) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 139103053766861) (lf 963882476215369804) (lf 139103053766861) (lf 139103053766861)) (node (lf 8389615707) (lf 990868891083964428) (lf 8389615707) (lf 8389615707))) (node (node (lf 51131384569869) (lf 1008913529384468508) (lf 51131384569869) (lf 51131384569869)) (node (lf 127008023060679) (lf 105564793733166) (lf 127008023060679) (lf 127008023060679)) (node (lf 15638241477) (lf 105014769303572) (lf 15638241477) (lf 15638241477)) (node (lf 8658034785) (lf 1044936275599491108) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 1409359877) (lf 3195187) (lf 120958225186866) (lf 1409359877)) (node (lf 10994736881380318601250) (lf 1135014320695902262) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 12322920488879339913230) (lf 16912449620) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 7449731119) (lf 1044946177043005514) (lf 7449731119) (lf 7449731119))) (node (node (lf 9887797105876965343236) (lf 3490139) (lf 8117477227315245695044) (lf 9887797105876965343236)) (node (lf 31339772698647) (lf 1135039060579942512) (lf 31339772698647) (lf 31339772698647)) (node (lf 1794139) (lf 7379562420672666271798) (lf 1794139) (lf 1794139)) (node (lf 1135041812513980596) (lf 7305793433487435923464) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1243039678521843730) (lf 3506559) (lf 1243039678521843730) (lf 1243039678521843730)) (node (lf 1564855) (lf 138548935098396) (lf 1564855) (lf 1564855)) (node (lf 778319) (lf 1008923970718318676) (lf 778319) (lf 778319)) (node (lf 9298289549712696230074) (lf 990893079265738772) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 188431) (lf 12885426211) (lf 188431) (lf 188431)) (node (lf 57729259970569) (lf 13825900622) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040911015) (lf 122608834625572) (lf 16040911015) (lf 16040911015)) (node (lf 3162371) (lf 990900775847247908) (lf 3162371) (lf 3162371)))) (node (node (node (lf 2617319431) (lf 3375425) (lf 8560172056890246201400) (lf 2617319431)) (node (lf 11142328850567594819598) (lf 107215269298240) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 102157552558725185994768402) (lf 918833291707645998) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 1657395039200723052) (lf 1826924) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 13758603405) (lf 3195235) (lf 9003056050843736145988) (lf 13758603405)) (node (lf 1515577) (lf 105562780467216) (lf 1515577) (lf 1515577)) (node (lf 9224371956933029675210) (lf 9150485886046581620800) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16577781975) (lf 76969840640012) (lf 16577781975) (lf 16577781975))) (node (node (lf 14429642887) (lf 107214464483344) (lf 14429642887) (lf 14429642887)) (node (lf 1614019) (lf 8043618171436002656284) (lf 1614019) (lf 1614019)) (node (lf 942181) (lf 12818571284) (lf 942181) (lf 942181)) (node (lf 1153060609606975708) (lf 15570108436) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 8191210140627507527822) (lf 14362632278) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1663051) (lf 138550679928886) (lf 1663051) (lf 1663051)) (node (lf 13282196226605860028488) (lf 1004410480452206634) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3178765) (lf 1099005860212703268) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1188959098322862084) (lf 3293511) (lf 909834881834975292) (lf 1188959098322862084)) (node (lf 1974417) (lf 1008918479804039244) (lf 1974417) (lf 1974417)) (node (lf 64327135158293) (lf 900825490670551104) (lf 64327135158293) (lf 64327135158293)) (node (lf 16577896691) (lf 945830694041583624) (lf 16577896691) (lf 16577896691))) (node (node (lf 11745222791) (lf 3375473) (lf 8117513259410799607882) (lf 11745222791)) (node (lf 1531963) (lf 963869285968166928) (lf 1531963) (lf 1531963)) (node (lf 53332555767885) (lf 9150503904843137646664) (lf 53332555767885) (lf 53332555767885)) (node (lf 16712130805) (lf 945832893065166860) (lf 16712130805) (lf 16712130805))) (node (node (lf 6107389979) (lf 13087506460) (lf 6107389979) (lf 6107389979)) (node (lf 8412634141899923931268) (lf 9298077833243826683932) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1925283) (lf 1044940126038065160) (lf 1925283) (lf 1925283)) (node (lf 2056439) (lf 882798990016725028) (lf 2056439) (lf 2056439))) (node (node (lf 15100813457) (lf 16912449603) (lf 15100813457) (lf 15100813457)) (node (lf 8043708269824413548682) (lf 119859653066816) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 8255283307) (lf 909832140437930040) (lf 8255283307) (lf 8255283307)) (node (lf 3375389) (lf 108862791794726) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1138823) (lf 3326247) (lf 9003001993354556440618) (lf 1138823)) (node (lf 10847144907794593103878) (lf 119859855130714) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 112713566560397) (lf 136353133035596) (lf 112713566560397) (lf 112713566560397)) (node (lf 13429788193594314408012) (lf 107764958199876) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 11476787339) (lf 3342675) (lf 990907372917112892) (lf 11476787339)) (node (lf 8929043885775664726162) (lf 1135024766928781398) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 9076798001593970114710) (lf 1080976072835465292) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 13724936103172250566740) (lf 97865662087176) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 3422724115) (lf 3187075) (lf 1098999263142969436) (lf 3422724115)) (node (lf 68723839311901) (lf 12080873500) (lf 68723839311901) (lf 68723839311901)) (node (lf 123709890863261) (lf 1117004865827668044) (lf 123709890863261) (lf 123709890863261)) (node (lf 8255266907) (lf 115454224138260) (lf 8255266907) (lf 8255266907))) (node (node (lf 121506572230797) (lf 11677319203) (lf 121506572230797) (lf 121506572230797)) (node (lf 118211393151111) (lf 11677630510) (lf 118211393151111) (lf 118211393151111)) (node (lf 7449944167) (lf 111063492804628) (lf 7449944167) (lf 7449944167)) (node (lf 8657838145) (lf 127550328635428) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 2483134469) (lf 3326259) (lf 8117513246216660074546) (lf 2483134469)) (node (lf 11745452171) (lf 918841538850160698) (lf 11745452171) (lf 11745452171)) (node (lf 1071978770998051014) (lf 136353804124246) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16175194287) (lf 14093639762) (lf 16175194287) (lf 16175194287))) (node (node (lf 9731940491) (lf 3277149) (lf 120959433146436) (lf 9731940491)) (node (lf 93696104730989123407757334) (lf 7084252365015470014480) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 104576584825608357357961290) (lf 864793388674187322) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 8121147495) (lf 882780301003620360) (lf 8121147495) (lf 8121147495))) (node (node (lf 1237015) (lf 1335363) (lf 1237015) (lf 1237015)) (node (lf 11806492703664705601592) (lf 837768497206870044) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1827023) (lf 1080987063388209236) (lf 1827023) (lf 1827023)) (node (lf 70926889492541) (lf 120952453562388) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 1319063) (lf 13422362659) (lf 1319063) (lf 1319063)) (node (lf 1477237857281671176) (lf 15033860192) (lf 1477237857281671176) (lf 1477237857281671176)) (node (lf 9076870068535266164902) (lf 1826852) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3227907) (lf 14093533220) (lf 3227907) (lf 3227907)))) (node (node (node (lf 10134560903) (lf 3506497) (lf 8560181064089500958776) (lf 10134560903)) (node (lf 11745419407) (lf 918844288233209928) (lf 11745419407) (lf 11745419407)) (node (lf 133605092909203) (lf 9150512897748741242926) (lf 133605092909203) (lf 133605092909203)) (node (lf 17248952553) (lf 1098993770618060882) (lf 17248952553) (lf 17248952553))) (node (node (lf 1140973575) (lf 3342691) (lf 115462009143366) (lf 1140973575)) (node (lf 171531867521081) (lf 9664364560) (lf 171531867521081) (lf 171531867521081)) (node (lf 9224371956382669815962) (lf 9150512907644345892928) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2039929) (lf 882782497342259212) (lf 2039929) (lf 2039929))) (node (node (lf 1515671) (lf 918841536031588368) (lf 1515671) (lf 1515671)) (node (lf 1613893) (lf 8265006121918684200988) (lf 1613893) (lf 1613893)) (node (lf 106994141370981130044981282) (lf 1004393985495842824) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1056891) (lf 1044950569250865172) (lf 1056891) (lf 1056891))) (node (node (lf 6509830173) (lf 14631329882) (lf 6509830173) (lf 6509830173)) (node (lf 58829979639883) (lf 12482936890) (lf 58829979639883) (lf 58829979639883)) (node (lf 136905372803301) (lf 945860936517435434) (lf 136905372803301) (lf 136905372803301)) (node (lf 3326221) (lf 8117369124431514189862) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1188989885118226436) (lf 3162443) (lf 1044942872669356092) (lf 1188989885118226436)) (node (lf 63225878470707) (lf 963883583041880142) (lf 63225878470707) (lf 63225878470707)) (node (lf 64327135043605) (lf 1008911881727639616) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577880275) (lf 747672307484622856) (lf 16577880275) (lf 16577880275))) (node (node (lf 1187857) (lf 3506545) (lf 1098989367538319434) (lf 1187857)) (node (lf 67623924949035) (lf 7896026197850478526480) (lf 67623924949035) (lf 67623924949035)) (node (lf 53332555702301) (lf 1008916274136907848) (lf 53332555702301) (lf 53332555702301)) (node (lf 17249018101) (lf 8117450174931155845132) (lf 17249018101) (lf 17249018101))) (node (node (lf 14698127515) (lf 878304192388087836) (lf 14698127515) (lf 14698127515)) (node (lf 47834058006599) (lf 1008892084881096732) (lf 47834058006599) (lf 47834058006599)) (node (lf 1876069) (lf 860285394758287372) (lf 1876069) (lf 1876069)) (node (lf 2023663) (lf 97860561813540) (lf 2023663) (lf 2023663))) (node (node (lf 319523) (lf 878304193596047406) (lf 319523) (lf 319523)) (node (lf 1679437) (lf 138551351017536) (lf 1679437) (lf 1679437)) (node (lf 7181262891) (lf 1044940129259290680) (lf 7181262891) (lf 7181262891)) (node (lf 3522845) (lf 127554489745446) (lf 3522845) (lf 3522845)))))) (node (node (node (node (node (lf 90119) (lf 3522847) (lf 93465736609834) (lf 90119)) (node (lf 1466531) (lf 981891932828155950) (lf 1466531) (lf 1466531)) (node (lf 51132458688525) (lf 119860189937736) (lf 51132458688525) (lf 51132458688525)) (node (lf 15772246187) (lf 115461539381308) (lf 15772246187) (lf 15772246187))) (node (node (lf 13490069641) (lf 3359055) (lf 1044943972181000252) (lf 13490069641)) (node (lf 11289920815357025861650) (lf 117660831105108) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1761367) (lf 109963243061320) (lf 1761367) (lf 1761367)) (node (lf 2007157) (lf 891787497707962376) (lf 2007157) (lf 2007157))) (node (node (lf 1224996691971784716) (lf 3277173) (lf 127558113624156) (lf 1224996691971784716)) (node (lf 138001260109995) (lf 9297996761853464100880) (lf 138001260109995) (lf 138001260109995)) (node (lf 68725718491165) (lf 8265123239698251857992) (lf 68725718491165) (lf 68725718491165)) (node (lf 141303956185273) (lf 909804097791148044) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 14698373275) (lf 927848736091652124) (lf 14698373275) (lf 14698373275)) (node (lf 98530627489893313900199942) (lf 9298140883638609985564) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7852630117) (lf 9396019212) (lf 7852630117) (lf 7852630117)) (node (lf 9445859000902036996286) (lf 945853783786012708) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 1335435) (lf 3326251) (lf 97863783120946) (lf 1335435)) (node (lf 1035927981531652258) (lf 138551552802940) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 120960038027404) (lf 131955220676686) (lf 120960038027404) (lf 120960038027404)) (node (lf 7584211047) (lf 14966898758) (lf 7584211047) (lf 7584211047))) (node (node (lf 1155085) (lf 3424599) (lf 1098999263142838332) (lf 1155085)) (node (lf 134152768102578) (lf 1080987066810892384) (lf 134152768102578) (lf 134152768102578)) (node (lf 1761481) (lf 131953475846228) (lf 1761481) (lf 1761481)) (node (lf 139104933028021) (lf 101164197019656) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 14161207443) (lf 3506557) (lf 14161207443) (lf 14161207443)) (node (lf 1564735) (lf 112160655638556) (lf 1564735) (lf 1564735)) (node (lf 1135030266232520860) (lf 9298167931624653324364) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 16980599003) (lf 11140382740) (lf 16980599003) (lf 16980599003))) (node (node (lf 990879889489084556) (lf 1474723) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 8486430125394151096454) (lf 136351119769646) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7986798631) (lf 122609640030228) (lf 7986798631) (lf 7986798631)) (node (lf 17249018097) (lf 990899676335603748) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 9463472261) (lf 3326265) (lf 12348522552) (lf 9463472261)) (node (lf 1400973) (lf 981886984287633466) (lf 1400973) (lf 1400973)) (node (lf 1728595) (lf 136354475212896) (lf 1728595) (lf 1728595)) (node (lf 16040714415) (lf 14967079004) (lf 16040714415) (lf 16040714415))) (node (node (lf 9731940485) (lf 3408225) (lf 8560235113882099269700) (lf 9731940485)) (node (lf 135802102669479) (lf 8264843985735028801552) (lf 135802102669479) (lf 135802102669479)) (node (lf 121510733439179) (lf 918836584202731578) (lf 121510733439179) (lf 121510733439179)) (node (lf 7986667575) (lf 120955406614536) (lf 7986667575) (lf 7986667575))) (node (node (lf 1237139) (lf 123158389325859) (lf 1237139) (lf 1237139)) (node (lf 17248559289) (lf 981883685282988060) (lf 17248559289) (lf 17248559289)) (node (lf 12987084341976450695200) (lf 8265123247394833252438) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 114852675792889672658419804) (lf 990899676335603732) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1269903) (lf 13691805772) (lf 1269903) (lf 1269903)) (node (lf 13490512009) (lf 105565330604086) (lf 13490512009) (lf 13490512009)) (node (lf 66528037642341) (lf 12819152934) (lf 66528037642341) (lf 66528037642341)) (node (lf 3482023) (lf 990907372917112868) (lf 3482023) (lf 3482023)))) (node (node (node (lf 11208417415) (lf 3227973) (lf 12348915768) (lf 11208417415)) (node (lf 8781505959233624260750) (lf 1080973874818842696) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1089990970752647314) (lf 1135007173736103990) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 7852679219) (lf 630578717038575624) (lf 7852679219) (lf 7852679219))) (node (node (lf 5301985295) (lf 3178861) (lf 8117513257211776352326) (lf 5301985295)) (node (lf 136902151184567) (lf 136349106503696) (lf 136902151184567) (lf 136902151184567)) (node (lf 53332555816989) (lf 8855401031261475225664) (lf 53332555816989) (lf 53332555816989)) (node (lf 13872528070710259515496) (lf 97865930522636) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 101165808402568) (lf 1008895936393117712) (lf 101165808402568) (lf 101165808402568)) (node (lf 97926681115943859833552900) (lf 8265042150715703230492) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1876131) (lf 1004411577682149384) (lf 1876131) (lf 1876131)) (node (lf 974959) (lf 801731996492808228) (lf 974959) (lf 974959))) (node (node (lf 10805813393) (lf 16107462768) (lf 10805813393) (lf 10805813393)) (node (lf 99740291233316286277107722) (lf 136351925076026) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 1117024664621465828) (lf 882810542271004722) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3490065) (lf 11140562982) (lf 3490065) (lf 3490065))))) (node (node (node (node (lf 548883) (lf 3260709) (lf 882798992701292586) (lf 548883)) (node (lf 1315106069256880132) (lf 107214598996022) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 59928551661581) (lf 138551887888456) (lf 59928551661581) (lf 59928551661581)) (node (lf 68726792478797) (lf 13153894463) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 5033271307) (lf 3490127) (lf 111057922768956) (lf 5033271307)) (node (lf 102816485367955) (lf 123158389325908) (lf 102816485367955) (lf 102816485367955)) (node (lf 12618104422856248573974) (lf 1080973873812209736) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 68727597867109) (lf 990866690986508296) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 9731956873) (lf 3375481) (lf 134155988795496) (lf 9731956873)) (node (lf 1126004372998078634) (lf 9298023783451228373008) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 123709890977997) (lf 9150666034429723279432) (lf 123709890977997) (lf 123709890977997)) (node (lf 2056315) (lf 9396125708) (lf 2056315) (lf 2056315))) (node (node (lf 33537050976269) (lf 981874339434151964) (lf 33537050976269) (lf 33537050976269)) (node (lf 118211393167559) (lf 12081020974) (lf 118211393167559) (lf 118211393167559)) (node (lf 7852564517) (lf 122604942622732) (lf 7852564517) (lf 7852564517)) (node (lf 8658067553) (lf 101159096746020) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 7158066364012550996100) (lf 3506479) (lf 108863597101106) (lf 7158066364012550996100)) (node (lf 1400875) (lf 981891933365026870) (lf 1400875) (lf 1400875)) (node (lf 61028197556295) (lf 15033172052) (lf 61028197556295) (lf 61028197556295)) (node (lf 7449960495) (lf 13557555274) (lf 7449960495) (lf 7449960495))) (node (node (lf 42332338626565) (lf 3391835) (lf 108864805060676) (lf 42332338626565)) (node (lf 16376070325) (lf 1135030264486920288) (lf 16376070325) (lf 16376070325)) (node (lf 2040033) (lf 1080987067951743072) (lf 2040033) (lf 2040033)) (node (lf 9298276040563618513076) (lf 9127297032) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 945853788618670227) (lf 3408255) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 516143) (lf 123155772080156) (lf 516143) (lf 516143)) (node (lf 794719) (lf 8265105228598277226574) (lf 794719) (lf 794719)) (node (lf 16846250203) (lf 882806686598234132) (lf 16846250203) (lf 16846250203))) (node (node (lf 270351) (lf 13087719478) (lf 270351) (lf 270351)) (node (lf 57729259987013) (lf 12886376512) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638257863) (lf 122606686879780) (lf 15638257863) (lf 15638257863)) (node (lf 17248952513) (lf 909835981346619428) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 1105927) (lf 3244349) (lf 107764488110136) (lf 1105927)) (node (lf 61026049810471) (lf 1080971125435793466) (lf 61026049810471) (lf 61026049810471)) (node (lf 63228026200147) (lf 138555109113976) (lf 63228026200147) (lf 63228026200147)) (node (lf 70926084186217) (lf 884799) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 10537246853) (lf 3514795) (lf 990899677409542212) (lf 10537246853)) (node (lf 9076653869361651925142) (lf 12080775184) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 121510733373595) (lf 7896107289032050409536) (lf 121510733373595) (lf 121510733373595)) (node (lf 16712130743) (lf 8117513223126915891208) (lf 16712130743) (lf 16712130743))) (node (node (lf 12282159251) (lf 10939924496) (lf 12282159251) (lf 12282159251)) (node (lf 581699) (lf 7084369465202851627036) (lf 581699) (lf 581699)) (node (lf 1153045214564941984) (lf 9298276029010826690656) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 141304224719069) (lf 13556596756) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1564823) (lf 1335380) (lf 1564823) (lf 1564823)) (node (lf 128106595131529) (lf 123157516910646) (lf 128106595131529) (lf 128106595131529)) (node (lf 13282160193960349040712) (lf 1099000915765919782) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3227913) (lf 1044956066809085988) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1122313) (lf 3162439) (lf 990893080339775544) (lf 1122313)) (node (lf 16174817455) (lf 963882483530252364) (lf 16174817455) (lf 16174817455)) (node (lf 51132995624981) (lf 1008908583192756282) (lf 51132995624981) (lf 51132995624981)) (node (lf 8255332403) (lf 74770817384456) (lf 8255332403) (lf 8255332403))) (node (node (lf 13892722831) (lf 3309933) (lf 127556905664586) (lf 13892722831)) (node (lf 16711622837) (lf 900818891184865296) (lf 16711622837) (lf 16711622837)) (node (lf 68725718605901) (lf 918844280784126024) (lf 68725718605901) (lf 68725718605901)) (node (lf 13872528070710259417144) (lf 828739304498331660) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 6107144219) (lf 10469269532) (lf 6107144219) (lf 6107144219)) (node (lf 125907840311429) (lf 7896125283639350624284) (lf 125907840311429) (lf 125907840311429)) (node (lf 1892515) (lf 14966390792) (lf 1892515) (lf 1892515)) (node (lf 2105583) (lf 945847186716147748) (lf 2105583) (lf 2105583))) (node (node (lf 1581217) (lf 16643981379) (lf 1581217) (lf 1581217)) (node (lf 129207314784459) (lf 113262583201856) (lf 129207314784459) (lf 129207314784459)) (node (lf 1117024664621449416) (lf 11946156082) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3277077) (lf 107763280150566) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1204357) (lf 3211559) (lf 120957688315946) (lf 1204357)) (node (lf 56628540203047) (lf 12080283715) (lf 56628540203047) (lf 56628540203047)) (node (lf 12249124504285601153036) (lf 119860458373196) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 110016824881924623630630988) (lf 945863686705791044) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 10403029131) (lf 3227987) (lf 15570108476) (lf 10403029131)) (node (lf 133603213631667) (lf 1008923975214694486) (lf 133603213631667) (lf 133603213631667)) (node (lf 16577650887) (lf 963882482523619404) (lf 16577650887) (lf 16577650887)) (node (lf 13724936103172250681428) (lf 7231889363602151653384) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 1204243) (lf 3473785) (lf 9003002015344788996178) (lf 1204243)) (node (lf 35738222026781) (lf 9298059812248247402512) (lf 35738222026781) (lf 35738222026781)) (node (lf 121510733389981) (lf 981896874993287244) (lf 121510733389981) (lf 121510733389981)) (node (lf 8389615675) (lf 9003056020057410568204) (lf 8389615675) (lf 8389615675))) (node (node (lf 85837127537679366701088780) (lf 1080971123422527516) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 118210990497927) (lf 109962840309806) (lf 118210990497927) (lf 118210990497927)) (node (lf 16443547845) (lf 105015306240020) (lf 16443547845) (lf 16443547845)) (node (lf 8658034753) (lf 107756703416356) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 2483101701) (lf 3227955) (lf 127555295051826) (lf 2483101701)) (node (lf 10994736874783047434250) (lf 864793393975787578) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 131405532717255) (lf 119861129461846) (lf 131405532717255) (lf 131405532717255)) (node (lf 16175194347) (lf 111063493083210) (lf 16175194347) (lf 16175194347))) (node (node (lf 9887797112474236461066) (lf 3539291) (lf 8560199085085080240196) (lf 9887797112474236461066)) (node (lf 30239992635415) (lf 85771570872336) (lf 30239992635415) (lf 30239992635415)) (node (lf 51133398278219) (lf 8855301946572114755638) (lf 51133398278219) (lf 51133398278219)) (node (lf 1135043461982748852) (lf 7453367386077380771848) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 1243039678052057092) (lf 3539327) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 1564847) (lf 810743600907665436) (lf 1564847) (lf 1564847)) (node (lf 1843423) (lf 1080981565829988436) (lf 1843423) (lf 1843423)) (node (lf 2072701) (lf 1098979471933243412) (lf 2072701) (lf 2072701))) (node (node (lf 778263) (lf 12886237248) (lf 778263) (lf 778263)) (node (lf 1477237857281687620) (lf 1474644) (lf 1477237857281687620) (lf 1477237857281687620)) (node (lf 16577781959) (lf 516132) (lf 16577781959) (lf 16577781959)) (node (lf 3187075) (lf 1044943972181000228) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4764803079) (lf 3408193) (lf 882806689282687032) (lf 4764803079)) (node (lf 11745452199) (lf 1008911880586788928) (lf 11745452199) (lf 11745452199)) (node (lf 102158438002440724053245970) (lf 9150422825756193669166) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 1657395039200723048) (lf 16375513183) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 7526974222789667537028) (lf 3228003) (lf 1098986069003436100) (lf 7526974222789667537028)) (node (lf 66524816023607) (lf 109960827043856) (lf 66524816023607) (lf 66524816023607)) (node (lf 8191345281055680184474) (lf 9298059838636526469184) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16577781943) (lf 882782497342128140) (lf 16577781943) (lf 16577781943))) (node (node (lf 14429905047) (lf 878301992559493136) (lf 14429905047) (lf 14429905047)) (node (lf 1630403) (lf 7379562406379015110684) (lf 1630403) (lf 1630403)) (node (lf 876647) (lf 107764958093380) (lf 876647) (lf 876647)) (node (lf 140754468946140) (lf 884756) (lf 140754468946140) (lf 140754468946140))) (node (node (lf 1318945) (lf 14362001475) (lf 1318945) (lf 1318945)) (node (lf 50033081294923) (lf 105565599039546) (lf 50033081294923) (lf 50033081294923)) (node (lf 136905372803303) (lf 909832139498405930) (lf 136905372803303) (lf 136905372803303)) (node (lf 3244301) (lf 134148204101668) (lf 3244301) (lf 3244301)))) (node (node (node (lf 9740205138888510980100) (lf 3342663) (lf 13153894460) (lf 9740205138888510980100)) (node (lf 16174817425) (lf 1080976073842098252) (lf 16174817425) (lf 16174817425)) (node (lf 64327672045637) (lf 918839889180065856) (lf 64327672045637) (lf 64327672045637)) (node (lf 16846332147) (lf 990866690986377224) (lf 16846332147) (lf 16846332147))) (node (node (lf 13892706439) (lf 3441009) (lf 9002956974950468698186) (lf 13892706439)) (node (lf 33539064487979) (lf 1008905282241953808) (lf 33539064487979) (lf 33539064487979)) (node (lf 68725987057749) (lf 9298077857433082495048) (lf 68725987057749) (lf 68725987057749)) (node (lf 16712130793) (lf 1044912086343712780) (lf 16712130793) (lf 16712130793))) (node (node (lf 10537361555) (lf 878297595318222876) (lf 10537361555) (lf 10537361555)) (node (lf 1026930679425286276) (lf 8265069172313467502620) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1990851) (lf 105012488142856) (lf 1990851) (lf 1990851)) (node (lf 2056431) (lf 909820588183601188) (lf 2056431) (lf 2056431))) (node (node (lf 15101075617) (lf 16913031292) (lf 15101075617) (lf 15101075617)) (node (lf 8634004080183119200394) (lf 123158187999296) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7315742795) (lf 12819300408) (lf 7315742795) (lf 7315742795)) (node (lf 3391773) (lf 111061815083046) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1204359) (lf 3162411) (lf 101167015591986) (lf 1204359)) (node (lf 10847144912192639614982) (lf 123157383241824) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 121509793849485) (lf 138552156323916) (lf 121509793849485) (lf 121509793849485)) (node (lf 13429788191944845590604) (lf 122608700719172) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 13624270987) (lf 3391829) (lf 1044950569250865212) (lf 13624270987)) (node (lf 8929061900174174208146) (lf 1008926174237950042) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 15101255881) (lf 1135019268364009548) (lf 15101255881) (lf 15101255881)) (node (lf 139104933028083) (lf 8117369107938839773192) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 5570207763) (lf 3219847) (lf 1099005860212736104) (lf 5570207763)) (node (lf 1423172670715281436) (lf 100066027552796) (lf 1423172670715281436) (lf 1423172670715281436)) (node (lf 139103322218653) (lf 1135019264605585484) (lf 139103322218653) (lf 139103322218653)) (node (lf 8255266875) (lf 120952453365780) (lf 8255266875) (lf 8255266875))) (node (node (lf 121506840682637) (lf 11678277678) (lf 121506840682637) (lf 121506840682637)) (node (lf 127007486173319) (lf 117659421818926) (lf 127007486173319) (lf 127007486173319)) (node (lf 7986815079) (lf 1564692) (lf 7986815079) (lf 7986815079)) (node (lf 17249050873) (lf 7248248868) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 4630618117) (lf 3424567) (lf 8560235103986494619698) (lf 4630618117)) (node (lf 15772016811) (lf 927843788759089210) (lf 15772016811) (lf 15772016811)) (node (lf 999912930287337614) (lf 123159932829786) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16040943823) (lf 14966997074) (lf 16040943823) (lf 16040943823))) (node (node (lf 112709673787531) (lf 3293533) (lf 127556503011396) (lf 112709673787531)) (node (lf 101717107957927) (lf 7379400270195359711248) (lf 101717107957927) (lf 101717107957927)) (node (lf 104575551798932480008470554) (lf 7527172404258653405242) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 8121147479) (lf 9002893888271801679880) (lf 8121147479) (lf 8121147479))) (node (node (lf 3691175955) (lf 112163272884259) (lf 3691175955) (lf 3691175955)) (node (lf 96718788228421268288241696) (lf 864790094971142172) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1843297) (lf 1117015860944044116) (lf 1843297) (lf 1843297)) (node (lf 68727329366109) (lf 127550328635412) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1319055) (lf 13423108168) (lf 1319055) (lf 1319055)) (node (lf 13490512069) (lf 16107602032) (lf 13490512069) (lf 13490512069)) (node (lf 1908841) (lf 127556167467044) (lf 1908841) (lf 1908841)) (node (lf 3285391) (lf 14764703780) (lf 3285391) (lf 3285391)))) (node (node (node (lf 11208302727) (lf 3522881) (lf 111063023042616) (lf 11208302727)) (node (lf 16040452263) (lf 109964249694280) (lf 16040452263) (lf 16040452263)) (node (lf 133605361344659) (lf 837769598329110582) (lf 133605361344659) (lf 133605361344659)) (node (lf 140753663541480) (lf 1099000918718709842) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 3154255887) (lf 3178857) (lf 120959567364166) (lf 3154255887)) (node (lf 106115288719541) (lf 117657408552976) (lf 106115288719541) (lf 106115288719541)) (node (lf 1810525) (lf 963875879145603136) (lf 1810525) (lf 1810525)) (node (lf 66528440393833) (lf 9395535884) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 12416458889) (lf 927848735286345744) (lf 12416458889) (lf 12416458889)) (node (lf 46734412161093) (lf 7527172387765978988572) (lf 46734412161093) (lf 46734412161093)) (node (lf 1892581) (lf 860280996443275272) (lf 1892581) (lf 1892581)) (node (lf 1056887) (lf 1098993765584617492) (lf 1056887) (lf 1056887))) (node (node (lf 4362346513) (lf 15033172003) (lf 4362346513) (lf 4362346513)) (node (lf 50033081278475) (lf 117660227125306) (lf 50033081278475) (lf 50033081278475)) (node (lf 132506789388489) (lf 990896932791222314) (lf 132506789388489) (lf 132506789388489)) (node (lf 3375377) (lf 828753594928267302) (lf 3375377) (lf 3375377)))) (node (node (node (lf 9731907719) (lf 3195211) (lf 107759387836476) (lf 9731907719)) (node (lf 63225610002451) (lf 981897981551394894) (lf 63225610002451) (lf 63225610002451)) (node (lf 12544308438262509879364) (lf 1080969475765698624) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 16577880243) (lf 765686706262540296) (lf 16577880243) (lf 16577880243))) (node (node (lf 9346855575561) (lf 3539313) (lf 120960372670546) (lf 9346855575561)) (node (lf 67623924883483) (lf 7084387473004291375120) (lf 67623924883483) (lf 67623924883483)) (node (lf 68725987057693) (lf 1080973869248577608) (lf 68725987057693) (lf 68725987057693)) (node (lf 16712114409) (lf 882782500026875916) (lf 16712114409) (lf 16712114409))) (node (node (lf 12550627475) (lf 864780749122306076) (lf 12550627475) (lf 12550627475)) (node (lf 56630687899719) (lf 1116978477548601372) (lf 56630687899719) (lf 56630687899719)) (node (lf 7315726437) (lf 882810539720867852) (lf 7315726437) (lf 7315726437)) (node (lf 2023647) (lf 882803388063301668) (lf 2023647) (lf 2023647))) (node (node (lf 352291) (lf 918841538044854318) (lf 352291) (lf 352291)) (node (lf 51132458688581) (lf 112163608428616) (lf 51132458688581) (lf 51132458688581)) (node (lf 16040943819) (lf 105015709368376) (lf 16040943819) (lf 16040943819)) (node (lf 3359007) (lf 11140956198) (lf 3359007) (lf 3359007)))))))
set_option maxRecDepth 524288 in
private def p37673 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3e9e78f8fa51e3211bc7d345498a5e15221bbc04906ed495e29d8537096549562d885eaa4a718e431b857aa4a30cd40a582caa49f077427c924d8a5e1e542a2924b8dce49264648913922a244a923c52f03ba13e42a2524592ea26ec4f189b3062e48f2921c5b10bcd49067b190d108e6445a91fc76d0eea1d42850c34d008604dc902836488cb1a14232500182f203040d04ff38f421d4a795cf2b200211cc7f94f419e824284239908088cb04b42324ef58f42469c914857a9dab3bd476a84731de148f6297879d0a8a46b41a0523b82de112425f523986b2181c2bd437980960de2188c333062148de0dd81c502cd48d62538460904f214c4135233838607440b35231a44e48be0f281c5034948b602f822aa45714e429d8460a45316e42da8786850b0804142522783ca059a912c47321393f1e39483109e3f3f1c78e846b1e3d3f1e23c84731f8d469e3d091a686931e941a4522386b61192910c5a100ae174490fc07b11c61f4646187d0a43b052c168521b840616c41135219866207bc1a4521781be09522d3c5a70cd60ae42ae821f0f8a2372189c33306254856199872906253c560bd81a69e0b160c2e846458c8a19042bd4eff83fe023411c4ef99df23bfc77e84011e293bfe77c8f0507fe3bfa783c3b50b060d92782c4051df33c1c782840b1df1433e3c68748880f101c20190cea42700fc907521183fe024c11c520f8b120d9a435c8c310d5483608f804108ea45a4905c7ef026d482646187f0a40f197432d8786a40b21b43f9c8530fe520a62b4856b0e691f262dd87c890430cc43d881f7069120663d8854e8fcb1e943ab413f83c21e64297862b065e037c17a88c5119624b447d87ff105224ac3f288f92406095408381090caa195c11785a300aa023401985f90afe08e44128821118624343e088d7103200442ae821f027e1b0c0dc876902d21c3c18952038c560cbc06f8252a4031e4419f45478a5e1e642a351ff86c6184c2e751fd8b0e47ee01b820ca3f3161c3a0861ea3ef162c2fc81ff011a461c11b91f5a2a620228f9d1cf0f3e1e1a383c6f90e0e1e1a8f8c093046d20ce48e8832a3df07b48f6c0ef022947ae8f590c10b1a44428f5c5870b12430a8f4c12d08d10aee19682baa3cf00e41b191e580ee478e3e68864a3570ca48d551e180720d8a114c20300d6097c11451df857e1f228eec09b07e9476e0be817907e9476629d913b005e05dc0ea51d7925a20a28eac1c103a604528e9c52f0a8e065c8e8c8c70fef24943fb51cf8e4a1c8c2bd51cd8bfe19228e5c2030451472604d83f68f93080c3e451c7a38a43048db90b0a38b471420184011e1d4716878840f1e05470e75c8ecb08023b0a8e0c331069146fe2c987010bcd46f60d98106a3771c9c28c8756a37305bc26151b78812100477d44418a7a03e422051b581360fe28d9c5190eb146c68d890c1081a3c3a8d8c40b08223bea8d7cf0b2212103c85e51ad90ba233646788cca357078c1a151a986661cc48d3c6370f0d469629c83330e661e1a8d1c685025a0a720d5c6750af61b2c35941a9835206ec0d5518b8aba462c30f51a188fa047409c420f8b0a083a8cfc5a900b20e2a8cec1ed0229466e106807980f2466640587cd923e1f328cbc05700f546563948786a32723ac40651918e7e104430f518f8f6e218a8c6c61b0aba462e473891d11a5462639f847b0d35082e0fd820aa30f07ec01e8210a30b17dc30d51838bf2186a8c0c7410aa545fe1b1917d8c3e45ee43388eb921a23aa8bcc7410d3545de36c8157059d21f643e891d10c545d600e8015011145ce43e891d101145c62c6804308fa0d9a8b7c5770ac60de62108378a2db1a0c399829ea2d711d408f8138a2d3163c108516783ba06e42a287ff125a23128b2c3530cca047c22c516382721fbe40786fb91e61fba379c6f30df61e1a8b0c04b06e9457e0c884110175457639384d8a2b31bdc38287868c430d648ac461d8b620b14033822a8aa718842a9861ca2b717dc202861ea2b3181c05283f6a2a3155c2e744418c8e11023adc53d0c8e11121b9c35506e51d663ac876b0eb50016002800122a1452e0a582e102cd207629e84408f8b1f1440e481b903621d64618874903f452c40f51578ed2195c495892d11e9455648e887c90df0d541bc47b78f6e21ba8a3c355228d3dde2fc85f71eed454e48e881ea01305340ea48478f8a211a44cc5f90bee40223dfc7bf113123862d083888f771eec47048398f7e20e2438c7bb10e145462fb83e49eeb091c7ba483586aa0dda40bc817123e20d28a7c61f229b21f48a5c91d11cd452648f8816a28f165c1bc51458f261baa40ac91d102920de41b9143921a20828a0c10b227f232c89ec8fb0fc944ee0a88155005d44e60a9814f005d44de0a48147005d44d6393817d09b144ce06f81088f9301ac115434186520d023e3c62b0f3214c406f81e10a8e231446587c90f8e22b43f288f90986041c20486548d6f027412c82448d631adc2b186b0a26306f40e281a6a11f05e40be83f8a0eb0d641aa9131211e103c83a51318812100c83f512f837e071c0d3420d83f60832896c7730ed60904189512b94e244a62248a6ea24f018c03381d4a247012c8915125a24a449c01980371da5449e8928e6d007a3992892c035007601047335123883a0de2890c1e3067d) (ReplayFast.packedGroup 6 0x153a956d29f0a914aae0f5854ea553017404452a782de1c54952c44909814a8e2878460a5434a4c94fc8cd11f94a762d8922c8ff344f43fc529b8f7e21a294cc71509814a5e46488a709194a5648388c6a5074a4493fd13f021149961b1926390d62012413c827100d4976215842507d2149a91dc8d91189017602d805d03a945068a09290a46b06e446e5221820e19543f488fea43b18ec22152178b1a49fa909c63b0cbd483e0708108a41b1e3c27f9292a403213446851ff825a1a1414f51f18e92161c3a5413f866604fa8f3c57f23fd3bd61018ef484cb0cdc13251e186b648d28b3c52f22cd45fe1a6917e8f8f138c3e351d38d7e498a8dcc3352439169e0fe85a6a35f0ecc91051a783ba474a8d0c34d23cd466e01b919aa32314c491d45458f2a15128afc03b22bd46262c39188a2d3163c8bc51338b0e4642890d1b1235d3c1e1999282926f14e493249358a624972203c409080d24ce2079212926300e4783492f8e4a469a496c32f242d206629b8818924b0ca4900492383f6483248fc34d241d24761a691e0922b17f48f8490d8a6246e2470c34f11c123ee0209168919f163c106420f83f6083a461c04323410a0e1008282841307ec104434386520d0a129c32f04a508d60ff8234847307fc11c423783fe08da45ac1df22650e161a7838487170d3c1c542bd865a0af210fc1fd043d086e0fe821a843b07f410e4255865e09521f2c35107c909461978250846707fc119428784020a1a430c32922410cfe194833e867b0ca419e433b86520cea1b1c34d06c50d861a6836086cf0d341b3445786a6115a1c3c34f070d0e261a78388871b0d3c1c6445386a6114a22ac35308a912fe29884be898714c426144338a6a10ca25ec53109792006430880090bf218442f484d90c22132420c861108120c643088308fd321843f441b9919e06e23fdc8cf0ff5223e467888e90a7233c45a47e7919e1f9a008c8530021204e42988128fbb214c3ee47d390a61f4a41ec85310791f0646187c0917f230c45f47db91861f6a44dc8c3113523e647d88f8911b23ec446487b91f621ea416c8fb105919ce48a86729143245445048a7922a229a43cc91510f1241e4928922915f2494457489f924a227a442c9251109212e492884a91b324b446c47c3925a1f0a456c92d1159228e49688a2910f24b44434849925a2122479c8f3120d22f647988bc90a323cc428484591e6211245dc90d117522064868880909f243442747d7921a1f5a421c91f1085234e48e88d28f6b24743da4893923a224a3b4c9330ed124ae49b8768920324bc3b448dd926a1da246dc9310ed1236649587688ce72404339455d91b2157246bc8d70ab9235646a855c91a7234c2ae480791ba1572402c8db0ab906e640281b89007200c0dc4801900e06e23ffc80103711f0e3ff81b880231f0c00847c18f8200423dec7bd00211ee63dc80108f6b1ed4008421183f6161c108430186560c02181c32b0605131629884c4898314c4260448b8a66122a246c5330919123e299848e886314d421844358a6a10d21f1c35107c50f9e1a883e687c30d441f0445986a61162949c52f0a89150629785408a8714bc2a1512d83c644b292cc33324b10dde1aa8376a2bb14e48ae434986620d22916c20324590de61aa8378a473081491c4fc786663f1a90cc2eb2431477e2dd91dea52307842a351ab8f3a46aa908c5fd2421476e1ac91daa3bb0d648ee51e98d0a47a28dac359236945c61a69170a51f162c8c3516d840e45b28e4c3592391467e1a7919ea2df012c8b7516186aa458289ac5192269099e19b8266888b14f4222512386b2448a1bac35506e9135629c84d486e30d541b843fb86b20fea1fac35907e90fce1ac83f2887f14f421f443d8a7a10f2221c53d08850b3619a82cc85a30cd416842d3866a0b4a230c35b08c10c561998314861f0ccc187430d86660c32115c2030455089e1018226845b080c11646b7840a1ada14cc20705310a76103829c88d30d6c234446386b6118a112c20304490ea61ab83a8893b14ec24e42cb866a0b2a167c335059d0a8610382a08537081c14d429f840e0a7a122c20504890eae1ab83aa874f0d5c1d343a386ae0e8a1d2c35707490fde1ac83f687f30d641fc446786b6119a26ec53909b9136629c84d889af14e426b44db8a72136a847c359211d153e29b854ea4e70d5c939526d85d249b2915c35b2455468e10391a2a2ef0cd48bb461d84061872946c063239508a62dd8228a517010c1b2528982724a1e9028364a50b047c85046af8ad61aba454c8cf115120fe48a883ea50708ec186528182f6068293fc69924fb0d9493dc86b12113cae08e90a09e4b3c9479547f191861fc409d5279834205f42915277a412242293ac5b90b621c32132c78704ca0752939c06b0b760eaa938c2070e521c8c15040f181ea03c40174365869a0d92937c56d0046472a936c3350d9e052c167512d8a5e1e742a24ff1830644b2794c31724d51d5639385190ea911961ad84649e4b3c94794847d1fe13c9623a84711e4949ae27c925ea4d305b40cc526788ea4312863c47d08ea431a932c18501d20752931c7950a66497422488ad115e24b449288c5114a15140d6848ca4c3077446881990ffb21843fe525f83c648f292ec1750e421124260525b83da059a92cc729061d)) (q (ReplayFast.packedGroup 6 0x7406b5467a6160d9aa32c08f10221f6c05c43858b420e12a31c4c723695186248945f80c20ea2a2ec08f0171332618b831d1991516e1e585eca8b3165c1bc5457901e23cc34a54558cf21ab2a29c041026d51461e5944f8b2a0dc2a26c333066a512e0968685054151261e7837580920dd2a23c59507964582a22c04b10dd510e4758618a8832cfc05a543f8002000c11c8837050d50f6333811d283a0b5ca1dc13724ee1a62639c31718e550e69a280b8a86f023405c54358e6e1ad2a19c5f91dfd2cfe3eb880c967b2cfc59e8319169950c609b87ef041d50be1d985a100ae0e2aa16c59706ed50ae020941aa8530ebc2d08f04a84f12441e294258b5e0ea2a11c59728430f341bb541f91e6203aa0ec2851076482409b5413879e504aa0dc1370df6203c10654198cce1a62a0bc699282b242c409820ca82716541bb529788f211cc94b912ca82344fc9ee540f866a0cdca06c05f0449502e3158654a8130cac38b88d8a74306fc0e393a0a80f31d418c8c68a80b1e6c978c1df25e1117622e849c8cff1a0c33f474b8e2e1d2a149c293025e19e4155540380820822a00c7ad255d4ffe35f86e6a7fb1fac09b533781ce4cda9fdc09f012a10929d2c1e101c24e942a453f9806e163c9fbc07b27eb466410653f3830e1ccc26c539f8f1e4e7a9f8c0e901d600ba9f7c08300fe00ba9b9c7a326e54fb69628342a7d705b438b83009033146c9f541f783ee20629f5c7a30ead4fa636b82d2a7cf1e3c2729292a7cb138c9f1c3d721d94f863ce93dca7bf07849b253dd83c2152215ec6c7028a0af29edc4ff03354f664098806a7af13fc61a46519192232c48988f90dde1d9c32853d5a27200bc14582cea7a71b0415e53d18b9631129e7c5cb189d4f360ab849ca7971afc37550f99df2101c85a840f21f14f26095812703a94f1e27d84fd09c62e1a9e2c4fb09fa13d45c053c385d6059a9e0c71509d6433a9dfc33302f607529dec17b06254eee32393b981f2110a9c8c14527214ede18193b59096215a9c4d38906c54b0e0f192c2a7671c84977536182f63f1a9a6c1d90f1a02c49b045ef91b24d322f6c5ed0abe17ba8dec1d90fce1fec8de53b1a27e041a9d7c17b26a54eb611d8312a7571efc22c48039006041a9d3d3a703020a629d4c055043d4e9e8d193a7053548360ee920ca74f1a0c26c516d8eea45b416753a588664e8e44688caa74303540d0539fa5264a543a4539d81c2037c62e539b86b60d6426b539982f606929c8c6c705754c461f4939091174c444455397828a1b1c91a5395853e0b3a9c9c18103a94e463b5876f09b6071c40e482b909620aa9c7c16f09814e360e384daa71705c418053898ba221963dd8864a70f1dec3ab538583d64c5a99ac33326694e0e0248372a5ab1c9c96a53818f5a4b329bfc18706214df616a8166a6f715842b886b2a6ab09049aa5379914e23229bbcf57222211f423a90c12206012c8b78373093e11829bac5930d654dce28d854ea6e308bc124536f82fa4da29b6c8af118d4dae0f5851d262d4da60f281a6a6cf0d040cd87fb10b94b4e3d192d2a6cb038408353638c9609e2984d30906c94d863099220a5571e8c955535f87aa11029aec06f07a54d6e0bb81a0a6b3053424e535784424d5614a802ea6a708ec90a531982da4c629a8c17702f200ba98cc31b26314d3e0be81a6900744f44014889915e22229a6c8f50ca94d2e0bd9214a693165c35947c782ea1c843e353478eda1dd43ab53458fba23c278ac0d51e2a069c3ab817926871c949a0c24504914cfe3d1933d8e521d5a99dc6d10f0d4ce61eb93378c6a10ca99ac72d062219fe33f8786a66718d412953318ba24cbe3dd880aa65b199c469532b90ba23342a45329807e02e2993c60504894c963988312a6471c9c2888756a6431ed4404820ca443037c3159220a63f05b418b819aa5cb0c74972419983b2483418d8198a63b037c083531b8f1e4a4a97dc31d25f54c6638b8302a62f1eb42a7531586be42c2989c5971069402629d900890f721ec4655311914e123a956d2ad0ca94c3e0258372a61b1e8c28d92ae836706cc978530b841a4c26409886ca60f44fc2a45305839a059a981c72107ae130a980c23f0c114bfe89c82d0a5fb039c21a52fb83b613fc91e52f98e661372362c0c7017a00ba319c6c7028a123a0ccc71702da0cac27f878f03ba14bc46288c710921fdc4838303060206640cd874b0e9247c404685f90cce0474058861b11ce454c41988d3046e0a14362863311b14bde0a582cea57b18a495e52f581c210d41d98656a5e7037c978c341258a041a493c6130f1a141c0b7871507ae1d2c49384c28ff3066c3fc8106a5df05d426152ed8b624bae02f91caa37b46f40cd52e98c7a197a973c5b123954b963c88340a5c705f426d52e18c5210ca96fc47521754b762dd83a8a5b7071c08a52d982de13cc96bc7150985249e4298926a5ab0fa426d52d38a364b32968c58b251e4b3e8c9861ea59b07c42a752c183ba4b02965c3e908811d860c3873309b519661c7843e8ca719643b08652a593077494952c783b61e6c1a052c58fce2172955c51f25554b0e3ce8340a5834a448e8819aa57f233441752bd81c210ca95dc5930bd54ae647c8656a56f033421552b583364ace8e89292a56318a41be843491ff217c47f52af83ea) (q (ReplayFast.packedGroup 6 0x9146c5808b0b961ed410a8c5684fb04741a68335066e0cc417b8d7b28e60c9c6c687f106322ce413e8b4e864f0bdca39831b0fe2363213ec27d064d1fc620085f70c3d0c9e13f81fd06660cdc193466b823a0d3459d831f0fe20bdc3358d7a8fe30ccc5d6466b84fe07f41998337066209f418b8c51064f085c10a88070f6a17c40458244863f047409840999b72358c04c8d990082379c6ab8e1d0b1608344048811101e20348a98833241223ac6e9823390a2047417b8c5f023a09fc19382f70bf208d411c828706420c8c1418619049e0934048866b0cde1e6c0c682b72469026604c82a51bda01142c8820d101a23ac4078851101220cc8a988130fe208cc1238d9484670bdc18f82350466156c262c00b050d0c7e17b834d1b5617e418f823900160a0a18fc27f042e0ae415b824d049e0bdc6aa81fd064e17e411c8807012219bc18f861906420c8c3cd81db24690c7e17b8c61063e1e4413f821705720adc126824f05ee48446ce8d5503fa0ccc19385f90e8a1cec11c88071b522374048867110a606e46d284c503be131c5aa80c91605318619983311c311fc60228591041a203c428881124122024419915304fe0ccc08e949705ee0a0c143855b046a08e4126809105de1fc45f48c5f86660cc470c81308fe30b5439b8323031a3564a504099866602643f88d9718d60bdc6d647f18b220114199833118d631e418b820d0fe2204204ccded0b22011413f8333066a0cc4a528dad023a11cc23e847901320acc62f8c61041a0c5c6e8c811241204c204cc591008a374404c820d101a23ac6eb40999cc637fc72d8de30cf21c0ca5580989baf17dc20094a89ba33744a4480991c7237d42b085710e061aca6e8cde51bba37446ef8dd70cf2518c38194ab8ac21acaa54c61f0e6e091c6f28dd1286b1c0c3584dad8b2201146ca9489013236746d585f10ac215c4200820d101a23ac8fc861f286a36b2a52c3332949529e42f891aa94b0bdc5d65463883e518a41ec287107a201aa51c7970dd6246c42f8342a94309fc19382b703722174199833117ae2f9ca4fc797068552762638e0708cd526e205891ea89b131c1fa541f8ac215c43564b3b86660cd41988c5f18c20c5c59d541d896e116271dc11d0086507265ec31b1979358e6b18db89bd3205410e4d639ac616442c58e1c9ac7358c6f48d9e9c0311cc08f8e009bd351346f484731c7538862b585630bd5381e00b802501ad37a60228e071bd2506a703c333066a381c33082a1022e3802703c045289a248c7038e5b22d2507c1084e19863a2f5a700c045283537a608b8de89ac735fc6cc8d631c01385e23a811f2415358e07e804104fe083440887d11c1604446b14e0b80aa01d2700ce1d1c020104a268e1706660cd410688091022203c4069153241223cc47591791c4219ec1508017004a526c0c5819301ae38641fe841f1c1652746e9c2471ba552762fc861f06364842a4dc11f026145e623a866522f102661998337013152663728698a92f091c6ec5495866e0cc413c5493a8f650daa47c20b2903464c30d4dc78766465a13fc27f1b8e1e143b994810cbe0cdc1989477819a09e2a1fc2f7287d51ce6bd94891b0550a62d085ce9b8f371ca40940f0f0a1dcc19b833123aa479632f8278904b20943ed94369cc30cdc19891d504f139768cc94029c6b19e49114e2b823e04da711c74528d509fe6e3946f04fd386e2b882449bd3047c1998335289a0a8433d8e5c9bc300e48f283649b7f00e41b1886d1b671f4c03d427fa8ee09fc6df85850b0636ca6dfce1b0b2236fa13fd47704fe371a6d8c7bb0b9935de4728d759026082a6b9c4c708c135c623e8f2a9ac301146b0820c9ad301049fb4d65a65e17326b0c80b0f7650a26afd309041932ce1998335066e3584112427f86660cd419b827f1c9232cc6af8d61803e0a842b582269abf0cd419b8224996751cc19a83371bce37a46d88225008a017c6b0948f041909fea398cb31c3638ac6df8e61281e35d41d8827f1b16103c48e886d1ab7204c947427fa8e638ac1d88057008a0cd419b8d5b1c6a089c19983370ad2166c13f8de1013302641224d5ba8e61e140e98335066e089c2b48443239132ce7118cb31ab6503c6b14d5b9ab6503c6bb4d5b9abe35a4a448d650bf2356a6b2cd5f1ad2524c3388d649ad3503c6b44d65808a51cc19a8337044a089ca079495003a15a46b28d710f6e0fe41d78863098e0d8c2058d72a927357c1a69493040223544389495a8e60cd419b8225044e503c027801d0ad235946b483f7075e10b44705493a8e60cd419b859b0b4208b402f8d649abf10040229473041a20444358363075e503c6b24d5ba81e357a659ce23281e356a13fc5f9069a080419983350802024c1b1886311a61ed4140827f1965388ea498e22a6174c2c1b14e23a8e6388aa49d4911b71523e01c948ea92300dc106948f8766015ca46c8110fa201eaa45c0570f9601eaa44c333066e521e30380a5048951de6e38335066e51dc2af8226a90b507c8c454838bf2234aa40d46f1b8d51fe2fe83e4a8fb005c437547b9c8606446cf5477a8ee371a998c5852662083aa18c11d286151e644d8810a8ef0cd419b886f00260892a3ac7c1102151ce19a833728e316ec035822ca8df0cd419b921aa8db0104a18546b8b1608348c9915aa8d3) (ReplayFast.packedGroup 6 0x36566ca887590ea20426e6c035232d37163a985269b8700dc1074dc1857e0bca3f7c7ef28a5364e6c98e269b5f37441064d938a7a14ec9398dca8d3311d434c4d67808e04440444d5f857e0a7400f8d8a9abb16842d18d6702ca35746d185a10b4637046e7859b1abe370c6e68dc51ace15442ac853b0a7200d46d7820d1012204441992091c5204dc6c98f1708c504de08f8475026d373629d853d077e0e8a6e0c5a11abe370c6b38703299e495a6afc5a10b46368c6af847d08e637346e74d5f9b4616842d185510a7614f46da8d5f24e63cac6e08df5250a364a6afcda3008615446b385a10b46357c6e78db506ca218c41985590b3637147148f2b1bd619ec151829d1e2f007c1154e2985620afc6f5811d0509357e6d180431b5e15446af85510ab21714a0b4dcd9c32364a3f6c7cd0fd9185e47586169b2714ec29e8dcd24e638a26b3d2331ace37d42d08f171c52364ca6994d1023e154409b86fb101e08346d754d38b42168c23984751b86508c6e754d1808236ba6b3c1d10efe0b3c2d085a30b3648cc78b922d1b89357629d853d1ace49cc6ae54cf877e389aa66c0372919532e40a87ca9b5f14ec29e8daea99301549fb54c7857e0a6aa62c04b106945060f09140a90707fc2bf9482a987048ca60c671107952fe27984ff1a7152f601991aea977199434c54b980aa466aa5bc0a7049152d60c5920aa967062c29354b18b46015410e54af8d8223626dac3b5075e389c78b8d6e9b5f168c2d08daf24e636d2a56c3ad24ad366e0f1879d068646b489644518f6a11444694d938a7614f42d185a11b2649cc6cd530796d2139c6864f178a7614f478b4e2d81c238260f093070211370e29d853d0b4616846e192731c11373e29d853d1b9e49cc71654aba53e1952a54c2f724215296373891311b537fe29b81c3039614e46ff438980b216a41c454a18cca3ee48b55497a4921bbaa3cc8a70ffd51ce3bc87710a6e14e421087530a454eae08f93aaa8cf17dc20284b707c136ce6d98806a837100c1b353cd802e118a69dc5370a722e0469d84e71a814d9e17291c0a5bb14e429e92db814a181c1fd52b98cf60a7a93bc41b23d139e601d811f06a611cc73c8932a4171cdc29351e98a7214f41fa83f3002a15844374df58a7614e46fa5195803a0fea8b1c04528cd453e20683669f7349dc34d4faf81ce4cca78bc3c71bd93b860ee8edb9cb64a4a73cd205026539be3eb87ce9cd31e6c31481df1ccb38ac1a14e638f324a4472dd29f0cad38e63cd833c9c574ae442d4e1da7ea01f270cc679245537fe0d085249beb0d6c8f44ded80c20e920d9c507016207643c6831d03664d9a5bdc4e516f5379e39981870625379603592dc9bc714bc27b86910a8a49243754ddf8f424652432c8650b9d37769e492229baf06ec96d4dd380b208726e3c5af074d36b609c845911261faa41dc89b10750dbe024836f1ce535fe3be865e88af115c004838a86df01246bf836e9b531c9c26a4da5a2c608326abc1fb11f5238630383f886df0124766436d809601242cb836f06da16544708013002a00c46ab8da51b5136ae12b91ca9b5311d47884da5802600540188d5708ea3f1400980150062355c018857d041a2044904811f08ea00c4098818f2135355e7aa8d571ce5358e0b1815d03a9355e2be8ed91aae3d642b0857d0abe3c6c6b18f4e9b3b148c0be852c9b33148c2968d9782fa13726b1c3f907ee083440487b7085a365423686651e9a083429c880f11e60ea421c8d9f1ea6133c24c81d50a9a358c0f2852c9ac71cdc0b186950dca3cc26abcf571e3610242fb808f041a2024408880d22aa1f6c47583e70172187c25a84eb03161cdc2958f529aab002403d48e1806200540098d551aae358c76c8f570ac215f42af8f1b1eb2083440688eb101207ec1a9866511c23d3c2fb840911a6186c2e18cee91c31994106880911261edc1fc83f7096a10b422c84530012121c1d488e11e99356604785f71ab1358e73c8e6d1cf63994332928f101e23cc8b48e6e9aaf00c400a80131ac6355c6bfc9231d15355e08f857d1aae506c2b0855f1afd36562d083b300ae0e226bfce2b0fd6224c6bf4d8da2f2063c484920922d535fe332811f08ae116424384b507520fe409b87ed0f9a35fc6e38fb89aff35fc1d98fb09aff33bc8cb84091f5d355e08f941b1dc2355c6bf4d8b857e08aa6bfc90b22f23b6a6abc11f1aad35f639487529af7168c9d44d798b420ecc2e84d638afa3f1408f80312835356620483e491c30ecc4704cff8c2633fa6aacf551ab2447c7ea8f17023e00c46aa4d5383f6354a6acc9231f81227644e8d578fe604da6aad20b251d354ea3c88fa98c3103c1b14c5f8eea1db462bc6ab0ea5314636c93cc96ab00741fb4b4f811e17dc204914f07c9213e1068323109e203259dc03d006e39a241cc24103060c32335c123050e19ac106482380820bdc08e82391046454c41c8809050e15541064b398b222c0e022820c8cd720cc404432788023632141c1db26cd09f60ed879b26cd08ce091867108b102667018db91ac607040e480991afe35f46bc81a1008a164410688091022203c4068813241221ac475866b054a0ab413e8d8d1066047414386610ab60a0c8a9834d1aa609fc0fe8333066e08cc6bd947308021fc41b1861b0e6e1c0c35685610b26)))) (q (q (ReplayFast.packedGroup 6 0x10048d055f98b163872afbc50709e6348a638c6bf12492d2e5a5831718e157362b695ccabeb17fc1fb55f38d824dfaaf8c7850f0657be04b809503a957b6009801501f557ae03283a6aaf71afc1be957b091d57a627e8c12abcf0f4c25383aaabcb4a7cabe55e385123f1caf0c1c5059d54d6297953529c54f6e27d84e519314ace27f92b327b5577e0f0954aabbb54bc37655db840e0b4aaecc88f10b957561be95d50a91575e2d585e8abab4e8c97e55d380420e9a7dbc2e11f6d57466f38524924b076c18e8925294e56eaae7c51f0ead57062b585710c914dfe29a93030e425702148c29126fd541e16782cd02a6472a3ffd5070ffd57362b98648ab9705ecae4c2890621571e101820705995716a0487170636570e4908748ab8322bc48055bf8b56179a2f2c5ab0bc901e601b80791b85537632194dcab7b0a4418855bb8f161a44375415782ae314434282d2902f205c14355b9840e0d6c342857a9f6f0a3497b475f8e4205d426046f19f6e0ec47d4443581c210d2376c6f10ebe1bb2adbc17d08cd56b63c795acab6b0c6438b95b38d221d22ad8c0fb03a956be28a84daab5b13ec2a0553b8f2a54eaad5c44709b956a691184dcab4f4c0c4449338ab4b039c21ac1450869568e3488bb6886b0df43638434ab43419482d83af209d567e280841986be1062971c51925c556763ca8548ab370a248bb5599a0320ed4805559782ae0b4aacac14509194986930929285cf0b9c38655938f2a312aac8cf0d0dca3c42ac7ce6b1e1a0ed477d558d80c210fa445c78f09ee4a4a21ac88b0869562eac18fc0ab1313fc18e9538ab0f0f5c8755585a0220ebc80554f1a9e2430aac1d4f31f451f361448fc68f731f343dc558189b613540c09222aaff1e642a4557d8f321502abdc1b508693e861da83b31f4155e67458fa3076a3f02abbc5a1266155d60228366aacb55947654e1d806e3872ab9c12903a93bfe8a98efeaae31ce446c556f8ace1594a29556d8b520e32ab5c18702fe119aab4c15705a137a66f48808aacf3b2c88683b321c540562389014a61701149855443a8862032ab2d0c10762438a081d13f0205374e2d48dd2aac7076c18e8924aac34f24233468d8d1a234aaafc03d016e557659f820caab71c2c2f65173a2e60f9a62bc7770ede315aa83c83f2a0d556623e9162aaaf2fe416b8bd0aaab0bc42f6555388420dcaaa8c795292d553e28a8750aa9b061c18a51e380d6472a03ed1e300f9552e3608de2893301a424c83a8aa933d247608f64aa8f10048bf5545911e2462aa1c401123955068bd891e9d131004744553783c654daa9fc4a3074521ee43d8548aa7b00d4742553b83ba525aa9cd12d235a2182a9bc79d26562182a9ac7212475525ea4b854881771b0437740b78176000405b5533879201846e35249a4921522a98c41f239154be48988f6aa5b049414e552b83ce0682a94c061074d549e333811d050d21964328362aa4b173434488d2aa47064c59a55218272547e00580b8aa3b04748fa551b921e1baa6c5c5630abe0afc6c5801f054154660bb812ea7eb00dc9fa54c386a6530aa50c4752941523e2c5948e8cd719c43354ddd9c3237729abc20726ad45fe2c4917ea9331604a4c54eda9da42faa0ec4e12839378e3c58de29b1b161c6c65431808250c26b0c5831ac14f6e0ee93daa5e7077c97954eb825253aaa71c1dd29c553660f094d8a2c716448b1541789ce505aa8bc0410419506e01f941a9c5311bc7144f2b8b063caa6efc3331bbd453e01f914e8fe316243f853c383de4f0a99cc0e726714c0e0ba9302a63b077c98e523d83c248f2953c4ed254d464627691908a8b14bc2a24a5b8b22296a59dc04516751176368845ca7d70c6c9f548198e522062972c1db25c94b5628a92d492670d344994931869a24c248ac1ff122921863ce8860a4331e9490c51358a7244d252dc04506c529462d085a31fe9266652d951714a20c5c4cc551786320c744bd4a5b946e296c18d897eaa2b164423c9162aa2702342fc8236aa23131c1fc4b038b062c0aa87c5930dfe0f4492a550d8b5616b43c3550b8cf60a8c3594dab8b6236aaa24c595289154262ca9160aa0f1b0415d55058476379aa81c5132709540694993a3086953fe0be84d8a9fb15b42b285e4a9f701a41d254f98bfe0feaa7bc51708cd53d62d983a69ec301940ea443181c210c2760c47708fa3d8275aceb51d8253b41d990be9d833b0475c4eb5a9ea3b0475a54f5a9da42baa79c3af1f6153c687283af221d53be2d1821ca9db0ed41d890e09d833b241d78ec0a7eb4fd403a54eb83960724a74c67f053d539e29e80ef03a9539610183570b76473aa71c4e72525225e45d8896a9c30c5c5a44b45862e2d12a6fc607014a148428c83f8a5eb18a4070885d10b61f9c44788f925ea0422a6ec63f0af5536e28783e92622153c0dd81bf09b61ddc40e54d981be4ec494854d781c218a421a54d58cf61ab2a69c0a3099e0fe2a68c76f0eee1d429c9c1ed126e4fbc29c9392a99f1ca41448311038a0b2aa3ec1e9238151ce3148e62a8a744dc0b3541782de505aa0ec93526da150aa0bc1dd03354c7e0ed931ea4e71e549e5523388c6158ca3e51f58cce0a12795c3af25153c5e2cb94449c53047ca0e4deb85460a726d2c0411b49373ea2c947291f707ec47d91f51229) (q (ReplayFast.packedGroup 6 0x219e1b385091176219a791d11908e63d9278ecf1d2cfe3c8a78ec47108fa3c728ccc043008a3c6a850c58d008611f493e869ca0570444015500da20243741d98ec49fdb0b5c5e64fe383ea47b248ac16f02da2f82413c799295655f22dac5b5044d17f62fe882712293f6e3cc92a10ca93f2e5e28317163d00ae0158fcb2cb53f665f58c0d05ae2f2247fc8ff2c9d3f2e015824904d61dbc3bb8753054600acb218dd71f8e07b495a4fa5851249627cfd0df220e3b1c7ba8fbe9f2f0b841504f7fa0562fe27bdcbeb1b3630227bac5850766015c8cd4f71983a2fb416b8bca9ed72fb46cd8c189d7b375ca954eb797ee2f3c16b8c469d37078c0ee8b2291ff23fcb264e97812651fa741c4e1165907ce0f983489d0344dc92d4e7da3320822738cb390b22011498448998b1a4a12015c275005508a67978f3708e23cca015c2290ede1ddc3ab8c572d1a1a9cadf80c7019a21bc35180c9017a09c401583ad01fa1e140868113048e09ac1e995cd0b66129c2568ddd0a4a595444c953f28a522663b787770eae1cdc3c28783054605740ea84cf113239f4b318fa303f25a147388e8d1cda39fe08f8473214139f644c86490be23a5cafd96851d0639f47488e8d1d0239fc0fe85a329853a5e7cb8f6b201a3eac7ba8fa51efe07f42d1857f298539c601c8fbb069a39c47bb95469ce33dec7cf8fd31f963c847b88f8d0bfa047c2d182f7298122668698fd91132470c98548999ce23af47558eb71d363a5c44c96649fb300dca5c820d101220448a9886b2d063f647f18fdb29523fb2922d24513c6078c4dd422998ae5a3435395bf018e0334437822900555a363bb876f0ea55a2e15782bf05595a263a994590ead08a611483d2ad0f27c44d782d7137557eeafd96858b12160c7e955fb9eda3f0c7dd80552bf5434e2c2858b0b22434ab41c3651e4e11cc7fc56818b6a472a836cfc308023eea75fc5b504be472a75dcebb08fa11cc8364ebba0b211d48284e7b8a2a062273acebb1ce239d42388e7a9d773aec23e84731da13aee75f84751d7559fe2398fccacfb199c34d567b8cca1a6ab39cfa51e3211d47d651618d4e17aa85bc1871f8d40ae5f283171661403683e8fa91e9242dc815900d0bfa599257fc05527e900ae066802a8bcb4d64259402b84ea1ddc3b7802b04e2091c62b80c904d61d4c3ab91612caa573434386a70bca54fcb318aff2ce5596618b9658ace70324af9cbeb180630245928f2917b12bfe06484df04d659dc75a9601092216cc24c95f115fe59caaabd55718952bfe16a82e11b362fe45f78bc7172a2fec3cc86c115fd57c65fb8b2f062e2f8aa9fc9cf13c226dc4b88f2913613b6e3cc8eda805709ac015876f0226153c28884df0eee188cae68271048e315c06380bd0ea6128ca9f95610aea44dc92d86a72a160b8492c8bff181a2e5c5f58c0117b22f246038797065e57caab0c63f236a5822a9fc5b32c020ea40109662805709ac01585ab18ae17a2015c785021a1e0c089876f261e3ad42d9849903aa57c4ae6854f0a2255843bb824718ae1d4c351802b29ba54fab3cd04f1d4e0ed4832402b8056081c92c8188ab33566474c56779d5e425c1da9076aceb01542c5919a923b10dc8e6407d923a00e403e5613840e584a90bc04308fa485ab39c1ed2cad1a563328694ac4b1a14b125671808239c2b37c58b0419530e17b94c29feb015c02a8ff4acdb0b5c6cd566b862e2932b34c6ab0b31599e195937eaccb024c41156638eee1dbc3a98c570d465372b30c7991cb538ae3cd8e2b258d597e46291d71f5d59769d19336acb707b4b218166acb305b4141565782ce053425956558eee1dbc6f385250ead55163cb95450685594e9e48462aca355fc2e58e5aab9f172c32b55618eee1dbcae74f5b8f0a1e0cab04f479eb611c47a3564f8f360d0a985c591261559363cd8654a53f55f4329d29f0ca54cae99591aaa55b1e64956564b83c659263ce8549235a4b0ab23c76f0efa5916353870cac8706f40e68114ac831afc245563f819a1092b1ec2a1055958ee44288c6a6331ddc3b7875318ae1a8c3225201a41a480498c55ab82d256aab08c4fb252549ce3ca924924e52c3e55d8b0ea56b1e143c18601048a584404e81d4a173078495a4ef98d2213dc9cf44079df243e42038411081a42e295ac0b109fa4ad2b1cc51b08555516a5386ec9097212c9f54aff8c461df424e837b0dd6551497e4abd8eee1dbc290875695772aec55e831b15fd58de309874aac6b1a8c1564ced8f2e33b2b19c04701ad58c6274937e95770c6418e8abaac5f529c9e5562d83c61522b15c9070e8d584eb09802eac531374292410382064a4ab13c7772bfa315c92954978f2a1afca4b5625825a119ab11c5110ea1588686190e507623b32af0c2892bc20c42ab6c0592ad9587e0f09550ac3b0e740364afd8d7e2bf2013c019004e035ab0dc39300d951a60099468ac3317e4a475617875e50a2676c78b19d95856351828d054d584e3c28783024a55cab08c0a12c0521ee43d83ba8aeb15bc2ba8648ac1f1e5c19f55cd86ae57325a8c31916a15836309911cac1716cc1d555cd86b25734b04c0ef087d33ae3ca879719d5581e075806cac0b162c6b456038c02091267dc4e709f233ea2f2c5930bc958062d983a2abff3d3c7ab84011e8557f63518ff2abf7) (ReplayFast.packedGroup 6 0x194e3299290a37f0b7c8f147838eee1e0c3b7950d237d396e31587991cb65b0a75dc4c908c108a675d8228ab47568c5e15767aece3c42bb8cc952db2327abb7d62518a15db61e69382aed70d548e3428582460a12bb4c58504155d9e861840f22215d9685f840f221922ee3be88bb05a15d8e2bc82a6a23f16242c1858d223d5d8660e85cb18352cfe2078fc2816700f41068b3f01655d7e2b485610bcd5d762b685650bcd5ab610296acaae70cd40a795730d9e0b3abadc28b05950f062ca85af078217aabacd35103415d5e01d818f01715d562c59481251d5d4e2d185ceaea31bfc95d574f82960cd43c391b905a60b8418494eaab4b18d4ad2574d8bf2187a5b6cb6d1a3e13fc68c567b83fe02343da54158b1e5054b3d574b823e11d422cc66508b15d2620e804b01ad35e62c28dc3265e35e26f4cde904194e7e27f81dd273d46b6b6191ad2c9d07ae0be81eb0a260692ba3c4eb12694e3e276938e9007037c40148a5915e2292ba2c5af07455cae3d192cc830b0614b9556ff808e5bfaba1c41b2e655d061df9732ae3f5c7c221573f848e379ab9ec2d712495ce60c392f908ca5ce2b9dc1872e731ccc188573790be0d02b9ac5af28bd15e62b385790d595cce2cb8370ae63165c41a80190af55cbe2c986ac9a03190c1cd844299ff340467f8ceeae5b0bc413c572b830200bab94c63b2bad5c9e2f5865eae4b0e443218442ae4702c41415721887a10fc3be971f839a1272b8ec1c709b95c6e39384dca71b10f421f877727194be60c392f8ae331cac397857aae2f18ec40e571581de110ab89c4a31a711b462d686d10af55c4624884c72a2215c4230570f84ae1172b86c73f0aa55c2e45e850aae1300fc1f1887d06c5226e44d8908a8c30f1ca3048cf807a233ab83c5350a6214cc2978d47071e34c2b7ad6f92dea225ab82c7a70cbd5c0e21c95eaae0314c429785170a3a341a43ac87507090f8e29a853107c5225e298852f2df5114e29885330cca114a284c5310a6619942368509112e114a284c5310a5e1cfc2368508adff026c01756fd803e488a94dc5310a6611c4332929b123d5bee39f8508a5374a6c22956f98a6a14c42fb83e0870b14d4299838487c7023c1f156f7a53611562988533023e1152b7ad15511715bce3d69212ade3015c1c34171a2a6024411c81710f690a163388284addf14843ac56ed8bee0f9ab75d51f02615ba631484f91dc14de6abf9379091d1ffe3a085870c3117f60ff85fc8237046c08c811d0ffd5b9e28881f6adcb1a7c35294dcadc70cd4367878691c3029447045bb80d616eab70c5dd0bae15ea893c6cd0e193e86893822c8de35b847d086f08b7716ec1d356e19d223a141d78e86adbf15a42b085eaadbb19fc14d56db99225b646434a27944e2864b6cc691178119f6340867d0f0d5b5e6778d1306fa3452b6ac40b2a2919de2d8822a8ceb19dc33a8786ac5f077c3cb962f06855b4e8da87310c0e0c4ab68c311025e1ccc3968460ad9f1e6c99546c98d961b242bd56cd83de0bc48e056cb8c521952b64c2ef0bd95b1e17491b8ad8b137c6cd56c18bb65b02b61c79927b95b062f091cead7f0e3c9dd56bd814e0682b5dc79327ba2324465891311f21b9cb5cc7670cad3ee624d80690751230e2c688c30cce3ee2b5bc04b2d6b165441a568fad1e300ab59c3a32c025ac62db8786ad5f172c5df56ad8406099aaeec5cb2bba55eab55c55f10695aa603283a4ad4f18acabd56a583be0d02b51c56310694bd60ef879b25ea0d02b50c0d52b9f14740d4557b8f26573a88bc4eb0892445a47bc6290f26172c32b88f711fa229cabd53eda7da041ab4fc14b02cd3d6e7ad8f549b5f01046d7554583be5512149c577052555ee447957a852715e4149802ead3b157cb4dd69308795a6633c84609e473c8c86a55d38ade574ab4bc67b05415a56044805b00c2110ab49c3a900ca2072b48c06101115a3e61985cb18615a1630183f2ad070baca3e567f8eee1dac32f56658bb2177c8e756518f265942b23c1ef069157363538758a9871e5c995c1e3265551d63938ae0a66f17742eb91ce9c03052c169413b9f5e4cdc447882e826b164470040038276000c09a4ca7994e31e45798e6919414a162d783c90bd149f6a3a82089dc31e64770502b86322c827adcf43075e3d3275fcbd9164a0c5c5f54e8396462ff418d8bd696b713e42708b5a98af30fc62484f3165d15d627c8e8283e711f4738402b84ea49f43be802b00fe07b48158ebf2372043c135815b18ae4a143b787770ea60ddc35187572cc6591c0f987852b9a530ca7a857527263d6c2f2851b28fe59948e38f712b4159967ec95fb17fd382e01a8e0aa2f3161c8bc4d8d807636328e9c4e123a557f62c8968499db1e546764ceb8f2633aaab4c7232bf9055e36c815685231ccc14852fd8c6a4bf27dbc6d31f6d4b8e39392e2a3c71b64ab4445d8b76478a0a8c15108b911461a98450a3cf0d348f3483d840220f278ac5211e29598e3bb876f0b5645843a9566183b655128b0c6ab22c15956b30957eabf7419c775840f209d551e2d585950bd1530e0159663022253061028248a9572c9c5ed831717d952a654d8aa308922a42a3fc5ff07e5514e2398e70a6130284182812903114a8603094f4a50b021c015527d82ca00aa7b2c5b3086e54a245dc05f2d01))) (q (ReplayFast.packedGroup 6 0x58c4135957d0c5218d4505557d8a6a2ab419589f1035e2a2c5508aa3140e13d4abe88c5119a475cc2588dd04e226ec92f82f91f5d612e1ab835b0d7e1b04c2556318a6a2ab419589f106ae0d6c5368a7514ee27fc53891d309c21c84537957d295f314446294af145106beb1884e3035d58c619589f1300a58c454758798eca18a45548aa303c605d4bbb5877955a0cac4f88a7b15022a0c53f852f23a6138439098510a821b0446688dd0c562804b3697f2b0eb0d641ad84dd1b3a1352c39c40927bd61c62bf918ab0df48644dd586d86aa0d64b1f586b814e1092c34d86330cf0d541ad90bb08fa4412c32cf5908e23d0ac31c35b1ea161861be90dcb0bf11c478850b586aa0d6427483d706be42d2c2ec5831e561684931585b8f2a538ac11c35706b61afcc114a0f86ae0d6c35f86c1141d49fe0f0927eb0b30a2415255d58c6a5752154c577005a5fcc4dd926f03de0bac8e082a90eda46e41505857b00a610cc1f85cb294961564dd87af28f960161ab835b0d7e1b04c0258538a6614c454a583d81c2037cc1e576b8052006c1ac827101ae5daa934c31b24d161461ab835b1456314453e495786ae0d6c4ab584f84e226eac11c6c1304527ee1ab835b13f6314450249af86ae0d6c4ec8c51135d5fc61ab835b0d7e1b04bf8583784e660dac26c0d50351612e54a8c51145d58aeb1588c6b0930d541ab81111d6959aeb358994b08f09c406b42878ce20a1ac22c6230879610e194832f2fe6282297ec37d25f961063cd8656b07f18a4315983d95025f9c504583b932a148453a583983ca4a02c1bc319137560d61758820b0675f9c5015831816253629dad3b527d550f60e58786941f283c6288a1a859b1b3c1664837807650f2143c12305ee0a1c41b9210b05f047c6d7512b8852128c28d912ab05b0cb419482d8a64307ec01e808f26414f660fd858b0bee4f641064c7384e626ea59ecb3d18e560ae01b94818b16520410652b38f1e4acac14c5f70802186a44fc289059a0b2c3ba889eaa871624aa149ff8c5618a44ff97e714d5609e38698258eea1d4ac11ca3518a22a72c10c0891d69607e27195a6b03b1454bf7581b86ae0d64b04571b86b20d6cb8d581981be605e0f08106b02b07849d8d3b12525604e0f08fdaafcb1474bf2536d89fe07743c792a726da4a4ac08c27501ad603e1ab835914a910a628897ee81970d541ac80cb0a4210a2c06c2c70455602e0f782e50691602629785330a6a2a04c03c4a314f9298e1ac835b14724be453158059462314454c580398a228a2c00c3592ed5255e4ab8c5112c55ffe0dd91c095671e542a04aadaffe2ab43cc8ab2afff1e4c3ca8aa8affb0d645428aa5155e4f9453c57fb83d20d22bfcd12f04cd5fde88490bd2feb100487657f384d226eabf8c97918a22632bf7c35906b636a2970c62925592436486850509fe2a3a486c98b09ee2652444d2e111122432153c289054d5fb628997e2afd70c6c3a557e981624502bf3c64706ae0d6407c8444afcb035421457e382fa4e6abf0c50109d22a92a02c98b1487290c0d44a558c7610f2521d7db038e290c547817d15160d541ab8359087e29ec9f2842314d9290e06497db014e05ec52181c712c207dc52a97dd25564e145498a9106325012beec35706b2037c07097dc8eb703e43ad57df945a314454357dd94f61d6c50157db83ca069293ac6cf059a49d4a8355c38e2a4a9c3c58691115a570abecc17703495f5e3408460afab4c3c0d157d38c263f6abe5d7cb18315f460f293be967b0c7459e4c7398e62cf2be7c50516e521ee0f0887aaf9b0c6477c4c578dfa1eca2bac57518ad5f2e5939589183d5f262db86d928bd5f1e1729250af8b430cbe1cf5908e64412be0c3190e9538de20784031c6d5efe05183fa8d9b16dc366945e87cb10b41f257bd89f613d461a43b986be0ee2950c63b254156c6af795b0af772fec5f38319189d5ee62739538af6f0fd48e357b58802417abd9c51522b9434e33c84669f57434cafe8fab0afe3ea2bd8c69f0d4a15eabd7c7a51af95eb6bb28f0caf570eac2b483fa816b023c05a57a9a9aa0a92bd3c04306c55e9607780e907ed5e8e01f97a18b06168c432579f95aa0b5c568579d97ee0b5c5e7560b8c76582a1b6c37306da0dc2bbfc16f2efd4ac607092b127465b0aacec1e12b394a1e9438002ab2f1b64acb579b898e5892412c82528655e660f7969e900b015403d47c180ae16841a980330afe07fc04685f911aa201443887c1089a50babcbc603099a0fe2bcac311290d5e4e33e8466af231334b42578f87fa5db2bc6c6792f17131c23356c78d9e5b1abc4d14d2dd95e1e27c8d9aa58b4b140825785851249b2bc1c317258d207e30f881f24215e060b6831b03355b363d596ccaeff0774273854726da130235ac5610ae21ad2bbec5972ef70eb41b841a781aa069a99dcd751215453e23b914e843320cc0fe8667023a234c3da821923e922ce29d933a911b19fc15041af87ae1c840ba93032eea22cc0d7888d086550ee332811f287536b612e91ca821715546d64105820a06bc08556b98f26216442d891311f25ae4377489f838a0c42242d293090a227c46357798f2205bc2798282aeef138c1eb9775a5264db426153b7862e4b1c0b693b6882f4d7c20b55bd8e5a56f2b1bc78d2c6d5dce2af856b0d69) (q (ReplayFast.packedGroup 6 0x6bcbf784df2e36071c0e28169303a10a44f88a8f14da2584bee879503ba42e40588103062e01bc4dd93c314311fd64f8835506b60d7c85a90c5089229f4c0794a929fa172c86641af835e1e8c96681af25561f044ee89f109be1fd44d78a0114ee260c63981db062e284c504c4a314dd28063fa81af13ba0d641ad8a012fce282454184a307ae52a48754a0984da28063fa84df035e4aac4ee835506b2283c5058977301e280498188b70ffa28244dd931f014e471a507c7f509be06bc95589dd141e265cc0795a7130d283e4d787f509be06bc4ee89f1141226ec0ed8317141e603c2518a132b4e29f2509c797126a5cdc45b4a0f93760c5c3cb817506ae0d6450796092b4e2a0a507c9bb2e4625aa504c7c125565daa4d7c7f509be06bc3e089dd152229b4c078a7b04da569c50147f589be06bc3e092ab13ba27c41ab83590f261fd44af89af0c4618a421e8a7a92bf27c41ab835b12bd26be53687210a620cac014835500360d5c1ac88dd11b24dfc42988f514f64bbcbf396091406035c8db940a8feb27c43c984df035e1f0495589dd0e4214c4195835706b20d6c3fa89832fe2215c46e937f10a6261c49a97211319215e1ab83590c4618a421e89868feb06bc3e092ab13ba27c41aa83590fea26ec4d791c710ad27fe77d985f1e11215e3e087210a620cac42b8956935f00a400d984692af1e4c1ab835b13fe237435f86c1300629ba3fac9f10f2606bc3e092ab13ba1c84014835500360d6418b87f501ae471c4ae89572d491fd618b81af13ba1c843fa92c712af217442bc85322564e3a3fac35706b2582418b81db09be27744f89801014e4c7c3fa87f7115a215c98189352c1e0b5cc2848afa12641dc238909a8f830d541ac851b084506be4ee81af0f8222bc6398979225a231445689af2606603c4ab49af92f227c41ab835b14da474c5378c512cda28a24bcc4e109c629b24abc9f114f6474c4ab41af915e1f0453a897913e21e5cc078a81035e18d41368a0892f329d454784e92fe62824c0795a7150122be3e089f1115e0ff40ba82f506aa0d64211842509be60ec29080a718e61e5cb358282915f27c41aa8359115e25144c5985b09ce231c3fb8425014e4c7c639494586aa0d644a248af86aa0d6445789458a42108a457c4e113e2474c3ca980f0e4214c4195835706b622bcbf88987131a31444bc966d2fe625dc31a88d9118a1502457c8af1e525fca457c9f123a6603cc3d88af243227e2457c9f10f2a0cac45798510c6a54d490c8a0e915f1e5419586c12a6a18d490c8a128f8327c41ab835906b62ab43e088af15222aa455191d309c22a6c6288a33128a15044648913135e5fcc50586352e422a0a4d7c6c105ae54e437583170d0e5bbc4cb4953894e299a4a2c35706b6474c54d8c5114661b04390852f09c20caca9a88d9132e23142a281e1019625aa457c7c107fa2ab439b832b13e20d2c4578a8b128a2a84c25852f12a629fcbf3981b140e259431581e12d86396c46292ad0b82171c46c871b0e3e462a4a9c52f30960cac314895311b21c3c38d871f135e264450e8a059e5261ba4d7c629128a0ff439b89af2c5a232c47c81e306964ab432b85c113f526be29087e51375254e46292472d8626440658964915f2ab419589f106ae0d6c2988721115e6014547983f11ba214c4d78a3118a22a642248952935f14c4556983f13e2601446e88a9151e250c54c89af094e2a3c55689f106aa53f453285cb30ae11c485f49af8a6260fcc0288dd10a6254e9c783fd30760d541ac842292871124aca48af955a27c445789433036254c314862b14f628048e984e12fe6255eb36985092a72ab44f8835706b6254c4ab895f8d7e1b04bef4957865654d44c585211485254e55687210a620cac4f891d309c2150446288d90d8226ba4a1c7210a620cac4f8896123a613844ab86c1128623644628ab2928718a4315895f2fce254a457c1750e4214c419589f103c25b0c46288af0d7e50744a148afad86231429889f106ae0d6c4578a8718a228b4360894391b218a4315983314f522beb6188c5115a078429883fd0e6e1384bba84c1089e22bc4a190ad0d822364314862b14fa5f9c50250adad86232c47c88c5069642b446c86551cc61af42fb89fb8b8e462a457d6c311a223140f0835706b622bc85688d90d72127409e880101be03844fd50ad8c5218ac4fdd8512fce27ea457d6c3118a078436088d90c5218ac45797f305ae46b2457c35706b20d6cb908a008f832ab419589f106ae0d6cabe87c114da29d453b89ff14e225748e9852f09c21c8494894af14dd1f064f8835706b20d6cb1898770f822a445548aa323a65c8454d47c1ac6261dcbf38aad065627c43e085310e4242b4c028a8f307e1da448084e911f222bcabd893514ca42ce2538a98a15b1c8429897e7155a0cac4f8835706b2138c2a088cd215a611446e50ad8d7e1b044fd87c712ad1f0619589f106aa0d5c1ac835b15162a84503984b12ca13d4297854101be396c31581e129b223144658fdb23ae236489e8409081e094c38d8109215a1f048595631955a0d54c3997f32c6218a40d78a8b1542281c4b284f503c24e94a6c8fdb014e46dac39caad30f206bc5458aa11546259427a854103c64e944658fdb227a61cac3dcf29137558c65548aa3303e282aabed81b30ee) (ReplayFast.packedGroup 6 0x4d2c06b81112eba0f4a2aed7ef13a200b452484e90aba0d541ac835b21ea431420091148abb274401697ef14920d5c1ad8449148a4d1c9ac42a986aa0d641ad90f5218a100c78941b789ea13a455041af8d225832016c9f1065606dc3fe878b055220dc4c5895f005a5fb454584ef035e184c548980f14f64dfc31a8572835f0aa43fe8837036e00b44af89f10f16262cbf68a8b09de14c438b832b035e4bbc456885312422374be097f31376280c3158273152106be4c597ed151614c438b832b07ae29ecbf3980f14062a4431585ee805b20dc4af81b713160aa41fe89f10ffa1e2c2bb8565035e1ab454784fb10c2289c3478689005a157445889bb280a148cc3a876b2d05157627d852f12821c5c195834b06ae0d641ad860f0e821004ad688c52116420c45688d925de169479c93ab0ab900b60d785770aca1ab40db87fd13e21e2c154883710c2289c54784fb13160ff41aa802d0c261d0454890751de20324139896113764bcc2b9c26d140500b6547898b05ea15dc01680290ae60d5445897f313760914a02852330ea1daca3e907f201e0b7c17b82a1205922c6be0929522592186547835510c2435c1aa8613152260dc84048618e2e0d6442b88610c262a44c1b909090c30d6487e485789f61004b1595ac906f06bc41b85770aca1ab44d582f5005a15dcb1e483785521ff428089f10d2215dc2b281af0d5a0d541ad9241125220dc1ab835b18a20aa43fe850113e21e2c38b81b7065622c4bf6898d0a66218446c862306ae0d6421e8857130e265c31a826d12ed22c641b82a90ffa27c41fe81af005a14b4c3a88b1137618b44f14929906e0d6c3fe89f1036e00b41ac97f12fda365cc02862d137622c63b58950906f0aa43fe850113e21a442bb8565035e1ab41aa8359106e43ec8688401223920de1ab835b18a21ff44f8869105520ff43c585770aca06bc35683550a56148c7a0854b063226eca3e82df143620dc50e48618d221e2c4878921279656d416a8821137520de280871706aa0d641ad84492e8e432c87b88ad080224843a342a993e21ff43c587170aee15940d786ad06560d5c1ad82a910c25fb441b8a6d14e21a44298892918a229bc35f91172e8e22c4429854b1226255c46e86e714ee188c2df865e925320dc53687fd055221844f897ed14e228a4360890d141120de154883710c10aa61548861836e25d2154c7fd12525f8c4308a8f154213ac1544861925206dca0297e313e21ff42bb8565035e1ab417a802d005215cc34884f70c5a2184bf982a1048a410c80e82f7214d25460a5968305ca45b2494c35906b606bc49485231b2e1dac4f887fd14da29d431689bb2d062842494c35506b20354212462d8e2e078cbe642a98ffa27c434882a90e2e15dc2b281af0d5a0d5cc028aa10a6205d431692d712522aa4c078a8112a210bc87249518f161c5c19588db11b2244c49095bb2b6a0b54c2a49298d221e2cc2b84a714c918b6c02878b0e2e0cac456885312422374ada983f137609cc55442a990c21ff44f8862d05522a64c028aa1146224364a188a52e8d0aa643082a90c5b614c4f887fd0f161c5c195895f151e28b44868a7b1252217446e863514065fcc18c862c90c327c43fe878b0e2e0cac1ab835b18a2614c430895f151e243453d892911ba18d450197f30632497a494c8cd0a812436bf3981b301e280c4b08a912d8618ac91d486186ae0d6c628985313e21ff43c587170aee15940d786ad06560d6434888611532601455097470892214c87b90e911ba10bcc1f8a81301e2aa2430c35706b63144154c8610ffa1c5c2bb8565035e1ab44f882a91df207840f1984f12c50aa617a83190552286a430d8530ffa15dc2b281af0d5a0bd44f891d310c20c641548a1c90c3474c35f86910f161c5c77c874903c2078c49089652fe65024c0d8a070c6a29fa41bc35506b25f923fec1af13ed18c626f97e32fc118b616b8860836f06bc4fb818b06b20d6c0db84df121a13cc2828a8b2736135410cc1bb0ed6153a0dbc9f913e206dc53d821903ba076c0ec8a8f1376258425184ad04ee2a1c52f88f7152108660db980913f229ec4af831b13e21e2c4a8821914065fcc3fe86290c5a18c4b9b89f912820c6c4f8878b0e2e25441fe834b12521d248f897eb0d1246323fec31b0f161c5c0b6832b125657143fe885f109a1a3c0cd92692ac620dc9f5421986361c5c0b6832b06aa0d6431a892b0ffa61ac0cd41b793f2257c18d89f10f161c5c4a8816d06560d2cbf3981b301e280c4b08a9103b2037c3158a01036e24acae287fd10622134347819b24d2480c12a93eb011a00ec08c823104324ff2500c35706b20d6c8b38a8f29b65c8421e98530c4648d24fcc5770aca06bc35689f106361a441aa835b1e811fd65498aa5094612b43fa8a6892a306bc4a889c7938e141c2818a92938f29e42828a6c92a3271c4f8980102da062c014801b014e035c13889bb0f2e0c5c14141af92a206bcbf784df06b644d421482f504e249124d7c47530cd25460d7835b226a25444ba495593e20d541d6835f29fa172c85f47b98f7201ea4a8c1af303a10a44d7895114ea2814508495192aa26ec18b89af005206bcc0e801b06b644d406b895106aa0d6c0588ed492ab06bcbf784df085248644aa83392fe648640588a2113f253641398a24935f))))) (q (q (q (ReplayFast.packedGroup 6 0x160c37340cb855206bc016835706b20d6c065842f30da0aea065c2bb036e032c15d81af005a28f40f380c9250110be51e92f90a4a10bc0a6849d0eda06dc0d7802d267a28f2217c2a909650aee15484b3057653f4011835500360d5c0448eb513850aee1ab835b029a12743be876d0aca15b4b9342a9894606dc0d7835706b61f045378277055229ac256986114b90aa60db87c1035e09dcc078a77055212b452e42a993e20d6c1d685cb29fa440213bc1af14da44a42b941b785760d6c1ac802d14a64be455289d1085e2a7422481b7155e0aa41ab986104ed10be15d81b709462aba15dc9d113e21a442bb85650d5a0aea0dbc35b13a206dc2bb85650d5a0d54be243838e261c4446a41b793e21e54154853513a200b41aa835706b20d6c34886930d16289c529982325f22a942708ab31192233445381b707ba0e0c51a832d0c6211c425d90af085e2372318c9d10aee1594356986887070d6c1ac8a5325f22a941a5835718a20a2454e844921ba12348198383028220f22b9c1af005a0d641ad8a3d25f229c2214c449091a06c494c42a993a215dc2b286ad06aa0d6cbe282a913a200b44f8835706b20d6c3488693036e294c5428aaf25f25f9cc0d980f087a2a94506896d156a188c27094d903c22d3c7ed42a985520eb44e885770aca1ab41aa83570852603ca7e94f1135e3d6a214c9d10aee1594356802d13e20d641ad8a8514821a4497c910514fe1124c0342a9894609de4e885770aca1ab401689f106b612b4534868f14c2112453141af835e27441aa835906b642c487584731e9d06de1aa835906b642c423890ea835f274401689f10aee15941aa835906b606dc0d784b525f210a43568a530d22430c1af84ad14c506be0d7980f13a227c42bb856504ee1ab4154869105770d541ad97c485532a941eb8a8484ef06dc13b98010a3e06bc1fe80290036604213bc27700520ff400d81af28024e1406b835906aa43e213bc1af09be4e020dbc9d104ee137c0db97ef0ae509de016835906b609dc97c8a4d0c620aa4520835b06b24be4016913512fa27c43ca8541119644f40d78275057602c44ad42bb84ea0aea318c9f1005a0d6c1ac827725f229343ca89d107fa15dc2b283550d5a61d4529870f0d22215c86142bba7be256a13bc1af301e09da154d80f035d09de0d783fd005a27c42bb856505521e542a088c9122609dc5208a7f057614942918c730e520df434386b32b9628ac2d2c6c105ae1baa1bec7291fe50aee4f8879513a215dc2b2835505761ab454286910e2a215c86842bb805a29040d787a1267909de1eb8277145e27c40d7966d18e509de01683d714920ff413b837d0b4a149415d85228b4b27c43ca8541119644f44b2802d149218c44c880b127bd0df61ab835b18a200b452489d107fa27c42bb856506fa0aec3568523154a1576348910a86fb27c4c2589d107fa0d541ab8525132212cc04383d3217a16fc238924e85771ca4ae58a1c84ef0f5c1ab835b18a22a544f8984b0f2a15044648913114e06bc1fe802d06aa59041be8a630576259404390ff07a614942df82770aba1bba15dc35b13e21e542a088cb227a0d549ef840908064322154caa107ae2a020d7c9d1005a0d641ad81af149e4be455182a929520d541ab835906b65c8454183d7057642c2154c1af06b60d640168a4f25f22a8c1ab82a915365c84ac38a8285770d7c4a942a986b60d5485d89f113a206bc0168a4f06b60d6497c8aa309d20aa42d28aa905761afc0bd85770aca1fd435986ad1f8e1f34a858a332ff605144dd929705ae3cca15dc6bf06b60d6497c8aa30d222ad4512872926c2572c13d8a33028a250c45588a31082231415d912d0a8a0b544dd81d706911fd61ad91048b4b0aa41ad8359005a06bc52792f913a227c42bb85650b4a52a495586ad156a1a3e34891048b4b06bc34785a515051a3e0d7835b06b200b452792f9154627441eb868f29520f5c1aa8359093e4c54533468f86b60d6487542a9835e0d6c1ac802d149e4be4551835705522aa43478a8307ae128ca548a9b21b60df42568a668d1f06bc1ad8359005a293c97c981b132e0ff4014801b06b6035c4b580b10b4a52a478445a586ae0d641ad9720855306bc1ad8359005a293c97c8aa3132e05bc4e884e907fa27c40148355003614fc3ca92470a4a231444385a514164ce4541981b01ae25ac15480b11dfa11cc8d345a586b60d6497c8aa32fce4f94541455d85aa5a1c0a59226835f60042d281af09be27441fe802d13e200a41aa801b06ae029c2ae86870d1e035c123851f2696256c52691412d76255403785bf07a628e2347c35702220d54347455d805a06bc2d289d106aa0d5c2ae81110d1f5d74c2483d31385157605384df07fa00a400d835901ae091c971851f26962934524895b0aba536452097e713f916964e889f10aee159435685a50d22184c88845a58aee159435681af13a20ff4016835706b20d6c52992f90a562a94c00855d150a10f43bb8247277915761ac835b07ae43cc7a7847521d506be4e889f10aee15942ae86ad0ae606bc0168a530b4a18c60bd97da8b4b0d6c1ac802d14a64be44e8857306aa101c1fe802900360d5c06b87f52c125ff22b9c3fd138e1404318899a8abb157439483fd06aa0d6420387570f464d1c014835500360d5c1ad85e5048e) (ReplayFast.packedGroup 6 0x28dc3ce88b114760924053895105061e844a9494b8866252a4a9c2b909be1d5c4a2c7271289252e4db879d1d3625c429782b900320cbc1038203040a4b0c42e82490372029c09e965912830b4c26f93468acb15941398565057200644b889e113ce09c43cc894f240620bc466929129c6137c4ed87270fc91a3e90c8a1e8acb26dc1818565062e25c22b2c9e10aca25444b888b1138915961028f7305721cdc32582750492401c013858b07fa154c240cd7511e10c0e1038205057249644d842fd86020bf418142b985721a3c240827512a1120634784810572006412582790aca0ae44cc89b713e626c44b889411296254a347c2b9136e120415c8019049608144aa8279049203244cc868f213125562408275040a27cc4aa87910492253c00c80a725e5255e0be97da92ab27cc18c89b092a713fc2828a8c92a30064125820528ee09224a5c7ad1282137c96649418f2205b410294b7050512064f98207040a0c340bd82b912821202335c671287e19aa4a0c9b7063a25c2240c2b9040e0814186817b090226dc4ed8971296e5de2494c687055922460de91c08fd303542d3c1e9269d0ae6b6682b9134d10ce10382032f8d0bf611885a68573081c17592192ec500664cf801904d6253a0d8c32d040e080c1029021200a0ae47f340198032267c13489b6803300640f09649133e24a407082fd133e00644a08317063218a44f98971129610cc44888870fd2231447a895127be4a440d884111389254610182050a422af406a97f892970f5497189db07ae271429080d5084d250613689e685fb0bf44cf49299252272217ec9411361006600c89e085730bec15bc2fd056e0ae491a494783c63f6a4a2c947153e25144c94947928e263c2708988928f139c27c8a88928b13b45464019933e09ac00c494383be593a4a0c207040a0c3418781c70eee5ab249fc4ed126900664cf84ad04da159c2b785e9003124ee28783fa803324a4ae98567003220d449d8eb5137d24ee0108019095a0222494c0f90c8e5ab2452c8a512692436363890c91130f5c44449218a1e4b3246ad2d3004d22c627e925e8903061c24048ab840e081492c486185e20bac358485780364cdc90348438eea1db4bff8310828305049f048418c8e57d241ec4911bc920de0f1862906b11ff637a86fd0f0d1fd68c783628f833794398d7c923711bbe23c847320d51b2e31e88ba8d1f27144f3861313e518c66ab80411ba117ee36585bc8aef06fc0e380cf034515ce6468d9b18e915b602480888acb0354a6044c180361cb439896e0897f18ec3d3870b0cbd12ee276850509f23522245cef3212a064479d448383ba076c0ec8b0a8903081c1028733062910be26e84d70e4e14b21b0cca9063a2d0a1adcc2f16522fc4ac48c3486b31e6c732435786ae3aac1d9907c86af0ec41d78eb286ab0bc4bfd434b83c24882154c3b3209909de27a8d9a836f1e7499540299d4a0ebc754402387620ed482e401b84ee0aa419c801b04f2606c014801b8aca0aa42b681b7075a17a4011835500360d5c135982085771b1c4a142a9b01e09b4014c27700520aa43ce81e3095206dc4d189d92baa272a154c029095e278a153c1e5034109de0db83ad1376008c00d827704e2022213bc56518e615b40db83ad0bd20d541ab8eb4836f270c2588028835f1e7cb2241439086202a0a0d13f1169032e18e925e805b1b3c1684029805261b40db8029128a06dc014981d055200b40658a8b1316139c54740cb8196138427c8990819726542768aa0805b06dc014981d01960aa44f88141028606bcc21980512d22654550983d216605bc0ec8531005a28c44a1814528f100b6154802d05c22882016c02d05522882016c1b7005a0aa452694cf1f4a095c93741af8f2a151492381e11295050e15489f11516262cc2d8a8e828327440d781410892050a0d7c1af0195050601689b3019605040d7c4a713b1050646288ad1192244c45088a7036e00a4c0e80cb075a0aa40d789f106961afc245848d028a05045478947132a2a845189191271e17ec3ae871904ee1b9c241847f0b42160c021926484ef0aa43438a2105c20a9a0a0c141028506c6314964c828706dc014981d13b905060a08143119206c423e986283631a1c45098670901050e46288ad1192229c4f886bf091a06c4260871901960eb41aa835b217606dc39b81af0b1a0d8443488f30d35050646288ad1192229c4f886bf091a06c42608719097e17ec3ca848b1226032c1d681af06961b9c2d081411282050c2c1926306c1050e0db8737035e0d2c1aa835b30e243220a0c9f10d7e23244898795114e122c37385a1118a22b424681b109821c6425f85fb114206bc1a5848308fe010c2c1836310c624ec469402981960eb415481af005a27c4014834b06aa006c1ac835b147a29b449f8a750ae64be44bc84a714de09dc35f82bb12ba07842a288c9114e2284217848d1306149406b814102864314789803f01521ef43da87d710c642741b197570b1a120a15dc0cb035e129c53782a914ea15cc4bc89f1057610bc4648ab2885f06bc0168a3d02f606dc4f886bf0ae629b4453894314521f3450842bb819606bc04380fd13e2129c53786bf04ee0aa453a857312f21e541ad8359005a28f497c83ad06aa0d5c4c1852530b6439c8628ecf1192015c8d089130b1a)) (q (ReplayFast.packedGroup 6 0x69e4f984df0386072c0d34a05a27a605a4f9c4df0ef21dc43ab89f30a6e14e4500ca011a46349c2758d189403280427b84e11a49280e4fe8b7509ca2dc2500cd1f09ca345a4fec4e709fe34924fcc9d7193d27de02a80571b2527ce4f98e55080a38ca4f9c5390a7a47748f489f31c3e10446c049f3881610346c749f185a20b4c170829e902f0dcc1b880130abe0e9a247c6c72722276c2478671102e374a4f3c0e12665278e271854693c3144495749dd96a22d5a4edc6c72b29224618c953890870b7c42195e1059e1dac44846a18d521a842bd49d99bce0a824ebd3db193613bc65549d587523ad24e9c4fb24bd2746393954e939f1e34309940a939753346e149c98f32195a4e2c0df132123fe30988fe937713f4c1849b180d23d822edc5e10bb615ea4d6c799259126ae05891bc8d1f061c39995c88623061c39993f308ca0c420cdd5cb051224e40cd451f87f2180c3ab41e793562fcc26f851f0a32148461c8c37182a078c4e28c3b0a8e231445681e7173e4ebc4e489bb17bd079e4d58bf30a3e30e40f18521182a137c4e28c3b0a8e232c47c88c5135a0b543ce852f0a3230dc19489b10c561a3c56f85bf03ce03249408bdf0e4223645dc86b90dc606bc61e49c993562fcc28f8c3903c6137c4e28c3b0a8e23144568519186e4ebc5ef89c7a6be4eca4e2c9c504ea2b7a4e2c4df13562fcc28f8c390f3a078c94988cb227a26b416a826d173e22d498e806f014e270e0f29237034126b64d589ad17e526ee9818c22935b147cb628c38935726dc61b81e90f4a09a478a8c15135a26aa4dbc1e9136705f428c81a4935b26cc0f089ac936726cc3ca96cd187926ce271929304e22b7c1398c3b136209a45cf49b193a6275c3e3813f17bd26be07b802e935b09c456f49aba55630e24d3c17d0a325f6a4d1c1e11df1267e1218c5f0af50c5618a81d504c64a324cdc0cf018223524ccc6792ad63f1a4cbc45d088216ea4cac16f03ba5dd24c8c1e12505263e2c7933b293126361369486931715bc2d885af00da00ba4c4c7270ea5261e3be876f0e1926160fd927c817f02fc08a45d58212041c02b8033011e01ec73780b88ba713ecbe945518baa15442e94983806a01ea4c0c5b32d61206e40d8dd2914b229415d401b80365ec24bfc01b263125f600d973092f7006cb7f497980365c62368c01b0da1061600d818492ef006cbac497580364d424b8c01b2d8125b600d93368d93006c364496b80364bfa4b4c01b2dc9259e00d966492cb006cb70496380363a024b0c01b2c25257e00d962692bb006c9aa495b803653724acc01b2725255600d93ee92a7006c9f8495180364f52322c01b0c89253e00d93568d8b006c362494b8036494a4a4c01b1de9251600d91f29283006c8ec41ab803606aa49ec01b239d24e600d9138926b006c89b48d5803644ea017c01b005d15ee00d857a88d31a0426484688fb3457c39f87d90fba23cc478869b0ab644ca458c7a10cbd216e2c491a08ff70724a1e478383ba4aca361c1df06851a3e31598408acb0ce459e44338f0a1e0a1a5c4032e110cee0f191ac86071e74b1642ff8d023aea17dc7272b5d0b362c6914e85730b94bcc42b78b0a545a141c09b2e91053e0a7975a81e3006c125801901e109360ee9260820707840814231aac25c520fcc6791bb906e607b961a83371dd416940ef81de2072013c02703360324a60419b8032081c102894f0336077c12489a7014e4c7489e885b054a0b5417783430f2e27b20cdc19b136d04ee1eb813a833709cc15c802703361e94b4189a6827b1e641a5402792e204f44a7827504e2009c1038205057249644d889b713ce5e0c42e88530f464abc26f8511139e276c49a84a313a906c63d19322827b03f409e419b8032092c13c413d804e0ae410288d50491009e15c80270d1e06c4013813d03360ae20d8c02704e2081400c8249014e06c4a6c894e8363009c15c84df128a1f92013c9b7004e25c418b8302827b009c1038205057249640dc8971062e26c2013c027135a081c10282b924b204f44d8419ba432288a09ec2031fce159400c823113c2066c29782b90e6e0cbc10381f9049e093410b813d1efa06c44db879d2586215414188b102da0bfc1fe893911b2409c361858b23150a0e96188551092006410b83010e361e741038f7d05721cdc0fc82050492409c053858b12e224f4b2c84fd231506c60cd852f04e6279c3cc81b0827b0064126824f0a5e0cbc17d82b70f3a04f40dcc273136d066e0f181e103ba25fc1388948827b1e743ca879914b25b345584027840a10cc1418a571326009c4b38275154e1e6ca5b813d14e6081c10282b924b2292cb2c85031519009e141843314ae264c09e820501fa009c124413d840e080cacb8a970a66076c10282b924b2292c0b680190492029c066896701be04f442e96a506761e5c16a82cd155504f615c8019065e081c10187fb0372066c09e8940850710cc1038205057249641418169129622c412480a7019a4b0c42e87e712a225ec4a4817527be263c96a898492a305a41038205057249640b6816f12b2291c9ef92d5147d22c61038205057249644588a3b02da26024a5ca3702da25fa458c8b102da25c2458c207040a0ae492c897b116228da141c20300321594141824d1fcd0a0e2198207040a0ae492c894b12f6) (q (ReplayFast.packedGroup 6 0x348a3b8c7950f163532396c3330a7a1dc43964e6f8eea39ba740d04f0dca430a737c6091ba13996399954c8f5719f491142e78f560b9a72fc9b10751396653582249cab1b04b9e4e4d8b0a36ba723cdd10a79069e14481a69c7f018c1154e3b93620e92719c56b244538a63cf8a349c4f05240364e1f85c24bda70cc7870455385623c846a9c1b11ac23e92409bff04bc017472d8e5a15ea459c8b30daa15ea6fdc3950b7937d6a65807a9be7006c4c34db58ad236d26f8d1110dca44326efc4c725b5377633e8d4593e6488a69fcd3f08f211ec82c4d3fa0a611f48384b8d88ee3cd25bfcd3f1a8a13fc5bf4b89971a13dc5c44dd593020e9a6e8c6d70da615ea6e7c93503a9372e4bc8dc5830a136a6dec6030a7936d62b886da9b4f3c0477d83af1e19368e01f815e9b2741dc84b83af2109363eac2901899f712441d24b9f9d5e363c84b4b6399fa33ec5b1435786ae2e7c8394d8f876642126c4d5911dd5360631091c69aeb34ec3ba81ae9ae3009c3d08d6f92ce1d4a6b1c5b9301935762178524970f2e1c83b4d3b8d4e34963cf87529a4708ac4ba893903a934660e38b709a131dd43b5870c98e7067c0ce81d4986f12c436d4c23823e36925cfd087076a3ab25c3d09507fe42225bdd0851d5e0ec483b4b71837e0692432c6c90efd057e2c1886482b3057c0ac8a3c96d7056c0b081d496a325d40ea4b3d972a2fbcaea8bf29617044c08681d4956b016cac64ab192f22a523f7c7ef28052abe31a93a495572aac4084aad84861822540ca8116392aae01d92090fb65482554c56904892a9e3a2874322212a968c9970c816b00f4aae803d01692a8e2fb9754954317dc8b94a9d8cfe0a7254dd1b92d8e16b42f54a9983f607f47b64a978cb6575a54ac60307f5134e26987fa95275b1c53d85eb0b5a2912548c7450aa5207e2fc881e951f3ffc7f387451ff52a367e18fbf0e8a3e62185c30b04892a2e393818889830ccc260853c951319947144a87811e28ca540cb8f176a2f0c5408bbc8307060c542c17f005d2a0e05183f8950359749064a7f977a2edcaef8baa92a7254c08a4a7d837e4c1253dc3350296075253ccde72c4903b60f680ed03a929deb8a96948e5f0fc4397971d088929d6170922690870a244214a73a4721092538c3bf107914e6282853894df1644aba4a6d81e2099a535c06700c60752534c1c723b6423c31f844294cf0ed4738498380ae0ecc4c14a65807606448b54a63a4a229868f1846494bf1634945446b94be11ac7af84771e8911ae235846d1e95297e7a38f6294bb02840ea42e78d9e0b9a52cc71706364e7a52bc58b04150c565d58bc105ae2eba0d3c1a7062926c60d389b09303069c4c04857834e215a3fec1a70ff9294e0d396dc949f069cad84a4d834e5e4a525c1a72fa129260d39158948f069c6b1488d834e2232522c1a72e9d290e0d395729483069cb294a3f834e53a251ec1a72bdd19f60d3867c8ceb069c33a4a3b834e5aca51cc1a71f4128de0d392a8946b069cb714a2f834e5432503c1a7240d280e0d38dde8cff069c33f49f7834e4efa4f9c1a7279125260d3933480bb069c02e4265834e0992497c1a7125d25160d389488f0f069c9144707834e1c1a3bfc1a712891bce0d386f28ee3069c8d4453d834e1e1a0eac1a703a914ee0be851926d114e63c595b28a6f30045ff8b9718122f64c0f8c0683a3069c4d883a683974f1c50141c38b5e51820d3c1c3034e14f40e541c38396368c0e18165140e396423e858d008637ec0d383ad03a21dfc92b86dd287638fc6fa8df1059e27cc71d929d0566372a0d3c1cb034e070c1e889f6834f14dc29d84b303960d7451781a7088e368c2398770834f28bc36e853b0a72069c23086611b46072c90b8e58834f072c0d38e470a6e14e472f8da70b1a4284021847d0e6e52cc9434a2f83961bfc4fbce4d0b0628ba0e5ce1513ee069c7238dcf039502ce0c780b294674a3c01e9440946315ac2b185e88b5316a446949f79c2a508c0e1453d9b6a39320e1c1c303a24df46de8dfb1ade14f44fb94ad146127de01b86dd0e1639346ae83b5266114f66d1853d1ade27dc6c48e5507fa00dc947881124121f6c519818b2dd528ce1fe81a71c8e14dc29c8a3324ee149c39b92d10bee38ca519c3fd034e391c29b853924164a3c40688eb0b165d349688dd50bee4b7470649f7834e37fc723453d9ade069c7238dcf0a7a39344fb8e151b7a01141da948d1b8514f66de81a71c8e373c70a853d14620ec47134a318b2228be6d18e7f1c7e38646fa8e590ef237c2516c80b14571eeca144a2984ae0922513c5630bcd28962109508944709b490d4899806e53223bcc58d1ae11dc66d18e591c7e226470a41cb8386072c0d081a71c8e1de43b885370a723712510c56b0d65287e207930a900b00dc4024a1d8e8245fa50dc5b10bd119ae17b866a94334c1c6844a1380864a1a29ec53b0a7a0f14ba24a118b1e59f2507c20b101e203447988eb0d36156c8fc4a0d8b962cca4eec9dd16d512ee2c1804306cd069e0d384df0ef21dc43ab41a7834e12ec5068d3a897714dc29c84bb141e13842758b8a941f14e429b84bb170e13dc5c24a0d834e14dc29c8a0d16f62df2506c5370a7252fa505c0530f7128260209330940f07440e186ff24ae0f440b349f38cc21994333922b1be5) (ReplayFast.packedGroup 6 0x4236607831d164933f667e8d9b19993246a038c909d5b3ab42124ef7a152423477b8a871f394da67de84731e3541e62379078a6af2fb40db8c18999333245a953558cbe484cafa4f1d9e3a59ca5edc31917b5257e4af865e8e57365c97c872b05414d4685e930b1f7d4d3e0c29138a67b28247ab4f459e8a3e1299dd0ff202e43b41439034a673582c32f5337851a58d299ac82913014cce470844091f73efc7a990ed202e23ec885507da0fa1092932c1c524c94cbe4c68248a65710fcb8a863f29a54c8e06a8a68a643061426e531997e206dc61746af8abe1aba944c29f2b8228fa8f4c0432511385609291e89c1b108c22197be88d73834235847b1c291ea63d487a30d614c562ff83f2a60f2ebc0db8bbca60b32340db8c74a31b54442b8978a89a7134c8c6530389a2314297fcbc12d5e2ec2977d76117fd4b7e2ff83f8a4cf3e8c59f8ede8e1b1e7c3864ec1aa923b0493352dd8036149a87dc7a521f536f6ae086748bff17fc6de47d988f61f6296bcca51b3631e2964c4c708c54b1e861930b1f894ace7c8904f20d2556479852a99bda517c32180eea4d310fc21e93bb037e073495a4ed7808a3b5a88dd26917f13b06aa48ec108f2446a723c3351c8d4a7684a8f0b031e3d4a85bc289216d4a66bcb853ca52f0c1470dce1b054129ce2b485610ae229ca94acbdb17da0c6460f528d8ad215842f44dfb807e37ea76bc03d00823b5a945c17b234d4a0e9419486a50f2384b9d9486a5075cec96d4ddf884a377c215493b927610aa513c56b144d49f618c8be296b32fc461a831d16512d4e5a98b8106322d6293bc1c1034128365068b30a4df256c22152698b962fea933d0d508f64332932c1bd034113063d384c09e9711d47a5499589ce26524f8c14b13e125de01389769a8313f46a052638b165d324fec4fd13f916963cb85a493b319ec4ec40bf81d202fa4bfc02712fd230e23e88c2a4c3012caa947718f261dc2397c63f0e5d37ae33d8dea81db0cdc0764a75829629d24f0c7a313c1429e34190a6a4af0f24b9a5253898e106c2b083f9004a158c233524b804e15ea3c3c2130f0d491e2999396a48b0d4499046518f2619420ffc475287505c60ff817082370cb408d524182fe5b424a3c629128d48ee27695c2a46b13f477045fd86a217f24aec20712b92546ae389509413168c504522b94a2173a914c50117152df65ba8d4116f9488607d81d49b030ff46c05217af6a419a49dc93b08493aa60138ea8a1970b848dc4f63a13641dc23e8f3a9077413c798847d20d10a167b18424846708cc41d82848827104cb1d92929c2b11bc70a90caa4171a14ab591fe92d7571c4b55207a2f618628f9d067209e102c8314fed98663fb45f851f1983254dc5f651e9825207528edcbdd185a30845ce981f185d47666158c21179a56945ce502b964a303c18e8bea97d32fa481551cf97ae2f1416b8be69d0731f4a708c6e97d33a0c18e831717d140ae59a902b1645350628185071a8146f63ac89890a4946de04c8ece998b521cade923893bb277418e831719893aa64a58ea8950f102454351ad804e25b43808ff2a35325b47f951a781420912706d2411c1a499c2354b758a7e4f145ba51a1968231d418e8c908acb1594741518d93e629325bacb6d09ee13e45ba51738f1e58ac949516d9d8e42f41da9106a2cf252c29e48b3916614f28afc96d0e0d45667c28fbd1f763de41438f98a29f4cbc59c513b8f421d5a89cc0a307e944de53591caa26719e4156512b8bbe15ea894c7411d9944762648522a22f19d49ba511588ba0f4a87ec96d0dfe3fca87dc7270a7943e66f6976d2b4143de3bb8756a1eb59fc3ab50e78dfe0aba19ec7970679436e4f98466a1af29ec051895483070ccc0c150d1a8860832864c6370c721a844c34e65a7e61194732478784fe1e1a85cd4fb217143164c08e5ea17311749f483a2a16b0d449ec507d8cbe484ca7c46f98f4e196c37c84c0a04b2f645e48c07180a22946014779a0fa3cfc85587792049372e1d98e8a872f303c60484ff1649060e0c18b6a872b0e541cb8dcaa167061426b50ada7ae2ca2853c30902520a82850c31302fe2a7418747338e6656a2848c335127200bc0ea812905a52a0e0c28a82a1170a841525087855a4a041504d659aca083a841c1650e19387e1448e1ea10313e427b8b34a0ff3a6c5e38bfd2a962fea82cd07320b2306283ac503165d41ce8398b2709ea2ca2839c4f92bd141c65fb8c4717c62cbc835c7972cb141761e989812bcd416661f84f1165d3b4e33a86ac9bf7010c76946d58daa37ea826d7cb17d9410e013801b0ea540b63d0865f0eee5a22813c69117e140865998b1f05ae2c8a80ed2130f5a12ca807c7730f0a197a6bfc76d1afd401e20e91c89f430114bd04f7da8461c327b9c55f0ad61ab27b1c3fb099e10aa7b0c0a3030a0fea7afd0e321820ebc8864f4b806a50ea7a3cfef08023fda63bcc9b1b3631da7a2c6671f893ce65f5964b18113cce5f581b718113c4e5dc8bab171e56945da4efdacbe0c0a5e5cbcb18222e64ad28c149df33064b258bec9deb14944c4852c9de32f545fe82d7189d3b562d686da9d9f19d433f82ac9d770f4453e4eb3a1864b7c7a14ead8856143c96d4eab8f2a492c9ee4ea98c1215ea752c1c1039e059a6a6cbe30e2e3122691c5b114d6)))) (q (q (ReplayFast.packedGroup 6 0x3a860a78ea127b23bb404d90032cf24d545f587a1211a411a801c09b095a3f8629687a126a93bb613a8e07246e3aa4b3c921717fd3aa625684a70a5a14943d089890e4e38d426e4ea1829e4f6453e9237014e09d4013864b07fa0314069841f1d4259fc49a9717048e09b40b3831303e23bb4af84e6f8f2a49243ca86e68e5b1cb44e14e55927a1d4a6b7cdd123712a062d7975094bb015cb0246d18c662fca33fcbeb181a2f246078b251caa300a0a7c6d1029e07c425684a304e619fc52e8e2126ea5a7c0b38315028e57ec98d8c1294bb091c0a784ad0cfe5b7c13986d103e2128c32d864b1d4a5a7c52e83152392485c801467f829e197496681f10946197432d8ea5055e227c3a686750cfd1b460a784ad0cb61b44a648333049207c42518ead14bb48dc53e93d48da3053c0f88027018a034c49a81668cff3a94b4f920683af402c80a901a829f09cc0a78e2103ae19fc36884b326ea478c18a95fb1fc21d6426f8c76940b55042a946d194fa053c25991e30cfe075c71096df04e6196c12486d1238e20747b893568cff053c25991e304e619fc0a784b303ae109471096df0da3196c0138249055e26342c9972f0da2280a0ebc1d704e6053c25991e30cff0c5498341d7804e053c32e865b0966478c25982472dbe48dc75282af054a164c76997510da248542d7944b0bc9053e32e865b0bb2177c0eb867f029e4ff4124414f8cfe075c0a78949a38e2eca33fc1d7078a177c2ec865d0cb61094124826d24722634a44948d247219fc94141d7829e075c12385df0bb209cc32e865b04ea009c91b8ea512921cb47038d6f147e494418a472d819e03042ffc935244d075e06a8247029e0f142ef826d04e6197432d802714fa3a94221911703ae0c548dc93ef1cde48fc1ea8a8083af053c1399306829f053c0eb84a70bbe176432e865b04923a9491b802727fa270c76782af054a15ec76984650c0a58a43ab41d7848e029c0a783c5094e177c2ec826d04e6197432d85bf04ea009c91b8a7d1d4a0abc8db872d08861a1c769857b12ce1d5c30485ff1d52137ca5986b9134e5a7c0eb90710a8649344658ae7273a28120a7c14f094e177c2ec865d0cb6059c91b914b1d4a051c396888d0549053e1e284a70bbe176413681bb037a06fc0e0806d029e5014212414f8bbe176432e865b004e029c12380c501a60abc8db802f1da615ec0a7896727a2182204ec09d14b9400e8018f912c32419a992ca7d04cd25264a49324a327154c52bd19314ad185e30b880ca99b3cec7cc9077026a424a068cbf517f62fcc8e98bd6818703440618934a997478c2594fe1abf65dc48344f4b8dca16047a54b558752397c00e818892770eb4b3f9213201e28ec75a42a987460e942b48b5480530eb43d68425242635fc8078fe10bfe007449d40238552008c01454c9a65e1092a60d10308e63d5aa5fcf0908e63b62a46d48d088552ce04c91b727a151061f98406a637488c114440d8a5a1032864c81d1a9603dc1d4504b97fa06dc624504595d22b5418c8ad29fbf5cec2914ea1a096411475083b51fbd415601390c92e093cde3d38027098228fa40dc15510353cbe83b908908024262751c1e1263534fe2fc948091232b8c56a8ae911222b4a40dc0f72c390e2640d8388971b34fc7978b8d1e6d0aa682a82a91d4541be04f83f89fc359fc75a92131ba93bbe8bd83629ddb06dc5fd8ad528825672774c64b20ca3e442c28ee9167608324afc0270f42257a5edcbed183e4ef45ed4ee990161eec2e785a31fc110367748eed081a103c8374eed9dde102c77654afa0ca413c7f097a31dd552b67f989892d0952a69de8de72d093f7e8258ea1208a3f7c01c97a09f433e3c82590451f423f7a82bcbf11b3630ba6b7c2730cba196c01380a7048e026488b8d6f209a47cc82390570a5152360e38948922b24543c15357a6ae188490b547da09e4c2c7c84aaf97822ed45c78bbd159e1e545575479838e01b2a3bc26d08b9487e90f85cea887150ca20d13f302e4f7c06f8b9aa87f304c60c8bed2f0e2c9a82bcde70ac93ba682b905308223ba2754c24723ba3aa2a1ec0b120d5481e76a8a068cfb19f4230489f8cea5cba396c0272b7a1cb444f86da86cb16249038364a877004c1d44aa58b162a941065407ad265d12a02ccc5049150063a094a0a7fb48e44c688e1291219fcb9d53f18b16460a90bd217209d4fbe0698247018a107c737896aa72f007c9cb414385ba050c10653e58c0a1cd2493cc0f124e301a9f0c787226d4efe2dd93bea7b71eb49744a7f978629fc56753d983de1ebc8e053d79afe46e29ead3c9088504ee5d18c19184a04ec61f53d18af63b542ff53cbaf3e2b9a9e4c5af1cbd134e26981d4a78f110c07b92e6a78b28bc2bd53bfa3c60e8ca7d85b705a14eae32380f904cd4c96992857aa73f026c54a539b8a7a260436d5397803a06245355393aa0e486a530ca6128951a760e382668d2f385415045558d3a155434b538184de11729bfc62b24694df653592e6a55b18ac95653359c2a0a7a93ccc9b193a26445784d4b92b610f2675d279035127764ee8bea8687593c1a18ceb1a9531be637831919610d861b08c78a05f384404c840f1ca133963108248999340bc81483af206d13362158425099a2a5265ed3d1188d2d4e6648b53197a3392854d3350751) (q (ReplayFast.packedGroup 6 0x214040802ea0371db480d4e8189fa5fa2693c3172c952c3e74090be960f03c413c42999c2a0a62565d5f71a4d2aee5878abb160e0c5c565436f86de3b12ad3c0172c79074e0e9878510393ba60df8ee8ab470ecc86f43918722190c21e4ffba2163efc7fd91071d8e160444c5595a77a5742a74cf991d5e426ca748fe6ab23542460e558d903a10fc32183a8aaeb55d423d846d1ea1562668c80d6ab0f017c2b6522188821174910557daafa561601d80411dbd55f678d803d1db1122ea9a848aaaf73c6c7de84751f8931ee5718ae123a62b4a636d57521fe11d47a94b4598da2d1463d55759eb24414237910a84c7098c11254e98b1e226288fcd79221d2c367628fbd21ba35e48804ac995922c3286ad4e905e53eb68b88f5a9f53435488f8fad0b023ea2269c4950926134a7b0c1c708863d82ab9c9af088555861998298aabb41dc8b18f98aaa73e640ca8edeaa9f16cca2f554d804e381c4bd4e3ba9ce38eaaa4c7a3255d15d62ba8cc6aa834e5c8e555379e863d5498dc3b51ce536f62a58dbc9a9306fc2a74d279a4e13c46a44297852e4c6a934d48724d154d60c981951db12dc62218a6916e13f6e3b28fda9a9f1b1c9bc4b89a102331a5bfcb7f171213e42828d4eaa431e4c32a46eb8f2a1baaa86d6070d89542659980b115cd4a662a592989cdb00e40218e6c9e83257414782f299233244b6d8f40a9fb119415654eb8182033c0174c6998d231d418b8b4080f33c8c73a80791e394896912907aa9d337447005221887e10f407b9680a18f12442324a6b94d60b14910436186c21594863846aa63720e498d54e1838e06fc0d04309866a0e8c85c8a3b29f60e942b580650611537684b8eaf1f3235e484254cf9e8639c478d54cb8c562372a59c43707a5421e9ad90869aa31dc43c787991aa126be07989aea95f18ac5ca548d80c6110aa44d259242a05fc6f55457a21e430c1da8ecca22b490c88a54419c2a2232a02c12f12a50a1e98582869c0338041794b9b8c5618a45cd53fd85fe3ba486284cb14814fbe580852ca7b34bfc9ebcf23176d272e02a89ca960336741534ac396122b0c18b8b0096a714ac6f38b52a7ab163ca2b820ca7a343bc1da8ec2a79f3ad433f53bf91323c929cec5a31bd14d5e83b8e711f310c260ea830926694c6e49c82d2a4fb124433e5249968632542788ca2a47f1c9cbeb50d5a23e163c2c290d491ab23540c4802f093a01940ea521f97562ecc5d68bb9177613a44525207a79e313260fd2070a0a140c60f5207966a14045934219861e086418651f39f364c2c83d51b7a00609e2899cca909ca328a87ecca309c63252856c4e109ee32b283ed07d1932138464d4cd984ce09e2663d0ad185d31f668f8cd90632331a637cc6f18f943d6624927d17ed431e6f39625061e0c34340956a96fb275c6584b6d96fa2db283ec4f509d232aa401c32f10050a1e805902921620a1c85d501b8eea1df43c088b2a02b4eec3e493aaa0074eac3e4875a94f329e4a254b05ac4a44cc2334ac9960a0c5c5644fe18512387c3ba830e9ebb084c13f819f033a29ac77746038c064722777c19f033a293a545ceef0c3524ee11387870e52084c13f8227044a39643c3801d003e2a2a260cbad163a0c5c5d7402989823f8401487a7095212c449d8bb09e473c8c8638f5d08e23d227f0c02920aa130601486f7004e196c26084af095217742eb96c721ce43f45db8ea5004e281c4bc8bc317562ef45dc8bad177613dc4524fa192f21372776c65b09811e0ead18bc08053009c3968028829f00d4a504029829e00a43c18273075a1e84b3c8eb52426257c9df83149dd3071c0e990c48f07053c9eb87829d5335bc7ec47838f0609cc7ec8ee88f07053c01487a1242612b475482731dd21e0c77685250e4e3e8418a92512372298c3be82490c424be4a7584dc9f43053c4af80289ddb4d1c3ab91b90e4e1c94a208f709d5309cc77480290f06053cb1c8ea929963f62754c7a1242610acb3f900f0a2a417400e907c9d4701542d1921e98e32c8c0588ad4881b14145974029829e10347548028881b10341398029095a07c48014029805209cc3c1852d224210c65f68c19183e2c9c609831d24d510360a79679005209cc3c1840d094612b46028c0d181e2c945f58c7118051036206904c805309cc7768fa1029e1e0c01482751afe10ac2128eb52372137c1ea837b1d6e4f2c8108ef11d4610c446288d107d222b442f92d925ca2fd27d0c14f2cf23bb61fe814f04e61e0c3258eed095a35fc8dc8fd9295d3bb6774814f04e61e0c13a8d7f085610948dc84df07aa3f641e9852706f60fa4218ceb7279640847788ea3118a2344443885f08624b945f74ee9829e1e0c7744ea989461eb449d491596ea5f3c6934783829e1e0c3d0891521e91e0e754923704e6029c123814f2cfe35fc18991b917d2473c77890212cee05b47ec8783095a3ada754c14f246e09cc48a82472cf2192cb3f91f306262fa47d04ea1981e48ec6034915829e245475093d91d523bb425184ad20293bb604d8fe09d53053c13a89151c0e3a849ec92371d523bb4251901583e21eb449d9003ad3e3f62776d3d91afe14b48dc895f0629245675093d9246e029c0a78027083e59fc6bf91b9018a034c1238315126a0a94189895f02ce4084a258ef117d207c426e89151d6d) (ReplayFast.packedGroup 6 0x2d4e3d18752946709d42f680fd1cf50d861b0827502ca033405981ed0946057466e937323de0ff4138829701da17b407e8a0d1f823dd47868f551466443a506c27525fe0b842cc902b240e0c7462c436184ea059406680b303da128c0ae8cdd26e647bc138829701da17b45cf824906c2119479f92ff05c219fa2ccca0d164902ce14b815d0b3202cc318c0a7261e02645854599819a02ce13882d50b3209d42f680fd16a63c347aa910d1f82443c0c785870c6202ca5a9cf33141a446ca9a8d9b1979166613a82d506af17b41ab909686c309d42f682ad25063bda1abd68f1e66414c88d96cf19b50a5e135940f038e07b40e483571c2a081c13a85ed02ca03f414b82e121f6092453c930f0d8a013c8bb968f28f10aa640d8d01044d0a5e1ab920b281e071c0f681c91c2a081c0b482750bda05740b282711b820bcc16182a916a63f8c05380bd018e4c3c362824724d616641cf836109be152c5228e5512b60a5c2b2967704f90d8613a85ed2a9211ac1b0968f1e7d2d4e154835704e237040e381ed0392385410381650966206c362811485530d5c13882f305863704a0781c703da09d40ae816505aa2d4c2518dd7017a031c987824724d60aa4184854b0f46344c1b08b8696a709c49834357a33a09d42f68c7f0b320d5ca0781c9038e05740b281ed04d609c41238027055a0bcc97f90b909663b042a5932b1bca4ff49f48f231e7e39545a94ec1aa923b041b09677190d42e6acb845d24424c0c1184c7fa81e071c0b281ed261e04521abc26b04ea17b4a07919d18fe128c987816504ea17b41388247055a0bcc97f90b906ae3ad46349259234131fe987816505aa09d42598271055a31fa8cec1c702ca4672689c5ed25de3b04689540f838e05940f680cd022928ce0c78a330c63002c31851779f52530c78e45e98ade159c2f450db84ea4b4caa48779238e4bba507c10f281e080c03f8959141e08ac3e4856b0b72436c24e4a0fa81e080c04381ed22ee571c70a8a0f132d5726798904f08e6418286dc1ed12b2436aae3d76f22ed41d627a9074ab8b1a8cab85351afee4d4213ecbeb164a09f460555718e9a1d3c9cd54d58e9e1d343fd54c3a7ea39d28b2cc2b186630c447b8c2090b745947e18fa310b63a2a8b2d30b23363ae2852cfa31d722bfc7f7507987965ada44ec89d22c93ac623c907880fb429483d8eb1170e162403e521fa43e2eda5b9c59729a91dc65d18bcf17c6311c6248c45165e18ac36087710d222dca79ecf3d213a41ec2399056a4d7581c8485053988a2fe49358b309eeb438c7658fc31eea443273dcf99212e3abc7ba9084995f1d6492c8e7a98ff4c1475a8491178251e42e58c7f298632ba68ecc39165e2f3c61f8be309da229268dc4af0bd9345613a85ec9a2733bc6898d1b1a2a23dc68e4f35a0a61bbc79a5561854a5dcaa9dc0a307ed28e6109827f2d3e48dc51c53878dfe17b2954d1e32d8e12ca510c55f144145ee39395809def09d407e8ef696c72d8c67e43059c2a0c144465171a0361272848d5db21213f568dc876d23813e5e1d88f4c9d271dcc9c34e898b0e187c8bd91709a17172ca9d4a83a8be4aa42b4856f1505341e0ae8b0a99d33a247494779899e44e2133cde504ce4eacb00435786ae1de266ecdd723aa38ea660cf332be206dc88d4cb996ce342c6838cd319821c849db4c5b949606940e481771f2e4cd262ccc590b96337465c8ce92b4a316a7e9cfd71fa6161c7ea4fd78b0a16042bf8fd699cf31fc6cd8cae99b7311c5fb8c45067a32de2e596b898b3336c62c8cb72b4a339aaa6cba318722f3cad28c24a8f3443c8808fc112463d52789cf1317611f662c387d8a15706dc65e4f3f9e7e42aaa21c7730ef61d4a990c1d51c2a43ea77bd2ff1ded249e6008c0b164a249c5ff509f8c5638aa828c64d2ae136d60bc908f1b6a4b7a57ec6c115f93e866228c190c263122097c1cd025e26ba6ffc4dd28f24c82535cbaf24be2ef249cc5b707550b4e013893914d60b4a2a4c78f0a9134be26883f4995b0784a214b8ba9c248725c4c38f1a952a76ab08a9c9633025407d4b09961206dc58c4b7d88de41425b9c5052b89275e4eb8b7c950b14bc29985351a5d10365c4840d189127f61df843e93f325d46ff49d793f2275c2718cac90733dcca2a8fa0839727f40e58b73171613bc5c2430d861a20e45424f9d82ca0aba209c1e10825327e64f8ca51962140464d4c9f9f3a325427b8c9e9f3b13d427d8ca89e7f3cfc7ce8923213d52a6bd482aea267027c93750ad975a2f0c18c8bae9b4b047c2378da49aab1f446aa4d778b0a35dc2e84cab908a0b6a275d133215a32c42758caa9af3437c7638fbf1af2441a4cfc741133d2b2ea34954c93fb27f456552978c4252a287dc0a1252d098e03182629aa314fc6a850f9866243ea247c145091d439e1d690f885fb1d8c17e41a7866a069a691c2031a45435e17790e68ff307643fc4a0f83da435a4cfc587141d147e04d851e915722ac4cf5247865a491aae1c34f30b9410e3cf90428e67061c39950838f3e420aae0c6250c4e234a899d133194956f662184e7188d56d61c99572ab6703644c8529da0ee4c2c7cc448b89164a72999d33327554efe78e93bf1ce943f614e829b0252485283ed07d21fa3292a83c56b0da6541aad8c08112ed33ae0f48ceaab5f))) (q (ReplayFast.packedGroup 6 0x43cbaf97a509ba11947e39340821f00ac04381ed022a03ac8f68dd7095a1494296872704e20b5425395e70ad25e948e384dd08ca3f1c049d4ab23e100ae049802b021e073c18582751c220ccc19b83311bee060c257836083070cd419882a91fb20d7c7b8410f84d60a5c0878b6b022209c4015976d02b6060c25782fb061225640c3953e86131494890429784e2024c14b809304ea00ac0c184af06120bec25481ed1bae47b4b218e3b12fa0c2c1af90751d6a42f437f87051de9060e13581830222060c0498297818e02f40138962830700ac04985e904e2128cb2d976d02b6020c03f82750bda07b408781d5150618c40c1867f0ee656820c1c093005617a431882710946596c03f808302b607b408781d515065db413a88bb004e060c4ac8be90a565c549a78927080e0a5a3b9c2750bda3f647b895571de2184c7af46318946596c03f808302b607b408781d515065db413a954913c24cac520863110451b3614b8bfe8c6309d42f690db146517a631887a886175db492d42a98bda0cd4198968f1fda37f2015c0cd04d600ac8ea87730f02024c18584af0bd203343bd83330662367c6c282a917d2380a154d2b71a76137c15445e9a8263df2185c0cd04d600ac04982750bda0ccc19a83311bee367c6c2830b1c923fb48108fd92aae473ca3d81910946172c2878c3d17a6229462143ed851e490213ec515256d00ae3ec810f0ff609c413a827d0bd2024c25794130952495c13a928d16d6056c041807f019a07b40c18959084a10ac0518f6109be149c4b0802b150e29aa13ec02701261fec3ec8083021e2dac4ee815b00fe12bc254827103da060c4ac8a4104fa56341f683eb12aa290c3668a770c86261c6f992dd0d4215942ba90948d9b12bc254827506f6553c3668a0d1a3a3a6c507964b17d2420ca6a92b6950f0a942604a0f97e62f5ca0e8bf4941b30bc6158c31179a3a6c0a28d4e84fb09c425795f30126020c4ee84a904ea37b44be95c90dba3d6cac59403101e211416d82b11e2635d413e49dd8952508ca1089870abe517c9758a772d8e0abc789497d985e30845f88b9d1856300c74d879d2ba91fee4be87fb261a128c3ec810f02b6020c03f82750bda09c40f689dd141a07e42bc8f7303062564a2f8a0f14673d5485f84732201283e1388be904ea17b42cc8a0f181a3a846024a0f84e22fa46c94a0da61a043c13880271ec6060c5f449ddad1e2fc45ce8b2918622d6484f497d8fb2043c5b5808300fe0334a1085610ace060c10c4823a2ca300a3fdc7d90c63024c0ad84b3141e4aa40878027010601fc0c1827104ea0c2e3188fed1fb23adc8109557239e13e41858f29295e3b82318c5ed0c611f6606687a98126596a335c691178518c679980e920c90d8618482fb06be0d5e6178bf1061b2ca46938bdc86173ca488d430998122ffc5928b9718163ce4315923520562ec42df8d7485f73be421894ab0e5234ec5d942a9963a063c5354297983a306c60a88f7182109f614b8be91e7209f4aa64297a3b2300a13ece9b20a6592c3cc8b3c8433469c12440938126074617882ef095e055e16a9306814302843fd8605061502ce1d283a300265aaa049c0b302ae5ccc0ae816504e20744053810d017a091c318809309460a5c15482e105460864b8a932b0ede4aba10cc169013209d42f682190612137c17d827d0a56061c4ee4309aa9219fa10cd67704320bec295818717d10bee01595c4843359dcaa4821917d10aa604c868704ea0b5417986b114421ea4aa489e126561d341d4801f03124964161853d0c462ec45e095dd177d0a5e04984a302ba07440ab863102d202ccb9980a7048e09c413582750bda059414b82e105523dcc1d193ce8553026413a85ed2a9200ac351948909be55c475a8ebf04f90a5e13a85ed03da0bcc3d483091d6a2ec2049c1d1004e05740ab863101665ccc0538099048e031c086827104d609d40b282d503da12cc049829705c20a8c15486c5030a0c344f9852520b23ccc8388f3d1b3652ac7bf911b172a4dfc5914297804e0434138826b05e642e470a8dc110361b12049c2750bda02cc0ab973303a23eac0ae8631048e02f4138826b02ca0b541ab829705c20a8c0498cc101d2522433f4093a03244347e08f55206e17e4411866b0126440469790ee852f09d42f680fd25fe3f047648aff1ffa4c1422e94ec83a309c413a80b302ae5ccc34385ed02ba059416a81ed03a2128c7f182490c42471c9778cdd1d6a33d4665966116bd074613880b302ae5ccc0b282d503da09248f68d81287d055e0b280cd04d647bc05982750492055c9868dd71d5a39843588f730b2e33143568dbd084d055e06680b302ca07b41358271004e09248f782d504ea12cc6eb81151cc2055c15192832c7e109c2cb81d11072149a0e8c42709be03ac13a8e611bae08bc7e382fb0e9a1d3c6ea81d11972366c5f541d184ea17b407e80e90fb1055e1798a21226e0744acb8c5102ae542c6ef856112f903b604796ec81d342ac88d40b386c202cc14b815d0c6203b407447d99eea3f047868a8721dd03a60b281ed02ba18c408a80e904ea128c66e8fe30bda03f47ba8fc11e1a3d548879479150e1f64877944d220d03b613a836125de02cc251827102ba0a5c076816503da3f8c08a8cdd049236041b8856114661adc5068fc7060e) (q (ReplayFast.packedGroup 6 0x1e1455e863d081a18ec31c947f129209d40cf819d019e030489b802906c2373a114c96111621e848dd827304ea4aac0f2897d0ac617742ef859306fa3fcc3ba822925ee052c14f839302cd08a626f8275062a595c2b1839308ce08a496b497d91621e848dd92ab12fa27743d08027255646ec458897d1caa1bfc9bd49dd8f42009c72a801b222e17aca3783d1005125f613a856b0bae16b42d885af0bb200a44b1c39308ce17924b0c8b10f42009c3ac8e930eae164c33a896d0d650a5e14b8c8292b3162c868495586e20dcc2af943a886b18d421a45e98bd20d9a4a9c10f03a91d466848750926f00f4a329186924f1c0ca85491da86e4d14ba648ffa3ba44e40d148bb89d2599a42dc6290c563172411c5630abe357a3fdd1a327e64e9a3ecc16f25491ea61eb87df110e4af23c0ccb712851dce1eb92bc8ee31e3430996ca8da318a447f46c58d8a1e64ac946c5988a1e4c623463192e23492301c5f9047117a676b8dfa8b6731245f18b2f0a934ed497243279c6e0c9c6c144dda18242c420290bc89b7102cbfa440d8ede43da1ddc40d198d05a65de8acf03c22eac03783bb171e037c0848169227a2ee4465959d09522f021ddc26d177a2b3c0f0806f177e1e64abf8e2d176a4eec46488a710f20eb45d5806f06f60eec31992ff097312a45dc4433a27e04120b4c1450a5e0cb40f081090fc61f7c89e88a70f86232c4ed81690a86152422384df09722f0c8ae8bba880f14f41618a5287db00dc9fb43998a4206a2116d471291a08b21c9c017003e02221b0c05b01f50d6e0dd84da8617071c0974227858e089a0cbc1d90162065a184c6d1178d0bee5fc8d9b18890aa631595dc852f31946498c972b4a315213ec7672aa1087e85d8219a206100487541f9991a2d0463a97b9191505fe0bf8f7483db16cc48e41b99d9a443c1d990e4830755d4636417f82fe102476f8e6b2cea3b8a0bfcff71f7659d4761411587663c02087c4951a8903a62d1821e81071bfc04140c788ee3d4a041ca2726e901fe8568c9f14d500ae0638111018e020c03f802b03da25da063c02b0192031a068d3611fbd03360748f32818f3af401540bd84d60862043c72916a501e64c083a8805700ac04380791d4a01e4015808723aa031c06680a704fe084c3c281c9066a0cc425384b1095a0eb4179809907960efc43797150ac2165c803817e80f300ac03c802701a2031c04380bd12c503ae8368fa281a300ac0f68087022a01e453e409397da2e646088efd183101e6138802b094e0574043802700f207b407580cd06d6254c13a84ad096247bc135815707da0b8416a80930492109c96d8311290d024e26f8a852632024c28a8d1d1b360342075c02b00f20efc0ae808701d6031c437855f0b2e2c2c0e3826b021e009c0f682e1055a089c70a950c81d701e401583bf0796129c2568087075a07b407e826b1bae47b408782e11cb233940bf859710de005c71a80ea82ff0ab4232842f0a4a41647fd410f805612b40ab40eb885e149482c8f9e81270d6c04990810ee102feade8b3281270d6c3b88d9b20fd01f62c58fd280f309c401580bf078a09d4258975f144e12b4253809300f2009c0ae82d5010e07b403e97a5022a46d45238d45018e47240c2826b088606e421994d124360afc23582ad021d01f613a802b096202fc51384ad094e024c03c815d05aa021c0f680eb1616071c6a2826b00fa445490d859305c21d64235810f96da4b5a03ec02b010e091c0f684a704ea12c405f8a27038e351406383c5095a024c03c802702ba0eb407e9607030a1b1482c8e15267601f2075c275005612c405f975f004e0574253808703da0454075804d0492254c35b8f41248102fe138802b010e0f4c25684b1094e024c03c802705aa07b413a80bf038e375c05e80c704d61174087818303f20e4c0c286c5148241640bf8be91e7907e63d98027075a4d3c30191dd239257d41cc853d062215842b886db1da60b842b294e88307043c0158087017e09ac1e9845d1bae091c06380bd014e071c25684b1094e024c03c802702ba0b540f68759268e07e40c1839321220614a449059263241c46cd8e9b141d060e01580871bae3eac063802705aa12b41d680fd269e013c0c1885b20ea4c620c1c0fd26323e9c8cd8ec6821f00ac25684b1094e024c03c82d5075a043c98c8c1f26a1043e01580bf038e12b425884a7012601e41d681ed0eb207e46d4905926a102fe0ae8b0b02ba07b40ea802b095a12c4253809329ce021c1e989b12bce15a4bd2856b0abe01e416a9121209a009c0ae81ed0eb245eca859699009a5012049c275010e07b406680bf23de1094266826b1bae09c40498a272ebe0fec13e87b3145e473429e82491daa0b0cbca4093810e07b4066811501d609c48f780bf04ea0f4c82e97ab04fa1eca03cc4df004e09d40ae82d5005612c42568087075a07b407e85250a5a24dc1388727021e029c0638183038e133c2658181030e06141358247009e01e4513975f078a262c2bd8dff0afa486c15f82e122b231dc8cd91c280f309ac16a802b094e12c42568087075a0f4c22e80790d0e024c07e8fab214a470c6f0907104ee3a6c5f981cfa4e62fea03cc2d5005612b404383ad01fa01e498c41839a0e043e01584ad0a4a14b4393815d03da24dc13a84a70962021c1358dd7022a) (ReplayFast.packedGroup 6 0x4d1499443d78e4a4c02114c0c91ddd087e95f9202839f009c4cd926482ff02f4458414f935e196209dc14f0276165c114413b829e165c013839903525384932973310de09240098015002e0124a6f821f2e82292c28f81a90e9e09241eb94df075a1d3426f92650a760e6434380bd004e4aac09d85fd0ffa1acc0f281672d0629d416a8e1903ce3dac0bf81cf17ee58bc62341cf836e07840e745fd8c8a580a09dd0d3045e1a1c01384a5093a314435986b91afe406c15082a5047e0b5409d86c50a82232448986eb1852312c60e8c3318862f9c42d88ba87af19ec33a936104b6580a10fc597103a11044ad96030cf64d820a7d68d088a087c124814f0f4a07a413480a10341053e10f91b3088a053c124968d29c21d64a6f881d0bfa02f41eb88b12dde5db436e802b04f2095cabe926509be4aac39b818b03ca059c9ad82d5260e415c53a8b052af6179424e820d075a079c40794e910a20c9419181b7179e229461f45fdadde1a520a7d68d043e53843ac96ef0492537c40e851f236617f40a78695877e205a2fed625055a2f043cf867d149a129400b8372829f02f4b7783d7043e1cdc0c5976d029d0f5e7e98fd70b1644320a7d4dd161a053c1eb8e731cd63b346c68eca87af00dc106880f11e61a5488f90e4829f3f14745814f1e35087e01380cf018224d4b7791b3045215848da930f075a15f43ac916f01925a3405e902d043e0efcbb684b123c20f5c1098f5d04fe097463943d7804e033c06089350eb2489c16a92ab236602f40c583d704960cdc1348c7301e2045c98c82472af651e46d78a511eb23d3c7968d770d1617f21ebc0c92dde4aac01380cf018224d491386d3155e2eec5d983d717691b4e1758278843f0efc21e40e796e2472205ec0e7017a0324067821f292a164c06080270dfe5d7c2f695bf0bce490c16983d1245e1e140d281bf03d218d61238cd8843f510c10f44458eda609210fc0bd0eb2039c06480cf033a067c01380c1126a18d42f68c731d760b541d691b3144e137c10f92ab07a2129c23091eb088a09a49be93bf176e1e94b414445a3d609e422293bf20ad18d669286310ef628dc38581668c63009c318444584ba348a05ec0e7017a17b422285e183ca0214ad844458c6a158493294e101ce02f42f68249043e0134153817b004e25d48d38257078a01b205ec6350ac2157c8218729088a02f4a9544458c6a164c8d996ef043e039c95585e10b2609242b0855f20861ca435b88e12d1a207422284a92e8911163ac84df088a1c2c1574635843e039c9558399035214eca7084df0c6a1b4c01592850492238404184458b7e5a342228d81193a326c649947315e11b4e369870b13851b4e93294e1043e039c01386d28c6b4994a70821f01ce009c31a86d38bce490c29b85af009a01b44ba82a68c6b039c0d4851f066a0bbc157453787a217b228fc1c924ed0cd63a7874d0d4e28bc2f3421f8b2a08a4a09821f13850b4e3a7874d0cea4f1210fc027043e1e7c38096ef289e25c43a9422981aa033c437421fa8b6039e0739451004e039c04989671fe6177c2ec85e3045215c49bd8335043e0a940148cb3128a0b24511421f81ce024c2f1802712ce17642ef82290c6e15c43d086d305a6087c29e43358a3e09b419a42d3804e039c04989670bc617642ef82291fe60b849bd422984e61e84013857b2ad208a41698e4705e5147e3d0802701ce024c4b387571fe6147c2f1945907822e2a28fc7a101ce024c01389671fe60f4431d85e30da6445c503867514ea087e2538ed482831e5c37440e78f42009c06a85212dde2af489793470eae164c501893d049216bc1369487088a2522049d44f043e1e84325873701ce3d0c86080930a3e52b485885f71f4601044ac409383164aac13a82730f4246ec10f826d0e6e039c860864b0aa623bc3ed8c131732305c5f68c1915b213840498141195a00cca1b40e784ea4aac10f826d0f4246ec139853718262ffc5cc8c1717da306456c8c110c6a039c27081e10f3a05041d895008a6f4aac10f826d0f4246ec28f837d0a6e0d7c8ed451f8a3e087c13687a10b26252419a902f0e9a00a451791ad0bd5147e13a821f04da16c490d92e702a6007428f875906fa3fcc7ae93428a3f009c2c991610bd624f41698e28843f18ec3d091bb043e538412488e11039087ea27863b0f42029c04c821f1fe628bc37992ba843f147ca2780a70132067c0ce80c1019e137c31d87a1237609cc01392ab0e9a5e5c10f81d5088a266c9e4421f84ea28dca2791eb0c7603e49be802905aa10f493e89611ed6087c82b8f1d06be619449190c292c34efc67e451f8c761e848dd80270eb21d5c0d48593127a147c2d78d1908892526c2680270f421d5c4b387592e66079401387a10eae259c3ac8593127a25b492a83350052057480081a9034a033c3c2c1c702ee262a19ac7a1237609d401392ab2a660cd4ab48785268e1d5cae6896712c51e163d0833502ca504c157874d0da628bc1e891608da7072404c80a7054d0cd6a0992ed04e61e8413a8229235a0bcc169833503ca052c800836103aa29143ba86d326ea3fca169c22904e609d4013877d0f0a18f4206968d0c7618dc31c801b05e6052c0f28949033a033c0608eef05a6007c95c8247242925260f2814b0c7a092494092b484531e848dd80270452)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x32aa202d0ef080a441a541c3ad261d297e28c962494a7067c0878c728eab354cba5460f8c1e3c322fec58b0ea9081610285fc8fb31624c14477b8b06585a276c4ed0fb10086010877a89af1e8c26b4147828e5462525c0631b59123e013821304fe1e848b342bd891e0af2522c1c71c19290e1ae8fac9467256c8644343a3560d0a516c5891515288e20794c0941f103ca5f47e9866642823bdc0132b691c4e2d794068c87145c3f445b78a361d6226bc7272c4512fe037872c8207029c081439f87d62ab21cdc32d0f161b043b4439187f244cc1f943779f82372c7d843758ef62f0a176c037008239ca0e9c2ed04f106be0d787950f2e334a0d7cd0d0f3a3352077c643087a0e7c1c88d6707220ddc321843d0b5e0e7c1cd8807141e157c40e84bf00de06fc0e380d90b6e03bc1c881d30ad610b41ba91c7095e28dc1c980312446135c26f9279035e4fba26bc1a309ae416488390ed1e163efc3899108941f1e9c99c4915922a2db225fc8070c8603bc1788441097e09e2506d411302d0dde2af83770849201e4038643087a0e6c1c884b28e271c4c6ac49379f22458c82748078c8610f41cf83910abe0ddc40388799ace1092403c55f0722190c077843d073e0ddc1cd85af03a611042b587eb100e21e48e382790f620e4c97787ab0d664f5a43cc643087a0e7c1c88d66900f190c21e85af073e0e6c3f580ef088260d413c47eb8f5a4ce2099c03b2eae063c00581328ec7340c67886131a091d56204808f251e2a842fb8409126e13cc96847139106204c107466b8136009c0238acb126a31ca320c05f0111045673581151e19185686c83b31d85183e20490ee8b93084c13f946900c6019c6394565838e423cac6422d8f0e08b2261cc91190d12e60e682cf1c7d099e6f293ab2d52099a242d101076a3b121ebc64107ad11363b687750efa06aa225c33706621066015827885031c6c140938a88275cec2b2851703510f665e08c6705ae320209cc19308f2010c09c920506cd0ef625a9624877300acb9643b79962366c640438182f60ccc51b804725010dfe0088bb081a34614047943881570a3425484af02f607940158027250240040d280d1019e119449a8a4b01564a5c97c85230e524ebc1b08d250e0629f2055c02703ca400494080cf126a292c254817b034a0a3425780d108ca12c41bf80ab2e7e148a055c17b0f3e146439496d301550dfe3b78777087636644b48752851b079401393a113ee030c9404173a2023d5473c910c815f1bdc77640ab9dd210f2049d047212e1b9484d407f98be3742039c28d2a0d00465d983ad00222ef49558bc3176e0d7c25784a30d625b64861837306da513c1b893830026005c2af85630752488c8748fcd223222947684011976600ac56781e1141a150c463888503ca2edc0498bc100e6111c2548bb90892112c5dd817d226a2f0c00886152d7a567a039c09317822ecc0158acf03c228342a188c9114e01cc25c848713b611949368baa80e72ecc5db835f00562b3c0f08a0d0a8623240498bc1114e12a45dc89db1756052c17492272eda42ea008c09317822ecc5db835f00562b3c0f08a0d0a86232445383ad06da12a45dc80110c662eacb638de5215d00465db80931782111c2548bb908922eec22683ad06da2f0c3c78bb306be00ac56781e1141a150c4638885119221e4466853f0a5e26a44d2838106fe12240b980ab00e602bc3da8011077a237c40385cd0e26189470788dc80e700ac5678bb301562edc22384a9177211245dd844d17861e3c1af853f135226940398011100e183c20983d52d9a4be403f417397862ecc5db835f0832105430983d5177e4be4139807e81272ecc5db835f00562b3c0f08a0d0a86232445088790a7e0eb436e8173076e283c1bd80930cd6493423f86b9088e1792049c3ad0dba024c2f64173976e2ecc0158acf03c228342a188c5115a5abc0b986870cd61e841dc837d175a1d7c3aa8bba8773288c0b9c6dd17662edc1af802b159e07845068543119222841d6847f088e0db40b98bbb226a1ac48614173976600ac56781e1141a150c46488a1176e0d7c23f84470f2a121408f96af122621e40f2818b13522694224844f177205cc1dc837b04e631445d785a5175505ce2e485c50dba07842a188c5115a2324489853f075a01bc03880732cae04c416a87eb0dd6234c3da876307b205cc2614a2397662edc1af83ad06da11d47a14a0f8dba2ecc5db835f00562b3c5de81e1141a150c46288ad1192228443c83ad141e0edc1bd8a230966179462886b92aa23aac16a83152ff619aa511cbb7088e11fc3358519177658943af93611759283e5d98a0d075a2edc1af90cd06e60db41b8930f002e444c2b1936f08cd283627a8bb6844f1dd43b68787044d27865678bbd177e53645c746998cca1a62318c6a70c6235d24eec0a726e1266e94788110fb620248aa803d0bee023c1f392d1017212d4a5a498b801236ba4bec58b113125c62cb94c492c711f452f49618bda495401449498b1e47ea4a2c02b07925a42477c05f1acd22ee2c28dc3076628b2452c58529210226015808890b74a3cbaa880b0aae36c23ebc08d22861f5c475943301720c6cba6478581462daa3bdcb1d063a2eba380c5930dfe0b4cb9746e990a20c8a0d5c53d0ffa4dec0d546d3a58a250a32cc08f0fe2) (ReplayFast.packedGroup 6 0x55549778f23192912666c283a3147605ec41441f7895a128cb5081e5093207dc34a97d506e60dc40e3817902fa004c2b083f92b19126625684a3095e5a840f2849902b60184a2f8ded0ad215940ea8439100d07de0d4815d05aa07942a7876f0f1207dc25184ad1bca12bc95596a10056029c66689b100ca05f45208ccf103a4ccc8478571283e316c23582ad18f22bcc5ce80df1969333e6668065094607940ae854f0eda07dc2568de5095e4aac1d1856b1ee6316c1568e00999b12b425196a1074a0ea42b485652fb512660f2854f0ed612b425196a102ce29f491b8149093244c4a7d85690ad6563408784d9236932ee4a195d929ad32d60ef93ec8f631ec4b41490f8e0e5b7a486c047033a28da451cd6700be18d2363cccd199e335c6688cb50576243436388a31976243c05595bb19a936164d883a49b073edc7f088ab1c3d35de29e8727198935aeb6f85eb05a6109c2d68a03265d2abe2c592cf041916f69a385bd155d35266a4926e9abf004cac64d55875a17b26a9d7890aa535466f6945f0ad203bca69843916d50b163438758813302641624a538132294a34bc0990d2d113604c844c8cd702643354229813208a23c2c0990f0906ae04c81aa85a70264169470181321c0219ac0990669101e04c840680f3026403c430581320c12087c099021d0a6604c82989a9f026489b4d45813236d269dc0992641134e04c84d29a5f0264aa04d2781324ff2691c0992531347604c927c91ab026446a4d138132510233ec0990cf9227e04c889e96ab02645aa4c73813231ca683c09927c1341604c90a89a0702649cd47ab81321eaa680c099266933f604c93c899cb02649cb4cdd81324b7a66dc0991c29336604c8d44998f02649444cc581324c52660c09922bd22ce04c88b2997b02647694cb981323b3a659c099218932c604c905c995b026472f4b6b81322daa655c0991ba9301e04c8e5890cb02644324b0b81322c2a4d8c0991361260604c898090af026442b47fd81321ff2527c099149d293604c8a4c949302645244a478132291a446c0991119290604c8a40947f026451f4a3d813228f233ac0990ce928ee04c8a3a946f026451b4a2f8132539a503c099201127ce04c8a2e937f02645034953813227ca02ec09900b924be04c892e8e0f0264383477f81321dfa4a0c09912811bce04c86f28a7b026429e41d581320752490c0991bb9222e3d689208e9702644a9474981321e843938a2e8b4f01846b3444b9c425cba09ecc09181e302c4df8cad15ae078409e8bd9195632c42a3413d8e9230246568ad703c226fc6078d51027a029c225888b1805112e6068c09118a475c466871715ae0784605852f0896169c8b9864d1762502435f86c1180a2f248df821304d224b45cb45a789be13942d38c0688971c5c60586df089609a45cb4749995a2b5c4df8c0d1816303c6048d510a5e16641cb920d118a231c4838cb117b20cac38b831b0e961d2436f9050996327044de8269027e2e5a656c271137f00ac5f58c0d181e302497d8599137e029cc1c8bd90c5a300a4dfcc0b181e2fac6048ad725f616644df8cad1ef6450416a84be995b303c655c4f7180504f6607813d17d60c6479c413d9812303c6558599181609a45cb813d0c86301c27294d9195904f66058c0925de184c09e8cad84e22b5a655c4ff03ba48348e89780911311e4444409d813202741224c9da1fa4962580cb010351326e2578522992f446c5f5415981320564b194c938132196c79b427daca2172c13e4c918b0a4e72645c6a30d5615ea5a8c09903ca2d42640c1f122950f0e02483c28d5b12bc3564b5983ca25da4eac40f0e822d62427c041109d136e1d689d487ff136c87883ff221131fe31d93bb278d222623b8f588bfb13c4444444b865e532a19bc64704f10cce9a483d286630adc40788f30dca11ec39f855484ff1b947ac41c9901e23cc34c40998132112a0e0d3632ea502668078c7f190247546dc83370662394413c864b190235ac63f8d85251e203447580370b1609fc04c81c1289e02641fe841b230a38ba0e0cd85251e20443ed81c10392390c0d1947b082217f45938e2f07fa0ccc19b948729263762640d413013131fe04c859504fe531263ac02b0c6931b62c583ec84ff31b472883ad04fe25f46dc4c6d813235ac1e7900f08952a8620d8aa08dd71b04375451f892212ca193c583271102667018e1101320cdc19980a70492521c19384250a3d319ea37937c8a3f0cc428f94aa8f0f1d343a7878698cb16c49c94c5d892238d2596c7a725d12cae5908b2d1656474c5974c59935e10fa5cfc409173d2f4e2488bd28273102c09c4c558812461260bc4c711c1305681b83b51d392f4e96480252e212e7e2fb808f23f24d14bab489d823e22725c5c79930292e1e77d818f20ed2dc60ed949e96b32d642ad8e8896bf3e5c7394b598b0e1a6c93d8932818f031c7a143c380c20f0c04445a9869e16a2162c2c51cb12cf61768f1b006a3a2a171c62b04a900b6171802c95e352ac77c46418092190255ed4210abe5182557c93d0ead2ab647991689543494c4378015002e4632545c05727f1183e04f89af07ed1566404880f0f6e23cc1c685592311101630790ef080242fc2028fc107fa4984bb683ad077e3d547648a5d21c12a1e0208d57285635544084a858562)) (q (ReplayFast.packedGroup 6 0x2ddc4c98b8517060fa41ca938c895739140fa85970a6612ac96994551c7a11bc24f8b788a3b14d4298852f16c22d9ca6d8b6487c7161c0a8c3fd083638c472983e31106204c9478dba829f06a42c381f50b2e14d429885330a5e5c0420d85170a3a0dac54f8d311a8e5c1c0a781511711161e0fa94231ada5144ba08dbb104a392a284c5310a5e11e402185890816219a229c8812df1100e249874f19b90bf61d787351e5508c629a85332de107d672b81f50462384c23e8da08463100c6c38509009610841bc83730b2a36ec72585352eda0efc6b68e251b2a370a0face531cae07d471e84531126240c3328dbb22d238120fac5090806361c1188e130842012c29a85310a6614bc550886f06e6159c0fa8d2b1a7234d422d814e83eb08c470985090806361c210804b06e614d429981f5093e34a20fad16f0842012c1b9849f03ee488c17e84cb024e07d451742318a12395c72985870806361c2988dbb008a1d5471e823106ce218c8aa867d1c62107c40342318eaa38f41188861080238c4a31857107fa5272118c4011c620ff426391dd17a608c23aac5310eaa3682430c18b1b4238143a088c31bde1a140968a5f29ee5e6c68f84011c6120a61fe84011c621f560888aca8a13395c7298e450a121f54709840b112e22f44348a6f1b751f5672285091ca6395c2018d870a6a14cc0258da10faa21bc1b98dbb0b2a392cbb683bf1ada38946e180570ab11f561fe841d2dea38c2284ce5708f63682201ce571ca6100c7228dbb0822368423d81911556355a201ce571ca636ec2848e1308063682284c5091c7a2a843ea8e308807142471e80a70a6214cc297835d08fa100c26397131a651f5629a8d591106204c6ab8da08a131f5470987eb1c6214244148e448a1310442844829883620a23f5c5350fd636ea414d4512eda392c1b68d6d1b760eb41df88259b8621d471247d5807e1f52403c4c71a2d1fae6ac8d5b11051f56207929a8f6314d4299956c8d2b1cd434a478589961d2a3b1c86903225c2a201cd871c62384c2c6847d08060f8c43e941a8e6b463c1c246db870e35b2368c3af07091b3665a8bf68d8f00fc34ac58918c10e1e29a853300ae0ec41c3467d88025be22ffc09f0f09153eb6f8e21004e5cbc2c993752cc60b4a17ec4612446144c70341718c56037c30586110a5e53644c89291006623148eb884924060b8c412943700aa50243ea817105f90fce2c986ff0bcd07de919846083d71014886401183d607940fb8165095a00440158821121a153c68c876f114507de0f596a12eda07dc25684af255617fc33e869507e519f633e869583d65a84bb681f703ca068453491c68cfb1ec4b50801103ee12b425184af005609e49dd86cc8bff00442568d1a83d7004425684af0bda07ac00881f7095a128c25792ab2d42062c2b286db0bfe119423184612d32045c01285711f520fe41568695190636bc07545ffad421cd495585ff094612b40fb80110db61594b5092ab095e507c8da86b10f6232043438011095a128c0158027048e033c060872d126a0b5415186c704f246dc0a380f118e619f45ff83ff218119f63b1867d2c5e077c6878cf51a221b4467c45ff8e6a5a8495584a3095a07dc00886db0aca00ac0138fa9019e03042ff89350fd633fc73a8f1d08d622641f6854b18e63c94027825d044e5a047ae8cdd08791fae39a96a1094612b40fb85652556004436d8c0326ee11aa39ad6a103ee1cd453482a68e6b5a8495584a3095a07dc00886db0aca471c6778cf119e611247de930b21751b6e2b2973306e60db400b8463220633fcabd8ec52202229486e467d962e2c443098b128acb3ad421a93cd06e510d675a836d20190fce3588c832ee253c2008d6a1095e12b40fb93852a061eb42b284df0946079401580111afe197c9ed967f0c7218dc0cd83f3086a57b452583731d6a4ef45d890cb204910d61f981e50f5a004432f863727b6066c31c84ad270a10d49308248886b079421a815d18e6092221aca3900510fce0f287ad0022197c13996a12a0612bc25681f7270a15946bf8cc509464aac015816502b65db4365890d2502471c7b890e7197e411c665831919ed0046b5084af095a07dc9c295030f5a159495581e50056514422596df07e6004421a8165121a471c261c2af176510d625784ad2dbe5a84a2881e504da066c21a819d049110d65238c670051066e123928b0341004613681c72a065a8425784ad03ee1eb42b284a30cb619f4955844b28a2079401580272bda319c51b84c3200247ac008819b0db610d45e5835f1d6510d65ce8c21179a30ac21a8adc8db74efc6014011895a2ec4b5080108987540cb5084af095a1eb4b6f84a30cb619f471092ab0896514413987350a7a27cc36d8a750022130a2b2c63b14aa484c22196df20dd12663728d6483ef12b425181e50aca33f44d887eb095a5a840f284a30aca32b42af837103ee152c95584af1ee633f469384992d064f6224cd6a1255612b40f284a303ee144c2a584991bca4ccc20c46959eb254dcb6d456583ee128c2568de50a265a840f292ab0a96126499984af0056071c0bd8d0500c21594a698d45086e158415c8a9323c915960e281e5095a07dc2a584a32556144c0bd8d0500c2059cb50801306e6379424c9333033a071c69384af2e2e471c20c88612d06) (q (ReplayFast.packedGroup 6 0x31f245ed1691216204c8fe8d571ced22e60208e2291470a2c1564897a77649a244ad09911071cfc84a487fae5210f22b2c5651d6a10d41b9837124a6132c00b85632b5121f611f827890ef12a491148759db23d0c2078f5690e710948e38b26906320c42294871894e30da437c58b23f500e601f8039008a399a433d1090e82442a386c861088a1c32430c027235120a63a6874f0a79008e6f28022904b168c24c480792da2922401cbaf1b362ef2400c79701c232d23f5c46523c6468a3e1c1e125c11efe23694ba8d1b17dc1a8820d155e1a3440447b1abca2722219c4332b391da63ca8a0c874f223415641f5a8ee00a2000c0011aa505561d395eb02aa07d230bc58b1aae1cfc30b476388163efa3aac0372ce11cd6067804c8db742647cc8ef313364222368c8931511137602084dc89e74b3425944dd9aae2044904880911265054ba584f322d50ffe1ff84dc8d2b25d4527467d881e458a31cd50f07a2059413a86ff0b265d447108393089618e42d68a211536280c8454659831228da322d625133117be1348b8e840f2efc5c78b1d1376079e0158ace82ef2dac02640fb892e340a02fc67b00be1aac103829b053e05dc00f8025002e164c2af817903ca0a9c53d81a5014e292c3a7874d26ce137c06c91ff226a4aac07d91e312d61df432f86c503ce2ef4c0a8ae718f62b7207dc40704c209e431d80fa840f05ec9a58247054d017e0bc867b00be1acc05e895e840b0b242dc822b003e223202fc179255619ec103805f09be14843a785190e9a542c359813b0af65fec0f29001040a0674067824700ba00bc14585ee8c0f562c6d78f5a8bdf029c0378279146e40541d691dd0bde485caab8eb722824f2a2f7cf7128f908160f29001040e538494082490d2e081413c823f1c8d017e02f81a88b0f44fcb61405f82f219ec359867b0546017a29ac027129506ae12580190c8905e6055879f0d4e1a9434f853503521d3401382a702f206ac10282488af7009c39645358d4e0354258837e80bf07949a3922f1a324e649188a3d0d2e011c4a8805f05a10e6e08f8e4c829f053c1cd4533829e200a298c14f0bdd14be0a791568a3b053ca52411b829e046a286c14f2811142e0a788da8a13053c3e144ab829e200222ac14f0ed1114e0a7892a8807053c48043e3829e23721e7c14f11b10e567e884791e410e1e35186ab12b50e16024914684cb099468342fda60e0b54b4f831482d305a45d84145829e051419688c9118a229c3e195ab13b507d6639946882a3164c33a857a829f053c17e83c5150207d20a7c151029e3892118c11f08de50aa0a7c2311c26053c0fa804b06970efc9894231870a36ec72583b51b420d2c71e930b1ce20ff423c8e4517a638c41188e52870b35b40a88e25078e01846b3814e869711ccb7b893085fb05447124231aa8621f433e4097812a025c5b5415184620bf40a781f51c2638f40a885610b26394c7258dbb075e1b4443987b71102218c33e8a5b1c62102ca318e4482a307d417e8e3d0cf208c4709834b070e35b40a883af1c961bfca878165079e51549ba8df914c648647b84151870e35b40a887b711be218c439888106960bf471e82311c260e541e78e4b0b423c1436e81f528aa394c0fa8679029e19f41c243cf83ea053c37f94551ca602f441443878462384c1c388770fa60ec401c9196869708c470983cf1ada00e41d883870f6e218c1a543cf82a21edc4318873110207d417e8e3d0462384c0a783cf075e392c37f94551b421cdc72985090cfa391420f8e3082a308c470981f50f621b440a843cf87fa08c4709839594b636ea1c2ce310816026c72284c7080635ca1a5c3fd06c616247294231846207d42cb94c5029d08c60a7804b03ea165c1d68231079e392c1a583848463053c02581f50b2e35b4118834ba28e448c4398e5307fa114c71842fd829e0bf402581f528464c4c1a58d6d075a21fc438823085fb0bf4709434b83ea053ca2c8e450b2e14d48918e5328ce38c217ec2fd08e6368217ec2fd08aa368217ec89510e20bf436887b103ea1b6c725950f1b210bf644a8871070e35b417e889510e21ec40fa81519b92543c725414f9b42361c0a7803f0a6214bc729840f02a2391423c87632935054672983951c960f8c71281f502a238f46c3814f081e162433c835d0a6614bc62e8491025635cc17f8e31084a0d2c69083ad0a96153465943e39b0e053c01f83af0d290e560fa81511c7a361c0a78e53081e162433c803f0b261bfca2a87370e9a1d3c4f980271c0a15ec0c7891d0cb2376c3038e3082a3361c0a7847308aa1efc43489331ca5053e6c381f5029e0eb47098597072a0f8c6d08e4b285a20d46b68dbb002e0ecc7128c5d1c7a12ac0a88e44895711bc0c883fd0a6214bc28588c110264a3c72943e383ea384c2cb977b029d0e560fa8e130b2e053c1d68d8707c60dc41fe841b1b4239147298191095617b4325839489571bfc0fa439583ea165c298852f072a142c286846f09550e560fa8597117222f444988ed072a154c255ce3d0e6e51521f1ce531b0e1fac718439588de11521b5c9f30bd5053e6c381f51c2636840a783e31c8a06441b597331b0e39140c8836b072a361c72281910a66127c5b784111ca50e560c885330a5e129c5c1436b83ea165c29a85310a6614bc28e836b0956) (ReplayFast.packedGroup 6 0xe64599831717ce48dc90a9353045e279c5d3439f8f42484c45b87a1242618ec4f6831717ce1ca41be89f3073e05424a5d25f188d22de05e8b3291172ccc619888b25a6310c62784a3187a4a9c45b885f25ca24ce1398bfa9263313c5998931126630340158c4b17f60c7457392e525ea06cc42e8c29183a214ca6d8c4325b24d7c13c4933895a24c66278bfb16664bec623492b80562b9a48ec27b0d0e0aaa455c17b05123c1a31ed6152bc63e9436b88aa88634d8413a805f06f90bf621884ad2eda10c43d6832504ea2ffc1b9944f06e210d400a96f30ac64d5417e44318c7a24743e6865f289210c23e6cc190eda1ebc3d08bed1df22ecc94a81b71c3e3dc2218c273123a30645f681b717663dc453a843115e248dc3e6463d8c7a18ec13a891d0192307456c8c1917323044ace88c523ae4dc47d7491d8962513cbb69733064a0dc41b98563002e247443b8434923b0abc64143b387663d3240bc1a9102d242e83c80289203163c2c5911091bf165c49348dd8222025cb1948db827e4a4246cc62b0a19230e4708248911b4c9c12447079a8248a45b646018c021814383446b8bb244aa057c7a700560e4c25485dd152e1eac01380af0bae517c38584af0dfe45d4a09846b18fe5b1c44682ab02d1215e491906088d7175c2ee86f7137e25e442b84a9095e1bfc55884cd238e326c500846b2dae437a451c65b02a1224676b8dfb1f4500e601c8b3b1d0a00cc76e40f781ee10e407783a890b7168419340a3a7f6028c0ea481789162c9a34ed3ad04761a723f5c6ff2e5d1e1e1e788c48ca356b430986508e9711742da84428db7162c42d4331a9521ac2049c3cd0056059484c8049012650b41b9909b0662106c7cc926100920dcc36e8f3b07fa20d42b1857d03921b6c84984a125450cc679d942d055e504c0498d09009220d42b0855f2086426c3a590a320920cc47cd474b8e7e11ec65443319e760104a168049106a15f404986dd21360abc10783310392202484e95871fd21fac3959022812750b4157941301262f020e4c1c91aad18e631c93868dfb1bf43a794548e5720cc40a82b323ea002407446fb8dfe5d4422590d30e9217b2340c5af09220f14a1383a3003e488c2b186811c425ca452446ef8dca55da366c6ff0796513cba885af0b5a3dcc96985e48d131e1c7b94649829654b2307c02727422d422b3ce9b09062d72289d33304ae4052277c13f2d85135635d87110d121e2c1e7951a894b156c9ea445b9e6a1bbc5be4407808a39b21bcc043008254f21adc0411cba01ea01dc03b06b604c4054898486b71bec4079402866f52146ab42fd802e119cb3f93db2bda0bf42a6878485fb0d6c98b422989aa53fc14141cb9d8e568c8834185825656da064c1cb02ca05740c2812f0096009c064832503ca28f4bec802f1a3201b20c2c1cb0192012c8a39445030a157c52581e513ee074e6c582ac8397012cbb69147055e0612086cf5320c643fc76391071e96442a064c02b0096381c98794452eda451c2b180c9025e1d6423384ad039644240c18816812b043404a9588830b03249878185094e07da0c2c0c9288a15848da930f025e061468c89fd030632546518ca127c6328c64a907d09de4aac6544185825e03240c281832492205c8844185a88a158c0fb8467092a381c0958b0a825f0324987812f095a14920a4cfc51e363f0c7cc94011f7904be98780c9095a04ec29140e78e82213a064c1850192039c0c283790ace15842af916f0096451c9879447064a052409781cd048e074c17e826d14aa08a400f833685fb091c0e98de70a32144c26f80a705fa1b7425294dd08ca0ab44f0826921590bf612381d30a26067c20380f104d2116ca7e82fc880f144c26f80a7080e10be15789e0880f144c28c8247039a074c88e84df014e0b04217864918b204b4203442f887a14f411484932df90b061a387b283a7379c0e680d90a32144c26f80a71b2e1dd43bb967f087a074c525922705aa0b04114801f13e21cac203c2ad13c10b0613482fb11221b145c586cc83a7036426f80a70dba3424a6e82d503a609a417d8891171643d20e9c4df014e074c4f0412f8096039c0a48095030a091c6f38519033a144c1bc85670ac2157c8b7914709be4c3cbcb83f70c1e2a8421d812f039a0364053922705aa0b0445193c310e214f43c48891302a1b32160c2d5080e0d1c983414981ce0614025914722de067c1238de718e60b046808a5306f2159c0a3814929d50b0615782ad19b60b04150418581ce0de42b3916f00964c3c015946901ae0a0c7038185012a230c3a584ad085d230e2a68337085d23065858e06917b5ef46248501185d039e0158027261e012c073895728d2381c8598dc50d020cde253922281cf0c9404d828314d234640d281e9224615841fb80e7243a0cda40bd09521fe3efc885866511790ece1d98f54864b205c1929103077e0db240bc3bf09222552192c3bf27060efc1b8855f06e6004c1d4849106da5d0488283bf06da0dc42af837300260ea42489093077e0db41b8855f06e6004c1d484911ea25d041df930f06da0dc42af837300260ea42488fbd224a084440788510e82125c00a85610afa514440b8f0922022e7c0c790eb109e0c94b81843705ea0ce446090ff29a6348c25493ef148e22c415792fe9183137c208847b0eb2)))) (q (q (ReplayFast.packedGroup 6 0x307c5948507186906b6390872d0a0630bc26f87a3255e1cb42788503185a5b9c26f872d0a0613c42568c2d03b62b746018bf1186202c425780bf2d1e128c61587810d7e3fb416b8bb7216e2f740b683172f0638ac42e88550eca06b442482330601076e25784a303b51cb63908b2f09be5caa390c3fd20e51b5e7788b1f063a2f1a34ac74d0a4d18e691184652481183e2608be9055e0a9435182a0891b0b84c2c442f9bce148a1bfc0270d2906b645487e7091a06d40d681068207036408194e08533225484d41a581920f4a0a3d6df24aa3aa2042c9f70531020614684a701020b9417582d52d9a079401580bf010a1e944db82691e2a051c02f9361243d051ebd7921e810b00440158a7e81030a340f2900104e6004401580272ff609a48e0872d0ede02041e3808502b625dc4ba802f0c1e029c52781a50a4610f426f84c7028e0dfc14589e086ff0a3401580270e5a02040f2808512ea069400897fb02b6183c8e0826912ee137c3b5824706262d4406c80a7094e1e2413996cd085e1a1c05f837f1a9a31246228be317462f3c7d087470c560cac360863886ff60542a08acd15a62ba45728afd11b22312146c28d06fe0a9401581e5051a009c396837f23821db413486d723721c841c083932002386c1244721870224341578d19054a19ec34b437f804e0a34396815b03ca47043b6826906fe0b4436bc8ef25d609242b4819a86ff00ac14680270e5a00440b4428d85d61b5c0d482732aaa5b341bf85210d621e0c14646d781aa0dfe175837e8cd706142f24639920e100a2f4d111221a3c3c76590e30b0252f22f1cd3d1a5639a467045a999be34a47348d368af3589415644dd8dca3f120b8c1711c3d04be210812e88db11b426e42058eda08120acc11102b102660e28098860b07f42d4417b838e0c12093c12702f5134e1e88638815f178c05741cd808a1d52087c1cd021d008600f8020897f3ac4912449badde32ba23fcc7318b5117e204899a88930d742f444318af220e21a1c339068501fe013807e8733107c33542d38b260b4a1a0c79f0ea10c160dd8304837b134c490410f837a043a165c28905950a3697f910e84e30a9433d82a103561a720edc7a109e505ee24d8e331f710486251802b2d3238d422f84cb19b2005c53e84ad146d02fe05f8c47024260d45e04121817e311c2568bfb0242312c3cd80bf188e09c49558b3303b60a341a0885d086230741cc84df02f510c605f8c4725a609c21ccc28d017e311c13892ab166630341fe8c330a060d7c83d97330eb10a3605f8c4704e24aac5998bfb062e2f9c99f8271017e311c9558b3317f60c5c5f38819183a2f040ed8c0d09be14446198c4306be00ac5739509051a1f8c450808709461a1c61e844908fd0a3605f8c47263a041c0828ba701c201bc11d8c2919024052138c121017e311c008893082f726ac495412182422ccc05f8011188d0486136817b189e048460e8275031654245fd831d0f222b9c9798ba68243062c090417b831605ec0908c1c82f702fc62384ad17f605ec614827515ce062ca8480bf188e30341368ba7263a1f7c44392fd094630f20bdc27515ce062ca8480bf188e1eb4b79826d174e4c743f087f7259a02fc62384df263e2f9c1be84ad0a9d04863ce80bf824214fc05f8b7f189e2ccc0bd8be7051a0e64625843104e22b9a218c16d06364b04053937124010e66139828d97f6048429f80bf16fe313c0658b3282f7048429f80bf16fe313c599817b01962fea0bdc17b174e048429f80bf16fe27bc4f5827115ce236c1398c4a82f702fc090826904da24c20bac06f02cd02fe29f817500560a345fd817b02420e64a8280bf1b362ccc3628c4329c6232c89e82d526a607140dd8ae702ce08ec03794b702090e66146817508310a360158ae702f61ca40ba8c4b13de27ac1348ba7027e4a4426f87e482f704845998c3309f22f9c0ba8c4b00562b9c94888d110be05ec5fd8317258505ee90c8bc082eb09cc5fd8121166630cc27c912d119644f41398bfb04ea2b9c090853f04da2e9c1cc9591263905c636b8d828243062c4f789eb0862313c3c7828d189605ec138826915ce2e9c0f0832f01be18ac2e98c1d0c86310c27293e729b2264476d9813118a04fc019857f02e2475c4568be724060b8c0ba875f011a1f5c02a850902421ef20bdcbc1051a00ac13c8bfb189610c462784bf183a13ec30989d3128e5eec614817b0476541445590032da60a9a25fc02b15ce2fec2188c4f01aa30cc27b923d30725eea146c27515ce07842188c4f051a30741cf88cb227a09cc5fd888b13da09b45d384bf116910c621881e50e4226cc62147218e421f1e290984c8e434ebc5f381750e4214fc136826917f6078c3628c1d116e5ddcbba935f185110c601581e5017a2e9c3e382790f423c548dd8431183a310c5f3981f242630a23e3cba715ce07844f789eb04e61e946258f152376307462189e30f8e04fc5f348b789ea30ca445c2d5051a30741398bfb04ee30ca1cfc78f2c210a3629f827317f60354619828d09be13dc215813b189d0a36445828d073e313a445c39912651e764458c46873f0e7c9b5888a873f30cc62384f724bd0a361cc8c4f06720c74bdd828d16650e66623879d04ea2b9c0f0894b2526366c46288cb05aa475c89e839f18524f7c90780a700de) (q (ReplayFast.packedGroup 6 0x7a41c640cb9862032c5988011188a040c62084e100562b940f0814d17f2066462681a1017e1514316869111922f944898bbf0b4a12345e841a181962cc40558be5020631040158ae5002231140f08c31283a12a461d4199829a2fe40818c4100562b940658b31002231140f08c3104f202f49d78be5033202fc3cf81792dde306c13b941d05aa449c61d419981962cc4015814d04f24ebc5f28c31002231140818c4109c22b940f086dd0a8a474c46282fb187622b416a95572b8e4ecc2bd91e307aa0f1c4cb414d81960204598410381962cc4081808117f1040e0158ae501962cc40088c4503c207944d98c4d02fa5f6c28b8c1b073e232c89e81a1014e1e3c61884f7004e4c745d295052002033c5f2893506320754a9c810305aa01bc91340cb986200ac57289e913ca032c5f2814d188a06642d48bbe829b032c0a68297031607c41428f7f034e0b54aab8bbf095a452c60585ed0f82024c6c941a7852e02fc1428bf90f2e062c0658f7f17ca053461d86bf186200ac57281d9067e249442e8c4d10a606c449f8c4081972efc0a68c3b052e02fc35f8c3100562b940ec818b05763134282878b0d22069c622854526da49344648c410b7e229c065884317a20c44b9c86330a5a106c1f4837b0242309c605935d1c59069e15d8c4d029a30ec14b80bf0d7e30c40f8828517f2249418e82d52aae48ec0a58e1f059631043ba85b9030e069a15dc2bb188a48645fc814d18760a5c05f86bf00562b940ec81712aae528c34380868577486461882970a7e13e40b8955705f50a5e0a68c3b186200ac2578c4509f216cc5df96cd2f0a2fe45e8912d1192229c15d8297188116ce5df8be5186212bc622802b15ca27a44f281990b53313490c8f2917f105362518bbf029a313490c8bf91862311427c802b15ca076489688d110be12a42d49557068516a60a68c4d188a48645fc8c3102e23ca45f2414d988a2efc90688d110be053416a82eb2ac62fe20a6cc4500562b944f281d913d248340cc8be5119644f45df814d1862566c5e884a9017e552caab8269174a037c084806f2785032e61884f901962fe228ec4a9017d129611d8fe0871b09a478a4297aa0a09e2142d835177d09c68eb89dd04a5066e0a18da682d318a43cc93a48243048412593bb02d20e32090c19b024210620b4c1431d6a36041d6802b04e212bc0cd86dd02ca562c7d588910242009c106880d11d609e4142887d04ae096c25285fb29e21a840b44271805609c4008819b0242050c13c93bb052e3ab46c0823b2956364a1c6d58b02860e347af427183360eb475a802b02ca562c090814304e209e41258f5f050a0e366c791f71b4d0a1613c8257255109c609083ad1d6a00ac0b295a1062a066c0b08393028609e4138824904b6092415282590476344a138c76b0f6659a412482af04ae09c20cdceb500560594ad0812100de0a1431d96f32426110cb82878901b2066c9e58e091d6d066e142863b0886071c75a8121277622c452a8d7f02c205948dc8d4f0ad20a5c4c6819b1b2661641ba429782860922146d25f0b650a1675a83ad005605841428a3716d609b4af64285875a3ad40b2815b02860a142d4828d09525c1482a8b2d0d960a5a146c2851d6a050c09081652b4216a40ad828d0d96197c3d687cc850b3ad432583ad0056562c0a1889122ea0ff414285f129023d7a146c5a91ee10486ac581431f563d6cb6680bf02422e1cc1790bb2d9a02fc39695a1024242fc2e28b0f215e0eb40158eb50672562c0a188911ebe59bc407884505b20ac440488150f6e05840ad839322ea434c71a8487094605a490c8f73245a3fbc15980591ba633241c6824b13b210b41b08d3a8243562c0a1872d2b42224475a8f5f2cde202c3dd880d11d60eb40158f5b072604d4b6a81210b961b943bd94f121be437433c978b0fb24362090d58b0e5a3ad47af83ad00563d6cb6a813502862244b37881110d605841c98f0d2f5a4404883828d0cf20484bc5845f21dd0a3639687068287181c19c872d2b423d6c1d6802b1d6a025c0238273048e09a4ac58fab1ebe058414696cd1b2620848e08d8f0082500c0a180d70d8a1dbc2fc880f101a0ff4b4a9481108a23acba691f91736172cc1682d90e761b0428e46078e5a1d1c32583ad1d6a3d7c1238d8f0bf2364c7ad958b280620248a9804700560e4c4778279049629b411b82350efa002c17a91b90c0e062c30747478e5a56847ad958b0082500c404880f22a621141238d8f0e8e0ac416c8f5f1b2617e44ac831d0632181c00586028e8f3d6cac58041045e1d1c69f8f5e8e8f3d6cac58eb52806204490480411f5600ac04b804707fa035c0c58003305e0c7c1af8cc914f242ea396c1651d691c86bb48b3928063d22383d4f114862c3a303cfab0c0d16a68908779238d1296448958b1ebe364c8fc87410949141e24896fd284d10c66ce84310a450cd62c98083066a13a2281c0df0ed1100e38b91b924a21ae413d884b080513c6207813289d31bfc7b983f2874b0e8c1d2856b2df9138e32e87a5005628a413c42bd894e1192091d39113b6048c15e43018bc616a4a4b8d4319c620dc69642339f864c2c86041db96ea1c1c48a41ad835a076c95584df046630bc2718957185908ce0d681db2556137c27a84e912ae30fa0edc1ad002222f20d6c3fd035a) (ReplayFast.packedGroup 6 0xdf405e8a3f058e111416742c7858e14f40b1872719c9006e013801b257618dc24742d387fa423c8e3417f875a09d41e0816505aa05fc32d8027100e5b7c05387a10b7e02f4136827309861a1c4b88593044a0b4c540836b0e922dec394815d02c64b3451e84cb0846291406983d507f6075406c84c105460c2c22384bd017e1da4af844bd8e521c3ca3a8ac315921bb448c8853097a4e3c2708ac68997058c0ae8a3d28d2381c8da887f1632062452344c382fe196c13a8027100e0eb413980bd0782130c3d0837d088a132c70389f1074f0e9c17944cb82fe0eb432d8027100e1d6451284df088a1e844c4837d04e602f41e0816505aa029c2db841f01a60314259893502c613f400f85030af2132a281d1eb075a12746e3971701b202fc82b90711cea3c9478e876915fd13f652688d4878305fc1d6890b017a1e8413a91750726134c023816106fa262432c417f875a009c32d817f091e5b7c1e082d32efa13ee8908816891f009c4b686f28783164c32d80271ad505fe3d083ad0ea60df40bf94c92d6a0054136888c82ff0eb443096df088a1e843a9898902fe09d4a28802922ea0e4c1fc91b9238e49c41568bb282ff0f04a2883ad02ca13ec1e0865b004e3304b6f84c30f4213f44c4844506fa05fc5bd82730a06471ca5580110cd60a9a0bfc4fb06fa1e844c484fd07820eb432d8163091e05fc292448f8b5e4aac251848f2849140ea69906f148d13f63ac84fb87820eb432d802719825b7c26187a105a6164c0a887490b5e0e441d684c9ae66471c40b43c18cb60f0426444cba3fe38021e0c02719821e841d6859506d61c9c3ba83c125a65ad400b8a4d0bc913261d6842b084a196c0138cc10a9e0df4997401b80364aea261c56b0ae2158c4328e20897311f45af44a18a2e6132247c01f16a912366178add1856300c9588c20880313f4c0a43c98f1e13ec9d843af871e0fa49c643a58eba1d9432b439f84f24b9cb4088b0872b3f04887910108da441a1c6cb49168613845a3438b9f323abc7f39097006e0154648435589220e92100c1fb04023e1217dcaf715d62be45778ab90d82342a15dc70905810a5e3818cbc850b2adc57184ff15d109de88381cb2852437a132c48b1639089632e88a2821f045cb468d250eb21ca43cf8989021e146c26f8269055e06862608a6a821f0994a288269021e4eecbc881a10b62095c12494691c0e08ac1578a3f24d906860cc81a10449043e087974484cb128477a4225844a471c5ff4225833229f431a41a196f60abc260411786aa045c16a81790f3e02f4c134117822e137c955817903420abc96b813b107506863858165022e146429084df02f21e7c1778b3d2556062c39b968d027647ac96b930518ee54dc090945706be528468e90ba822f05e43ac410f9bca4cca039d25524361e9c0398535146903f678d8f4d1eaa22947394063844a018c3a54077977a2b3c2818b8e808716449478daf1022002c3ed8296800703f43f9800308fa010c18f8077207604c408b84730342204c269810f04ee134c71a8c5d090e40d4bc6804316720d747d58f8b1ece3e0c7c08f8d08020ebc3fa919e821f134c08b82850cf238d4869810f092609947c48b032081099626484cb02c205945b582650972157c37e428589a609de81f8b031f0d03f63f9800300860c7c03b847320661f4c40980430fe60c7c0d0800308e604c4004811700ee11f481d82770cf238d462e849301fa0cd43f586fb125e009c23542779d3e40f433c8e3521a63174249903107623e246e1880520823f743f585930dfe490c393848e84df0a8ca1a407780861fcc09881170576204c00181a108e60bec03b826f18ba00243e980fd057a1bea137cb391e3d01de15d867b00861fcc098811700ee38d48698493099209bc13b83350fd6164c24742778fa6204c3f981a1000611cc02181310012045c15d82fb00ee317407e426f8fa6204c3f981a1000611cc02181310012045c15d82fb00ee31741ae838d01fb0d7459c86f104ed01de17d82bb00861fcc09881170012000c23981a110261f4c42387c5071637ac1428b390f9219ec0218e8d1f263ecc1d8898300ee3f2407e83350fd61bfc90d805f04de4082142c35d071a2ce4142827687170d74158838b071a2ce47468f6f1af63f221c6c3350b26249c014438b85620afc59c8e8d1f2601ec16d83ad076a1b742a78fc8867f2204b7642fb90262ce417d4311857a23ba17dc2bb09a60d747d580430fe604c408b82fb18ba000c71a8487001206841888fb51f9e0e542d083af07161edc43187632f4d0c463f980430262045c15d82fb21a60d74bc684cb057a058402e8d67054e21ca17dc7f3000611cc4098b391f790aee40987f3000611f459c8fc4852f103c99442859d1a0ed47e44277808601ec7488e8f1d1a160cbc68e3518ba121c74385a107161edc4318ce92f4d068623c800283330f4468d8199034207a604088dc834f045c6d741a18342164c2b08199008e00ac13c8945277623748e483d10056066405e82790496011c12385ed03ca28dc48690d702fa275c47d41a18332011c015824704f20f4447783932bae29b20ccc1990792495c25485ec833306640159449238e44841e8928d0bda45d41fb93bb04f20ee404096470a5906662698165098505368888f111f8a2a8c87941038f4a))) (q (ReplayFast.packedGroup 6 0x47e481490bb035a1a14096978b2179063616a800f0bf23e8c2c585bf0106430c6ab8809101e20348a9885111d608d483b87410ffe213c190862b031a0d62094c3c70b4d04467d18f430082003c2fc858b041a20248a994330472484477d800b216241dc0888f430252062c0c98391159504a67d18daf1e85049615882af2345003e17a82f7001e049409490bb055e47fa094cfa32186248c7a141259e86003c86182f705ea049485d91ff05c2512a092cfa31aae203c479917920ed003e17b89dd1df60bd47d1858b010619ec85f8f430082003c82782a3298e0a7c14d8fef024a04a415885a3041a2c2c404880b102a1eec6bd821b1d72092c1c983ad05ca0702007cfa305ee0bd47a18083217e19ec4ee8efb056e203c406884511d641dc007818b06360c5c93183fd05b20ac4150812502522302007cfa30b160e5404190bf1f460bdc17a8f430bf201041cf89590c9a193c2c5907705f20adc407884510121a1c13d8e0f2176512c1588daf05b6003c37185c10a1619cca41439f9f46162c17b907705ea3d0c04190bf056e203c4228319072a42eca2582b105b10e567a1982f1f450bde81482f720ed0e4620f90bc871311f44ea4379a57a4e8c9484355877e0d5219ac3bf18050c2e25a83e08603443c88084751ea90b261ca8f5483130e4c51b917503110b1e0e6820c850f18ac1c44271908207b2135cf0121c6102486c422592d21dfa0ebc0df0d8632d41388854838b06b47bd417f806e39f440241418282529ca4f41518e9e1ac2089c45b1e61035e314811281a70de478c408381a6020c06b817f066a05420bfc17f0bb2009c0e28571044907160bf80d30106009c06b846b048e29ca0bfc6ff01a65d4406b80832dbe009c2d58e210e020546123842a81a70f2c069408382a20f14269802b004e035c37f859302fe0cd4adf8a2724865d7c2748083084610ac04d80bd038a06c43d18d4907f507160e2950b24b2486416a80d7075a0ff434385bf03ae1bb448c88cd01964a74af88e9b2afd075e37f80be838b4864992827882ff054437f865b0cba227c01385d9044a24bc392860901ae4d1c20f824882a3134c01580d707fa1bfc2c986870b7e2a04ba896df0bda258422585ad0b561e8416a801b0e92280c2a7836b04e6108c2158a4509e60f5404d83fb25a65f6cb8f844716c605440e291f302fe12f20e2cd0d19aa330c7948b6882ff1bb4aa2891919a2334c5ab88cd30b5054650c86ed1236217c0a8954516e22afa0a8cb5b19a5035e06b86ff1a2a054406b97510dfe02f47b9415181ae5d4437f8f7301ae1bfc0a885ed01ae5d4437f85ab0ade5b7c2b587010b5a19743a48d77259a035cba885ab0ade1bfcb6f856b0e0216b454085e50992381c869415181ae5d442b7856b0dfe5b7c54085930bda352c3a4839081af0f1401384ad03ae035c0bf81c50a5a14943a6874f098e1cbc4f98151191618ec04141c583ae02f437f941f1ee6009c112833482ff0f1406b81d7095a009c37f85930862352c21f8679038e02f46ae40d783ae05fc19a81d7095a164c37f84310e9a1d3c4f980d70796471c01382470cb61824112417f83ae0cd42ec86210ef200ac1e883cb02fe0714136824928d22c648e58a47005107160eb83350bb2009c37f8519038905fe0eb84ad02fe148a119c4c72f1a00941fa42039fea01ea0ebc1d709d217640eb80270dfe07120ebc02703ae259c89d41d781ae0f2c37f859303ae1e941f995bf224216b41ff90f9013633720ebc02b01ae0f141e586ff2ebe448413c93bb23920ffa0e9c2c905490716a0f822482ff02f429241538c56044e3c9865681af0f441e283ad01ae044c2c48b3d06c621b43e9930b1d163ec46e68f1a8227035c1e883c507960eb48578eb91f46015c63640d787960eb411940d3a6261b3400b86fa80cf034c157806681a7019c06981d280cf035c089806681af158c069968d088a075c3ac84df017a054c14f80d70b6e06820a9c0d30ac65a3422281d70b2a158410180bd18ca09b4135825702a609241d685db25ee19dc18a946907fa51f2089c1631046187416a8257049209ac136856301a65a3422281d70b62292c3ac8595017a16fc089895301ae0ff420f817f2442329c7b182871e39044e51e81d505aa062426b930680cf158c06987590ac24b9c00e801f048a0a7c124806718ce126c01585c880cf111490d856301a64b9c00f829f00ce0b3c16a8561003a0914124968d03ae1d6426f817f0226071413c85b70bbe15ca0ebc5b1017a09a487c92e7243634bc00f8067068a4e520e2c39f003a17249a040d7802e009400f92e71b5609ac06b824881a716542b185610afa16c42df837d0e5235f4b4690430eb20b1c2f68a4b09c6091c1e284432a6200acb468a4b08861ca43ac8d7d1fe25ebc043837d04f2565490a81c50e520c3c22297af010e0df417a873707fa034cab5894f093a327415782d50466075c58485e303c20c020ebcf1d03ae4c2c40f90b0858f16c4394856120860df46aa417f875a006c0bf82c708b905fe1d6801b0bda1e7c94685b10406556c37b817f0782004c00f968d20860c2cab98729198e31921e0d2e706170eb400d82c7aab6054a0bfd55b055d054e2f6810f84d6043a00dc3ad02fe16c400d826d24365a2c1d6817f0b62006c32d87a104da486c9738153003e) (q (ReplayFast.packedGroup 6 0x704c2640c3896207040138167246e04340d180c32fa904360e084a908ca29f491b969f0736336c19f84b1086204342ca87052bae0abc54e4431867e070425787590ae90e6e26c93f30d061a5a1b7cf5322163efc87f81c98b1e072219fc4a908ca12c40e084af0106237c989867b12e2508c0b3969f002e44c432482a10d4e4fcc2ba8f53220e3efc87f848b0735018e9dd80628383070425782f105de0b5426f8802838312c4047c08f0dee07043bb89bf2a8d0706254808f282629f4b5a8013289e106cac680170e0a020c2ca92610f5607041b78a1b01061c1425487ab284a12bc26f8ff5005616fc065848d2af624049fa80cb055e2ef4a398bb48383292491b84af004e201c2eb8979054e149a047c4a9011e070453e833f08c2110c20d8324867f261cb9993130836357a0e0d423130e10c2047c4af0952498436e80b303823c3424d808f09710706930957d095202cc36e81c11f863ec476f857f235e023c74541c1a4c255f42c284a901661b740e08f01235e55dc7359423067d070625792612afa161425480b30dba023c25c81c108bd12e620d8aa106da2c32047d423011d117e87191af1d950706abe81c108be55dc86c449b9e1a4434877845f1f810cfe2548987067e0eb4218846108362a84192843488c329f440e4431aeda508420d969c867f0eb425492610dba02ccabe849b2eda508420d857d011e3b647868f0f1dbe3c047888f031aae07fc2d081fb069e17dc4048f0911a611943338ee6811f50842b1857d2eda106c1fe92612afa12a405986dd08623f0478d8fc31f623f147dd85a103fe0d3c04785f71f7a119423082011e8a12d419f88d6886350842b1857d24c200acabe86dd09723d5c88881ff0862440a25cd2612afa50842b1857d2eda106c257802b0dba117c7a790f303fe10c4875449b89520eb40598d09095e4984ab38565083607021f1c6c107c511a623e84711ea1116e3a08958800b4534002445989725882225d45708fa54da223c0091f8a11f478d4431872621da1fac3fd00de0c9413583f3954210d21f0cebf26a640aa1e0c41b21e10e7e7ab910308da44221cac35d02424b1c9858fc11f223ec4372885a872300247e18f991f8a03ac7bb8a1c86cb3e6478d8fc31ef23f143a085f908fa0d921add0e308ba3ffa19ed5fb28f90c7e1ae91eb0b12160c041910c85f31a449e042f79fb645ca15ac24f18110aa634c889b08b10a7e127813c84ab1e14233424f8b9602fa095ca3b1b0a04ac23440f181e225d40ea42418afe45444ac42398436220c84d4235a12e1d04887421d848e404a10dcaa710cd07061bb811508be1854877418d9d9a43947e288a5221d054e2ca9254822316542f540b78e7214ba048c57f1f8500ee76591291d5d003e00a96b4801b03540644009a182038c85f800f20163e8c1238efb251e202440a800d0496095c7f785a3043a00247a18b871c990036006800f2016091c8e3948705ea43047d190770122038c7d58f43170e213c30980ca801b43047d1800f2016091c77d928f10221f6c83b8f43170e5d5c05b80070016003401d4107867a216448985a48123041c17a8fa301c642fc0888eb9006e192c7d5800f2016091c13980911b8622ec4048811101642bc40a92090f765c3c7f780290b4635ec2e682b10dba0bcc1518f4320522e1c18f41078c96003c083900a8223192c007900b0222041e4c68247020d044617a80910c96003c8058247020e0904139827501c6054c1fe8d81236204449aa88e12de62b3c5718ad50f4e1a3c9e58d9a82a7003c805824711223e8c07190bf041e202c3dd880d11d6192c0838efb20ee09d48608fab2eaa2a442ab90bd0b9e0eb41c9978d21763d0c5c3982e8223003c80582470c96041c77d83fd224202c460b90bb01c63eac1ca4091801e402c12388911f46038c85f820f101a23ac40788511df641dcb3f82750c9643048618ff30e8202448c04107a18242c42fb8fa31df6471cbaa40e3a182038c36e80832186003c8058fa3048e41dc77d88910e824f542ad866525a242ec1fe91c7182e4482071c1072182020c861800f20163e8c12390771df61d04947880f10a2038c29b4107822216c47f78eb90b5e3fd42cd8fa3006e430404190c30b1e003c805824710de37a483b8efb101e1d0442880e30b7e17b405f80cb075a041a088cfa30106430c75c90c1001e402c83b91fd101e21443a082471df6038c2f38fa3001e402c8609077048e3bec04190c30e8247f4407885101c6163c2df80cb0bda02fc1d681070222095c44c8fee8223020c861800f201641dc3a082471df63e8c01b858f1752019c05e8fef163601546f494b90aae02c455741078c56054c47a91d704a2480ca5c40e3848e020c325827504da464c8e3948705ea0df4048c32301622ba2007c00f218101d64188254801f003c2fc8fa30b163d0c02081111d720634827820d10122044407880d22a648243e8884511d650cc11c82352422001c00580e3012235a403a942b0262076429981070fbe1f843f391d7110a23f40e0861b0c32140420a41c1ad4e0b8c15a82da831b3d0c0c690bf02223ae47d18dc3001e17e440491530472001c90890b1046a092c006880d11d6203c479883305aa162c70790770382430c38180bf06b604842e282a908ba520c30c8fef049e13520e0d52722f2) (ReplayFast.packedGroup 6 0x2cc1258edf0026001c2f6815300c2022476c801702ca02fc09a8d8918ba3c220a9c24b0166001c2f68f0d00260d74ac7818902a61a1c134802b15ae02fc64b8f332c5e128c602418984d205aa003c0cb078a3b7c1e38e6b1e1a0eb400985911e1e370c44c83ed2616202477180070c1a454cb8782371dc902ce0c483ad0166020c0a940b3875a4eec009835d07a60594787801306ba224476f8e71261602cc1fe91c5224208cc50741899e023b7c2f68f0d03122294735418980260d742f6812104d20594775816b80322ec20a9cf111dbe004c0f98ed8824b004c788858d008a083c6b08809101e3c0447983c7022a20f42488ee30e56119477341159e22004c1ae8f0913fe52ea088cedf002639ac7868ed902223c4423e8a6682231c0c05f40139df63b64009808328463c347358edf0b0a0444780811500ae35a2088ced900263bec1a5801718ba3c2408f832507fa0efc78780831e1a3b7c2c294231cd6561415b823102d620244088f0b000e01548aa87d103123b8c78185bb0bee0f92009cedf1e22004c7848ed92afa385c6ab40139e22004c78681af03463b62009cefb1e2251441e594132d6a3b647358013002e355ca138809101e3c043db881511e6075423296250d0a121c2498495024a054c0888ee30b3616ac9d4919f0562072c15091a308f64694785854b0a2a4f0c32e87b2824b3bec7888ed91aae202440788f303aa211436e870b1dd6049416d41d587965ad400994271e0220cc76c858f1dce199ca8e8f0f23120ac47858aa11e0617dc18286771dc5072e1d68ed91e223bec0d78f0d2d6a005c6ab9585102248242c7880f11e604dc78481cb08ca488c773856b28321b7408841cb9db23c442c7848703963b9c08e942a83970eb476c8d5710123becac288112412163c09b8f09035e3c34a2883fd1e1e504c73596b50026509c78080570b2a22fc3e891552c4a12d40e58f0308360fbc78595b9066e1564b7d85b10ab63b8c30b81691c15072e25a8f0f07fa5bb4005942a835f3b646ab95851022482409b8f09035e075424881cb1e1d075623294311dcd072e0d785bf1df60454bb683fd133e3bca0d7c5bf1db2355c4048efb2b0a2044904858f026e3c240fd847b1e162a847818f0f06a217dc0e581152f1e06ba0e5ca7109223b8c23285a3265a3b9a0d7ced91df611ec7858f0f1aae561440892090b1e04dc7848aa11e0607ec78085a10d19068e78881af08ea3c240d18f0e835f3c44ac285bf035e02cc0b28e6b0b0a2a1a0d7c3351df5068e77d9585041e20242c281fb08f63c2c5508f0306a217dc0d78f0114e23b8c2d181a3141106be10788090b0a07ec2d0957703471a2c469416b9df65614107880d11d620443e8806f034605ac775807b0b2e249c7738f0f0b0a16fcac283ad022a4c4c1b8801707fa3174784846f0ce23c2c20d8f03230a170c85a416b9df6068c2cb9585041e2034475880f108a20242c285bf00de07ec6b48e4d27ea0eb408a931306e2005c1fe8c5d1e120d4c23787b51e16036c0b5841b1e063c3c2fb87f9230a2abc2e5831d05b9068ea158585031b020c786418988365ccc1c283ad1cd6465c1928f00821711cc08f810b23d1028605893648133026405081d4828f5b342f6410d8e2e14e200ccfd9003232047ec801905aa30240a5922717d62c9497d8c0f0c7a3afcb254019803223bc51440199fb200ac16a91b90e621df400c81af277201bc56b8c011c5a302200cc1f11fb20b540a5801124a209ec8dc877d0eda1cc4165802b22ea049c2f6824b00320abca16810d18be06c42de81890a36011c9dd97b717fd03f607e8bd8824f3f640a58bb104ea0b5413681471afe257c0c691b925ee387c13d812722ea2aa4975414785aa2ec401381470b260aba0c6cfd902962ec416a8d7f12be46e497b8e1f04f6049c4778248824f489c086cb2517b2303c2a48bea81fb303c2a48b24818707640ef8b5681673bac7808f0d1dbe1bbc7884085876639ca024c0271add00c62c28d64802b074400a402589820e2a00ac4b1010a49b40e084af005600940098015002e00c4025804914fa059c91b84a9226204340d180b31a120aac061844301fa321c5778c89191e32346318c851682060c0ec957f01c205a452083d5028903f60c681c10dba072c1bb858f041a203c47987bf201a21dc33093d50e7e17a2061c127018502ce53e9237034612a40e08e350166110c1d495610d4e0992059c7fd2e6612a491b81c1095e1b7405982012f662c346bc80fd072e11bc08f87ef06ed080654a8426834712a40e084af0ede1ddc4c380792e6638d426c81a329f2109a0d1c987004e1b744b485751af1043601281c1002e021404182ab2a8e1c1404184a90f56030e0c18bb6804b5ad404281c10dba009441a93130abe15f42b184a90186007c1d48201220e418c8858fbf21be40d47a991091aae0d3c2d086670082202424c88d30c164f52061c1c10dba21dc1b74025810a070498983411a12030c00f8025106a0224ab740c3818620d42b1931306e60704257802b10ee060c27596cd185e31e411484132c95030e98982aa810b070425784b1067e030c17782e902ba1fec08687590aea02ac04285772d460a6a086c2f105de0b54257880281870cfc25484650382030ca098341021a070425786dd07760dba086c0c32eda))))) (q (q (q (ReplayFast.packedGroup 6 0x66c7ab81651d9600c62c281d500623ffa0cdc16502533b2c01b85850c96083c40587bb2ea607cc7ff402983ea066c16a807306ba08040948028840351dc0cd41f58c96419c0fa90e302ca22ec76541f5a0ce3f0c048820128ee07d2100c3b502ca3b2a0facfff0c96453cba9419ba1c60d747e18073014e16fc0cd80910c96453ca1441f39f86192ca3b88bb21c5075603785bf075a559c1da883d0012440c0978971221211b4888403180de16fc01a864b0b4607541d69567076a0024097897122124444236803122061b741aa84912039075601a864b1d45072e88190c72071068e059864b251e202c3dd858b0b9e155cbaa88110fa200f40d195f900f602c44c541c3807e02cc1368ec90386438422e897d1ff9070e94788110fa200f48cb41a381664a3c40587bb0b1600fc136864b1ce63d5445d97531e9a117479340c7a10a425c45d8eae80e701cc1ae803f04da192c05980c7081e19f4baa8a1f251e156c2fb85f908960484a9b8809102220349e8959910661f6c47594870aa651dc17a8737005259dc1379757098a3052063c073007e09b48868ecb076a031c22e89cb1ffd01ce03981a30166287c0f98f5680e7068c1ae83ad00e6164401f864b0166461c05f881110d60b340e18f572aca4424aac83fd238a04d45e99102838716448c3880d11d6103c33e86910aa5068e041835d007e02cc7ac91112ece4c2c1d6962100e6388433e84730a0e4412063c0b30b22192c8c38a1f1016443451590e2815f1a448c9403f838609d401f81a3075a02bc71083932826224400480830c9602cc0e58f1b1eb23d5c8b1948108e2031c2fb8f512f163d3a0e5c1cb1f863f141c48f988397192caac91112ab2458ca8a948108e6442c2fb91052f1643ca0e1c275007e068c1d680af2dbe45d4a0988910012020c05983fd081e47141af91212ece54441fc9103096a227443a41a382ca068a0d7c64b1eae460c79641a3807e02bc0d1803f2826020cafd92b283470f441398126826704cc7cc403f82ca00fa0c6c59b25d629420afd51f1b5d04968a3910e8123161404841159f86545c7ab403f822a0eb401f957d04ea0024ac3864b024a057c8328f9120ce3cc482d8a5103f61614107834f28462024407880b20d223cc3dd818d2a4a25620c6d42320d2156c2fb918920be418c0c4c41b2ed9057e08a803f075a35fc004815304ea561c13991b9062a508c15741538f4e3df2092c3c3001100fe08a83ad06ba0484950865f2e0a1eb401f95fb126e147cae4403f822a0eb41ae81212542197c3d787ad0f125c141bd8d7f00de09d401f947723724f2c43d8eb6807f045409283ad06ba0484950865f0f5a5c14afe80b3007e054c7e18f1b02be0d9c43687f30fba0d74278955c82bf11cc25984911f79054e08a8125075a0d7409092a10cbe1ebc3d687892e0a02cc01f8d7f04da09d43258b3922c6203c42280bf08ba1b8c8dc93cb1d6e054ca40982d2b3a17d42f9878682a712cc7ab849108e6440a092c35d024202cc1fe8b3f081e47148908bd310ea04d4881411584da192c059812502a60d74afe8b3f081e5d9459c880b0f7604520a9c1252f1e0022092c26d0166192c092803f02a64c2c7e18a2d0aae057a0a9d30b1f810496325800905fa04947e0910d2eaa4a3c2fb880d21de23ac20d91071522024a092c1250b0a00f4107880d101623ac3dd97530b9e155c2cd861b25d63ffa092cfc30afe049447487bb28520f0c7d841259f86154c8c28fbb08362a3208ad4292ea60d6a088d5131ef101ce13680af00e6486c0148111238e10941778bb2822302bc039921b0052009c37c811080e70ba436785dd015e020c014811525ce007c64980af00524b9c00e80830bba0454039828911190456014896124361e9c93a40b3822a3c440c680b31dbe004c59c880b0f760454788864b0b7e1decb3f8f0102a604941d692a10ffa197c3d68ed9026a147c784412582a6049477580b30c963b7c0098b3910161eec3bd8f010b225d4c2a88ee30dba4e041e3812682a70494059864b1dbe004c59c880b0f761dec780835d03e9049605985bf0c963b7c0098b3910161eec3bd8f010b220d740b28e6b2b1e2264a3b8ee2822b1a1c0598f0f0c96004c1ae88911dbe3bcc108874108b6045440685f70bf211dc4ff88eb1e063b94785855307fa305a08ac21108b6203c2ad8aac816702cc788800700263b7c1ae88911e1e3bcc1088741101e203442888eb0fe23c0c015827906720c8417a8111a90e0922059cedf00260d74059802b02223b648b1930b08e60eb4784839301063174090411181663b7c009835d07fa06647868f0f238a44841248c171e123b64507811f28d902ce003801306ba020cac78f0d1cd63b7c2c888a511323c0422e8ee2811300ac1c94007800e1b740598089022a1c2c0884115800e1b7405980891cd6004c76f859106ba3bac0a98f1112920494407958f11e61a0408a41539dd61b740448e6b00260d74041958f024b3b7c009859106ba224444c820d1dc6203c54287c881133b7c00983c700c2022476c8165002e3bac0928c5d026a3c22092cedf002616441ae88911e2204940ff8f0d03863c22059cf01000e1b7476f80130166020c78881531cd606641fe95591db1054e1d88a8a81673c04009835d1e1a04842d080131dbe0d744489330800f) (q (ReplayFast.packedGroup 6 0xc60d680b3007e00f426f80290106021432580311f8a464c888403d807a00cc745403189be00a404180850c96022c01887dd0fb623c4408970d04123f0a045c0b30c960654aa98aa5213100c6124826d0166517405c808b01260bd405a8f990dd200c205ac0290106192c480820d101e464c42883232131024e325898d048a3eec87885f112b100c6059864b101e23b446791811f8500a6014910d012600c480c864b1f82011469f840b220e09241fe85f912b21cdc59c840501364d543d6827504e6425c053873d1012454cb3f80b51bce4ef429440b5a08a43d4c0a80df01b608da049c029212e00c4124910d203217e47e0858b0c960024025948f016a0ff40924031805244347e0824700620eb40e1403184da00a48868fc10b16091c03980b3007a083440688eb006243bca4382f5101e214400490971eaa063c19182350e8a5d0c883408584360a6203ac41d001100c6014910d0c960f540f59184805309b4018809300e6002401f864b018e0ff40148e7311760c947a64029812602cc01480c708220ff43258091006201cc8c3880d11d6315440587bb1012454c004803d007e03444ac80852866544c195871702023b0c7638aa11d8a0d4c08f967b01ca0db41d697530b9e15442ce859f0f1601d2080c093006201cc06383fd0012192c45d8101064a0eb404980b3005210441fe803100e616fc048918710161eec004803f0c9609ac1f98276820300c404985bf034600a2042c3fd0062024c0398009010a00fc3258e9911760c9480840d1812602cc0148411006201cc2df8091010a461c40587bb001200fc32585570bf2173c74c9017075a22ec1fa40c78062024c0598073012202148c3880d11d620443ed8009007a00fc014864b035e460c0638e9911764044192841b202e06440af409381a20ff40498085006200a432596191e5903460498085006200a4048864b01a2011c79685f91e7602d47ac8101228e0022080c5bf0126034401888dd0052021479685f9012209d4325835d008a2ce407394cf12b220444058a2d0a0221ac3dd8f5323ce5d4c0ce819f0b36353c79340d18126034401880910c962cf4739820d1176202c7a687bb28ee5d4c79340d1a6362a0c00440938b7e021401880290122192c020820d101a23ac049810b00121f6406883fd081604049e88143076a45b45e981351d890406014810b0012192c2df8031010a024c068840b07fa0244020820d101a23ac3ec880b0f7609d473885cf048211cc2cd810108ba472c2e48276821702440188041041a0214139880d11d604542df902d006200a4048967f04ea192c06393f1050610745ed9004812702440188041041a202c3dd880d11d6021401482750c96042c1e18093031a173c1d6856d00b6045406393f115220e6480b411587fa0322085c5bf012200c4020820d10161eec40688eb005209d432580090fb2039c738930b0b9e090423983fd0b364bac080c0910c965d4c9158ff7151e2f4c7fc40e7808e0eb4b48814281a32ce440688eb26164fc4acc40c7a30a4fc480940b589021ffa042c247006200a42df80910c9602cc01f9187101a202c47587bb18aa02142e785570b36186c1fe80b5018e068c76140c78c4218eca3b8a4b088502d60148031016616fc04891870c96202c3dd803f2ea6068c74a4085816a263417a803100e60eb40048029016600fc2df80910c9603441929733010a031c0dc818f01cd03462df8273006202cc03980910052461c40688eb001259fc32583fd08365d5436d85532276122c0d485f30dba1e2c11c955f16362c8c2cb81d705aa0cc205ac03100e6192c04880290166461c40688eb18aa20443ed8009007a00fc7a78ec31176436419283fd2112063c0af4031806202cc01f8e8b006600a432580b5167e0ed451685571b4502d62df8f99006202cc78d818f007e3a2c0198029012259fc3258009016a0ddc19283fd01a23eec20d984d151a44ec59a40b5806202cc01f8e8b006609b4048864b016a238c3e881011d463db2080c03308ba465c7d840b5a8525d4c7d8845d1ed900de36888e6806300a42df8d7f04ea09cc01883ad006e002481680b506ee561c0b2942324c23e440a991b9055e08e41ec40b5875a00dc78d80091f320c9493080d51f7e2a34a914037875a16fc1ae94f30b4e55e2018cf1b0b7e00c474580470052091c7bc85f904e602446bf82750c96056c0b28f91006e00248cc8365145a0ff407588dd0ec6026c9aa819f033a1e9c0a8805d146e0a4c2538d7300e339fc7de403782ca0f340a98126806316fc7cc806f1e3600c4004902d025e03247df8a8d309a548a018c5bf1e3601bc59e8029048e3de42fc864b06ba28b41fe80eb0ec6026c9aa87ad0f42148c29684b5098e062c0858fbc80533f0c0188129006200dc8338029001216fc13a83cd2846561c6f8933d1ffd00c601b9067005200242c282750c960eb47ab804100623b2ca119587222220947ff40318052161408a88110fb63d5c00485bf00de559c0188071016500c60188f5680e30c941fe804102be0644884841b21e202d403881f3023e04740e54037805200242c285bf0c960b540b28ecb006e066cab383251eae0754059826d08ba083c7ff88091022202c2d18055102a1f6c3dd93a90b9a2bfc08080ff023607ce1fe815f0322442492283c083ab) (ReplayFast.packedGroup 6 0x56463a93ab038e03d40d28079015e20a4bed41598d4e007c03b816505c212cc04187c9034903960ef80e4815f02fc57881ad20e23a6c0db927317e501de95581cb00ee02bc6b188292e5502be041801f2556056403b8247054602643d186a70d56003c0539835083212b413382650186137c0574077801e25fcc1a8418803f068c03b82a30d461aac0e780cf0182091c0c29135051a007c0e68065073a0e8463991dd0336492c2068608839b44d411c849d0e4a1df49a3860918e6089c8ee4185834601dc35181852fb6068c0678077039e1a8c0cf851918e6119c00f84931052098413182728347128c0d140d3880e073406941a380ee003c14c82470832056414981cb1e2e1a9c04180a703461db43ba8d63268e4eac26f8cb100f2048405741a3853201dc35386ab0d46003c20c81ab0106068a14cd21900ed0a4e03b82a3013101de03b8729001e026402f867b03720a741239215038e0afc149840d0fca31d2149c0770e52091c25195948443299c8e140998e52091c18740778132003c05383b9094601dc05f409984d2026438182f281330b9404c81b9257249b425195970db2020c007825f034720a416a80c9094e00240668f551f82441cb6a910c813305e402f80cf0182026413482f303ca565c110825d034502660078081083100ae0158098804f009cad740e78056039a146c02713f103c601380f0844b009c112428580560bea03bc02b00ed0a0e015828484f300ac1c0427780562c1a13ac027191509ce015837e84df00ac2b3426d805621f20aac02b02a909ae013880680bf00ac02f4265804e16f2131c027070d0956015890c8483009c2264239804e45c211bc02b06c108d60158c7a8467009c86a42318056329a114c02b2c65089e01389ae843700ac638421180564f2a104c027146508060138d4a83f300ac55d41f5805645d20f9c0271165075e015848283ab009c36441cb805651a20e1c02712b506e60158e06835f009c3bf41a3804e25020cdc027127906560138934832300ac4a6418d80562bca0afc02b15d9054e0158afa82a300ac577414d80562bd2017c027005d050e0158ade826f00ac566413380562b62097c02b15a104a60158ab6824f00ac56a412580562b4a08dc02b15b504560158ad6821700ac56e410180562b8a07bc02b157103a60158ae881cb00ac56340db80562b12068c02b1581031e0158ae08187159417f843481730eec5f4828c80cf020c03340b59fda4c6202cc2b300b203a204cc257044e09e416f8345068e098c2da8098815f2c9405f8beb20d62f62049c423273e10aa047cc6903f1022e0f080c30022334a03cc497127101ce334866d079d016e4b88008808712048fc403f8d0e1cfc3ac8b80807b011c2d38a7680632e3471a8112805300a4041803d07fa00248cc8fab06ce21b43ee87f322c63c6c01885a7007d00c6014803d010600c201fc133016500f6014800907fa003c01e808302ca4da401f85a7016610947b280431eaa032c985824f09521ff43e08ded01ee429c5b5404380124da423991030086063ca66403f80120484985403d805219ec0158393004e58940b0803f084610ac4bd84d100b900a60158393001201bc0078029111205940b0883b00761a1443b84650bda128c2488121007a442c01fc2552f36016c43c403d801e17b423e8f551ea61b9460482551a1e56cc58a403b88d25f0a014c00907fa05948f580290076169c9598425085611248b188691f823f1447994990cca5e6c7de403b87fa00248f5802900630484601402980560e4c00785ed146221dc8cc801b86ce458c4368fc51e363ef43f98136801f00a400783fd28a200a4041865d04da003c1fe8273003600f4053824700760abc16a803f00622fa46f3852b010a4b3482540318052020c007801b07fa09cc136803d014e00ec157803f02b209d4a34865d00623d8c9ab90951e5e2dec1d6809b2f2e01e424b89be807f00a4041800f00360ff4139826d007a029c01d82af23d6196c018818b018200fc7cc8f3b1ec64d5c84a8f2f18460eb4bcb9093121e518a01fc00f007a033c06080290cb6197400d83fd04e609b404180a7007632e415682af048e00c413a802700220bbc0f28935017e11fc67680d91a3210bc822981521e900ee13a8b8f175e2f0c56780df03be1e441e492f1177a00441ba401b84e600a405e801b001e00c413a808310c235c41be80bf17d62c9456b943d17b1003e014802700e600fc045826d0cb6197401d9079055a32e41248093011e26fc1838605264e11ac0074093804e18044b2408f8b2a1dd41618ed5094e0daa01dc27304da022c16a8073007e00a4a09803104ea192c5d98acf171e2ebc6cd8bbd0b6e4dac5e1837500761e447cc909903ae18bcc15408b80e600a41e582fd007e192c1578bb100362f0c0428a250836023c5db96d9029901ce01480830012022c8b180292616006c0398f630126059405795592f861a04b1040af80520024045916300e64c2c00d8f6301261c2c05f864b1eae02bc7ac409384e60abc1ba80d51765022e7e180290106002432584471f8a3e643a09199140900f6004807324cd00c601e8009006241e4014403f810600a201ec03f007a01140d680290c963cec7ab8745140a020c444403f807a06b4a8a403d835a137c3258fc3151a466478d84791409))) (q (ReplayFast.packedGroup 6 0x4deca6991b500ee0a9c2924077831e01dc410851b0a222384955874f007a477404d81cb236a33742b4937b03a6023a03bc51b0a2200f40c7807726f646d20c7c51b0a22230a007c00f031d062600781888133003c04c402b801e00aa00ac00f00290a760078c5684e3003c138429b801e0aea142c00f0509066600781988197003c0654299801e0b02136c00f04d9081e0078206827b003c09e4293801e31d2146c00f0d89033600780cc8503003c2cc427f801e325a0f6c00f03d909de007834284e7003c977426f801e4bfa135c00f2d9109960078b4a8457003c3d9408f801e023a0e9c1d3045509863a090968337066c304924a84bf16248be891e846b02fc11a814284ab095412f8c2510022fda12fc7951b3660540708bee838b07145ff409f87ee54ec04f8b6a84ab049c6cd8100848720a4296424181ba0422118cfe5114a3da20c7c41904ae03541244189aa0a10620b3c18f2eae002c6d7407d83ea004411440139d4e419c03e81671f22062479890630e7e0cdcbb6855b07fa1074968801282cf508c834407da84641a47989413284601f41e68167157a5db48328f9120be416c0fd8d5706a217dc2d0880911a64554333901f2c4a190425a8a6101da05f43b041679e62215c7c840ed881203b20a3c821028e591c0f7814b0102059c0fa822903b714b427d4147ac8e076c007814683b75ccc118800f01962084173829f03b508c6064882119d5081604194510391076e0ed852d220d07569078e69114a32ea0e6cc0f164a06cc5f541c18c7e18220dac00f0bd906be02a8032811b092c0a440338bf20234019807b0f721f2c3e7915311a61f5c140860282fb10840594179a6be26520aac35f0471045e07085fc821f1afc9bc81b503ad038e3b38358811f4eac20c4063807a018c047870d0c6235d4b66810f0831023e1778063896200f4b46815502f200f469296cd0eb21e7c4c484af0e52111408b841902fa420c68482e902ba058cb66841904960704047841f014613340318024811f058c16a96cd083212a40e084df0882023c07192d682fb00f4385810e82f300f43cf84af022e46f20aac26b116100f604196cd095e00f2049d2d306e100f60bc86a702fa00f40e686a50f3e1d5c394809329ca1064260824b0715024e0e6879f0eae1c9c39481790d4e00f40aa86dd29ba35e474184f9071900f625881d50ffa1c9c37a9423039a05e43cf803d012635dc1ff88dd102d00f60ea87fd0e4e1a9437a81af284607343cf80ef0bfe337401e842a83ab10340e6c74d0d3e1a94b6687fd0a6a07320e1c13f252505560aa96cd0d3e1a9435381790f3e2d0c0c68c79040a0c5c63581d5038614d465080cb0eae137c11888190362304c65187a90141075651a853d0fd2090c0ea4231994a285c50a818d035614d45ce80cb027e26b2102d6cd0d4e31e40c681550f3e12bc652923d09be1d5a0bec69f0d4a14d424788b082ab1a9c0aa84af19490556b6686a718f205e45a1872918d60c5c3938ca3031a139c91e40f781ee3ca40af40a183b20282086c31b0219022e0ef808a8293003c20c40fb8efa0812061c3ad018502f607d853c801b05541d14007801e0ab417782e105aa00440f28419000e421c1538249035215c412d817b09be0b04b77813b05a63daa003c007055a0af405e8157031600340698fa9029102f60ab818b010605cc05e801b055a0f2c15e91eb01a605260048149007639c205ec01b001e05cc0be83c508324eec05e8a272ebe0f2c179814b094e020c2df815705aa00440698241048e03548e4800907222f041188c9f26163d8c01d8ce7076e194431c8c6e848305cc1e5873508320f140f2897729c228a4713417d896205ce007955a82af0eb4067c01102ae001e00780cf05d60bbc17096c905aa00440f2818b309a03543e3851726b64a0412487b3160a106412d83a7197a165c0038009019a05ca067c2eb001e004420c82ef05c25b2416a81e5019e5f6c0d4817d0a2623fc06480cd00120ffc7e08f552a2a441a067c2eb001e004417796c905aa137c067817d033a230c1208c971b360ad4622424183d63daa067c2eb001e004417796c905aa062c15380cf001a3eac52380cd04ee3f040d38f548473004c9878008844f0cb41f141d78b0e605a095c083055d03960eb8e9b01ca09ba071c009007604ac090801b01c508965da81e70f862ef2107c5cb253d073e93f96c280c71f2403140e388b2038a083c2d7020d07360d58418839300ec004401b8106504c0049199001e06641fe83d1011228c42f691eb10ee00ec00d41c783ca09520d2c00f0bda443a0d1c8b9213501d603a82c9030a071c0d14075830607340d28fbf1f8a3ef47e085810d320d4c332811f1206242448282a9241221ac3dd84b5096e29947dd80b31f8623bc7b681fd0b461734469860d0be212ec03a91b4834b073402081a52202443c2c781fe834b16140e6818306de0694020820f101e23cc0e485550e86424a0e6c1831e623d647aa8f511e3619944c74185830a3f020e3c2c90b0a0694372906108da418a0d2d105221636940c9909a834709fc798418589ba3e420acc32f01be12aa07ad1c71ae64482057d1b523ba15a42b0937b0d6a0904112409984be106200fc6a7003e01dc0b2921909660a8c35186ab01061a1c00780a705aa026412384190356) (q (ReplayFast.packedGroup 6 0xa000c02f00020022017cfc500363f042c080cb1e36011c1ae9199006e0eb4ac185cb012e0184017816103fe3ef4a308cfb12a610e40774037806e006c0b28184806f3c6c7e2896310d223cc23e8fc30aaa1d047cc400b8002508c59e80012846032420e8421001600dc7658ec71ce63b0c45c8eae806f002c0008971075a012c1a594230106032420e83fd084200dc01f910c806f010401b8f5314ba437a020cf3b14ba421201bc745006d002e00080831f8203247e1841d1f7617dc025834b1f62508c74584211f7e3c6c4b883ad07fa3e640c9898300e21f2c005811d023e45541f38f85077a3ef201bc037221a3b2c01fc8a521c500de55785f70bf20872000c001019210748798f590842442c88881a31f890006064842100023f0c78d8fbf08f610847cc819301aa00fa000c0c9083a0ff42108901000241e401b804121da17dc021909480831cfc0208f4f14ae456a020c73f00820cdc2ad8aae806f24047ab90f12212443423d8d571012203c8aa88f3010a032c72785550d3628443c986df0ab6198c81c85312c4a18a41854001819210841cf80c90842060c480841d07fa267c00080370e7e01e404885f7155e0bb40b283cd00e902467a7846d21d501e639f9413167a5054a3590ea806f07ec1b790ff1c8243b47a9820b0f260d4c33285f700822024ae088d3155e170435e80b68003108484a841d07fa00dc7a78f1b1eae3d4439f8aa5096e000201bc41d07fa01e47e18fbb1f7a00dcb864079808211b4552910280e300d409887ed232d01ae256809280d306bc17140658f32538c46588f9227a231442491d711a205bc27381e10c5626ec06f815905c6480cc0c89c52816398c02985a30afe00ca027cbaf25f62c72022c629050d00e65fb8c392c5e0402012c3ad010600843a6874f13020f1c1d583bf00ca01a401c8fab009e00948e38c73039500e67d5804f07fa0096004930b1b7e3a2a002c03d0e9e1d340128021000a146cb998fab0072011403580eb238622649108f471ffd01ae28d80210e9a1d3c01e81f119061aac3518263229602f410040458072001428d97332556008455a80ef09465a6cac6826301e608a48e38c828073001428d9733007a1d3c3a6802500421cdc0048039008a47141394045800a146cb99803d0e9e1d34012812113024aac0e584a3075100e67e090ef03d6443402285f7155d001601e874f0e9a0094010842d0e6e001401c90ef03d644342fb858b0c3e2d3c47380b322aa091c74b90188073008401e84b30072098c3118005085a1cdc26f858500e20024035973302fa0ff48c38b4f102242247a787db02cd01c6311807100ef093c065407189be01ac60481510196193c2a088cb227a161450f81d7020a03741f6406b8196209c15a4039804210f424b8828800b00f43a7874d004a008439b803900d601c41ae80eb085a1cdc002407186ba03aca7995791f763f0c4c094610bee4da48cc825e80d700e421680210e6e00247dd8fc3012251645a780b2807300f43a7874d004a3f02002cfbb1f8617dc3f8800522fd00962c9836a80431d343a7803d00ee003400e86ab004200941f5826303e612ca012c00d083e145496d824880431d3c3a6800d083e007404186a30d56106c01083d313020092010c01d0d461aac006841f0042009691c824880431d3c3a6800d003a106c28a89810ad248640b0815b01460fec9dd8148803b020c006803d26f6288428a8021004a00e4414801d092e0ea200ec74f0e9a003428a803d26f60084012801d00ee0184035881b096500761fd801d195500e621b919529e900960068521007201c4125841f049228a4134823b004901c6010874d0e9e00f40f68675017a602c0a44039878e0086010800d083e145412492db277605840b2834902910086006841b083e14541fe80770e9a1d3c12492db112e19149dd80391f560f4c090803d001212cc1b1935918a221b43be822d0fa6204c101820d1d15003603b874f007a023c8dd800d26f6020c01094590faa472403893bb02420f4c0658b4102a2320c64689bb18a501c6041874f011e46ec01094591f5600f400687d50136288426380770e9a09c441486752376072c03c837b017a125c15c8071014a2f02038c009299e39c403840a581ca029ca668baf048e379c1328b451d06043c07b4079892e136a010c03d011e131c0068083099e02947e3867b0d66165c01080b3001201e40908c8324ce288c738407980ee008401e808f099e02947e3874f0e9a01e4138882902ee1b6425941778cf602f2010c03d011e003426780a51f8e19ec3a7874d010601e4124937b07ee00840bb803d011e003451084cf10e22dac21d882882ef0a5401340218cf61acc2cb94b30666008405e843902ee2572052c03d0e9e1d3403b808f23760034041807904924dec1fb84cf09be225c12286b704e2092c12b8269105219d4052838f1a0629ec0b08024814b0094be48315100501e60528248801b020c3a7808f2376063c00f82a50372131c03b803d00f2003412389d918a212ca006c18f011e1d343a78981001a0fc413a40798e9e023c8dd818f0faa072c04d94590e9a0f4c4c0827104ea20a41f88078831f1a8c355808f0e9a1d3c12486212472098c4c084432776225c0df9287054647040c4408f918601dc047852500be007c152408f807a) (ReplayFast.packedGroup 6 0x1662e086271dc1013e5de81dd019613e42a389a9134a231c483818b021a013c5d68269027e2e3a00ecbbd03ba032c27c854700c20ff403589a9134a016436e88cb11f244f446288ad110e475c5e180712d7616fc1378073003a187c47388f10f6e4554423805b176a01e40a4833905b1016e0ee816929ae483c9ef80ed285e016c276407981f2191c96596bf103a2eec5dc807587aa464200ecbbd0196151c46588f90f324ab432a8225171e188c07c8df1103a00748844073977a032c3cc86250caa17e42fa85f7240605a44ca8b8f176a4b2c5dd407189f21a2c37286531dc218948c5406b83ce01645d580cb177a0774035807104fa13e42a388c523ae232448980750d0e451435c876700e501d64d489a50f4a01845de80cb13a22eec03285ee80e32f0c0658bbd03ba01c4035805909f2151c46291d71bc61ae43b38bab00e7052c17282d1042609a44968b8e80e32ef406581dd04fa054c0a8869124e6129c0a6406b80d62eba030cbbd00e22ebcbc3807100c22ef436e84f905aa062c5de80cb1766052418a81a103ce052c9a98e81037605d2038cbb3177a062c134820680d75e1c5de406183162ef427c852d17861b74358855c80b717d438a87192315016602c81ef05622ef40ee80cb09f2151c4648913031609a40308bc32c8e1e9449d805b05aa2a641d686eb0d0e079c5c789a9131201945dd4061977a077406584f90a8e231c483810d03ce2eb45c789a5135204fa02cc0591779017646488a70c660dec21f843d01b21ddc0a2405b83162ef402d8baf0d821b740ee80cb09f2151c464891300ba1a441378e6e80bb07bc5de80cb0f32017405d82d506922f0a02ec6dd04dd016e15880cb177a0b5c19d828480b32ebc16b9786809702c4200404587d24b544e885151b5206041d78e34808700042bd4041801a2f0a01dd4b100aa37d2012cf991d5e425c0bf8230801b4b4c3d192cd0a2212b4251804b001a0094b99836d064a07dc7de90dd1d8a22941028300804b1e8c25692ab004a0034020804b09464b3428880590076011400e91c6807700240dc846326d200ec057804280b30d7c02c80c3064a002202cc35f289e0022025c041004a4aac02580b300b202c45a14059804a0632025c4af0082003401287a32556128c96684ad0a22321c065804b0ea65a345e08ca3031a2d0c38787250b96045c8da81eb19421c4c21e404b814e0eb411c800b010602bcabc822103d5011689091c70a9a011407a8a410ae241ba022c9ff14460022020c0251765003601287a3255606640f884a3259a12b49c18d5102b60484020800d1905010651e8228801b1e8c2569383259a471c00685ff2f2e2d4a012d72b25a606c43d1802500821a8c355808f0e9a128c256806b010601140908bfe808b26041048a3a8083012c3d18753010e4b4c0128c13255660d425194ab247e22ba012c025008a0104025d2d30f461d4c3918087055e12b417095a706e501163d187530e4a4b4c0d888e1236a0922020c7a3004a1d4c96992ab238e06e415682af05c249c2012d72b25a606c495586a30d56023c02091c70372119c01240438012010caff4025a38e03ac95581cb0e9a1e8c0418025000a32ac00495ff0242010ea298218804b020c8e3874d0f4600041e9849f13020094925824703810106355806a807f09ec4944037814e105a000c3cd00120c7c0b2804107fa0f1c1e883ad261600fc7e08fc31f6200042d0842b0166224419386c7072a00dc36e88630d12454c975824b04ae044201fc3cd02ca01041fe803e8083059402083cd075a0cf4258804b078e010c0a493bb00820f341e8806f017e0164256804480b302cc00491c7081e027c6f88021283d012e02083cd09f5010eb238042808b0a3460c81331c5a3042021c3cd008212b404081da806f4c2c1ca8fb1006e3db2020c3c703d205249dd800111ba056c1e683d11f5600241d6930b00824c8c8ee809f1ce25f6c28c84c70962507c01d404191ba062c02383ff2bfe06740cf805d034e03c201fc3ad28f9000e1898696800336dc053806f00021a1c01783ad0016020c1e380091f563f047d8834d0b423c6c8cc8fc300061b7401f836310c60104256804308f23efc065828d009619344ef8c190202107c0828fbb0fc644f42fb891311a61aec8a2804508a9012e0058009005e0f1c0008f1b014e01bc0418fc100060104256804308f22acc4648913118a1e547df8fab23320eb401f836310c63f0c7d885a1069a1a1c6db80cb0c9a10cc0c88133083e3eec2fb88d30d7645141e78045806e19bc7b683111f09010e0858433185d0106000808300163eac004802f078e46641d6803f06c6218c44987b71f823c6c0018fb100de029c7de93691f863f042d08db701961e4c326810b139a04143ef913d00e6570c22b85f50912115201fc02f078e00040418fc100163c6c00186dd1f863eac00483ad07fa03ac3b187d50042062ca0f946326d2284a01bc0831f820d8c43187b7102a467c02c84871f0a3c6c73f8fbd025a38d2017c03706ba00040378db7014e23bc2d38f6d1f6200bc065801b1e363f040018f990f26045402281050fbe1f9c47e952102ca3e443718433079e0584604873b00fa4dcc607403780b60002017c0830241000e2df8fb10b42002c090800923323eac2e8832711ca0ff407587d50316)))) (q (q (ReplayFast.packedGroup 6 0x740da90971cde5e74032c4a52be10186071814080971a1c0218035006e039405f80610095015e00e82d52f3a578caf8404b8096527a021c043009f0bac00e4043875a06d405f8077212e0a3401b9647003a032c03b83bb04d2010c0748ba91cb63122021c077009e015c59780430636210c5f1405781961ec4b5d862b026d013e06587410d22083c6174043819601dc5e782690d822e8c373952f2d4d00de04080bf00ee0eb40da8043006d012e0658cb7017d010e00e804f05aa004402580430089013e000804b85aa15ea022c1e50af6022413c8f9d2d2e01ca021d2a9008323bc042403782ae419201ac03517ee12b40204035806a06b45f684df010e61345914035806a2c8c06581272522232c47c88c5110e00dc5f7837907aa01145fe87710196049c9488035006e2fbc1bc80e10086232c89e81e100820eb42ea4045824e032c3e392e317da1dcc5fa403780860dec01a8b230196049c94888c5115a00dc0a493af0eb62f5c1ea93b3134e2fd2021c0351646032c0939291118a22b444394d717de00dc0a493af17ae010c29d89c717e9010e09381e10082023c06580a7021e025a01bc04317da00d459180cb024e4a4446588f9118e221429f8bfd0c26273c5ca80371601010e01a8b2303ca032c09392911192229c02080d50bc2052402b914b175d00d60658127008601040c5804f17d2130401a8bf50e4e012c5f680450a2a2fbc3ac83790d460f5425395808097032c0939291119644f402580a117dd012e02780cb024e4a4446389bb172a062c10d803517ea010c2608be9110a2324453844107aa0fc420a835d0096015e02096bf27760dec184404b8c8e03e402093372e4a02cc925966900ce0a4a01ac04f17ae032c0939291118a22b49d983d50ebe010c18d88cb11f201041d6808f0f2626d44dc805900ca2e5401a844117e22fbcb74844f2d960f744fd4035936a032c02083ad024e26e40278bd72522231445693b30ebe05b446387f7011e1e4c740804b032e0f6c01a80dd023e1ee2027c0cb024e4a4446588f9227a231c3fb8041075a023c3c989b51372013c46d8de7172a2fd402c816f00ae2fb40508e810096065c5f780dd02f200d438c871d074a171c6d940578196049c047804f00b2379c5fa9291119623e44da89b907fa015c3b287150e321c741d289fb3025015e0658127011e013c02c8de717ea26e44da88db172a4a4446588f9227a078402083ad0f262654bbf83d508822fbc07086292a02035c9ef920f07be0f7402b85c7015a1144a4540438196049c0a4804317ae08ec0c48bf501224a4446387f701262c8ca5b94168127032c09380912522231c483804317ae06245fa8149011e4ebc5fe82f917e102460218bd703122fd40a484e709ca2c8c9d78bfc8087010c59180870196023c3c9812700862c8c0b6832b03c201041d689b513724a4412692c1118a02b4054809100023aba048c0ff0a12046450540438082010c09381e1019602440d68547118a231c483963717fa3cec45688c91226024c00e4097894e2fca049c2d5011e269c1708bf117ea2f1c3af84750dd502465f680910f8e2ff2048c08f024e1c5c4d18bf0810f13e45f8404f845e049c065823b010e2e52020c01d0196023c36e827f17d601045fe800d17ee049c0f0804f04fa5aec16a86871f3a15ea027c08f0dba09fc09380cb17d606d40208bfd001a2fdc5918e5b172a26d44dc8bf10122024cb0f804f07fa086c0aa4093811e1b7413f81b50d821b845e382e120c9024627c9107249e443c35c897f1051018616a806a80830244049809717e6032c04786dd04fe2fac3c9801116462fc4348850527fe246448889171152214c48388f900c20434b538bf517ae2e542878040812f128c04840938196023c36e827f036a2fb4309910c81232fdc065808f0dba09fc09390272d75023e05f812701262fac0318bfd012214745f9808f00de025c59180cb0f324f74462884917e24db45fa801d05de026c5eb93eb123a296204dc9b51372049c065950509de2e5204bc1570af5024e25880be812302fc2578bf6811f02fc2548beb024e02fc065879917e64f7495881cf11922fbc06f88a7172a4eec1bd8de52d8e0c22043c21f2d850216514814880fb08ac65e4079a9620904a7740778dba01da039c2a5003901c6156801c80d70abc00e40618d7e10a201fd20d118e241c462884909fe1c5c18d93eb219e00fc00e40458a2a4c4402240418476399200ec01d095a2ec40658bb7003a003425786b11782172c02096d903490106020801c80b7137c162401d976e01845c78bbd00e22f0400e805b175e01ac6cd82d5062a079c2bd806f000210cc95480a7145101c600e805b175e01ac5de806300e2054c92f83190156057a038c06b177a016c5d7923d003a018c05590ac803b007458e406b803a2ef426f84f709ea1384039807100d501ce5de84e109ea018400e8baf00e62cdc5a3964b2a0a1302039cbbd175e0c0c468885f03c6137c0398c9f094213aa039cbaf00c62f049a38759293e017c16a92f70f8e3dc2038c7e50e4e32640818b4680d7327c5a6864309d50186125814900b700740408b1c803b00745e096cd175e00745e08bbd03ba032c27c854711a2217c97280631785013e27c80590d2601c200ec1e7177a032c27c8059009e00742e386932d75) (q (ReplayFast.packedGroup 6 0xdc01a8149022a250c42e87e7202a005a00dc01b00470054039401b87fa0924011801d05de00ac11781b5003609a411d8035019600140fd89c1017e033c75f8bd9164a3abc84b93b70e3e1c6c0bf85850b821c5c8c58fea8047074401b4017819600d408a8c010116075200ac01d002e002c00a4017802e0bac00b80152d9a48645b9806a802f00140a48035002e0a8c124823b05de001c01b8023001a09ec25680fc8047052400b82490476021401a82d505de00141518007006e0b840a4825b04b200540438a47261205ec14c87590a2a137c1928d9b2be2009200bc015055e19ec2cb8017001a1ab200bc015055e165c33d8149010e09ec0028249145209b411d89c300920a84016801700c60d2c01b80bf0086009200ac01d002a008c17582ef04d600dc018c03501060af40e48020804704ac00a4019a19601fc0164015803a001400a8fab058e202440a801904d20a8c00282e105de001c01b802300530034256867e80470064134803505de00dc01082a3000a0b541258f33057a00a48ef83d28043032c16a8c03021612b419d8c2e802b007400a82af0d0e00641348035000a48dc2bd8fab0042008c01984ad057a129c25880bf007e010c14793ad2a0a4d4c34a803105ae1b5a021c0351f962fa402d95f0807f00147578f3b020e3ac470e923d179d00ce01a8bc907c2592c0838c09095e02fa011c269180612b425880b48043001401b84a908ca012a00ac289055e19ec00c8269006a09ec00280cb0e4248dc2bd8c81101e21141ab80232be60af425384b1017e00b44bf96690042044c00a934722ba015c865823516565b0c1118257062e23140cd8bdf17c222b403a402192fe20a401083d700fd00b605c803480470ac41d6803725521b7425482db004500a67928f23296239d200cc01d0032006e175814880330064002857a803301ac041814910425b34b238043006602fc604839700ce045200ac4bf1e75004e08a83fd01960b5406781c5001a0732002c01d02ca000400c8005002a2084037835d00ca004a00cc00500222084014800d095e032c01a8037181e2ffc59281b30229001601f807b00360064157807300be2374004824909f600143a7874d1b024c2c09089812a51006603d801b011e011c47782af00e619ec048808103ca03040ca8093012a4e6434b814901ce071401680188127023c0e3809180f62372047c07b27de13ea03dc03f0051009e013940c807f01bc1ae8013002a00dc0329219010200fa00ac161002900a60148072804f0bac0f791c10eda4bdc145876b2bc2052c0138001028d01960a48037003100fe0658c09022a303c59289bd1382483401f806517b101e6134805880d309a4019406584d204fc02c405d8066052202ac00d006a0404094810b2f0e3ca4108801d02e20492019c081095a0eb402c80cb011e01943cc8079006604a459a897312de2c7c0f096cd017e015459083bb0385015636081e10c56174c06f8799065e1c5c286814f0a5e14c422987df105a171c2e0884d303201a40844033895a023c03c806500b25b340ee80cb0f3218ac04081ef065e02fc01980e9050604bc2e986c10266150c46291d70a1a0f3c0928715018e379c0c3822f04a63ebc06c811b140e0fa402e81428067020404880cb0c560eb406f803309fe483401f981329b22714462860b015a015403d91d70f963bfc1294033819626ec06f81fd03ba1e6431583ad065e27d45ea86c1042e085404988c51196475c42483cf227a23e412983a530320424a0585c70065024e06583bb252102460ee80cb0c56024406587990c560cbc0748283025e1b042a188c523ae14341e78251024a1c541178de7018d01e606580650f320164315808103de0cbc17280792d9a210c8e080bf0eda432c10984a70126077404b80e9050604940a185450e2e1afc3c34097819618ac0484093819618ac049407985ca01e2049c129012324b495f96c280cb0164624806505ca01e40a582e501961e3408080df01022cbc31581ef065e210c8e08be30eda100c167821304f60b8c41593ea80cb04040658c4901022cbc9a68c190f1a076406f862b179e00740498c3f00ca2f8c6a6816d0121019608080cb05225cec6f3828f045e480c253882f0e66223c1ea83e900c9024e065878d0202076406f862b0e2a05bc048d247094e30e2047d219003901a6034920280b7078c36082d72946016c6cd4027a5d615a404e8249018a009c4774079ac8e0ae403c92eb2d9a1abc035407983de3f5202cc059174612b402c8ba3095e00dc5cb405982922e740408b1b026e07840658799133a268427c92931196233489e81ef003a5b3490c80bf1752016401f869105ee2e4cb5d86110c1619344218b91044e1cec38a871107062e844699149030e202403c8c072ed23da2043c3cb02e601de041806a80cf303c065813d0ca60984b5d4065a57a3092025c0092af254dc09a8484806f02fc01b804b00c360d400e404b8196052401b804b05aa0184251803505aa004400683ad196e38e45b881f901b608ec47b826727760342030c7810069012e03b83ad036a419401b8149075a06d401a80770022003416b804b17d2425a025c01d094a1b5c84b4037808600d40a4803701ca02fc03b80cb0096018400e80670ece5954597979d00ca38aa033c03500ee039406583ad00c2) (ReplayFast.packedGroup 5 0x3401780cd003100360038001001a0184008808d006a01ac04184af006e00ac6078019002a0c741404007800e05cc000c03100ee0002018c04f0002020c04383ad006201c2000c0690962000200ec0450039009e1258027003900be032801c800b0014017402b82d60162014c1ab00b1009613380588047092c11b4021849634ea00fca6d00b1006e354801c803300147ca401784ae016200ac0051f1d003e11d80588003001400b8149000e0004007801d14fa00d42bd84ad246e01cc03582bd002600549a9897f00320a4c07d88291f4e0c3461740198002001c91b8149001e15ec0398013002a4d4c13d801d095a0924514826d017e00640214017800a0524000824b075a002c5148016802b007401a8be930b2408418e8ef0801f00140038f90801300145464007803a0594175801d05de003c067801d05de003c16a80070d0e002426f8035017e00442538d9b00710026002801d000e0bbc00781a900163eac0098fc3003a0a8c0028f851e363efc00a8008800f00741778007001d005608e8138801f003c00e82d505c200dc05f80290292092c00d80a7048e002c9d580d304aa005426f83bb00861034394869c8037092c12491250476010c00a400f800a007416a8099006a052417082ef02ba058c12e803714520084005801b000e00440078c73003e0a740de8fa68037006c799800d0cfd006e05f824b006a129c256801301ca09dc0218859036e0bd4453883f1872048c5e74017967a3a2c7e0803b1ed9005600290971d5e00ec7b440139f3200160118005003a0bbc175803700260074175803505de02fc16a8015055a1a1c25384ad036e00e2009c01317fd001600a807303a2005400e802b002e0014123801b075a0174134801d05c202fc16a80d5014e005425680250f924eec12a83bb24b200fa012c0cb006a0394b278859107e21547d580bf014e00549d582550776496402a80250da5006e0058005802a01cc00d82ef00360054002802b81060ab2002c01b000a00cc02682eb0492052411e819504b6096411d82e10056005c1d682d5095a00fc00381a916b2129c29084a1053619d403693e51a0500fe7d58035017e0014072827710b2215441f802500863aba019c01706d2006c124802b000a0bac0a4826d04b600cc17580070276573c14d8296806702fc06582eb006a0da404382d500661a1c256807d01ca09d4a4f86d510ba2334abf803880670054156402591320ca405f83ed1c3a014402981df27a614245e2816d163d006e00b84b1002e0eb41fe930b0012005c02e8269002a0da41248a29047e08ca00bc01500e6006c00e824705aa032c17782e105d6))) (q (ReplayFast.packedGroup 2 0x12a40008025000e01ac01a803d010615ec75a908d0025000e003807300d600340008037002201e404081ef2c8e4704607876d0ede000c123800503ea508c0ad802705a20084011800924ba090a002c1ef0002595a001c00100d601cc33d8249000a07bc8e0876b246e29f415c800280230004003806b0106) (q (ReplayFast.packedGroup 1 0xf4b66808d000a003c00b96c7003a00b2002c00700d601cc33d80032d9a023400d80290002092400280890082011c00f40058492002c00196cd011a) (ReplayFast.packedGroup 0 0x38001001a01ac039827b0006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37673 : (runProg 6 (evenMask 217) (s37673,get4 s37673 0) p37673).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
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
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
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
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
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
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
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
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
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
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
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
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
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
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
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
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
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
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3906 := (m.poolC true [19] [16, 32] 0 1 (by decide))
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3958 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3981 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4121 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4193 := (m.poolC true [19, 22] [16] 0 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4197 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4225 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4229 := (m.poolC true [19, 42] [16] 0 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4245 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4393 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4395 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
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
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5927 := (m.poolC false [39] [30, 46] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6205 := (m.poolC false [17, 39] [30] 0 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6637 := (m.poolC false [39, 45] [30] 0 0 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6645 := (m.poolC false [39, 53] [30] 0 0 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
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
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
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
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [20, 39, 40] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h26 h40 h74 h76 h82 h84 h86 h88 h94 h104 h106 h108 h118
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s37673 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3463,Z7387,(R u1 Z4 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4340,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1930,(R (R Z5269 u20 20) u84 84),Z1930,Z1930⟩,⟨(R u113 Z2739 113),(R Z6494 u94 94),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u76 Z176 76),Z3665,(R Z7696 u94 94),(R u76 Z176 76)⟩,⟨Z1254,Z4636,Z1254,Z1254⟩,⟨(R Z2158 u44 44),(R Z5541 u26 26),(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R u113 Z2955 113),(R Z6751 u82 82),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z364,Z3837,(R (R Z7820 u40 40) u104 104),Z364⟩,⟨Z1470,(R Z4842 u106 106),Z1470,Z1470⟩,⟨Z2365,(R Z5773 u106 106),Z2365,Z2365⟩,⟨Z3112,(R (R Z7002 u40 40) u104 104),Z3112,Z3112⟩⟩,⟨⟨(R u79 Z657 79),Z4154,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1774,(R Z5177 u106 106),Z1774,Z1774⟩,⟨(R u49 Z2543 49),Z6064,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3259 127),(R Z7218 u82 82),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3521,(R (R (R Z7581 u40 40) u94 94) u104 104),(R u65 Z26 65)⟩,⟨Z960,(R Z4408 u26 26),Z960,Z960⟩,⟨Z1968,(R (R (R Z5285 u20 20) u84 84) u106 106),Z1968,Z1968⟩,⟨(R Z2779 u22 22),Z6566,(R Z2779 u22 22),(R Z2779 u22 22)⟩⟩,⟨⟨(R u65 Z237 65),Z3710,(R Z7722 u94 94),(R u65 Z237 65)⟩,⟨Z1287,Z4696,Z1287,Z1287⟩,⟨(R u108 Z2274 108),(R (R Z5559 u26 26) u106 106),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z2995,(R Z6818 u94 94),Z2995,Z2995⟩⟩,⟨⟨(R u1 Z421 1),Z3873,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R (R Z1522 u22 22) u26 26),(R (R Z5061 u20 20) u84 84),(R (R Z1522 u22 22) u26 26),(R (R Z1522 u22 22) u26 26)⟩,⟨Z2394,Z5803,Z2394,Z2394⟩,⟨(R u63 Z3140 63),(R (R (R Z7051 u74 74) u82 82) u118 118),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R (R Z718 u74 74) u94 94),(R (R Z4195 u20 20) u84 84),(R (R Z718 u74 74) u94 94),(R (R Z718 u74 74) u94 94)⟩,⟨Z1811,(R (R Z5217 u20 20) u84 84),Z1811,Z1811⟩,⟨(R u49 Z2597 49),(R (R (R Z6143 u40 40) u74 74) u104 104),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨(R u127 Z3292 127),(R Z7248 u82 82),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3579,Z7627,(R u1 Z43 1)⟩,⟨(R u86 Z1057 86),Z4484,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R Z2027 u104 104),(R (R Z5304 u20 20) u84 84),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u127 Z2847 127),(R (R Z6637 u40 40) u104 104),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u86 Z281 86),Z3749,(R (R (R Z7752 u40 40) u104 104) u118 118),(R u86 Z281 86)⟩,⟨Z1370,Z4760,Z1370,Z1370⟩,⟨Z2318,Z5668,Z2318,Z2318⟩,⟨(R u63 Z3025 63),(R (R Z6849 u40 40) u104 104),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z525 15),(R Z3946 u106 106),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R Z1630 u24 24),(R Z5105 u26 26),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R (R Z2475 u40 40) u44 44),(R Z5849 u106 106),(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨Z3195,(R (R Z7127 u74 74) u94 94),Z3195,Z3195⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4215 u20 20) u84 84),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1847,(R (R (R Z5233 u20 20) u26 26) u84 84),Z1847,Z1847⟩,⟨Z2652,Z6244,Z2652,Z2652⟩,⟨Z3325,(R (R (R Z7275 u40 40) u82 82) u104 104),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3620,(R (R Z7667 u40 40) u104 104),(R u65 Z118 65)⟩,⟨(R u88 Z1165 88),Z4568,(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R Z2130 u106 106),(R Z5510 u26 26),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z2912,(R Z6702 u118 118),Z2912,Z2912⟩⟩,⟨⟨(R u15 Z309 15),Z3794,(R (R Z7779 u40 40) u104 104),(R u15 Z309 15)⟩,⟨(R u76 Z1423 76),(R (R Z4779 u20 20) u84 84),(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨Z2349,(R Z5734 u106 106),Z2349,Z2349⟩,⟨Z3075,(R (R Z6915 u82 82) u118 118),Z3075,Z3075⟩⟩,⟨⟨(R u108 (R u76 Z609 76) 108),(R Z4024 u106 106),(R u108 (R u76 Z609 76) 108),(R u108 (R u76 Z609 76) 108)⟩,⟨Z1733,Z5149,Z1733,Z1733⟩,⟨(R u113 Z2526 113),Z5978,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3234 63),(R Z7167 u74 74),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z767 15),(R (R Z4238 u20 20) u84 84),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1892,(R (R Z5253 u20 20) u84 84),Z1892,Z1892⟩,⟨Z2687,Z6338,Z2687,Z2687⟩,⟨Z3393,(R (R Z7336 u40 40) u104 104),Z3393,Z3393⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3488,Z7445,(R u1 Z9 1)⟩,⟨(R (R (R Z885 u20 20) u22 22) u26 26),Z4356,(R (R (R Z885 u20 20) u22 22) u26 26),(R (R (R Z885 u20 20) u22 22) u26 26)⟩,⟨Z1934,(R (R Z5273 u20 20) u84 84),Z1934,Z1934⟩,⟨(R Z2750 u118 118),Z6536,(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨(R Z190 u84 84),Z3682,(R (R (R Z7705 u40 40) u94 94) u104 104),(R Z190 u84 84)⟩,⟨Z1262,(R Z4654 u106 106),Z1262,Z1262⟩,⟨Z2203,(R Z5545 u26 26),Z2203,Z2203⟩,⟨Z2966,(R Z6756 u82 82),Z2966,Z2966⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3848,(R (R (R Z7828 u40 40) u104 104) u118 118),(R (R Z378 u24 24) u40 40)⟩,⟨Z1492,(R Z4852 u106 106),Z1492,Z1492⟩,⟨Z2369,Z5781,Z2369,Z2369⟩,⟨(R u108 Z3116 108),(R (R Z7016 u40 40) u104 104),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨Z669,(R Z4162 u106 106),Z669,Z669⟩,⟨Z1788,Z5188,Z1788,Z1788⟩,⟨(R u49 Z2547 49),(R (R Z6076 u40 40) u104 104),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3264,(R Z7223 u82 82),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3536,(R (R Z7590 u40 40) u104 104),(R u65 Z30 65)⟩,⟨(R Z966 u84 84),Z4436,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z1975 u118 118),(R (R Z5290 u20 20) u84 84),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u63 Z2814 63),Z6580,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z249,Z3722,(R (R Z7730 u94 94) u118 118),Z249⟩,⟨(R (R Z1337 u74 74) u94 94),Z4712,(R (R Z1337 u74 74) u94 94),(R (R Z1337 u74 74) u94 94)⟩,⟨(R u108 (R u76 Z2278 76) 108),(R (R Z5571 u26 26) u106 106),(R u108 (R u76 Z2278 76) 108),(R u108 (R u76 Z2278 76) 108)⟩,⟨Z3006,Z6826,Z3006,Z3006⟩⟩,⟨⟨(R u65 Z449 65),Z3879,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R (R Z5066 u20 20) u84 84) u106 106),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2398,(R Z5817 u106 106),Z2398,Z2398⟩,⟨(R u127 Z3154 127),(R Z7062 u74 74),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R (R Z722 u74 74) u94 94),(R (R (R Z4199 u20 20) u26 26) u84 84),(R (R Z722 u74 74) u94 94),(R (R Z722 u74 74) u94 94)⟩,⟨Z1815,(R (R Z5221 u20 20) u84 84),Z1815,Z1815⟩,⟨(R u49 Z2610 49),(R Z6154 u74 74),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨(R u127 Z3296 127),(R Z7254 u82 82),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3589,(R Z7639 u94 94),(R u65 Z65 65)⟩,⟨(R (R (R u86 (R Z1127 u82 82) 86) u94 94) u118 118),Z4496,(R (R (R u86 (R Z1127 u82 82) 86) u94 94) u118 118),(R (R (R u86 (R Z1127 u82 82) 86) u94 94) u118 118)⟩,⟨Z2084,(R (R Z5309 u20 20) u84 84),Z2084,Z2084⟩,⟨Z2855,(R (R Z6642 u40 40) u104 104),Z2855,Z2855⟩⟩,⟨⟨(R u86 Z287 86),Z3760,(R Z7757 u118 118),(R u86 Z287 86)⟩,⟨Z1382,Z4766,Z1382,Z1382⟩,⟨Z2327,(R Z5692 u106 106),Z2327,Z2327⟩,⟨(R u127 Z3045 127),(R (R Z6866 u40 40) u104 104),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z3978,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨(R Z1655 u94 94),(R Z5111 u26 26),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R (R Z2479 u40 40) u44 44),Z5865,(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨Z3200,(R Z7134 u74 74),Z3200,Z3200⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z4222 u20 20) u84 84),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1854,(R (R Z5237 u20 20) u84 84),Z1854,Z1854⟩,⟨Z2661,(R (R Z6267 u40 40) u104 104),Z2661,Z2661⟩,⟨Z3341,(R Z7280 u82 82),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3637,(R (R Z7672 u40 40) u104 104),(R u65 Z129 65)⟩,⟨(R u88 (R u86 Z1210 86) 88),Z4588,(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨Z2135,(R Z5522 u26 26),Z2135,Z2135⟩,⟨(R u49 Z2926 49),Z6721,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u79 Z328 79),Z3811,Z7786,(R u79 Z328 79)⟩,⟨(R u76 Z1430 76),(R (R Z4783 u20 20) u84 84),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2353,Z5741,Z2353,Z2353⟩,⟨Z3093,Z6972,Z3093,Z3093⟩⟩,⟨⟨Z618,Z4036,Z618,Z618⟩,⟨Z1750,Z5155,Z1750,Z1750⟩,⟨(R u113 Z2530 113),Z5998,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3247 63),(R (R Z7177 u82 82) u94 94),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z787 79),(R (R Z4243 u20 20) u84 84),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1899,(R (R Z5257 u20 20) u84 84),Z1899,Z1899⟩,⟨(R Z2696 u84 84),Z6414,(R Z2696 u84 84),(R Z2696 u84 84)⟩,⟨Z3399,(R Z7349 u94 94),Z3399,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3495,(R (R Z7454 u40 40) u104 104),(R u1 Z18 1)⟩,⟨(R (R Z889 u22 22) u26 26),(R Z4388 u26 26),(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨Z1944,(R (R Z5277 u20 20) u84 84),Z1944,Z1944⟩,⟨Z2764,(R (R Z6542 u40 40) u104 104),Z2764,Z2764⟩⟩,⟨⟨(R u1 Z211 1),Z3688,(R Z7711 u94 94),(R u1 Z211 1)⟩,⟨Z1268,(R Z4664 u106 106),Z1268,Z1268⟩,⟨(R u108 Z2217 108),(R Z5550 u26 26),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z2977,(R Z6761 u82 82),Z2977,Z2977⟩⟩,⟨⟨(R u88 Z391 88),Z3859,(R (R (R Z7832 u40 40) u104 104) u118 118),(R u88 Z391 88)⟩,⟨(R Z1496 u94 94),Z4859,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2377,Z5788,Z2377,Z2377⟩,⟨(R u63 Z3125 63),(R (R Z7021 u40 40) u104 104),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z689,Z4172,Z689,Z689⟩,⟨Z1797,(R (R Z5209 u20 20) u84 84),Z1797,Z1797⟩,⟨(R u49 Z2551 49),(R Z6107 u74 74),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨(R u63 Z3268 63),(R (R (R Z7231 u40 40) u82 82) u104 104),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨Z35,Z3543,Z7601,Z35⟩,⟨Z1038,Z4456,Z1038,Z1038⟩,⟨(R Z1999 u40 40),(R (R (R Z5295 u20 20) u84 84) u106 106),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R u63 Z2823 63),(R (R Z6603 u40 40) u104 104),(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨Z262,Z3737,(R (R Z7741 u40 40) u104 104),Z262⟩,⟨Z1341,Z4722,Z1341,Z1341⟩,⟨(R u108 (R u76 Z2288 76) 108),(R Z5583 u26 26),(R u108 (R u76 Z2288 76) 108),(R u108 (R u76 Z2288 76) 108)⟩,⟨(R Z3014 u106 106),(R Z6835 u94 94),(R Z3014 u106 106),(R Z3014 u106 106)⟩⟩,⟨⟨(R (R Z480 u12 12) u26 26),Z3883,(R (R Z480 u12 12) u26 26),(R (R Z480 u12 12) u26 26)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5070 u20 20) u84 84),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5828,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3165 127),(R (R (R Z7111 u40 40) u74 74) u104 104),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4206 u20 20) u84 84),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1822,(R (R (R Z5225 u20 20) u26 26) u84 84),Z1822,Z1822⟩,⟨(R u113 Z2624 113),(R Z6182 u82 82),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨(R u127 Z3300 127),(R (R (R Z7258 u40 40) u82 82) u104 104),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3602,Z7646,(R u1 Z89 1)⟩,⟨(R Z1151 u24 24),Z4510,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2102,(R Z5420 u26 26),Z2102,Z2102⟩,⟨(R Z2880 u40 40),(R (R (R Z6646 u40 40) u104 104) u118 118),(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨Z291,Z3764,Z7765,Z291⟩,⟨Z1392,(R (R Z4771 u20 20) u84 84),Z1392,Z1392⟩,⟨Z2339,Z5712,Z2339,Z2339⟩,⟨(R u127 Z3056 127),Z6873,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z3984 u20 20) u84 84),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5128,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2509 49),Z5872,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R Z3224 u118 118),(R (R (R Z7152 u40 40) u74 74) u104 104),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u79 Z753 79),(R (R (R Z4228 u20 20) u84 84) u106 106),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u108 Z1864 108),(R (R Z5244 u20 20) u84 84),(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R Z2671 u20 20),Z6302,(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3357,(R (R Z7288 u82 82) u118 118),Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z148,Z3644,Z7684,Z148⟩,⟨(R u88 (R u86 Z1222 86) 88),Z4604,(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨Z2144,(R Z5529 u26 26),Z2144,Z2144⟩,⟨(R u49 Z2932 49),(R Z6738 u74 74),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z340 79),Z3817,(R (R (R Z7801 u40 40) u104 104) u118 118),(R u79 Z340 79)⟩,⟨(R u76 Z1439 76),(R Z4817 u26 26),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2357,Z5755,Z2357,Z2357⟩,⟨(R Z3097 u44 44),(R Z6982 u94 94),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u15 Z630 15),(R (R Z4122 u20 20) u84 84),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R Z1759 u106 106),Z5160,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u113 Z2534 113),Z6006,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3251 127),(R (R Z7186 u82 82) u118 118),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),(R (R Z4248 u20 20) u84 84),(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨Z1911,(R (R (R Z5261 u20 20) u84 84) u106 106),Z1911,Z1911⟩,⟨Z2700,(R (R Z6424 u40 40) u104 104),Z2700,Z2700⟩,⟨Z3418,Z7356,Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3501,(R (R Z7471 u40 40) u104 104),(R u65 Z22 65)⟩,⟨Z937,(R (R Z4396 u26 26) u106 106),Z937,Z937⟩,⟨(R Z1950 u40 40),(R (R Z5281 u20 20) u84 84),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R Z2775 u22 22),Z6554,(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨(R u65 Z226 65),Z3703,(R (R (R (R Z7716 u40 40) u94 94) u104 104) u118 118),(R u65 Z226 65)⟩,⟨Z1282,Z4680,Z1282,Z1282⟩,⟨(R u108 Z2224 108),(R Z5554 u26 26),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R Z2989 u26 26),(R (R Z6786 u40 40) u104 104),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u1 Z408 1),Z3863,Z7841,(R u1 Z408 1)⟩,⟨Z1504,(R Z4885 u106 106),Z1504,Z1504⟩,⟨Z2384,(R Z5798 u106 106),Z2384,Z2384⟩,⟨(R u63 Z3136 63),(R (R Z7043 u74 74) u82 82),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z694,Z4186,Z694,Z694⟩,⟨Z1801,(R (R Z5213 u20 20) u84 84),Z1801,Z1801⟩,⟨(R (R Z2593 u82 82) u118 118),(R Z6130 u74 74),(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,⟨(R u63 Z3272 63),(R (R (R (R Z7241 u40 40) u82 82) u94 94) u104 104),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3559,(R (R (R Z7616 u40 40) u104 104) u118 118),(R u1 Z39 1)⟩,⟨(R Z1048 u22 22),Z4476,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2016,(R (R Z5299 u20 20) u84 84),Z2016,Z2016⟩,⟨(R u127 Z2837 127),Z6626,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R Z272 u22 22),Z3742,(R Z7746 u118 118),(R Z272 u22 22)⟩,⟨Z1356,(R Z4754 u26 26),Z1356,Z1356⟩,⟨Z2302,Z5606,Z2302,Z2302⟩,⟨Z3018,(R (R Z6841 u40 40) u104 104),Z3018,Z3018⟩⟩,⟨⟨(R Z484 u26 26),Z3903,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1606,Z5091,Z1606,Z1606⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z5843 u106 106),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3182,(R (R Z7120 u74 74) u94 94),Z3182,Z3182⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4211 u20 20) u84 84),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R (R Z1840 u40 40) u44 44),(R (R (R Z5229 u20 20) u26 26) u84 84),(R (R Z1840 u40 40) u44 44),(R (R Z1840 u40 40) u44 44)⟩,⟨(R u113 Z2635 113),(R (R (R Z6206 u40 40) u82 82) u104 104),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3319,(R (R Z7263 u82 82) u118 118),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3616,Z7651,(R u1 Z104 1)⟩,⟨(R u88 Z1158 88),Z4542,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2108,Z5461,Z2108,Z2108⟩,⟨(R (R Z2885 u24 24) u40 40),(R (R Z6652 u40 40) u104 104),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨Z300,Z3771,(R (R Z7769 u40 40) u104 104),Z300⟩,⟨(R (R (R Z1415 u12 12) u20 20) u26 26),(R (R Z4775 u20 20) u84 84),(R (R (R Z1415 u12 12) u20 20) u26 26),(R (R (R Z1415 u12 12) u20 20) u26 26)⟩,⟨Z2344,(R Z5718 u106 106),Z2344,Z2344⟩,⟨(R u127 Z3063 127),(R (R (R Z6894 u40 40) u74 74) u104 104),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u76 Z599 76),Z4002,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5141 u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2515 49),(R (R Z5927 u40 40) u104 104),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R (R Z3228 u94 94) u118 118),(R (R (R Z7157 u40 40) u74 74) u104 104),(R (R Z3228 u94 94) u118 118),(R (R Z3228 u94 94) u118 118)⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z4232 u20 20) u84 84),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1879,(R (R Z5248 u20 20) u84 84),Z1879,Z1879⟩,⟨Z2679,(R (R Z6322 u40 40) u104 104),Z2679,Z2679⟩,⟨Z3376,Z7297,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3654,(R Z7691 u94 94),(R Z164 u20 20)⟩,⟨(R u88 (R Z1233 u84 84) 88),Z4620,(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2154,(R (R Z5535 u26 26) u106 106),Z2154,Z2154⟩,⟨(R u113 Z2946 113),(R (R Z6746 u74 74) u118 118),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u79 Z346 79),Z3829,(R Z7813 u118 118),(R u79 Z346 79)⟩,⟨Z1456,(R Z4823 u26 26),Z1456,Z1456⟩,⟨Z2361,Z5766,Z2361,Z2361⟩,⟨Z3106,Z6993,Z3106,Z3106⟩⟩,⟨⟨(R u79 Z646 79),Z4140,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1763 u106 106),(R Z5172 u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2538 113),(R Z6030 u74 74),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3255 127),(R (R (R Z7195 u40 40) u82 82) u104 104),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z811,(R Z4316 u26 26),Z811,Z811⟩,⟨Z1922,(R (R Z5265 u20 20) u84 84),Z1922,Z1922⟩,⟨(R u49 Z2707 49),(R (R Z6467 u40 40) u104 104),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3455,(R (R Z7377 u40 40) u104 104),Z3455,Z3455⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3464,(R (R Z7427 u40 40) u104 104),(R u1 Z5 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4344 u106 106),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1931,(R (R (R Z5270 u20 20) u84 84) u106 106),Z1931,Z1931⟩,⟨(R u113 Z2743 113),(R (R (R Z6506 u40 40) u94 94) u104 104),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u76 Z178 76),Z3670,(R Z7697 u94 94),(R u76 Z178 76)⟩,⟨(R Z1256 u26 26),Z4640,(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R Z2159 u44 44),(R Z5542 u26 26),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u113 Z2956 113),(R (R Z6753 u82 82) u94 94),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R Z375 u40 40),Z3842,(R (R (R Z7821 u40 40) u104 104) u118 118),(R Z375 u40 40)⟩,⟨Z1471,Z4844,Z1471,Z1471⟩,⟨Z2366,Z5776,Z2366,Z2366⟩,⟨(R u108 Z3113 108),(R (R Z7009 u40 40) u104 104),(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R u79 Z658 79),Z4156,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1782,Z5179,Z1782,Z1782⟩,⟨(R u49 Z2544 49),Z6070,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 Z3260 127),(R Z7219 u82 82),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3522,(R Z7584 u94 94),(R u65 Z27 65)⟩,⟨Z961,(R Z4410 u26 26),Z961,Z961⟩,⟨(R (R Z1971 u104 104) u118 118),(R (R Z5286 u20 20) u84 84),(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨Z2806,(R (R Z6574 u40 40) u104 104),Z2806,Z2806⟩⟩,⟨⟨(R u65 Z238 65),Z3716,(R Z7727 u94 94),(R u65 Z238 65)⟩,⟨Z1318,Z4700,Z1318,Z1318⟩,⟨(R u108 (R u76 Z2275 76) 108),(R (R Z5567 u26 26) u106 106),(R u108 (R u76 Z2275 76) 108),(R u108 (R u76 Z2275 76) 108)⟩,⟨Z2998,Z6819,Z2998,Z2998⟩⟩,⟨⟨(R u1 Z426 1),Z3874,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R (R Z1525 u22 22) u26 26),(R (R Z5062 u20 20) u84 84),(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨(R Z2395 u106 106),Z5807,(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨(R u127 Z3151 127),(R (R Z7052 u74 74) u82 82),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R Z719 u74 74),(R (R Z4196 u20 20) u84 84),(R Z719 u74 74),(R Z719 u74 74)⟩,⟨Z1812,(R (R Z5218 u20 20) u84 84),Z1812,Z1812⟩,⟨(R u49 Z2598 49),(R (R (R Z6144 u40 40) u74 74) u104 104),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨(R u127 Z3293 127),(R (R (R Z7250 u40 40) u82 82) u104 104),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3582,Z7629,(R u1 Z44 1)⟩,⟨(R u86 Z1058 86),(R Z4488 u106 106),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R Z2028 u104 104),(R (R Z5305 u20 20) u84 84),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u127 Z2849 127),(R (R Z6638 u40 40) u104 104),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z282,Z3756,(R (R Z7753 u40 40) u104 104),Z282⟩,⟨Z1371,(R Z4761 u106 106),Z1371,Z1371⟩,⟨Z2319,Z5670,Z2319,Z2319⟩,⟨(R u63 Z3031 63),(R (R Z6856 u40 40) u104 104),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u15 Z530 15),Z3950,(R u15 Z530 15),(R u15 Z530 15)⟩,⟨(R Z1631 u24 24),(R (R Z5108 u26 26) u106 106),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R (R Z2476 u40 40) u44 44),(R Z5850 u106 106),(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,⟨Z3196,(R (R (R Z7130 u40 40) u74 74) u104 104),Z3196,Z3196⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z4216 u20 20) u84 84),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1848,(R (R (R Z5234 u20 20) u26 26) u84 84),Z1848,Z1848⟩,⟨Z2653,Z6256,Z2653,Z2653⟩,⟨Z3327,(R (R (R (R Z7276 u40 40) u82 82) u104 104) u118 118),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3632,(R (R Z7669 u40 40) u104 104),(R u65 Z126 65)⟩,⟨Z1167,Z4572,Z1167,Z1167⟩,⟨(R Z2131 u106 106),(R Z5511 u26 26),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u49 Z2917 49),(R Z6710 u118 118),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u15 Z314 15),Z3799,(R (R (R Z7780 u40 40) u104 104) u118 118),(R u15 Z314 15)⟩,⟨Z1424,(R (R Z4780 u20 20) u84 84),Z1424,Z1424⟩,⟨Z2350,(R Z5736 u106 106),Z2350,Z2350⟩,⟨Z3080,(R (R Z6925 u40 40) u104 104),Z3080,Z3080⟩⟩,⟨⟨(R u108 (R u76 Z610 76) 108),Z4028,(R u108 (R u76 Z610 76) 108),(R u108 (R u76 Z610 76) 108)⟩,⟨Z1735,(R Z5150 u106 106),Z1735,Z1735⟩,⟨(R u113 Z2527 113),Z5990,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3237 63),(R Z7169 u74 74),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z768 15),(R (R Z4240 u20 20) u84 84),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1893,(R (R Z5254 u20 20) u84 84),Z1893,Z1893⟩,⟨Z2690,(R Z6342 u118 118),Z2690,Z2690⟩,⟨Z3394,(R Z7343 u94 94),Z3394,Z3394⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3489,(R (R Z7446 u40 40) u104 104),(R u1 Z12 1)⟩,⟨(R (R (R Z886 u20 20) u22 22) u26 26),Z4360,(R (R (R Z886 u20 20) u22 22) u26 26),(R (R (R Z886 u20 20) u22 22) u26 26)⟩,⟨Z1941,(R (R Z5274 u20 20) u84 84),Z1941,Z1941⟩,⟨Z2755,Z6538,Z2755,Z2755⟩⟩,⟨⟨Z194,Z3683,(R Z7706 u94 94),Z194⟩,⟨Z1264,(R Z4656 u106 106),Z1264,Z1264⟩,⟨(R Z2210 u44 44),(R Z5546 u26 26),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z2968,(R (R (R Z6757 u40 40) u82 82) u104 104),Z2968,Z2968⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z3849,(R (R Z7829 u40 40) u104 104),(R (R Z379 u24 24) u40 40)⟩,⟨Z1493,Z4855,Z1493,Z1493⟩,⟨Z2370,Z5783,Z2370,Z2370⟩,⟨(R u108 Z3117 108),(R (R Z7018 u40 40) u104 104),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨Z671,(R Z4164 u106 106),Z671,Z671⟩,⟨Z1789,Z5189,Z1789,Z1789⟩,⟨(R u49 Z2548 49),Z6090,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u63 Z3265 63),(R Z7224 u82 82),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3538,Z7594,(R u65 Z31 65)⟩,⟨(R Z967 u84 84),Z4440,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R (R Z1976 u104 104) u118 118),(R (R (R Z5292 u20 20) u84 84) u106 106),(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨(R u63 Z2815 63),Z6590,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z251,Z3724,(R Z7731 u94 94),Z251⟩,⟨(R (R Z1338 u74 74) u82 82),Z4714,(R (R Z1338 u74 74) u82 82),(R (R Z1338 u74 74) u82 82)⟩,⟨(R u108 Z2285 108),(R Z5577 u26 26),(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨Z3009,(R Z6829 u94 94),Z3009,Z3009⟩⟩,⟨⟨(R u65 Z450 65),Z3880,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5067 u20 20) u84 84),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R Z2399 u106 106),(R Z5819 u106 106),(R Z2399 u106 106),(R Z2399 u106 106)⟩,⟨(R u127 Z3162 127),(R Z7067 u74 74),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R (R Z723 u74 74) u94 94),(R (R (R Z4200 u20 20) u26 26) u84 84),(R (R Z723 u74 74) u94 94),(R (R Z723 u74 74) u94 94)⟩,⟨Z1817,(R (R (R Z5222 u20 20) u26 26) u84 84),Z1817,Z1817⟩,⟨(R u113 Z2621 113),(R (R Z6162 u74 74) u118 118),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨(R u127 Z3297 127),(R (R Z7255 u82 82) u118 118),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3591,(R Z7640 u94 94),(R u65 Z68 65)⟩,⟨Z1129,Z4498,Z1129,Z1129⟩,⟨Z2086,(R (R Z5310 u20 20) u84 84),Z2086,Z2086⟩,⟨Z2859,(R (R Z6643 u40 40) u104 104),Z2859,Z2859⟩⟩,⟨⟨Z288,Z3761,Z7758,Z288⟩,⟨Z1388,Z4767,Z1388,Z1388⟩,⟨Z2328,Z5708,Z2328,Z2328⟩,⟨(R u127 Z3049 127),(R (R (R Z6867 u40 40) u104 104) u118 118),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z3980,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1659,(R Z5112 u26 26),Z1659,Z1659⟩,⟨(R u108 Z2492 108),Z5869,(R u108 Z2492 108),(R u108 Z2492 108)⟩,⟨Z3201,(R Z7136 u74 74),Z3201,Z3201⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z4224 u20 20) u84 84),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u108 Z1858 108),(R (R Z5238 u20 20) u84 84),(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨Z2664,(R (R Z6268 u40 40) u104 104),Z2664,Z2664⟩,⟨Z3351,(R (R Z7281 u82 82) u118 118),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3639,Z7674,(R u65 Z130 65)⟩,⟨(R u88 (R u86 Z1211 86) 88),Z4592,(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨Z2141,(R (R Z5525 u26 26) u106 106),Z2141,Z2141⟩,⟨(R u49 Z2927 49),(R (R Z6724 u40 40) u104 104),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u79 Z331 79),Z3813,(R (R Z7797 u40 40) u104 104),(R u79 Z331 79)⟩,⟨(R u76 Z1432 76),(R Z4813 u26 26),(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨Z2354,Z5747,Z2354,Z2354⟩,⟨(R Z3094 u44 44),(R (R Z6975 u40 40) u104 104),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u15 Z620 15),Z4040,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1751,Z5156,Z1751,Z1751⟩,⟨(R u113 Z2531 113),(R (R Z6002 u40 40) u104 104),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3248 127),(R Z7178 u82 82),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z788 79),(R (R Z4245 u20 20) u84 84),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1900,(R (R Z5258 u20 20) u84 84),Z1900,Z1900⟩,⟨(R Z2697 u84 84),Z6416,(R Z2697 u84 84),(R Z2697 u84 84)⟩,⟨Z3412,(R (R Z7351 u94 94) u118 118),Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3496,(R (R Z7461 u40 40) u104 104),(R u65 Z19 65)⟩,⟨Z917,(R Z4392 u26 26),Z917,Z917⟩,⟨(R Z1945 u40 40),(R (R (R Z5278 u20 20) u84 84) u106 106),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨Z2767,(R (R Z6543 u40 40) u104 104),Z2767,Z2767⟩⟩,⟨⟨(R u1 Z213 1),Z3697,(R (R (R Z7712 u40 40) u94 94) u104 104),(R u1 Z213 1)⟩,⟨Z1271,(R Z4672 u106 106),Z1271,Z1271⟩,⟨(R u108 Z2218 108),(R Z5551 u26 26),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨Z2979,(R (R Z6762 u82 82) u118 118),Z2979,Z2979⟩⟩,⟨⟨(R u88 Z393 88),Z3860,Z7837,(R u88 Z393 88)⟩,⟨(R Z1497 u94 94),Z4865,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2378,(R Z5789 u106 106),Z2378,Z2378⟩,⟨(R u63 Z3126 63),Z7023,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z690,Z4174,Z690,Z690⟩,⟨Z1798,(R (R Z5210 u20 20) u84 84),Z1798,Z1798⟩,⟨(R u113 Z2569 113),(R Z6108 u74 74),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u63 Z3269 63),(R Z7232 u82 82),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3553,(R (R Z7612 u40 40) u104 104),(R u1 Z36 1)⟩,⟨(R Z1044 u22 22),Z4460,(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R Z2001 u40 40),(R (R (R Z5296 u20 20) u84 84) u106 106),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u63 Z2824 63),(R (R Z6604 u40 40) u104 104),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R Z268 u22 22),Z3738,Z7742,(R Z268 u22 22)⟩,⟨Z1343,Z4724,Z1343,Z1343⟩,⟨(R u108 (R Z2289 u106 106) 108),Z5589,(R u108 (R Z2289 u106 106) 108),(R u108 (R Z2289 u106 106) 108)⟩,⟨(R Z3015 u106 106),(R Z6836 u94 94),(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨(R Z481 u12 12),Z3884,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5071 u20 20) u84 84),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z5838 u106 106),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3166 127),(R Z7112 u74 74),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4208 u20 20) u84 84),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1828,(R (R (R Z5226 u20 20) u26 26) u84 84),Z1828,Z1828⟩,⟨(R u113 Z2632 113),(R Z6194 u82 82),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3316,(R Z7259 u82 82),Z3316,Z3316⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3613,Z7648,(R u1 Z90 1)⟩,⟨(R Z1153 u24 24),Z4512,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2104,(R Z5421 u26 26),Z2104,Z2104⟩,⟨(R (R Z2882 u24 24) u40 40),(R (R (R Z6647 u40 40) u104 104) u118 118),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R u86 Z292 86),Z3765,(R Z7766 u118 118),(R u86 Z292 86)⟩,⟨Z1393,(R (R Z4772 u20 20) u84 84),Z1393,Z1393⟩,⟨Z2340,Z5713,Z2340,Z2340⟩,⟨(R u127 Z3057 127),(R (R Z6884 u74 74) u82 82),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z555 79),Z3992,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5131 u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2510 49),Z5879,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R (R Z3225 u94 94) u118 118),(R (R (R Z7154 u40 40) u74 74) u104 104),(R (R Z3225 u94 94) u118 118),(R (R Z3225 u94 94) u118 118)⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z4229 u20 20) u84 84),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1867 u104 104),(R (R Z5245 u20 20) u84 84),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R Z2672 u20 20),Z6310,(R Z2672 u20 20),(R Z2672 u20 20)⟩,⟨Z3359,(R (R Z7290 u82 82) u118 118),Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z154,Z3645,(R Z7688 u94 94),Z154⟩,⟨(R u88 (R u86 Z1223 86) 88),Z4606,(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨Z2145,(R Z5531 u26 26),Z2145,Z2145⟩,⟨Z2935,(R (R (R Z6741 u40 40) u74 74) u104 104),Z2935,Z2935⟩⟩,⟨⟨(R u79 Z341 79),Z3823,(R (R Z7802 u40 40) u104 104),(R u79 Z341 79)⟩,⟨(R Z1442 u84 84),(R (R Z4819 u26 26) u106 106),(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨Z2358,Z5756,Z2358,Z2358⟩,⟨Z3099,(R (R (R Z6985 u40 40) u94 94) u104 104),Z3099,Z3099⟩⟩,⟨⟨(R u15 Z633 15),(R (R Z4123 u20 20) u84 84),(R u15 Z633 15),(R u15 Z633 15)⟩,⟨(R Z1760 u106 106),Z5161,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u113 Z2535 113),Z6014,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3252 127),(R (R Z7191 u82 82) u94 94),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z792 79),(R (R Z4250 u20 20) u84 84),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1918,(R (R Z5262 u20 20) u84 84),Z1918,Z1918⟩,⟨(R u49 Z2701 49),Z6428,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3420,Z7361,Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3505,(R (R Z7473 u40 40) u104 104),(R u65 Z23 65)⟩,⟨(R Z939 u20 20),(R Z4400 u26 26),(R Z939 u20 20),(R Z939 u20 20)⟩,⟨Z1955,(R (R Z5282 u20 20) u84 84),Z1955,Z1955⟩,⟨(R Z2776 u22 22),Z6558,(R Z2776 u22 22),(R Z2776 u22 22)⟩⟩,⟨⟨(R u65 Z227 65),Z3704,(R (R (R Z7717 u40 40) u94 94) u104 104),(R u65 Z227 65)⟩,⟨Z1283,Z4684,Z1283,Z1283⟩,⟨Z2230,(R Z5555 u26 26),Z2230,Z2230⟩,⟨(R Z2990 u26 26),Z6808,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u1 Z411 1),Z3864,Z7850,(R u1 Z411 1)⟩,⟨Z1510,(R (R Z5058 u20 20) u84 84),Z1510,Z1510⟩,⟨Z2388,(R Z5799 u106 106),Z2388,Z2388⟩,⟨(R u63 Z3137 63),(R (R (R (R Z7046 u40 40) u74 74) u82 82) u104 104),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z695,Z4188,Z695,Z695⟩,⟨Z1808,(R (R Z5214 u20 20) u84 84),Z1808,Z1808⟩,⟨Z2594,(R Z6136 u74 74),Z2594,Z2594⟩,⟨(R u63 Z3273 63),(R (R Z7244 u82 82) u94 94),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3560,(R (R Z7617 u40 40) u104 104),(R u1 Z40 1)⟩,⟨(R u86 Z1051 86),Z4478,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2019,(R (R Z5300 u20 20) u84 84),Z2019,Z2019⟩,⟨(R u127 Z2840 127),(R (R Z6630 u40 40) u104 104),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R Z273 u22 22),Z3745,(R (R Z7748 u40 40) u104 104),(R Z273 u22 22)⟩,⟨Z1364,Z4756,Z1364,Z1364⟩,⟨Z2312,Z5653,Z2312,Z2312⟩,⟨(R u63 Z3019 63),Z6842,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R (R Z485 u12 12) u26 26),(R (R Z3906 u20 20) u84 84),(R (R Z485 u12 12) u26 26),(R (R Z485 u12 12) u26 26)⟩,⟨(R Z1627 u24 24),(R Z5102 u26 26),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z5846 u106 106),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3186,(R (R (R (R Z7121 u40 40) u74 74) u94 94) u104 104),Z3186,Z3186⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4212 u20 20) u84 84),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R (R Z1843 u40 40) u44 44),(R (R (R Z5230 u20 20) u26 26) u84 84),(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨(R u113 Z2636 113),(R (R (R Z6207 u40 40) u82 82) u104 104),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3320,(R (R (R Z7265 u40 40) u82 82) u104 104),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3617,(R (R Z7653 u40 40) u104 104),(R u65 Z115 65)⟩,⟨(R u88 Z1159 88),Z4550,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2122,Z5462,Z2122,Z2122⟩,⟨(R u88 Z2892 88),(R Z6666 u118 118),(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u15 Z302 15),Z3773,Z7770,(R u15 Z302 15)⟩,⟨(R (R (R Z1418 u12 12) u20 20) u26 26),(R (R Z4776 u20 20) u84 84),(R (R (R Z1418 u12 12) u20 20) u26 26),(R (R (R Z1418 u12 12) u20 20) u26 26)⟩,⟨Z2345,Z5729,Z2345,Z2345⟩,⟨Z3068,(R (R Z6906 u82 82) u94 94),Z3068,Z3068⟩⟩,⟨⟨(R u108 (R u76 Z600 76) 108),Z4004,(R u108 (R u76 Z600 76) 108),(R u108 (R u76 Z600 76) 108)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5143,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2518 49),(R Z5962 u82 82),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R (R Z3229 u94 94) u118 118),(R Z7159 u74 74),(R (R Z3229 u94 94) u118 118),(R (R Z3229 u94 94) u118 118)⟩⟩,⟨⟨(R u15 Z761 15),(R (R Z4234 u20 20) u84 84),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1880,(R (R Z5249 u20 20) u84 84),Z1880,Z1880⟩,⟨Z2681,(R (R Z6323 u40 40) u104 104),Z2681,Z2681⟩,⟨Z3378,Z7322,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z3656,(R Z7693 u94 94),(R (R Z165 u12 12) u20 20)⟩,⟨Z1235,(R Z4624 u106 106),Z1235,Z1235⟩,⟨Z2155,(R Z5536 u26 26),Z2155,Z2155⟩,⟨(R u113 Z2947 113),(R Z6747 u74 74),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z349,Z3830,Z7814,Z349⟩,⟨Z1464,(R Z4825 u26 26),Z1464,Z1464⟩,⟨Z2362,(R Z5769 u106 106),Z2362,Z2362⟩,⟨Z3108,(R (R Z6994 u40 40) u104 104),Z3108,Z3108⟩⟩,⟨⟨(R u79 Z647 79),Z4142,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1765,(R Z5173 u106 106),Z1765,Z1765⟩,⟨(R u113 Z2540 113),Z6042,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 Z3256 127),(R (R Z7200 u82 82) u118 118),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4320,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1923,(R (R Z5266 u20 20) u84 84),Z1923,Z1923⟩,⟨(R u49 Z2717 49),(R (R Z6468 u40 40) u104 104),(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3456,(R (R Z7379 u40 40) u104 104),Z3456,Z3456⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3465,(R (R (R Z7437 u40 40) u94 94) u104 104),(R u1 Z7 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4348,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1932,(R (R Z5271 u20 20) u84 84),Z1932,Z1932⟩,⟨(R u113 Z2744 113),(R (R (R Z6507 u40 40) u94 94) u104 104),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u76 Z182 76),Z3672,(R (R (R Z7698 u40 40) u94 94) u104 104),(R u76 Z182 76)⟩,⟨(R Z1259 u26 26),Z4648,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R Z2162 u44 44),(R Z5543 u26 26),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u113 Z2958 113),(R Z6754 u82 82),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3843,(R (R Z7822 u40 40) u104 104),(R (R Z376 u24 24) u40 40)⟩,⟨Z1490,Z4847,Z1490,Z1490⟩,⟨Z2367,Z5778,Z2367,Z2367⟩,⟨(R u108 Z3114 108),Z7012,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u79 Z659 79),Z4158,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1786,Z5183,Z1786,Z1786⟩,⟨(R u49 Z2545 49),(R (R Z6074 u40 40) u104 104),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u127 Z3261 127),(R (R (R Z7220 u40 40) u82 82) u104 104),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3524,(R Z7585 u94 94),(R u65 Z28 65)⟩,⟨(R Z964 u84 84),(R Z4412 u26 26),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R (R Z1973 u104 104) u118 118),(R (R Z5288 u20 20) u84 84),(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨(R u63 Z2808 63),(R (R Z6575 u40 40) u104 104),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u65 Z239 65),Z3718,(R (R Z7728 u94 94) u118 118),(R u65 Z239 65)⟩,⟨(R (R (R Z1335 u74 74) u82 82) u94 94),Z4708,(R (R (R Z1335 u74 74) u82 82) u94 94),(R (R (R Z1335 u74 74) u82 82) u94 94)⟩,⟨(R u108 Z2276 108),(R (R Z5568 u26 26) u106 106),(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨Z3002,Z6820,Z3002,Z3002⟩⟩,⟨⟨(R u65 Z446 65),Z3875,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R Z1526 u22 22) u26 26),(R (R Z5063 u20 20) u84 84),(R (R Z1526 u22 22) u26 26),(R (R Z1526 u22 22) u26 26)⟩,⟨(R Z2396 u106 106),Z5810,(R Z2396 u106 106),(R Z2396 u106 106)⟩,⟨(R u127 Z3152 127),(R Z7058 u74 74),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R (R Z720 u74 74) u94 94),(R (R (R Z4197 u20 20) u26 26) u84 84),(R (R Z720 u74 74) u94 94),(R (R Z720 u74 74) u94 94)⟩,⟨Z1813,(R (R Z5219 u20 20) u84 84),Z1813,Z1813⟩,⟨(R u49 Z2606 49),(R Z6146 u74 74),(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨(R u127 Z3294 127),(R Z7251 u82 82),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3585,(R Z7633 u94 94),(R u1 Z45 1)⟩,⟨Z1075,Z4492,Z1075,Z1075⟩,⟨Z2029,(R (R Z5307 u20 20) u84 84),Z2029,Z2029⟩,⟨(R u127 Z2850 127),(R (R Z6639 u40 40) u104 104),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u86 Z283 86),Z3758,Z7755,(R u86 Z283 86)⟩,⟨Z1375,Z4762,Z1375,Z1375⟩,⟨Z2321,Z5671,Z2321,Z2321⟩,⟨(R u63 Z3036 63),(R (R Z6863 u40 40) u104 104),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u15 Z531 15),Z3954,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u88 Z1649 88),(R Z5109 u26 26),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R Z2477 u44 44),(R Z5852 u106 106),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3197,(R Z7131 u74 74),Z3197,Z3197⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4218 u20 20) u84 84),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u108 Z1852 108),(R (R Z5235 u20 20) u84 84),(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨Z2655,Z6260,Z2655,Z2655⟩,⟨Z3328,(R (R (R Z7277 u40 40) u82 82) u104 104),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3633,(R (R Z7670 u40 40) u104 104),(R u65 Z127 65)⟩,⟨Z1174,Z4576,Z1174,Z1174⟩,⟨(R Z2133 u106 106),(R Z5512 u26 26),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u49 Z2920 49),(R Z6713 u74 74),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u15 Z317 15),Z3800,(R (R Z7781 u40 40) u104 104),(R u15 Z317 15)⟩,⟨(R u76 Z1426 76),(R (R Z4781 u20 20) u84 84),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2351,(R Z5737 u106 106),Z2351,Z2351⟩,⟨Z3086,(R (R Z6939 u40 40) u104 104),Z3086,Z3086⟩⟩,⟨⟨(R u108 (R u76 Z611 76) 108),Z4032,(R u108 (R u76 Z611 76) 108),(R u108 (R u76 Z611 76) 108)⟩,⟨Z1736,Z5152,Z1736,Z1736⟩,⟨(R u113 Z2528 113),Z5994,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3238 63),(R Z7171 u74 74),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R (R Z4241 u20 20) u84 84),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨Z1894,(R (R Z5255 u20 20) u84 84),Z1894,Z1894⟩,⟨Z2694,Z6346,Z2694,Z2694⟩,⟨Z3395,(R Z7344 u94 94),Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3491,Z7450,(R u1 Z14 1)⟩,⟨(R (R Z887 u20 20) u22 22),Z4368,(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨Z1942,(R (R Z5275 u20 20) u84 84),Z1942,Z1942⟩,⟨Z2756,Z6540,Z2756,Z2756⟩⟩,⟨⟨(R u1 Z200 1),Z3684,(R Z7709 u94 94),(R u1 Z200 1)⟩,⟨Z1265,(R Z4658 u106 106),Z1265,Z1265⟩,⟨(R Z2212 u44 44),(R Z5547 u26 26),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z2971,(R Z6758 u82 82),Z2971,Z2971⟩⟩,⟨⟨(R u88 Z382 88),Z3854,(R (R (R Z7830 u40 40) u104 104) u118 118),(R u88 Z382 88)⟩,⟨(R Z1494 u94 94),Z4857,(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨Z2372,Z5784,Z2372,Z2372⟩,⟨Z3119,(R (R Z7019 u40 40) u104 104),Z3119,Z3119⟩⟩,⟨⟨Z683,Z4168,Z683,Z683⟩,⟨Z1791,Z5192,Z1791,Z1791⟩,⟨(R u49 Z2549 49),(R Z6094 u118 118),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u63 Z3266 63),(R (R Z7225 u82 82) u118 118),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3540,(R Z7595 u118 118),(R u65 Z32 65)⟩,⟨Z969,(R Z4444 u106 106),Z969,Z969⟩,⟨Z1977,(R (R (R Z5293 u20 20) u84 84) u106 106),Z1977,Z1977⟩,⟨(R u63 Z2820 63),Z6600,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨Z258,Z3733,Z7733,Z258⟩,⟨(R (R (R Z1339 u74 74) u82 82) u94 94),Z4716,(R (R (R Z1339 u74 74) u82 82) u94 94),(R (R (R Z1339 u74 74) u82 82) u94 94)⟩,⟨(R u108 (R u76 Z2286 76) 108),(R Z5580 u26 26),(R u108 (R u76 Z2286 76) 108),(R u108 (R u76 Z2286 76) 108)⟩,⟨(R Z3012 u106 106),(R Z6830 u94 94),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u65 Z452 65),Z3881,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5068 u20 20) u84 84),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R Z2400 u106 106),(R Z5821 u106 106),(R Z2400 u106 106),(R Z2400 u106 106)⟩,⟨(R u127 Z3163 127),(R (R (R Z7075 u40 40) u74 74) u104 104),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z4202 u20 20) u84 84),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1818,(R (R (R Z5223 u20 20) u26 26) u84 84),Z1818,Z1818⟩,⟨(R u113 Z2622 113),(R Z6166 u74 74),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨(R u127 Z3298 127),(R Z7256 u82 82),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R (R Z87 u74 74) u82 82),Z3596,Z7643,(R (R Z87 u74 74) u82 82)⟩,⟨Z1141,Z4500,Z1141,Z1141⟩,⟨Z2087,(R (R Z5311 u20 20) u84 84),Z2087,Z2087⟩,⟨Z2860,(R (R Z6644 u40 40) u104 104),Z2860,Z2860⟩⟩,⟨⟨(R u86 Z289 86),Z3762,Z7763,(R u86 Z289 86)⟩,⟨Z1389,(R (R Z4769 u20 20) u84 84),Z1389,Z1389⟩,⟨Z2329,(R Z5710 u106 106),Z2329,Z2329⟩,⟨(R u127 Z3050 127),(R (R Z6868 u40 40) u104 104),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R (R Z3981 u20 20) u84 84),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5114 u26 26),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u108 Z2493 108),Z5870,(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨Z3209,(R (R (R Z7138 u40 40) u74 74) u104 104),Z3209,Z3209⟩⟩,⟨⟨(R u79 Z751 79),(R (R (R Z4225 u20 20) u84 84) u106 106),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u108 Z1859 108),(R (R (R Z5240 u20 20) u84 84) u106 106),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R Z2669 u20 20),Z6272,(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3352,(R Z7282 u82 82),Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z139,Z3641,Z7677,Z139⟩,⟨(R u88 (R u86 Z1212 86) 88),(R Z4596 u106 106),(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨Z2142,(R Z5526 u26 26),Z2142,Z2142⟩,⟨(R u49 Z2929 49),(R (R Z6731 u74 74) u82 82),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u79 Z334 79),Z3814,(R (R Z7799 u40 40) u104 104),(R u79 Z334 79)⟩,⟨Z1433,(R Z4814 u26 26),Z1433,Z1433⟩,⟨Z2355,Z5749,Z2355,Z2355⟩,⟨(R Z3095 u44 44),Z6978,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u15 Z621 15),Z4048,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1754,(R Z5158 u106 106),Z1754,Z1754⟩,⟨(R u113 Z2532 113),(R (R Z6003 u40 40) u104 104),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3249 127),(R (R (R Z7181 u40 40) u82 82) u104 104),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),(R (R Z4246 u20 20) u84 84),(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨Z1901,(R (R Z5259 u20 20) u84 84),Z1901,Z1901⟩,⟨(R Z2698 u84 84),(R (R Z6422 u40 40) u104 104),(R Z2698 u84 84),(R Z2698 u84 84)⟩,⟨Z3413,Z7354,Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3498,(R (R Z7468 u40 40) u104 104),(R u65 Z20 65)⟩,⟨Z934,(R (R Z4393 u26 26) u106 106),Z934,Z934⟩,⟨(R Z1946 u40 40),(R (R Z5279 u20 20) u84 84),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨Z2770,(R (R Z6544 u40 40) u104 104),Z2770,Z2770⟩⟩,⟨⟨(R u65 Z221 65),Z3699,(R (R (R Z7714 u40 40) u94 94) u104 104),(R u65 Z221 65)⟩,⟨Z1273,Z4676,Z1273,Z1273⟩,⟨(R u108 Z2219 108),(R (R Z5552 u26 26) u106 106),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R Z2987 u26 26),(R (R Z6772 u40 40) u104 104),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R Z401 u104 104),Z3861,(R Z7838 u118 118),(R Z401 u104 104)⟩,⟨Z1499,Z4866,Z1499,Z1499⟩,⟨Z2382,(R Z5796 u106 106),Z2382,Z2382⟩,⟨(R u63 Z3127 63),(R Z7032 u118 118),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z691,Z4176,Z691,Z691⟩,⟨Z1799,(R (R Z5211 u20 20) u84 84),Z1799,Z1799⟩,⟨(R u113 Z2570 113),(R Z6110 u74 74),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R u63 Z3270 63),(R Z7235 u82 82),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3555,(R (R Z7614 u40 40) u104 104),(R u1 Z37 1)⟩,⟨(R Z1045 u22 22),Z4468,(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨(R Z2002 u40 40),(R (R (R Z5297 u20 20) u84 84) u106 106),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u63 Z2826 63),Z6618,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R Z270 u22 22),Z3739,Z7744,(R Z270 u22 22)⟩,⟨Z1349,Z4728,Z1349,Z1349⟩,⟨Z2295,Z5598,Z2295,Z2295⟩,⟨(R Z3016 u106 106),Z6839,(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨(R (R Z482 u12 12) u26 26),Z3885,(R (R Z482 u12 12) u26 26),(R (R Z482 u12 12) u26 26)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5072 u20 20) u84 84),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z5839 u106 106),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3175,(R Z7114 u74 74),Z3175,Z3175⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z4209 u20 20) u84 84),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1834,(R (R (R Z5227 u20 20) u26 26) u84 84),Z1834,Z1834⟩,⟨(R u113 Z2633 113),(R Z6200 u82 82),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3317,(R Z7261 u82 82),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3614,Z7649,(R u1 Z91 1)⟩,⟨(R Z1154 u24 24),(R Z4528 u106 106),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2105,(R Z5422 u26 26),Z2105,Z2105⟩,⟨(R (R Z2883 u24 24) u40 40),(R (R (R Z6648 u40 40) u104 104) u118 118),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u86 Z293 86),Z3767,Z7767,(R u86 Z293 86)⟩,⟨Z1394,(R (R Z4773 u20 20) u84 84),Z1394,Z1394⟩,⟨Z2342,Z5715,Z2342,Z2342⟩,⟨(R u127 Z3061 127),(R (R Z6890 u74 74) u94 94),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z556 79),(R Z3996 u26 26),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5133,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2511 49),(R Z5883 u74 74),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R Z3226 u94 94),(R (R (R Z7155 u40 40) u74 74) u104 104),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z4230 u20 20) u84 84),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1871,(R (R Z5246 u20 20) u84 84),Z1871,Z1871⟩,⟨(R Z2673 u20 20),Z6312,(R Z2673 u20 20),(R Z2673 u20 20)⟩,⟨Z3372,(R Z7291 u82 82),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z3649,(R Z7689 u94 94),(R (R Z162 u12 12) u20 20)⟩,⟨(R u88 (R u86 Z1224 86) 88),Z4608,(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨Z2146,(R Z5532 u26 26),Z2146,Z2146⟩,⟨(R u113 Z2940 113),(R Z6742 u74 74),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u79 Z343 79),Z3826,Z7804,(R u79 Z343 79)⟩,⟨Z1447,(R Z4820 u26 26),Z1447,Z1447⟩,⟨Z2359,Z5759,Z2359,Z2359⟩,⟨(R u108 Z3100 108),(R Z6986 u94 94),(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4124 u20 20) u84 84),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1761,Z5164,Z1761,Z1761⟩,⟨(R u113 Z2536 113),Z6018,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3253 127),(R Z7192 u82 82),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z793 79),(R (R Z4251 u20 20) u84 84),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1919,(R (R Z5263 u20 20) u84 84),Z1919,Z1919⟩,⟨(R u49 Z2705 49),Z6462,(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3451,(R (R Z7363 u40 40) u104 104),Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3506,Z7485,(R u65 Z24 65)⟩,⟨(R Z940 u20 20),(R Z4404 u26 26),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1957,(R (R Z5283 u20 20) u84 84),Z1957,Z1957⟩,⟨(R Z2777 u22 22),(R Z6562 u118 118),(R Z2777 u22 22),(R Z2777 u22 22)⟩⟩,⟨⟨(R u65 Z232 65),Z3706,(R Z7719 u94 94),(R u65 Z232 65)⟩,⟨Z1285,Z4692,Z1285,Z1285⟩,⟨Z2241,(R Z5556 u26 26),Z2241,Z2241⟩,⟨(R Z2991 u26 26),(R (R Z6811 u40 40) u104 104),(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u1 Z414 1),Z3866,(R Z7851 u118 118),(R u1 Z414 1)⟩,⟨Z1516,(R (R (R Z5059 u20 20) u26 26) u84 84),Z1516,Z1516⟩,⟨Z2389,(R Z5800 u106 106),Z2389,Z2389⟩,⟨(R u63 Z3138 63),(R (R Z7047 u74 74) u82 82),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨Z706,(R (R Z4193 u20 20) u84 84),Z706,Z706⟩,⟨Z1809,(R (R (R Z5215 u20 20) u84 84) u106 106),Z1809,Z1809⟩,⟨(R u49 Z2595 49),(R Z6138 u74 74),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨(R u63 Z3274 63),(R (R Z7245 u82 82) u94 94),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3561,Z7619,(R u1 Z41 1)⟩,⟨(R u86 Z1052 86),Z4480,(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨(R Z2024 u104 104),(R (R Z5301 u20 20) u84 84),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u127 Z2841 127),(R (R Z6631 u40 40) u104 104),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u86 Z276 86),Z3746,(R (R Z7750 u40 40) u104 104),(R u86 Z276 86)⟩,⟨Z1366,Z4757,Z1366,Z1366⟩,⟨Z2316,(R Z5656 u106 106),Z2316,Z2316⟩,⟨(R u63 Z3023 63),(R Z6846 u118 118),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z512,(R (R Z3907 u20 20) u84 84),Z512,Z512⟩,⟨(R Z1628 u24 24),(R Z5103 u26 26),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z5847 u106 106),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3192,(R (R Z7124 u74 74) u94 94),Z3192,Z3192⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4213 u20 20) u84 84),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R (R Z1844 u40 40) u44 44),(R (R (R Z5231 u20 20) u26 26) u84 84),(R (R Z1844 u40 40) u44 44),(R (R Z1844 u40 40) u44 44)⟩,⟨Z2645,(R (R (R Z6208 u40 40) u82 82) u104 104),Z2645,Z2645⟩,⟨Z3321,(R (R (R Z7272 u40 40) u82 82) u104 104),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3618,Z7657,(R u65 Z116 65)⟩,⟨(R u88 Z1161 88),Z4556,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2125,Z5486,Z2125,Z2125⟩,⟨(R u88 Z2903 88),Z6670,(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R u15 Z305 15),Z3774,(R (R Z7776 u40 40) u104 104),(R u15 Z305 15)⟩,⟨(R (R (R Z1420 u12 12) u20 20) u26 26),(R (R (R Z4777 u20 20) u84 84) u106 106),(R (R (R Z1420 u12 12) u20 20) u26 26),(R (R (R Z1420 u12 12) u20 20) u26 26)⟩,⟨Z2347,Z5730,Z2347,Z2347⟩,⟨Z3071,(R Z6907 u82 82),Z3071,Z3071⟩⟩,⟨⟨(R u108 (R u76 Z601 76) 108),Z4016,(R u108 (R u76 Z601 76) 108),(R u108 (R u76 Z601 76) 108)⟩,⟨Z1712,Z5144,Z1712,Z1712⟩,⟨(R u49 Z2524 49),Z5968,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3232 63),(R Z7160 u74 74),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z762 15),(R (R Z4236 u20 20) u84 84),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1885,(R (R (R Z5251 u20 20) u84 84) u106 106),Z1885,Z1885⟩,⟨Z2684,Z6326,Z2684,Z2684⟩,⟨Z3380,Z7328,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u20 20),Z3661,(R Z7694 u94 94),(R (R Z167 u12 12) u20 20)⟩,⟨Z1248,Z4628,Z1248,Z1248⟩,⟨Z2156,(R Z5538 u26 26),Z2156,Z2156⟩,⟨(R u113 Z2952 113),(R Z6748 u82 82),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z353,Z3831,(R Z7817 u118 118),Z353⟩,⟨Z1465,Z4832,Z1465,Z1465⟩,⟨Z2363,(R Z5770 u106 106),Z2363,Z2363⟩,⟨(R u108 Z3109 108),Z6997,(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R u79 Z648 79),Z4144,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1770,(R Z5174 u106 106),Z1770,Z1770⟩,⟨Z2541,Z6050,Z2541,Z2541⟩,⟨(R u127 Z3257 127),(R (R Z7216 u82 82) u94 94),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4324,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1924,(R (R Z5267 u20 20) u84 84),Z1924,Z1924⟩,⟨(R u49 Z2719 49),Z6482,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3458,(R (R Z7380 u40 40) u104 104),Z3458,Z3458⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3467,(R (R Z7442 u94 94) u118 118),(R u1 Z8 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4352,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1933,(R (R Z5272 u20 20) u84 84),Z1933,Z1933⟩,⟨(R u113 Z2745 113),(R Z6510 u94 94),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u76 Z185 76),Z3680,(R Z7702 u94 94),(R u76 Z185 76)⟩,⟨(R Z1260 u26 26),(R Z4652 u106 106),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2189,(R (R Z5544 u26 26) u106 106),Z2189,Z2189⟩,⟨Z2965,(R Z6755 u82 82),Z2965,Z2965⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3847,(R (R Z7827 u40 40) u104 104),(R (R Z377 u24 24) u40 40)⟩,⟨Z1491,Z4848,Z1491,Z1491⟩,⟨Z2368,Z5779,Z2368,Z2368⟩,⟨Z3115,(R Z7014 u118 118),Z3115,Z3115⟩⟩,⟨⟨(R u79 Z660 79),Z4160,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1787,Z5186,Z1787,Z1787⟩,⟨(R u49 Z2546 49),(R (R Z6075 u40 40) u104 104),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3263 127),(R Z7221 u82 82),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3525,(R (R Z7586 u94 94) u118 118),(R u65 Z29 65)⟩,⟨(R Z965 u84 84),(R Z4420 u26 26),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R (R Z1974 u104 104) u118 118),(R (R Z5289 u20 20) u84 84),(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨(R u63 Z2811 63),(R (R Z6576 u40 40) u104 104),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨Z247,Z3719,(R Z7729 u94 94),Z247⟩,⟨(R (R Z1336 u82 82) u94 94),Z4710,(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,⟨(R u108 (R u76 Z2277 76) 108),(R (R Z5569 u26 26) u106 106),(R u108 (R u76 Z2277 76) 108),(R u108 (R u76 Z2277 76) 108)⟩,⟨Z3004,(R (R Z6822 u40 40) u104 104),Z3004,Z3004⟩⟩,⟨⟨(R u65 Z447 65),Z3878,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1553,(R (R Z5064 u20 20) u84 84),Z1553,Z1553⟩,⟨(R Z2397 u106 106),Z5813,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u127 Z3153 127),(R (R (R Z7061 u40 40) u74 74) u104 104),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R Z721 u94 94),(R (R (R Z4198 u20 20) u26 26) u84 84),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨Z1814,(R (R Z5220 u20 20) u84 84),Z1814,Z1814⟩,⟨(R u49 Z2609 49),(R Z6148 u74 74),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨(R u127 Z3295 127),(R Z7253 u82 82),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3587,(R (R (R Z7636 u40 40) u94 94) u104 104),(R u65 Z62 65)⟩,⟨(R u88 (R u86 Z1105 86) 88),Z4494,(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨Z2083,(R (R Z5308 u20 20) u84 84),Z2083,Z2083⟩,⟨(R u127 Z2852 127),(R (R Z6640 u40 40) u104 104),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u86 Z285 86),Z3759,Z7756,(R u86 Z285 86)⟩,⟨Z1376,Z4764,Z1376,Z1376⟩,⟨Z2326,(R Z5673 u106 106),Z2326,Z2326⟩,⟨(R u63 Z3037 63),(R (R Z6865 u40 40) u104 104),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z3958,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨(R u88 Z1650 88),(R Z5110 u26 26),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R Z2478 u40 40),Z5853,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3198,(R Z7133 u74 74),Z3198,Z3198⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4220 u20 20) u84 84),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u108 Z1853 108),(R (R Z5236 u20 20) u84 84),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2658,(R (R Z6266 u40 40) u104 104),Z2658,Z2658⟩,⟨Z3335,(R Z7279 u82 82),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3635,(R (R (R Z7671 u40 40) u104 104) u118 118),(R u65 Z128 65)⟩,⟨Z1181,Z4580,Z1181,Z1181⟩,⟨(R Z2134 u106 106),(R Z5520 u26 26),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u49 Z2921 49),(R Z6714 u82 82),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u15 Z320 15),Z3810,Z7783,(R u15 Z320 15)⟩,⟨Z1427,(R (R Z4782 u20 20) u84 84),Z1427,Z1427⟩,⟨Z2352,Z5740,Z2352,Z2352⟩,⟨(R Z3092 u44 44),(R (R Z6964 u40 40) u104 104),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u76 (R Z612 u74 74) 76),Z4034,(R u76 (R Z612 u74 74) 76),(R u76 (R Z612 u74 74) 76)⟩,⟨Z1737,Z5153,Z1737,Z1737⟩,⟨(R u113 Z2529 113),Z5996,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3241 63),(R Z7175 u82 82),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z786 79),(R (R Z4242 u20 20) u84 84),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1896,(R (R Z5256 u20 20) u84 84),Z1896,Z1896⟩,⟨(R Z2695 u84 84),Z6410,(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3397,(R (R (R Z7346 u40 40) u94 94) u104 104),Z3397,Z3397⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3493,(R Z7451 u118 118),(R u1 Z16 1)⟩,⟨(R (R Z888 u20 20) u26 26),(R Z4372 u26 26),(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨Z1943,(R (R Z5276 u20 20) u84 84),Z1943,Z1943⟩,⟨Z2761,(R (R Z6541 u40 40) u104 104),Z2761,Z2761⟩⟩,⟨⟨(R u1 Z201 1),Z3686,(R (R Z7710 u94 94) u118 118),(R u1 Z201 1)⟩,⟨Z1267,(R Z4660 u106 106),Z1267,Z1267⟩,⟨(R Z2214 u44 44),(R Z5548 u26 26),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z2976,(R Z6760 u82 82),Z2976,Z2976⟩⟩,⟨⟨(R u88 Z385 88),Z3858,(R (R Z7831 u40 40) u104 104),(R u88 Z385 88)⟩,⟨(R Z1495 u94 94),Z4858,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2376,Z5786,Z2376,Z2376⟩,⟨Z3124,(R (R (R Z7020 u40 40) u104 104) u118 118),Z3124,Z3124⟩⟩,⟨⟨Z688,Z4170,Z688,Z688⟩,⟨Z1796,(R (R (R Z5208 u20 20) u26 26) u84 84),Z1796,Z1796⟩,⟨(R u49 Z2550 49),(R Z6096 u118 118),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u63 Z3267 63),(R (R Z7227 u82 82) u94 94),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3542,(R (R Z7598 u40 40) u104 104),(R u65 Z34 65)⟩,⟨Z1023,Z4452,Z1023,Z1023⟩,⟨Z1989,(R (R (R Z5294 u20 20) u84 84) u106 106),Z1989,Z1989⟩,⟨(R u63 Z2821 63),(R (R Z6602 u40 40) u104 104),(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨Z260,Z3735,(R (R Z7734 u40 40) u104 104),Z260⟩,⟨(R (R (R Z1340 u74 74) u82 82) u94 94),Z4720,(R (R (R Z1340 u74 74) u82 82) u94 94),(R (R (R Z1340 u74 74) u82 82) u94 94)⟩,⟨(R u108 (R u76 Z2287 76) 108),(R Z5581 u26 26),(R u108 (R u76 Z2287 76) 108),(R u108 (R u76 Z2287 76) 108)⟩,⟨Z3013,(R (R (R Z6832 u40 40) u94 94) u104 104),Z3013,Z3013⟩⟩,⟨⟨(R Z455 u74 74),Z3882,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5069 u20 20) u84 84),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5824,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3164 127),(R Z7108 u74 74),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z4204 u20 20) u84 84),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1821,(R (R (R Z5224 u20 20) u26 26) u84 84),Z1821,Z1821⟩,⟨(R u113 Z2623 113),(R Z6172 u82 82),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨(R u127 Z3299 127),(R Z7257 u82 82),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨Z88,Z3601,(R (R Z7645 u40 40) u104 104),Z88⟩,⟨Z1142,Z4504,Z1142,Z1142⟩,⟨Z2089,(R (R Z5312 u20 20) u84 84),Z2089,Z2089⟩,⟨Z2870,(R (R (R Z6645 u40 40) u104 104) u118 118),Z2870,Z2870⟩⟩,⟨⟨(R u86 Z290 86),Z3763,(R Z7764 u118 118),(R u86 Z290 86)⟩,⟨Z1390,(R (R (R Z4770 u20 20) u26 26) u84 84),Z1390,Z1390⟩,⟨Z2330,Z5711,Z2330,Z2330⟩,⟨(R u127 Z3051 127),Z6870,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z3982 u20 20) u84 84),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5116,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2504 u104 104),Z5871,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3215,(R (R (R Z7145 u40 40) u74 74) u104 104),Z3215,Z3215⟩⟩,⟨⟨(R u79 Z752 79),(R (R (R Z4226 u20 20) u84 84) u106 106),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1860,(R (R Z5243 u20 20) u84 84),Z1860,Z1860⟩,⟨(R Z2670 u20 20),Z6292,(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3353,(R Z7287 u82 82),Z3353,Z3353⟩⟩⟩,⟨⟨⟨Z141,Z3642,(R Z7683 u118 118),Z141⟩,⟨(R u88 Z1217 88),Z4600,(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨Z2143,(R Z5528 u26 26),Z2143,Z2143⟩,⟨(R u49 Z2930 49),(R (R Z6737 u74 74) u94 94),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u79 Z335 79),Z3816,(R (R Z7800 u40 40) u104 104),(R u79 Z335 79)⟩,⟨(R u76 Z1436 76),(R Z4816 u26 26),(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨Z2356,(R Z5754 u106 106),Z2356,Z2356⟩,⟨(R Z3096 u44 44),(R Z6980 u118 118),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4121 u20 20) u84 84),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1757,Z5159,Z1757,Z1757⟩,⟨(R u113 Z2533 113),(R (R Z6004 u40 40) u104 104),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3250 127),(R Z7182 u82 82),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R (R Z4247 u20 20) u84 84),(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨Z1905,(R (R Z5260 u20 20) u84 84),Z1905,Z1905⟩,⟨(R Z2699 u84 84),(R (R Z6423 u40 40) u104 104),(R Z2699 u84 84),(R Z2699 u84 84)⟩,⟨Z3417,(R (R Z7355 u40 40) u104 104),Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3500,(R (R Z7470 u40 40) u104 104),(R u65 Z21 65)⟩,⟨Z935,(R (R Z4395 u26 26) u106 106),Z935,Z935⟩,⟨(R Z1948 u40 40),(R (R Z5280 u20 20) u84 84),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2774,Z6546,Z2774,Z2774⟩⟩,⟨⟨(R u65 Z225 65),Z3701,(R (R (R Z7715 u40 40) u94 94) u104 104),(R u65 Z225 65)⟩,⟨Z1274,Z4678,Z1274,Z1274⟩,⟨(R u108 Z2223 108),(R Z5553 u26 26),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R Z2988 u26 26),Z6783,(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨Z406,Z3862,Z7839,Z406⟩,⟨Z1503,Z4867,Z1503,Z1503⟩,⟨Z2383,(R Z5797 u106 106),Z2383,Z2383⟩,⟨(R u63 Z3128 63),Z7035,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z693,Z4180,Z693,Z693⟩,⟨Z1800,(R (R Z5212 u20 20) u84 84),Z1800,Z1800⟩,⟨(R u113 Z2575 113),(R Z6118 u74 74),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨(R u63 Z3271 63),(R (R Z7238 u82 82) u94 94),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3557,(R (R Z7615 u40 40) u104 104),(R u1 Z38 1)⟩,⟨(R Z1046 u22 22),Z4470,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2015,(R (R Z5298 u20 20) u84 84),Z2015,Z2015⟩,⟨(R u127 Z2834 127),(R Z6622 u118 118),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R Z271 u22 22),Z3741,Z7745,(R Z271 u22 22)⟩,⟨Z1355,(R (R Z4751 u20 20) u84 84),Z1355,Z1355⟩,⟨Z2300,Z5605,Z2300,Z2300⟩,⟨(R Z3017 u106 106),Z6840,(R Z3017 u106 106),(R Z3017 u106 106)⟩⟩,⟨⟨(R (R Z483 u12 12) u26 26),Z3886,(R (R Z483 u12 12) u26 26),(R (R Z483 u12 12) u26 26)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5088 u26 26),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z5840 u106 106),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3177,(R Z7117 u74 74),Z3177,Z3177⟩⟩,⟨⟨(R u15 Z737 15),(R (R Z4210 u20 20) u84 84),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R (R Z1839 u40 40) u44 44),(R (R (R (R Z5228 u20 20) u26 26) u84 84) u106 106),(R (R Z1839 u40 40) u44 44),(R (R Z1839 u40 40) u44 44)⟩,⟨(R u113 Z2634 113),(R (R (R Z6205 u40 40) u82 82) u104 104),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3318,(R Z7262 u82 82),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3615,(R Z7650 u118 118),(R u1 Z92 1)⟩,⟨(R u88 Z1156 88),Z4538,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2107,Z5452,Z2107,Z2107⟩,⟨(R (R Z2884 u24 24) u40 40),(R (R Z6651 u40 40) u104 104),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨Z295,Z3769,(R Z7768 u118 118),Z295⟩,⟨Z1401,(R (R Z4774 u20 20) u84 84),Z1401,Z1401⟩,⟨Z2343,Z5716,Z2343,Z2343⟩,⟨(R u127 Z3062 127),(R Z6891 u74 74),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z557 79),Z4000,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5138,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2514 49),Z5915,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R (R Z3227 u94 94) u118 118),(R (R (R (R Z7156 u40 40) u74 74) u104 104) u118 118),(R (R Z3227 u94 94) u118 118),(R (R Z3227 u94 94) u118 118)⟩⟩,⟨⟨Z758,(R (R Z4231 u20 20) u84 84),Z758,Z758⟩,⟨Z1873,(R (R Z5247 u20 20) u84 84),Z1873,Z1873⟩,⟨Z2678,Z6318,Z2678,Z2678⟩,⟨Z3375,(R (R Z7292 u82 82) u118 118),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3651,(R (R (R Z7690 u40 40) u94 94) u104 104),(R Z163 u12 12)⟩,⟨(R u88 Z1228 88),Z4612,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2153,(R Z5533 u26 26),Z2153,Z2153⟩,⟨(R u113 Z2943 113),(R Z6744 u74 74),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u79 Z344 79),Z3828,Z7807,(R u79 Z344 79)⟩,⟨Z1452,(R Z4822 u26 26),Z1452,Z1452⟩,⟨Z2360,Z5760,Z2360,Z2360⟩,⟨(R u108 Z3105 108),(R Z6989 u94 94),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u79 Z645 79),Z4132,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1762 u106 106),Z5168,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2537 113),(R Z6022 u118 118),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3254 127),(R Z7194 u82 82),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z794 79),(R (R Z4252 u20 20) u84 84),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1920,(R (R Z5264 u20 20) u84 84),Z1920,Z1920⟩,⟨(R u49 Z2706 49),(R (R Z6466 u40 40) u104 104),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3452,(R (R Z7370 u40 40) u104 104),Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3517,(R (R Z7571 u40 40) u104 104),(R u65 Z25 65)⟩,⟨(R Z941 u20 20),(R Z4406 u26 26),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1959,(R (R Z5284 u20 20) u84 84),Z1959,Z1959⟩,⟨(R Z2778 u22 22),(R Z6564 u118 118),(R Z2778 u22 22),(R Z2778 u22 22)⟩⟩,⟨⟨(R u65 Z233 65),Z3708,(R Z7720 u94 94),(R u65 Z233 65)⟩,⟨Z1286,Z4694,Z1286,Z1286⟩,⟨(R u108 Z2273 108),(R Z5558 u26 26),(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z2992,Z6814,Z2992,Z2992⟩⟩,⟨⟨(R u1 Z415 1),Z3868,(R Z7852 u118 118),(R u1 Z415 1)⟩,⟨(R (R Z1521 u22 22) u26 26),(R (R Z5060 u20 20) u84 84),(R (R Z1521 u22 22) u26 26),(R (R Z1521 u22 22) u26 26)⟩,⟨Z2390,(R Z5801 u106 106),Z2390,Z2390⟩,⟨(R u63 Z3139 63),(R (R Z7049 u74 74) u82 82),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨Z712,(R (R Z4194 u20 20) u84 84),Z712,Z712⟩,⟨Z1810,(R (R Z5216 u20 20) u84 84),Z1810,Z1810⟩,⟨(R u49 Z2596 49),(R (R (R Z6142 u40 40) u74 74) u104 104),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨(R u127 Z3291 127),(R (R (R Z7246 u82 82) u94 94) u118 118),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3575,Z7620,(R u1 Z42 1)⟩,⟨(R u86 Z1053 86),Z4482,(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R Z2025 u104 104),(R (R Z5303 u20 20) u84 84),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u127 Z2846 127),(R (R Z6632 u40 40) u104 104),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z277,Z3747,(R (R Z7751 u40 40) u104 104),Z277⟩,⟨Z1369,Z4758,Z1369,Z1369⟩,⟨Z2317,Z5663,Z2317,Z2317⟩,⟨(R u63 Z3024 63),Z6847,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z524 15),Z3938,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1629,(R Z5104 u26 26),Z1629,Z1629⟩,⟨Z2454,(R Z5848 u106 106),Z2454,Z2454⟩,⟨Z3194,(R (R Z7125 u74 74) u94 94),Z3194,Z3194⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4214 u20 20) u84 84),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u108 Z1846 108),(R (R (R Z5232 u20 20) u26 26) u84 84),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2647,(R Z6222 u82 82),Z2647,Z2647⟩,⟨Z3324,(R (R (R Z7274 u40 40) u82 82) u104 104),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3619,(R (R Z7660 u40 40) u104 104),(R u65 Z117 65)⟩,⟨(R u88 Z1162 88),(R Z4564 u106 106),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2128,(R Z5509 u26 26),Z2128,Z2128⟩,⟨(R (R Z2906 u104 104) u118 118),Z6672,(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩⟩,⟨⟨(R u15 Z308 15),Z3793,(R (R Z7778 u40 40) u104 104),(R u15 Z308 15)⟩,⟨Z1421,(R (R Z4778 u20 20) u84 84),Z1421,Z1421⟩,⟨Z2348,(R Z5732 u106 106),Z2348,Z2348⟩,⟨Z3073,(R (R (R Z6910 u40 40) u82 82) u104 104),Z3073,Z3073⟩⟩,⟨⟨(R u76 Z608 76),Z4020,(R u76 Z608 76),(R u76 Z608 76)⟩,⟨Z1723,Z5148,Z1723,Z1723⟩,⟨(R u113 Z2525 113),Z5970,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3233 63),(R Z7162 u74 74),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z766 15),(R (R Z4237 u20 20) u84 84),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1886,(R (R Z5252 u20 20) u84 84),Z1886,Z1886⟩,⟨Z2685,Z6334,Z2685,Z2685⟩,⟨Z3392,(R Z7332 u94 94),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3663,(R (R Z7695 u94 94) u118 118),(R u76 Z172 76)⟩,⟨Z1251,Z4632,Z1251,Z1251⟩,⟨(R Z2157 u44 44),(R Z5539 u26 26),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u113 Z2953 113),(R Z6749 u82 82),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z354,Z3832,(R (R Z7819 u40 40) u104 104),Z354⟩,⟨Z1467,Z4838,Z1467,Z1467⟩,⟨Z2364,(R Z5771 u106 106),Z2364,Z2364⟩,⟨(R u108 Z3111 108),(R Z6999 u118 118),(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R u79 Z656 79),Z4146,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1773,(R Z5176 u106 106),Z1773,Z1773⟩,⟨(R u49 Z2542 49),Z6062,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3258 127),(R Z7217 u82 82),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4336,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1929,(R (R Z5268 u20 20) u84 84),Z1929,Z1929⟩,⟨(R u113 Z2738 113),(R Z6486 u118 118),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3460,(R (R (R Z7381 u40 40) u104 104) u118 118),Z3460,Z3460⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37673 ok37673)
