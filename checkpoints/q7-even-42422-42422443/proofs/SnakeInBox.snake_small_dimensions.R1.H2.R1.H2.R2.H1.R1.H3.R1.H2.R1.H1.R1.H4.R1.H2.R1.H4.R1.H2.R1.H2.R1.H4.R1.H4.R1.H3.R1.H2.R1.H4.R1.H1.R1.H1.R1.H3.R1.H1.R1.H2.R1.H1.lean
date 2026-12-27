import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s33409 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326217) (lf 91270471270436) (lf 57349)) (node (lf 1286173) (lf 13690830883) (lf 1286173) (lf 1286173)) (node (lf 532543) (lf 138550143057966) (lf 532543) (lf 532543)) (node (lf 16040911015) (lf 103360469106748) (lf 16040911015) (lf 16040911015))) (node (node (lf 7305658333200028598407) (lf 3506491) (lf 9002893904764476096550) (lf 7305658333200028598407)) (node (lf 10805780625) (lf 1117005970372755534) (lf 10805780625) (lf 10805780625)) (node (lf 50033081294923) (lf 9298167921729048674362) (lf 50033081294923) (lf 50033081294923)) (node (lf 16040714415) (lf 7231754255613330292744) (lf 16040714415) (lf 16040714415))) (node (node (lf 3154255887) (lf 3539297) (lf 15570763880) (lf 3154255887)) (node (lf 61026049777679) (lf 102264782405656) (lf 61026049777679) (lf 61026049777679)) (node (lf 16443285653) (lf 105015709597704) (lf 16443285653) (lf 16443285653)) (node (lf 16577880247) (lf 8560136001704948105224) (lf 16577880247) (lf 16577880247))) (node (node (lf 10537345173) (lf 927848735286345744) (lf 127556905664586) (lf 10537345173)) (node (lf 101717107957927) (lf 8265105201110486532124) (lf 101717107957927) (lf 101717107957927)) (node (lf 1827023) (lf 105014367060004) (lf 1827023) (lf 1827023)) (node (lf 1153060609606975676) (lf 8560172032700990390284) (lf 1153060609606975676) (lf 1153060609606975676)))) (node (node (node (lf 1138823) (lf 3277077) (lf 1098979475154960420) (lf 1138823)) (node (lf 103914386186389) (lf 16644333688) (lf 103914386186389) (lf 103914386186389)) (node (lf 17248559293) (lf 138550948364346) (lf 17248559293) (lf 17248559293)) (node (lf 108807456308923179341512744) (lf 1044942878508122180) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 684626317392527492) (lf 3293509) (lf 7231970447087142141994) (lf 684626317392527492)) (node (lf 1315073083908046852) (lf 1135039060579942512) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 1679437) (lf 9298239982621621616704) (lf 1679437) (lf 1679437)) (node (lf 8255332403) (lf 8559955857719852957704) (lf 8255332403) (lf 8255332403))) (node (node (lf 1187857) (lf 3342701) (lf 909830484996472892) (lf 1187857)) (node (lf 16174817425) (lf 8265123213309972791320) (lf 16174817425) (lf 16174817425)) (node (lf 16711950551) (lf 1004392886252634124) (lf 16711950551) (lf 16711950551)) (node (lf 136905775456441) (lf 111059801817096) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 10268893331) (lf 963859940656201752) (lf 16375513196) (lf 10268893331)) (node (lf 136901614297241) (lf 16107044904) (lf 136901614297241) (lf 136901614297241)) (node (lf 106994141370981130044981282) (lf 122606687453222) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2056431) (lf 1098955282677858316) (lf 2056431) (lf 2056431)))) (node (node (node (lf 4630618117) (lf 3490079) (lf 111061680865316) (lf 4630618117)) (node (lf 221207) (lf 1135014320695902262) (lf 221207) (lf 221207)) (node (lf 11953832472922519257092) (lf 16643981384) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 16040943819) (lf 1099000918181838922) (lf 16040943819) (lf 16040943819))) (node (node (lf 11476770955) (lf 3359055) (lf 11409391658) (lf 11476770955)) (node (lf 88859811120685952352403462) (lf 9664266256) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 13758972044) (lf 8265069198701746569292) (lf 13758972044) (lf 13758972044)) (node (lf 1675407239156768882) (lf 6567788562548890320904) (lf 1675407239156768882) (lf 1675407239156768882))) (node (node (lf 1204243) (lf 3424633) (lf 9002902928456405270596) (lf 1204243)) (node (lf 8929061901273685835922) (lf 10469572636) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 104576584825608357357895706) (lf 860285395295158292) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16980599027) (lf 9003056017858387312648) (lf 16980599027) (lf 16980599027))) (node (node (lf 1261025489527685128) (lf 918841536836894748) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 138001394393267) (lf 1135012667535654952) (lf 138001394393267) (lf 138001394393267)) (node (lf 1876069) (lf 882810542271004722) (lf 1876069) (lf 1876069)) (node (lf 8658034785) (lf 801722103706828820) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 1006706695) (lf 3457327) (lf 93469628776486) (lf 1006706695)) (node (lf 1564815) (lf 123151745351715) (lf 1564815) (lf 1564815)) (node (lf 98531217821735768159698950) (lf 123159932829786) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1957999) (lf 16376389748) (lf 1957999) (lf 1957999))) (node (node (lf 86321394720907) (lf 3539287) (lf 134152364916786) (lf 86321394720907)) (node (lf 1400875) (lf 85772107743256) (lf 1400875) (lf 1400875)) (node (lf 12470404365078690807826) (lf 122604673818632) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 2007269) (lf 7453286321284087955464) (lf 2007269) (lf 2007269))) (node (node (lf 7748434236364146507923) (lf 3441023) (lf 8560199086184591867974) (lf 7748434236364146507923)) (node (lf 16443187349) (lf 8265006121918684200988) (lf 16443187349) (lf 16443187349)) (node (lf 53332555702301) (lf 105013293449236) (lf 53332555702301) (lf 53332555702301)) (node (lf 70926889558125) (lf 6936723446222775697420) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 6789122479188201341064) (lf 112161125400616) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 68723839311901) (lf 1008926169741606952) (lf 68723839311901) (lf 68723839311901)) (node (lf 15369543845) (lf 1507423) (lf 15369543845) (lf 15369543845)) (node (lf 3162371) (lf 891794097328144404) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 548869) (lf 3260685) (lf 6936741473815424745508) (lf 548869)) (node (lf 33537051025421) (lf 13825761358) (lf 33537051025421) (lf 33537051025421)) (node (lf 1581247) (lf 112162400469046) (lf 1581247) (lf 1581247)) (node (lf 9076870068535266164902) (lf 1098983325056270396) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 40133852209159) (lf 3350935) (lf 11140825126) (lf 40133852209159)) (node (lf 15100813457) (lf 1117010368419266646) (lf 15100813457) (lf 15100813457)) (node (lf 58829174300683) (lf 1116998268757803072) (lf 58829174300683) (lf 58829174300683)) (node (lf 13577380161132323242088) (lf 630578721870413832) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 5301723143) (lf 3309923) (lf 12348915804) (lf 5301723143)) (node (lf 11142328850567594819598) (lf 113259898847256) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 47834326425623) (lf 1004410478170505224) (lf 47834326425623) (lf 47834326425623)) (node (lf 9150697582724241866934) (lf 7453367386077380771848) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1253525) (lf 1116999919636250640) (lf 111057922916426) (lf 1253525)) (node (lf 135801968418983) (lf 9150666010240467468316) (lf 135801968418983) (lf 135801968418983)) (node (lf 12987084341976450695200) (lf 1099000915631702052) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 1056887) (lf 111060070252556) (lf 1056887) (lf 1056887)))) (node (node (node (lf 1204363) (lf 3424537) (lf 103365099356196) (lf 1204363)) (node (lf 103914654638221) (lf 878301994572759086) (lf 103914654638221) (lf 103914654638221)) (node (lf 1597507) (lf 117660629778496) (lf 1597507) (lf 1597507)) (node (lf 1117024664621465828) (lf 1099000917779185732) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 83572548509830) (lf 3260743) (lf 107763548586026) (lf 83572548509830)) (node (lf 1315106069256880132) (lf 9297843639466133225488) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 59929625469003) (lf 1080976068271767624) (lf 59929625469003) (lf 59929625469003)) (node (lf 16443662515) (lf 6567779555349635563528) (lf 16443662515) (lf 16443662515))) (node (node (lf 10035172900632860393480) (lf 3441009) (lf 12617351228) (lf 10035172900632860393480)) (node (lf 131954281660560) (lf 864776894657396764) (lf 131954281660560) (lf 131954281660560)) (node (lf 1843353) (lf 122607895674892) (lf 1843353) (lf 1843353)) (node (lf 136905641238713) (lf 115457848393736) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 12282159251) (lf 1116982327987077144) (lf 1098993765584830546) (lf 12282159251)) (node (lf 136902151184537) (lf 1135002771930857512) (lf 136902151184537) (lf 136902151184537)) (node (lf 1876163) (lf 882810541734133802) (lf 1876163) (lf 1876163)) (node (lf 2023647) (lf 8560027921910960783380) (lf 2023647) (lf 2023647)))) (node (node (node (lf 9463472261) (lf 3227941) (lf 127554355527716) (lf 9463472261)) (node (lf 1319067) (lf 1116994973108994106) (lf 1319067) (lf 1319067)) (node (lf 15369609413) (lf 119860458373196) (lf 15369609413) (lf 15369609413)) (node (lf 15772246187) (lf 14966997074) (lf 15772246187) (lf 15772246187))) (node (node (lf 11476885643) (lf 3490127) (lf 1098971775352143914) (lf 11476885643)) (node (lf 127005875298439) (lf 131951059927056) (lf 127005875298439) (lf 127005875298439)) (node (lf 43435743043599) (lf 9298140910026889052236) (lf 43435743043599) (lf 43435743043599)) (node (lf 139104933028083) (lf 91268592222216) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 5570207763) (lf 3539321) (lf 13154091076) (lf 5570207763)) (node (lf 16443187379) (lf 119857237147676) (lf 16443187379) (lf 16443187379)) (node (lf 1126021967331868874) (lf 882810540257738772) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 16846315739) (lf 828743704692031500) (lf 16846315739) (lf 16846315739))) (node (node (lf 101715094462601) (lf 1008895937198424092) (lf 101715094462601) (lf 101715094462601)) (node (lf 138001260109995) (lf 123151745351720) (lf 138001260109995) (lf 138001260109995)) (node (lf 7047258149) (lf 12819251250) (lf 7047258149) (lf 7047258149)) (node (lf 8657838145) (lf 7305757411287486660628) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 4764852231) (lf 3227955) (lf 882806693175001126) (lf 4764852231)) (node (lf 4362346525) (lf 138551552344136) (lf 4362346525) (lf 4362346525)) (node (lf 963883583311200390) (lf 131956428636256) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 7584210991) (lf 1098993770618060882) (lf 7584210991) (lf 7584210991))) (node (node (lf 112709673787525) (lf 3539291) (lf 12617973820) (lf 112709673787525)) (node (lf 10994736881380117200906) (lf 8264843990133075312664) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 14430134419) (lf 107764958093380) (lf 14430134419) (lf 14430134419)) (node (lf 8121147479) (lf 909828288926007304) (lf 8121147479) (lf 8121147479))) (node (node (lf 10182728842672787832836) (lf 13086818339) (lf 13288439878) (lf 10182728842672787832836)) (node (lf 16443023509) (lf 981870486714122268) (lf 16443023509) (lf 16443023509)) (node (lf 12839366271999406604316) (lf 1004396186398179364) (lf 12839366271999406604316) (lf 12839366271999406604316)) (node (lf 68727329366109) (lf 846777894411141132) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 3959644179) (lf 13087653934) (lf 3959644179) (lf 3959644179)) (node (lf 1423205656265465884) (lf 1117015860944044072) (lf 1423205656265465884) (lf 1423205656265465884)) (node (lf 7986815079) (lf 12819300444) (lf 7986815079) (lf 7986815079)) (node (lf 3227907) (lf 115458653700116) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 548875) (lf 3375377) (lf 765702103854563364) (lf 548875)) (node (lf 33537050976269) (lf 14631067738) (lf 33537050976269) (lf 33537050976269)) (node (lf 1581121) (lf 136351656640566) (lf 1581121) (lf 1581121)) (node (lf 66527500754985) (lf 1004413780731969604) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 40134926016521) (lf 3473729) (lf 1044926379995136038) (lf 40134926016521)) (node (lf 319523) (lf 1080983768276009050) (lf 319523) (lf 319523)) (node (lf 99740291233316286277107722) (lf 8855355995265201438784) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 1657395039200706664) (lf 6567707497755597504520) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 9731956871) (lf 3228009) (lf 7305793462074738245692) (lf 9731956871)) (node (lf 16040452267) (lf 136349643374616) (lf 16040452267) (lf 16040452267)) (node (lf 14430134471) (lf 14966390792) (lf 14430134471) (lf 14430134471)) (node (lf 13872528070710259515496) (lf 882780301003620360) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 1677910035) (lf 878297595049787416) (lf 127557442535506) (lf 1677910035)) (node (lf 9076653869361651925142) (lf 12482723880) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 843877) (lf 1004411579695415334) (lf 843877) (lf 843877)) (node (lf 974959) (lf 9396125708) (lf 974959) (lf 974959)))) (node (node (node (lf 7158066364012550996100) (lf 3375389) (lf 846766897147379748) (lf 7158066364012550996100)) (node (lf 846764701413228692) (lf 1080971124630487086) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 680003) (lf 136352327729216) (lf 680003) (lf 680003)) (node (lf 136355549880550) (lf 1004418178912763974) (lf 136355549880550) (lf 136355549880550))) (node (node (lf 2885787659) (lf 3424585) (lf 9002893906963499352106) (lf 2885787659)) (node (lf 25841275035655) (lf 9664004112) (lf 25841275035655) (lf 25841275035655)) (node (lf 51132458639373) (lf 1008926169741606984) (lf 51132458639373) (lf 51132458639373)) (node (lf 16846315699) (lf 7305649318299359805448) (lf 16846315699) (lf 16846315699))) (node (node (lf 1224996691971768328) (lf 3539313) (lf 1044938474623041596) (lf 1224996691971768328)) (node (lf 63225878470707) (lf 1008892084880736284) (lf 63225878470707) (lf 63225878470707)) (node (lf 1794139) (lf 14966423564) (lf 1794139) (lf 1794139)) (node (lf 17249018041) (lf 134149546344456) (lf 17249018041) (lf 17249018041))) (node (node (lf 14429905047) (lf 10940022812) (lf 1099005860212736104) (lf 14429905047)) (node (lf 33539064422427) (lf 918836583665713192) (lf 33539064422427) (lf 33539064422427)) (node (lf 1892547) (lf 14966669354) (lf 1892547) (lf 1892547)) (node (lf 1827007) (lf 747678908178284564) (lf 1827007) (lf 1827007)))) (node (node (node (lf 10000375941) (lf 3162407) (lf 945846088949710884) (lf 10000375941)) (node (lf 1826977) (lf 981890282822516800) (lf 1826977) (lf 1826977)) (node (lf 1630279) (lf 138552156323916) (lf 1630279) (lf 1630279)) (node (lf 68727060930661) (lf 15570108511) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 15944059559947) (lf 3227987) (lf 8560136024794692288562) (lf 15944059559947)) (node (lf 1035927981061849222) (lf 9297978747454954586128) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 999912930287337614) (lf 9298276018015710412876) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 139104933028069) (lf 7231889363602151653384) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 10403094675) (lf 3391869) (lf 945863680062013508) (lf 10403094675)) (node (lf 12013838485) (lf 138548935098396) (lf 12013838485) (lf 12013838485)) (node (lf 9224371956382669815962) (lf 12819005460) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16846119099) (lf 666609717912698892) (lf 16846119099) (lf 16846119099))) (node (node (lf 10805780629) (lf 1116999920441557020) (lf 10805780629) (lf 10805780629)) (node (lf 9224227824150620029098) (lf 963882476215304232) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 7852564549) (lf 105015306584114) (lf 7852564549) (lf 7852564549)) (node (lf 17249050817) (lf 846758099980615700) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 10134560903) (lf 3359031) (lf 7231970444888118886438) (lf 10134560903)) (node (lf 6509830169) (lf 981896882039767116) (lf 6509830169) (lf 6509830169)) (node (lf 57729259987013) (lf 138554572243056) (lf 57729259987013) (lf 57729259987013)) (node (lf 16175194347) (lf 127556167499880) (lf 16175194347) (lf 16175194347))) (node (node (lf 7526974222789667537028) (lf 3293533) (lf 13154844740) (lf 7526974222789667537028)) (node (lf 1053944579064422562) (lf 918817891967893528) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 2007251) (lf 666607518017028104) (lf 2007251) (lf 2007251)) (node (lf 7986798679) (lf 1044936277747367944) (lf 7986798679) (lf 7986798679))) (node (node (lf 1243008891726479364) (lf 878287698908119056) (lf 945864780647383110) (lf 1243008891726479364)) (node (lf 1098979476094877844) (lf 7600977378459460927516) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 1826911) (lf 882810541331480612) (lf 1826911) (lf 1826911)) (node (lf 114852675792889672658419804) (lf 1044936278015803404) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 12550643867) (lf 12483584058) (lf 12550643867) (lf 12550643867)) (node (lf 16980091067) (lf 100067235512366) (lf 16980091067) (lf 16980091067)) (node (lf 7449927719) (lf 1004410481660166204) (lf 7449927719) (lf 7449927719)) (node (lf 3318163) (lf 134150351650836) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1138821) (lf 3522833) (lf 891813892295540772) (lf 1138821)) (node (lf 85837127537679366701088780) (lf 16107044899) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 11806492703664705601568) (lf 112162668904506) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 66528037642313) (lf 14966882372) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 79791760605864921497911300) (lf 3178821) (lf 97867943788586) (lf 79791760605864921497911300)) (node (lf 1368227) (lf 1080987066810892384) (lf 1368227) (lf 1368227)) (node (lf 8043708269824413548682) (lf 9298140903429819285568) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1990771) (lf 7305577260705321746440) (lf 1990771) (lf 1990771))) (node (node (lf 13892706443) (lf 3195245) (lf 8560172059089269456956) (lf 13892706443)) (node (lf 8781505959233624260750) (lf 918817891968155672) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 9076798001593970114710) (lf 122604674056200) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1693423836756607080) (lf 7748524298456525225992) (lf 1693423836756607080) (lf 1693423836756607080))) (node (node (lf 3691175955) (lf 107212584845336) (lf 884828) (lf 3691175955)) (node (lf 12416639129) (lf 13825065000) (lf 12416639129) (lf 12416639129)) (node (lf 876647) (lf 14966636582) (lf 876647) (lf 876647)) (node (lf 2105583) (lf 76973062455308) (lf 2105583) (lf 2105583)))) (node (node (node (lf 2483101701) (lf 3522845) (lf 9002893903664964468772) (lf 2483101701)) (node (lf 270363) (lf 107214598111286) (lf 270363) (lf 270363)) (node (lf 1728707) (lf 14362001480) (lf 1728707) (lf 1728707)) (node (lf 7315742795) (lf 13556768842) (lf 7315742795) (lf 7315742795))) (node (node (lf 2885902347) (lf 3260747) (lf 111062083518506) (lf 2885902347)) (node (lf 56628003266567) (lf 1134986279256391696) (lf 56628003266567) (lf 56628003266567)) (node (lf 112713566560397) (lf 1117015860944044104) (lf 112713566560397) (lf 112713566560397)) (node (lf 68727597867123) (lf 8560027915313891016712) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 9731940489) (lf 3309941) (lf 1098981670956924988) (lf 9731940489)) (node (lf 12282388627) (lf 95667980976156) (lf 12282388627) (lf 12282388627)) (node (lf 50033349713947) (lf 1004392886789505044) (lf 50033349713947) (lf 50033349713947)) (node (lf 8389615731) (lf 1044909887320719368) (lf 8389615731) (lf 8389615731))) (node (node (lf 18143619751945) (lf 878301993364799516) (lf 18143619751945) (lf 18143619751945)) (node (lf 94905178124558541550665754) (lf 981890277923356712) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1925283) (lf 1099000916034355242) (lf 1925283) (lf 1925283)) (node (lf 8658067569) (lf 765693306687799316) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 13221666949) (lf 3244331) (lf 1044925280752042020) (lf 13221666949)) (node (lf 1826971) (lf 113262784528456) (lf 1826971) (lf 1826971)) (node (lf 56630687883271) (lf 138552290541646) (lf 56630687883271) (lf 56630687883271)) (node (lf 13429734148749317144652) (lf 884831) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 9887797105876965343236) (lf 3359063) (lf 115460666966066) (lf 9887797105876965343236)) (node (lf 57727112241161) (lf 9298122862643030704144) (lf 57727112241161) (lf 57727112241161)) (node (lf 1728595) (lf 9298276019115222040654) (lf 1728595) (lf 1728595)) (node (lf 2040053) (lf 765686710691774472) (lf 2040053) (lf 2040053))) (node (node (lf 14161207443) (lf 3539325) (lf 1044942872938086468) (lf 14161207443)) (node (lf 12685090965) (lf 8264979100320919928860) (lf 12685090965) (lf 12685090965)) (node (lf 68725718605901) (lf 81370034987028) (lf 68725718605901) (lf 68725718605901)) (node (lf 68727732084829) (lf 90169349013516) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 101715631349897) (lf 548904) (lf 101715631349897) (lf 101715631349897)) (node (lf 1548349) (lf 1117004865827602472) (lf 1548349) (lf 1548349)) (node (lf 15638241477) (lf 122608164470844) (lf 15638241477) (lf 15638241477)) (node (lf 17248952545) (lf 882786896999645204) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 13355835527) (lf 3522871) (lf 8560136018197622521894) (lf 13355835527)) (node (lf 10805813401) (lf 1135019269370642508) (lf 10805813401) (lf 10805813401)) (node (lf 12101532526851584983048) (lf 918834384642572342) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 16040943823) (lf 6051162634893771505672) (lf 16040943823) (lf 16040943823))) (node (node (lf 918820095555379332) (lf 3440993) (lf 108863999934534) (lf 918820095555379332)) (node (lf 1433647) (lf 1116976278524985368) (lf 1433647) (lf 1433647)) (node (lf 16443400341) (lf 1004392885984198664) (lf 16443400341) (lf 16443400341)) (node (lf 16712130791) (lf 7305757404690416893960) (lf 16712130791) (lf 16712130791))) (node (node (lf 10268876947) (lf 13087408144) (lf 1044943972449714246) (lf 10268876947)) (node (lf 30239992635415) (lf 8855355975473992138780) (lf 30239992635415) (lf 30239992635415)) (node (lf 778319) (lf 12819136548) (lf 778319) (lf 778319)) (node (lf 139105067245757) (lf 8560136003903971360780) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 12550627467) (lf 589859) (lf 12550627467) (lf 12550627467)) (node (lf 139101174472861) (lf 112161863598126) (lf 139101174472861) (lf 139101174472861)) (node (lf 16577798375) (lf 14966816828) (lf 16577798375) (lf 16577798375)) (node (lf 3178761) (lf 1044916484659019796) (lf 3178761) (lf 3178761)))))) (node (node (node (node (node (lf 90117) (lf 3178765) (lf 747687704271306788) (lf 90117)) (node (lf 15944730714125) (lf 13691543628) (lf 15944730714125) (lf 15944730714125)) (node (lf 516155) (lf 102266795671606) (lf 516155) (lf 516155)) (node (lf 16577781959) (lf 103361341284412) (lf 16577781959) (lf 16577781959))) (node (node (lf 1122313) (lf 3522875) (lf 108862791794726) (lf 1122313)) (node (lf 12953329817) (lf 1135020368882270286) (lf 12953329817) (lf 12953329817)) (node (lf 58829979623499) (lf 9298239979323086733370) (lf 58829979623499) (lf 58829979623499)) (node (lf 8855513644349823500462) (lf 76974940848136) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 5301739535) (lf 3162467) (lf 1507436) (lf 5301739535)) (node (lf 11142112669538808283150) (lf 105563317338136) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 134154513055892) (lf 122607895642120) (lf 134154513055892) (lf 134154513055892)) (node (lf 16577781975) (lf 846751503984590856) (lf 16577781975) (lf 16577781975))) (node (node (lf 10537345173) (lf 963877532305375248) (lf 13556875338) (lf 10537345173)) (node (lf 101717107859607) (lf 8265123215508996046876) (lf 101717107859607) (lf 101717107859607)) (node (lf 1843297) (lf 122606553104420) (lf 1843297) (lf 1843297)) (node (lf 140754468946108) (lf 882782500026875916) (lf 140754468946108) (lf 140754468946108)))) (node (node (node (lf 1204359) (lf 3293461) (lf 7231970443788607258660) (lf 1204359)) (node (lf 103914386186381) (lf 16644595832) (lf 103914386186381) (lf 103914386186381)) (node (lf 12953526433) (lf 12885491776) (lf 12953526433) (lf 12953526433)) (node (lf 108807751456828358694338600) (lf 107764958199876) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 684626317392527492) (lf 3342661) (lf 103365502009386) (lf 684626317392527492)) (node (lf 1315106069458231330) (lf 1135043458626453624) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 51132458688581) (lf 963882476215304264) (lf 51132458688581) (lf 51132458688581)) (node (lf 7718199347) (lf 666607518889443336) (lf 7718199347) (lf 7718199347))) (node (node (lf 9346855575561) (lf 3211631) (lf 115461338054716) (lf 9346855575561)) (node (lf 12886327440) (lf 9298140881439586730008) (lf 12886327440) (lf 12886327440)) (node (lf 15101255833) (lf 1004393985764278284) (lf 15101255833) (lf 15101255833)) (node (lf 16712130745) (lf 909801897694150664) (lf 16712130745) (lf 16712130745))) (node (node (lf 10268893319) (lf 963877532842246168) (lf 115455969427538) (lf 10268893319)) (node (lf 12953526425) (lf 16643981352) (lf 12953526425) (lf 12953526425)) (node (lf 1892581) (lf 1099000915765919782) (lf 1892581) (lf 1892581)) (node (lf 2056415) (lf 7231862348601457147924) (lf 2056415) (lf 2056415)))) (node (node (node (lf 2483200005) (lf 3522847) (lf 909817290856939556) (lf 2483200005)) (node (lf 221199) (lf 864793393975787578) (lf 221199) (lf 221199)) (node (lf 97926681079912863791333380) (lf 16912449608) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16040943787) (lf 14093533247) (lf 16040943787) (lf 16040943787))) (node (node (lf 13624254603) (lf 3408207) (lf 134151828045866) (lf 13624254603)) (node (lf 100617059360903) (lf 112159850332176) (lf 100617059360903) (lf 100617059360903)) (node (lf 112713499443340) (lf 8043744298613848326220) (lf 112713499443340) (lf 112713499443340)) (node (lf 1675405039932162148) (lf 828753600028393480) (lf 1675405039932162148) (lf 1675405039932162148))) (node (node (lf 1543675923) (lf 3449251) (lf 111063828348996) (lf 1543675923)) (node (lf 12685090995) (lf 112160655638556) (lf 12685090995) (lf 12685090995)) (node (lf 138003407855819) (lf 1004400583371014164) (lf 138003407855819) (lf 138003407855819)) (node (lf 16980599019) (lf 1098953083654602760) (lf 16980599019) (lf 16980599019))) (node (node (lf 1261025489527668744) (lf 927848736091652124) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 103916399583387) (lf 112155286896680) (lf 103916399583387) (lf 103916399583387)) (node (lf 7315726437) (lf 1004410480989077554) (lf 7315726437) (lf 7315726437)) (node (lf 8658034753) (lf 846777894948012052) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 2617319431) (lf 3506479) (lf 765703203366191142) (lf 2617319431)) (node (lf 8191210140627507527822) (lf 131954482479176) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 127008023109831) (lf 131956025983066) (lf 127008023109831) (lf 127008023109831)) (node (lf 7584211051) (lf 115461539463250) (lf 7584211051) (lf 7584211051))) (node (node (lf 112709673787531) (lf 3359067) (lf 8560235103986494619698) (lf 112709673787531)) (node (lf 58827831894059) (lf 7084252369413516525592) (lf 58827831894059) (lf 58827831894059)) (node (lf 12470512451469747699730) (lf 105012488036360) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 2023543) (lf 97865662087176) (lf 2023543) (lf 2023543))) (node (node (lf 1220629) (lf 3473791) (lf 115462009143366) (lf 1220629)) (node (lf 12684927125) (lf 8855301932278463594524) (lf 12684927125) (lf 12684927125)) (node (lf 68725987057693) (lf 122605479493652) (lf 68725987057693) (lf 68725987057693)) (node (lf 70926889558109) (lf 91268860657676) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 1269787) (lf 136350381572136) (lf 1269787) (lf 1269787)) (node (lf 1423172670715281436) (lf 1080983764853276712) (lf 1423172670715281436) (lf 1423172670715281436)) (node (lf 1099005867796758692) (lf 1827000) (lf 1099005867796758692) (lf 1099005867796758692)) (node (lf 3187075) (lf 111060607123476) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 90119) (lf 3293453) (lf 7453250307880231714852) (lf 90119)) (node (lf 18143888187405) (lf 13826023502) (lf 18143888187405) (lf 18143888187405)) (node (lf 1564859) (lf 117659958689846) (lf 1564859) (lf 1564859)) (node (lf 1908841) (lf 1099000917242314812) (lf 1908841) (lf 1908841))) (node (node (lf 13745036271621) (lf 3375425) (lf 127554489745446) (lf 13745036271621)) (node (lf 15101075617) (lf 1135024766928781398) (lf 15101075617) (lf 15101075617)) (node (lf 99740291233317385855918146) (lf 7600977398250670227520) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 1657386792662171752) (lf 6051198663690790535176) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 5301985295) (lf 3342691) (lf 134152767570012) (lf 5301985295)) (node (lf 91277957943849737030778894) (lf 117657945423896) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 12617996332616565440534) (lf 1004411577682149384) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 2039929) (lf 107761266884616) (lf 2039929) (lf 2039929))) (node (node (lf 10537312389) (lf 878287699444989976) (lf 1098989367538188362) (lf 10537312389)) (node (lf 135801968320663) (lf 9298239962830412316700) (lf 135801968320663) (lf 135801968320663)) (node (lf 12987084341976450695200) (lf 1004400584578973734) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 1056879) (lf 115458116829196) (lf 1056879) (lf 1056879)))) (node (node (node (lf 1335435) (lf 3473689) (lf 7748479277853414228004) (lf 1335435)) (node (lf 103914386137229) (lf 878304193596047406) (lf 103914386137229) (lf 103914386137229)) (node (lf 565315) (lf 119859653066816) (lf 565315) (lf 565315)) (node (lf 1117024664621465828) (lf 1004413780866187334) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 83572548509828) (lf 3293511) (lf 882798991627550762) (lf 83572548509828)) (node (lf 125355399856260) (lf 702640709391581200) (lf 125355399856260) (lf 125355399856260)) (node (lf 51132458688525) (lf 1117004865827602504) (lf 51132458688525) (lf 51132458688525)) (node (lf 16577880275) (lf 828752500516749320) (lf 16577880275) (lf 16577880275))) (node (node (lf 1224988445433233416) (lf 3457393) (lf 134153036005436) (lf 1224988445433233416)) (node (lf 16107700368) (lf 85766739132444) (lf 16107700368) (lf 16107700368)) (node (lf 2039961) (lf 882810539720867852) (lf 2039961) (lf 2039961)) (node (lf 16712114361) (lf 9127559176) (lf 16712114361) (lf 16712114361))) (node (node (lf 14429642899) (lf 1116999920173121560) (lf 127550597431388) (lf 14429642899)) (node (lf 1116998273120780440) (lf 918834384642424872) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 1876131) (lf 1004410480452206634) (lf 1876131) (lf 1876131)) (node (lf 2023615) (lf 738671709997269012) (lf 2023615) (lf 2023615)))) (node (node (node (lf 10000343173) (lf 3260709) (lf 11006738468) (lf 10000343173)) (node (lf 1319063) (lf 1116999922454822970) (lf 1319063) (lf 1319063)) (node (lf 13758931077) (lf 123158993305676) (lf 13758931077) (lf 13758931077)) (node (lf 1126030764498567338) (lf 753727) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 13624369291) (lf 3539279) (lf 1044928579286925354) (lf 13624369291)) (node (lf 819750800901554310) (lf 136349106503696) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 12322920488879339945998) (lf 9298167931624653324364) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16712114419) (lf 747672311108517896) (lf 16712114419) (lf 16712114419))) (node (node (lf 5570256915) (lf 3187075) (lf 127556503011396) (lf 5570256915)) (node (lf 12685041829) (lf 123155772080156) (lf 12685041829) (lf 12685041829)) (node (lf 999919527894007962) (lf 1004410478975811604) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 16846315707) (lf 7231790286609372577804) (lf 16846315707) (lf 16846315707))) (node (node (lf 10268893321) (lf 1008913529384468508) (lf 10268893321) (lf 10268893321)) (node (lf 138001260109979) (lf 131948912115752) (lf 138001260109979) (lf 138001260109979)) (node (lf 7852630117) (lf 11946156082) (lf 7852630117) (lf 7852630117)) (node (lf 17249050873) (lf 7453331363877431509012) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 4765048839) (lf 3277107) (lf 12349390886) (lf 4765048839)) (node (lf 6509830173) (lf 927853684363739212) (lf 6509830173) (lf 6509830173)) (node (lf 1035941177349128326) (lf 136354475212896) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7449927727) (lf 1099000918718709842) (lf 7449927727) (lf 7449927727))) (node (node (lf 112710479126669) (lf 3178845) (lf 103366441795644) (lf 112710479126669)) (node (lf 102816082649227) (lf 9297861658262689251352) (lf 102816082649227) (lf 102816082649227)) (node (lf 14698569875) (lf 122608834625599) (lf 14698569875) (lf 14698569875)) (node (lf 8121147447) (lf 12349145096) (lf 8121147447) (lf 8121147447))) (node (node (lf 10182728842672787832836) (lf 113262784528419) (lf 134153707094086) (lf 10182728842672787832836)) (node (lf 846777896962130068) (lf 1008892084880998428) (lf 846777896962130068) (lf 846777896962130068)) (node (lf 12839492374438441861148) (lf 1004400584444756004) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 68727329366077) (lf 882806691430170636) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 6107389979) (lf 12215148598) (lf 6107389979) (lf 6107389979)) (node (lf 12953559227) (lf 1135030259721961512) (lf 12953559227) (lf 12953559227)) (node (lf 7047274567) (lf 14966784108) (lf 7047274567) (lf 7047274567)) (node (lf 3260675) (lf 9932865556) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 286739) (lf 3440913) (lf 6936777502612443775012) (lf 286739)) (node (lf 51129237020685) (lf 14631329882) (lf 51129237020685) (lf 51129237020685)) (node (lf 1441187619047702560) (lf 138550679928886) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 57731273269289) (lf 13153894463) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 40134926082057) (lf 3506497) (lf 91266713616422) (lf 40134926082057)) (node (lf 352291) (lf 1080983770423492698) (lf 352291) (lf 352291)) (node (lf 120410416455883) (lf 9150503900445091135552) (lf 120410416455883) (lf 120410416455883)) (node (lf 16175194345) (lf 828743704423596040) (lf 16175194345) (lf 16175194345))) (node (node (lf 11745239183) (lf 3309929) (lf 7453367414664683094076) (lf 11745239183)) (node (lf 11745419407) (lf 138548666662936) (lf 11745419407) (lf 11745419407)) (node (lf 16577650887) (lf 945860934235734024) (lf 16577650887) (lf 16577650887)) (node (lf 1693423836756623476) (lf 9002893888271801679880) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 1677910023) (lf 878301993096364056) (lf 14093746258) (lf 1677910023)) (node (lf 9076653869361651826838) (lf 12885426216) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 876645) (lf 1004413778718703654) (lf 876645) (lf 876645)) (node (lf 115457138689183988937637950) (lf 134149814779916) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 1089541) (lf 3391773) (lf 107763145932836) (lf 1089541)) (node (lf 846764701413228684) (lf 1116999921649516590) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 1614019) (lf 138551351017536) (lf 1614019) (lf 1614019)) (node (lf 136355549880548) (lf 122608834805830) (lf 136355549880548) (lf 136355549880548))) (node (node (lf 5033271307) (lf 3457353) (lf 108863060230186) (lf 5033271307)) (node (lf 30239321546759) (lf 79169669365776) (lf 30239321546759) (lf 30239321546759)) (node (lf 59928551661581) (lf 1117012562409111624) (lf 59928551661581) (lf 59928551661581)) (node (lf 16309182643) (lf 7453223270889304653832) (lf 16309182643) (lf 16309182643))) (node (node (lf 9731956877) (lf 3178869) (lf 103361341521980) (lf 9731956877)) (node (lf 11289920813158002606098) (lf 1080949679992406044) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 51133398278219) (lf 945860934504169484) (lf 51133398278219) (lf 51133398278219)) (node (lf 16712016057) (lf 945830694713180168) (lf 16712016057) (lf 16712016057))) (node (node (lf 7896026202252887867526) (lf 10469531676) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 67624059232299) (lf 105557948629032) (lf 67624059232299) (lf 67624059232299)) (node (lf 1892515) (lf 1004418177033715754) (lf 1892515) (lf 1892515)) (node (lf 9445859000902036996286) (lf 8560036929110215540756) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 11074117765) (lf 3424553) (lf 1044925280483508260) (lf 11074117765)) (node (lf 1269911) (lf 1008911880586788928) (lf 1269911) (lf 1269911)) (node (lf 47834058006599) (lf 123159127523406) (lf 47834058006599) (lf 47834058006599)) (node (lf 68727060930637) (lf 15571083368) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 42333143932939) (lf 3277139) (lf 107764085456946) (lf 42333143932939)) (node (lf 8486322024707295297670) (lf 9298023783451228373008) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1071978770998050958) (lf 8265123242996786741326) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16980582645) (lf 7453250292487068925960) (lf 16980582645) (lf 16980582645))) (node (node (lf 12013707411) (lf 3416479) (lf 8560235113882099269700) (lf 12013707411)) (node (lf 16443138213) (lf 7527055294175667142684) (lf 16443138213) (lf 16443138213)) (node (lf 53332555817037) (lf 9932890132) (lf 53332555817037) (lf 53332555817037)) (node (lf 9298289549712696230074) (lf 6125057699778824273932) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 101715094446217) (lf 1135014318951071772) (lf 101715094446217) (lf 101715094446217)) (node (lf 9224227824150620029082) (lf 981896874993221672) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 7852564517) (lf 122607492759602) (lf 7852564517) (lf 7852564517)) (node (lf 17249018097) (lf 8560136008302017871892) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 11208302727) (lf 3424567) (lf 7453331373773036159014) (lf 11208302727)) (node (lf 4362346513) (lf 1080976071694614604) (lf 4362346513) (lf 4362346513)) (node (lf 40136939708425) (lf 138555109113976) (lf 40136939708425) (lf 40136939708425)) (node (lf 16175194343) (lf 134153237332076) (lf 16175194343) (lf 16175194343))) (node (node (lf 918813498284261508) (lf 3318163) (lf 1044942878038360132) (lf 918813498284261508)) (node (lf 1053937981793255562) (lf 963853888912687128) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1728661) (lf 1004384089891045384) (lf 1728661) (lf 1728661)) (node (lf 7986798647) (lf 101164197445640) (lf 7986798647) (lf 7986798647))) (node (node (lf 1243008891927830532) (lf 89619861667856) (lf 1044943972181180486) (lf 1243008891927830532)) (node (lf 1098981675118133396) (lf 7896125283639350624284) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 794719) (lf 1004410480049553444) (lf 794719) (lf 794719)) (node (lf 114852675792889672658288700) (lf 7231970430594467725324) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 14698127515) (lf 13087752250) (lf 14698127515) (lf 14698127515)) (node (lf 139100906021021) (lf 102266258800686) (lf 139100906021021) (lf 139100906021021)) (node (lf 7986798663) (lf 1004411581171810364) (lf 7986798663) (lf 7986798663)) (node (lf 3326211) (lf 945837291782946836) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 1204357) (lf 3178773) (lf 12349374500) (lf 1204357)) (node (lf 85837127663781805736280084) (lf 16107462768) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1441222253865320480) (lf 123157785346106) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 66528037642281) (lf 945863686705791044) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 79791760605869319544422404) (lf 3195205) (lf 882806693443436586) (lf 79791760605869319544422404)) (node (lf 1400995) (lf 1135030262339436640) (lf 1400995) (lf 1400995)) (node (lf 8634004080183119200394) (lf 8855446067257749012544) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 8255348851) (lf 7453151213295266594824) (lf 8255348851) (lf 8255348851))) (node (node (lf 11745222791) (lf 3244397) (lf 882808888305942588) (lf 11745222791)) (node (lf 12953444497) (lf 8043699234030272217112) (lf 12953444497) (lf 12953444497)) (node (lf 1843415) (lf 1098983321566609416) (lf 1843415) (lf 1843415)) (node (lf 136905775554793) (lf 891787499184635912) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 5838659603) (lf 918823944382414872) (lf 16375513180) (lf 5838659603)) (node (lf 16711622839) (lf 14362001448) (lf 16711622839) (lf 16711622839)) (node (lf 942183) (lf 1004418176765280294) (lf 942183) (lf 942183)) (node (lf 2105567) (lf 1098955282677727244) (lf 2105567) (lf 2105567)))) (node (node (node (lf 4630585349) (lf 3359007) (lf 108862657576996) (lf 4630585349)) (node (lf 270359) (lf 981891933365026870) (lf 270359) (lf 270359)) (node (lf 1613893) (lf 14630469704) (lf 1613893) (lf 1613893)) (node (lf 7315742763) (lf 14966931530) (lf 7315742763) (lf 7315742763))) (node (node (lf 5033517067) (lf 3293515) (lf 9002920928561263624234) (lf 5033517067)) (node (lf 88858040197222780681601030) (lf 100065222246416) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 13758972100) (lf 1135030259721961544) (lf 13758972100) (lf 13758972100)) (node (lf 68727597867109) (lf 738665112927502344) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 10805715085) (lf 3342709) (lf 7453376426261984362564) (lf 10805715085)) (node (lf 16308953267) (lf 100066027552796) (lf 16308953267) (lf 16308953267)) (node (lf 67626072694811) (lf 747678908379611156) (lf 67626072694811) (lf 67626072694811)) (node (lf 8389615707) (lf 74774039199752) (lf 8389615707) (lf 8389615707))) (node (node (lf 10330320810210796666888) (lf 878304192388087836) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 94905178124558541550600218) (lf 1008911876090232872) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1990851) (lf 105015709941810) (lf 1990851) (lf 1990851)) (node (lf 8658067553) (lf 7231925398996240449556) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 13221798021) (lf 3309867) (lf 9003056033251550101540) (lf 13221798021)) (node (lf 1237135) (lf 117660831105096) (lf 1237135) (lf 1237135)) (node (lf 98531217821735768226848834) (lf 123159664394326) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 13429788193594314408012) (lf 1826924) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 9887797112474236461066) (lf 3424599) (lf 11946131506) (lf 9887797112474236461066)) (node (lf 57727112224777) (lf 9298167898639304491024) (lf 57727112224777) (lf 57727112224777)) (node (lf 63228026216531) (lf 9298140915524447191126) (lf 63228026216531) (lf 63228026216531)) (node (lf 16980549861) (lf 9002776794681489833992) (lf 16980549861) (lf 16980549861))) (node (node (lf 12013756563) (lf 3359103) (lf 9003056050843736145988) (lf 12013756563)) (node (lf 16443220153) (lf 8855274910680699322396) (lf 16443220153) (lf 16443220153)) (node (lf 51133398229021) (lf 105013293318164) (lf 51133398229021) (lf 51133398229021)) (node (lf 68727732084797) (lf 738667310877016076) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 10805780617) (lf 107214061027368) (lf 10805780617) (lf 10805780617)) (node (lf 35738222026781) (lf 1135019264605519912) (lf 35738222026781) (lf 35738222026781)) (node (lf 15638241445) (lf 107764958822468) (lf 15638241445) (lf 15638241445)) (node (lf 17248952513) (lf 882786898073387028) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 11208417415) (lf 3359035) (lf 846767996659007526) (lf 11208417415)) (node (lf 10805813393) (lf 963883583041880142) (lf 10805813393) (lf 10805813393)) (node (lf 1477237857281687560) (lf 8265006138411358617658) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 16040943791) (lf 6124949611188743929864) (lf 16040943791) (lf 16040943791))) (node (node (lf 1171471) (lf 3473761) (lf 13557497930) (lf 1171471)) (node (lf 25841409253391) (lf 1134990677302902808) (lf 25841409253391) (lf 25841409253391)) (node (lf 2007237) (lf 747672311309844488) (lf 2007237) (lf 2007237)) (node (lf 16712130775) (lf 7453331357280361742344) (lf 16712130775) (lf 16712130775))) (node (node (lf 10537312403) (lf 878297594512916496) (lf 9003056051943247773766) (lf 10537312403)) (node (lf 65424633258023) (lf 9150503880653881835548) (lf 65424633258023) (lf 65424633258023)) (node (lf 1843423) (lf 11006631972) (lf 1843423) (lf 1843423)) (node (lf 141304224719037) (lf 846753703007846412) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 14698111115) (lf 1335368) (lf 14698111115) (lf 14698111115)) (node (lf 16980091037) (lf 113261375242286) (lf 16980091037) (lf 16980091037)) (node (lf 15638257863) (lf 945860937725395004) (lf 15638257863) (lf 15638257863)) (node (lf 3211529) (lf 6567788577942053109796) (lf 3211529) (lf 3211529)))))) (node (node (node (node (node (lf 155653) (lf 3195149) (lf 747687705345048612) (lf 155653)) (node (lf 33537051025429) (lf 13690830915) (lf 33537051025429) (lf 33537051025429)) (node (lf 516151) (lf 105565330604086) (lf 516151) (lf 516151)) (node (lf 16577781927) (lf 105015977803836) (lf 16577781927) (lf 16577781927))) (node (node (lf 13745036271623) (lf 3244349) (lf 111061815083046) (lf 13745036271623)) (node (lf 15100813465) (lf 981902379597906006) (lf 15100813465) (lf 15100813465)) (node (lf 50032947060747) (lf 918839882200711232) (lf 50032947060747) (lf 50032947060747)) (node (lf 1974385) (lf 630578720796672008) (lf 1974385) (lf 1974385))) (node (node (lf 5301723147) (lf 3228003) (lf 16376070260) (lf 5301723147)) (node (lf 11142328850567594852390) (lf 10201137176) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 1761367) (lf 1004406080123928584) (lf 1761367) (lf 1761367)) (node (lf 16577781943) (lf 9002857859474782650376) (lf 16577781943) (lf 16577781943))) (node (node (lf 10268876933) (lf 981891930814890000) (lf 134153975529546) (lf 10268876933)) (node (lf 135802102669479) (lf 9298140883638609985564) (lf 135802102669479) (lf 135802102669479)) (node (lf 1585337444088922204) (lf 90167201751076) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 139105000128700) (lf 9002893890470824935436) (lf 139105000128700) (lf 139105000128700)))) (node (node (node (lf 1335431) (lf 3326229) (lf 7305757420083579682852) (lf 1335431)) (node (lf 88521223348365) (lf 16912769148) (lf 88521223348365) (lf 88521223348365)) (node (lf 17248559289) (lf 112163071557696) (lf 17248559289) (lf 17248559289)) (node (lf 136905372803303) (lf 122608700719172) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 79174032212100) (lf 3162439) (lf 846770194608521258) (lf 79174032212100)) (node (lf 10773348921001831055364) (lf 83572547584016) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 59928551710789) (lf 981896874993221704) (lf 59928551710789) (lf 59928551710789)) (node (lf 16577896691) (lf 9002677715489687502856) (lf 16577896691) (lf 16577896691))) (node (node (lf 18143082815497) (lf 3285391) (lf 12617220156) (lf 18143082815497)) (node (lf 16107700398) (lf 9298167903037351002136) (lf 16107700398) (lf 16107700398)) (node (lf 16711868569) (lf 1004400582834143244) (lf 16711868569) (lf 16711868569)) (node (lf 141303956283625) (lf 8560199052099731406856) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 12282175639) (lf 981891931351760920) (lf 1098993765584699474) (lf 12282175639)) (node (lf 16711688377) (lf 16912449576) (lf 16711688377) (lf 16711688377)) (node (lf 1925349) (lf 1004400584847409194) (lf 1925349) (lf 1925349)) (node (lf 2056383) (lf 90169885884436) (lf 2056383) (lf 2056383)))) (node (node (node (lf 4630683653) (lf 3178789) (lf 115459727441956) (lf 4630683653)) (node (lf 188431) (lf 963877535123947578) (lf 188431) (lf 188431)) (node (lf 11953940559313576148996) (lf 113263388508236) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16846250187) (lf 14094426194) (lf 16846250187) (lf 16846250187))) (node (node (lf 11476787339) (lf 3440975) (lf 945849386410852394) (lf 11476787339)) (node (lf 127005875364007) (lf 119856431841296) (lf 127005875364007) (lf 127005875364007)) (node (lf 13758922892) (lf 8265123241897275113548) (lf 13758922892) (lf 13758922892)) (node (lf 1675407238955417700) (lf 6936723444023752441864) (lf 1675407238955417700) (lf 1675407238955417700))) (node (node (lf 1812111379) (lf 3473785) (lf 909834884116725828) (lf 1812111379)) (node (lf 12416606373) (lf 113260167282716) (lf 12416606373) (lf 12416606373)) (node (lf 120410684874907) (lf 846758098034458644) (lf 120410684874907) (lf 120410684874907)) (node (lf 16980599003) (lf 6051198665889813790732) (lf 16980599003) (lf 16980599003))) (node (node (lf 84122774184073) (lf 963877533110681628) (lf 84122774184073) (lf 84122774184073)) (node (lf 138001394393259) (lf 117653516124200) (lf 138001394393259) (lf 138001394393259)) (node (lf 7852597349) (lf 1004411580500721714) (lf 7852597349) (lf 7852597349)) (node (lf 8657969249) (lf 12349243412) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 4764803079) (lf 3522863) (lf 6936777503711955402790) (lf 4764803079)) (node (lf 2214830105) (lf 136352529055816) (lf 2214830105) (lf 2214830105)) (node (lf 118211393151111) (lf 136354072559706) (lf 118211393151111) (lf 118211393151111)) (node (lf 7584211047) (lf 122609640112210) (lf 7584211047) (lf 7584211047))) (node (node (lf 112710479093899) (lf 3391835) (lf 945853785531105330) (lf 112710479093899)) (node (lf 10994736881380318601250) (lf 7526974227183351070744) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 12470512453668770955282) (lf 105012756471820) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 8121147507) (lf 801715507710803976) (lf 8121147507) (lf 8121147507))) (node (node (lf 15944596496403) (lf 3506559) (lf 13288308806) (lf 15944596496403)) (node (lf 16443220133) (lf 9298023790048298139676) (lf 16443220133) (lf 16443220133)) (node (lf 68725718491165) (lf 1099000914557960212) (lf 68725718491165) (lf 68725718491165)) (node (lf 70926889558077) (lf 8560036924712169029644) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 3959660571) (lf 11678277678) (lf 3959660571) (lf 3959660571)) (node (lf 1423205656265465914) (lf 1135026961187029032) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 1892455) (lf 115461540216914) (lf 1892455) (lf 1892455)) (node (lf 3195139) (lf 909808494763917332) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 155655) (lf 3326221) (lf 93469494558756) (lf 155655)) (node (lf 33537319477269) (lf 14362632278) (lf 33537319477269) (lf 33537319477269)) (node (lf 1564855) (lf 123157516910646) (lf 1564855) (lf 1564855)) (node (lf 66528037642343) (lf 1004411581708681284) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 22541666230281) (lf 3408193) (lf 11140956198) (lf 22541666230281)) (node (lf 8265006124671490523280) (lf 1008926174237950042) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 99739700883462732043010058) (lf 7896125303430559924288) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1657395039200723052) (lf 6124985639985762959368) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 81605370723237347941498886) (lf 3178857) (lf 127555697737832) (lf 81605370723237347941498886)) (node (lf 11745452199) (lf 123155503644696) (lf 11745452199) (lf 11745452199)) (node (lf 12618104422856248672278) (lf 12818907144) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 66528440393833) (lf 882780299929878536) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1286293) (lf 10939990040) (lf 1044946171472969802) (lf 1286293)) (node (lf 7010591510958326464662) (lf 11677319208) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1585337444088922144) (lf 122607895887910) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 1007735) (lf 9395994636) (lf 1007735) (lf 1007735)))) (node (node (node (lf 1597579) (lf 3490073) (lf 846766896073637924) (lf 1597579)) (node (lf 6936696433977169445004) (lf 107214061240366) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 581699) (lf 123158187999296) (lf 581699) (lf 581699)) (node (lf 131957033582820) (lf 13288333382) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 1138699) (lf 3342663) (lf 8560172049193664806954) (lf 1138699)) (node (lf 1368103) (lf 85771570872336) (lf 1368103) (lf 1368103)) (node (lf 59928551710733) (lf 1135019264605519944) (lf 59928551710733) (lf 59928551710733)) (node (lf 16577880243) (lf 6936714436824497684488) (lf 16577880243) (lf 16577880243))) (node (node (lf 1224996691971784716) (lf 3482023) (lf 945859282015502396) (lf 1224996691971784716)) (node (lf 1466419) (lf 963856087935942684) (lf 1466419) (lf 1466419)) (node (lf 16711950489) (lf 12818939916) (lf 16711950489) (lf 16711950489)) (node (lf 17249018089) (lf 127552476479496) (lf 17249018089) (lf 17249018089))) (node (node (lf 12282159239) (lf 1135014318682636312) (lf 1099005860212703324) (lf 12282159239)) (node (lf 1531963) (lf 963870381587218472) (lf 1531963) (lf 1531963)) (node (lf 1925351) (lf 12819185706) (lf 1925351) (lf 1925351)) (node (lf 1958111) (lf 6936723450620822208532) (lf 1958111) (lf 1958111)))) (node (node (node (lf 11074084997) (lf 3309861) (lf 134151425392676) (lf 11074084997)) (node (lf 1319055) (lf 1135014320964337722) (lf 1319055) (lf 1319055)) (node (lf 15369543813) (lf 131955086458956) (lf 15369543813) (lf 15369543813)) (node (lf 68727060930667) (lf 778332) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 13624500363) (lf 3162451) (lf 12349489202) (lf 13624500363)) (node (lf 1035927981531652258) (lf 138548129792016) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 12322920488879339913230) (lf 9150666036628746534988) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16980549875) (lf 747672312182259720) (lf 16980549875) (lf 16980549875))) (node (node (lf 5570453523) (lf 3219847) (lf 13154222148) (lf 5570453523)) (node (lf 12685041813) (lf 131951865233436) (lf 12685041813) (lf 12685041813)) (node (lf 1126021967331868826) (lf 1004411578487455764) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 16846250203) (lf 81373255860236) (lf 16846250203) (lf 16846250203))) (node (node (lf 12416393367) (lf 1080953531236483100) (lf 12416393367) (lf 12416393367)) (node (lf 138001260044443) (lf 138546787188776) (lf 138001260044443) (lf 138001260044443)) (node (lf 7315693637) (lf 14966734898) (lf 7315693637) (lf 7315693637)) (node (lf 17249050865) (lf 103364025614356) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 79187223900077411688054791) (lf 3309875) (lf 1044936279760633894) (lf 79187223900077411688054791)) (node (lf 2214797329) (lf 927853686511222860) (lf 2214797329) (lf 2214797329)) (node (lf 1035945575395639430) (lf 138553498501216) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7449731119) (lf 12818677852) (lf 7449731119) (lf 7449731119))) (node (node (lf 112710479093893) (lf 3244381) (lf 103366441926716) (lf 112710479093893)) (node (lf 129205167055019) (lf 10200875032) (lf 129205167055019) (lf 129205167055019)) (node (lf 8929206034056095482002) (lf 666607515869544456) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 7986896983) (lf 945857085945036808) (lf 7986896983) (lf 7986896983))) (node (node (lf 1243008891927830546) (lf 734170311808974864) (lf 945864779573641286) (lf 1243008891927830546)) (node (lf 1098981675520901284) (lf 1116978477548503068) (lf 1098981675520901284) (lf 1098981675520901284)) (node (lf 105181121531399715726917660) (lf 122607895871524) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (node (lf 68727329235005) (lf 12349177868) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 10537361555) (lf 12214362166) (lf 10537361555) (lf 10537361555)) (node (lf 139101174472891) (lf 1135039055815114792) (lf 139101174472891) (lf 139101174472891)) (node (lf 7047274535) (lf 134153237889140) (lf 7047274535) (lf 7047274535)) (node (lf 3285391) (lf 127553281785876) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457297) (lf 97867541135396) (lf 77978150488493595035746308)) (node (lf 51131384569877) (lf 15033720928) (lf 51131384569877) (lf 51131384569877)) (node (lf 1441222253865320508) (lf 105565599039546) (lf 1441222253865320508) (lf 1441222253865320508)) (node (lf 66528037642341) (lf 13154902084) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 79790579942186610048679940) (lf 3522881) (lf 1044926380263669798) (lf 79790579942186610048679940)) (node (lf 417827) (lf 1117012567442522202) (lf 417827) (lf 417827)) (node (lf 120410282221707) (lf 9298077853035035983936) (lf 120410282221707) (lf 120410282221707)) (node (lf 17248952553) (lf 6936642379230459625480) (lf 17248952553) (lf 17248952553))) (node (node (lf 13892722831) (lf 3342697) (lf 107764756545596) (lf 13892722831)) (node (lf 16040452263) (lf 7527136356769936703512) (lf 16040452263) (lf 16040452263)) (node (lf 14430036119) (lf 1004418174752014344) (lf 14430036119) (lf 14430036119)) (node (lf 1693419988264583272) (lf 7453376393276635529224) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 3691192343) (lf 837759151089598488) (lf 134154512400466) (lf 3691192343)) (node (lf 9076653868811560468630) (lf 589864) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 942181) (lf 12819152934) (lf 942181) (lf 942181)) (node (lf 2105595) (lf 945832894810177548) (lf 2105595) (lf 2105595)))) (node (node (node (lf 872488965) (lf 3440925) (lf 8560172045895129923620) (lf 872488965)) (node (lf 846763051944411276) (lf 1135014320159031342) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1630403) (lf 13690830920) (lf 1630403) (lf 1630403)) (node (lf 1925227) (lf 122608834936902) (lf 1925227) (lf 1925227))) (node (node (lf 2885804043) (lf 3162443) (lf 891806190882308138) (lf 2885804043)) (node (lf 30239724199943) (lf 918813493921382416) (lf 30239724199943) (lf 30239724199943)) (node (lf 59929625468941) (lf 1135026961187029064) (lf 59929625468941) (lf 59929625468941)) (node (lf 9224480056519836713138) (lf 90169080578056) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 9731956873) (lf 3228021) (lf 1044938474891575356) (lf 9731956873)) (node (lf 11289920815357025861650) (lf 1116978477548240924) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 67626206978131) (lf 1004418175020449804) (lf 67626206978131) (lf 67626206978131)) (node (lf 9445854497302812360888) (lf 8560235080896750436360) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1253401) (lf 13087506460) (lf 1253401) (lf 1253401)) (node (lf 32439015923739) (lf 918839882200645672) (lf 32439015923739) (lf 32439015923739)) (node (lf 1990891) (lf 105014769713194) (lf 1990891) (lf 1990891)) (node (lf 2105473) (lf 7305676346494193844244) (lf 2105473) (lf 2105473)))) (node (node (node (lf 13221601413) (lf 3506473) (lf 90167201988644) (lf 13221601413)) (node (lf 1269903) (lf 1080969474624847936) (lf 1269903) (lf 1269903)) (node (lf 56630687899719) (lf 131955220676686) (lf 56630687899719) (lf 56630687899719)) (node (lf 110016824881924623630630988) (lf 884799) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 42333143965709) (lf 3293523) (lf 882803389674061874) (lf 42333143965709)) (node (lf 22542605918217) (lf 918813493921644560) (lf 22542605918217) (lf 22542605918217)) (node (lf 1071978770998018190) (lf 9298140911126400680014) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16980582645) (lf 93467615510536) (lf 16980582645) (lf 16980582645))) (node (node (lf 14161191059) (lf 3441021) (lf 1044942872669552708) (lf 14161191059)) (node (lf 16443138197) (lf 9297978754052024352796) (lf 16443138197) (lf 16443138197)) (node (lf 68725987057755) (lf 14966489108) (lf 68725987057755) (lf 68725987057755)) (node (lf 2072701) (lf 828752500785184780) (lf 2072701) (lf 2072701))) (node (node (lf 10268876937) (lf 327715) (lf 10268876937) (lf 10268876937)) (node (lf 9224227824150619963546) (lf 1008918473160097832) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 6778560549) (lf 1099000916571226162) (lf 6778560549) (lf 6778560549)) (node (lf 17249018081) (lf 7453367392674450538516) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 13355786375) (lf 3473719) (lf 103365233573926) (lf 13355786375)) (node (lf 6509830161) (lf 1117004870861127756) (lf 6509830161) (lf 6509830161)) (node (lf 57729259986953) (lf 9298023799943902789678) (lf 57729259986953) (lf 57729259986953)) (node (lf 16175194319) (lf 134155384815724) (lf 16175194319) (lf 16175194319))) (node (node (lf 918820095555379338) (lf 3375457) (lf 107764488437828) (lf 918820095555379338)) (node (lf 1053944578863022218) (lf 981868287690604568) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 16443400389) (lf 738665109907603464) (lf 16443400389) (lf 16443400389)) (node (lf 7986667575) (lf 1098979473275912200) (lf 7986667575) (lf 7986667575))) (node (node (lf 86321931657363) (lf 107212047712272) (lf 108858899660870) (lf 86321931657363)) (node (lf 1098981675520786580) (lf 8043699236229295472668) (lf 1098981675520786580) (lf 1098981675520786580)) (node (lf 778331) (lf 1004411579561197604) (lf 778331) (lf 778331)) (node (lf 114852675792889672121417788) (lf 103363488743436) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 12550627475) (lf 12886237248) (lf 12550627475) (lf 12550627475)) (node (lf 12953559197) (lf 105564793733166) (lf 12953559197) (lf 12953559197)) (node (lf 6912794663) (lf 12616982588) (lf 6912794663) (lf 6912794663)) (node (lf 3408135) (lf 945837292856688660) (lf 3408135) (lf 3408135))))) (node (node (node (node (lf 1335429) (lf 3195157) (lf 1044936279626416164) (lf 1335429)) (node (lf 85837127663781805736280076) (lf 16107044931) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12953559225) (lf 131953878499386) (lf 12953559225) (lf 12953559225)) (node (lf 62129453998121) (lf 1004418178778546244) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 84122371432583) (lf 3227973) (lf 12349423658) (lf 84122371432583)) (node (lf 1466531) (lf 1135030264486920288) (lf 1466531) (lf 1466531)) (node (lf 8634058123378647646346) (lf 9298167925027583557696) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 7852679251) (lf 81372987424776) (lf 7852679251) (lf 7852679251))) (node (node (lf 13892706439) (lf 3260781) (lf 108864268189756) (lf 13892706439)) (node (lf 16174817455) (lf 8265060162915189489688) (lf 16174817455) (lf 16174817455)) (node (lf 2040023) (lf 1099000913752653832) (lf 2040023) (lf 2040023)) (node (lf 16712130805) (lf 891787500258377736) (lf 16712130805) (lf 16712130805))) (node (node (lf 5838659591) (lf 918841536568459288) (lf 15570141288) (lf 5838659591)) (node (lf 106115288719513) (lf 14630469672) (lf 106115288719513) (lf 106115288719513)) (node (lf 942187) (lf 122606687322150) (lf 942187) (lf 942187)) (node (lf 2105535) (lf 1044912086612508684) (lf 2105535) (lf 2105535)))) (node (node (node (lf 1409392645) (lf 3440927) (lf 891802892347424804) (lf 1409392645)) (node (lf 270351) (lf 1080971125167358006) (lf 270351) (lf 270351)) (node (lf 55530505183301) (lf 15033172040) (lf 55530505183301) (lf 55530505183301)) (node (lf 7449960491) (lf 1004418179181199434) (lf 7449960491) (lf 7449960491))) (node (node (lf 9597722763) (lf 3342667) (lf 11409260586) (lf 9597722763)) (node (lf 88859811084653856798556166) (lf 102264245534736) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 112713499443340) (lf 1135043453861691464) (lf 112713499443340) (lf 112713499443340)) (node (lf 13724936103172250681444) (lf 9002749773083725561864) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 10805715081) (lf 3252619) (lf 108864805060676) (lf 10805715081)) (node (lf 12550824083) (lf 102265050841116) (lf 12550824083) (lf 12550824083)) (node (lf 67626072629275) (lf 1004393986301149204) (lf 67626072629275) (lf 67626072629275)) (node (lf 8389615675) (lf 1098953083654471688) (lf 8389615675) (lf 8389615675))) (node (node (lf 1261025489527685140) (lf 864780749122306076) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 103916399648939) (lf 1080969471201902632) (lf 103916399648939) (lf 103916399648939)) (node (lf 1990819) (lf 122607895986226) (lf 1990819) (lf 1990819)) (node (lf 8658067521) (lf 97866467393556) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 7231862348606289805445) (lf 3359023) (lf 1098968476817391652) (lf 7231862348606289805445)) (node (lf 1564823) (lf 119852807815203) (lf 1564823) (lf 1564823)) (node (lf 98531217785703672605851654) (lf 131955757547606) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13429788191944845590604) (lf 16376127604) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 9887797112474035109892) (lf 3473751) (lf 127555295051826) (lf 9887797112474035109892)) (node (lf 1333122667058085896) (lf 9298275985030361579536) (lf 1333122667058085896) (lf 1333122667058085896)) (node (lf 50033618214931) (lf 9298167939321234718810) (lf 50033618214931) (lf 50033618214931)) (node (lf 16980549861) (lf 828760197098258440) (lf 16980549861) (lf 16980549861))) (node (node (lf 14161240211) (lf 3383707) (lf 1098986069003436100) (lf 14161240211)) (node (lf 12416491669) (lf 864776895194464284) (lf 12416491669) (lf 12416491669)) (node (lf 68725718605853) (lf 122605479362580) (lf 68725718605853) (lf 68725718605853)) (node (lf 68727732019293) (lf 8560027917512914272268) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 12416458905) (lf 102265520603176) (lf 12416458905) (lf 12416458905)) (node (lf 68723839311931) (lf 1080981565829988392) (lf 68723839311931) (lf 68723839311931)) (node (lf 16443547845) (lf 122608835559494) (lf 16443547845) (lf 16443547845)) (node (lf 17248821441) (lf 7453376399873705295892) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 13355901063) (lf 3391803) (lf 9002857875967457067046) (lf 13355901063)) (node (lf 12953329821) (lf 981897981551394894) (lf 12953329821) (lf 12953329821)) (node (lf 1477237857281671176) (lf 8855301948771138011194) (lf 1477237857281671176) (lf 1477237857281671176)) (node (lf 16040911055) (lf 828739306377019400) (lf 16040911055) (lf 16040911055))) (node (node (lf 1140973579) (lf 3490145) (lf 14094368850) (lf 1140973579)) (node (lf 61026049810471) (lf 95667712540696) (lf 61026049810471) (lf 61026049810471)) (node (lf 1613973) (lf 1004393985495842824) (lf 1613973) (lf 1613973)) (node (lf 16712130743) (lf 103363220307976) (lf 16712130743) (lf 16712130743))) (node (node (lf 1220755) (lf 89619861930000) (lf 115462277578826) (lf 1220755)) (node (lf 11437512784544503578646) (lf 9298077833243826683932) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1827035) (lf 14966620196) (lf 1827035) (lf 1827035)) (node (lf 140754468946164) (lf 107761535320076) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 14698373275) (lf 589891) (lf 14698373275) (lf 14698373275)) (node (lf 1135012671898730652) (lf 123156980039726) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 15638257831) (lf 103360267542588) (lf 15638257831) (lf 15638257831)) (node (lf 3260681) (lf 828753601907441700) (lf 3260681) (lf 3260681)))))) (node (node (node (node (node (lf 286725) (lf 3244301) (lf 9002758795676143108132) (lf 286725)) (node (lf 51129237069845) (lf 13691805772) (lf 51129237069845) (lf 51129237069845)) (node (lf 516143) (lf 12214403126) (lf 516143) (lf 516143)) (node (lf 15503777959) (lf 103361341546556) (lf 15503777959) (lf 15503777959))) (node (node (lf 22541666164743) (lf 3277117) (lf 115459861659686) (lf 22541666164743)) (node (lf 12953329809) (lf 1080981571400237142) (lf 12953329809) (lf 12953329809)) (node (lf 58829040082955) (lf 1080969471201968192) (lf 58829040082955) (lf 58829040082955)) (node (lf 62129856946281) (lf 8559919828922833928200) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 3154239495) (lf 3260771) (lf 115461069832274) (lf 3154239495)) (node (lf 11142328850567594852366) (lf 112160387203096) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 65426781003847) (lf 882810539452432392) (lf 65426781003847) (lf 65426781003847)) (node (lf 16577650871) (lf 7305793433487435923464) (lf 16577650871) (lf 16577650871))) (node (node (lf 10268876933) (lf 1080971122617221136) (lf 945866978596896842) (lf 10268876933)) (node (lf 100617327796375) (lf 9298167905236374257692) (lf 100617327796375) (lf 100617327796375)) (node (lf 1585320401457348640) (lf 122606553235492) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 140754468896956) (lf 108861046964236) (lf 140754468896956) (lf 140754468896956)))) (node (node (node (lf 1597575) (lf 3375385) (lf 7453331372673524531236) (lf 1597575)) (node (lf 103914654638229) (lf 16913031292) (lf 103914654638229) (lf 103914654638229)) (node (lf 9445602264933595545760) (lf 113262583201856) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 136905372803301) (lf 1098986074036666436) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 83572078723204) (lf 3211591) (lf 846770195682263082) (lf 83572078723204)) (node (lf 10773348921001831055364) (lf 7526956208386795044880) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 42336231399437) (lf 1008918473160097864) (lf 42336231399437) (lf 42336231399437)) (node (lf 16846332147) (lf 6272631650169745866760) (lf 16846332147) (lf 16846332147))) (node (node (lf 10035172900632860393480) (lf 3375473) (lf 127555966140476) (lf 10035172900632860393480)) (node (lf 16107552912) (lf 10469310492) (lf 16107552912) (lf 16107552912)) (node (lf 2040033) (lf 105015709630476) (lf 2040033) (lf 2040033)) (node (lf 16712114409) (lf 9002920909869565952008) (lf 16712114409) (lf 16712114409))) (node (node (lf 14429659287) (lf 1080971123154092056) (lf 1044950569519480914) (lf 14429659287)) (node (lf 16711622809) (lf 918829986595848232) (lf 16711622809) (lf 16711622809)) (node (lf 1990885) (lf 122607895920682) (lf 1990885) (lf 1990885)) (node (lf 2023663) (lf 738671708923527188) (lf 2023663) (lf 2023663)))) (node (node (node (lf 4630814725) (lf 3195173) (lf 11006607396) (lf 4630814725)) (node (lf 86441664369572614215221262) (lf 981891933633462330) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 11953940561512599404548) (lf 117661435084876) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16846250155) (lf 14093639762) (lf 16846250155) (lf 16846250155))) (node (node (lf 13624270987) (lf 3457359) (lf 93465736871978) (lf 13624270987)) (node (lf 127005338427527) (lf 123154966773776) (lf 127005338427527) (lf 127005338427527)) (node (lf 61028197556295) (lf 9150566957436944203852) (lf 61028197556295) (lf 61028197556295)) (node (lf 1675407239156768868) (lf 7231871349203642138632) (lf 1675407239156768868) (lf 1675407239156768868))) (node (node (lf 3422724115) (lf 3506553) (lf 115461874925636) (lf 3422724115)) (node (lf 12416606357) (lf 117658213859356) (lf 12416606357) (lf 12416606357)) (node (lf 138003407790235) (lf 860290892853379092) (lf 138003407790235) (lf 138003407790235)) (node (lf 16980598971) (lf 6567707499954620760076) (lf 16980598971) (lf 16980598971))) (node (node (lf 10268893333) (lf 981891931620196380) (lf 10268893333) (lf 10268893333)) (node (lf 102816351084699) (lf 119852807815208) (lf 102816351084699) (lf 102816351084699)) (node (lf 7047258181) (lf 1004413779524010034) (lf 7047258181) (lf 7047258181)) (node (lf 8657969217) (lf 101165002620948) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 2617368583) (lf 3162419) (lf 97867675353126) (lf 2617368583)) (node (lf 2214830097) (lf 138546787188771) (lf 2214830097) (lf 2214830097)) (node (lf 1035945575865442498) (lf 138553095848026) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 7584211023) (lf 122609640243282) (lf 7584211023) (lf 7584211023))) (node (node (lf 86321394720901) (lf 3490139) (lf 882808893406216252) (lf 86321394720901)) (node (lf 10994736874783047434250) (lf 8043483061248158040088) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 14698602707) (lf 122606687084582) (lf 14698602707) (lf 14698602707)) (node (lf 8121147495) (lf 882806691161735176) (lf 8121147495) (lf 8121147495))) (node (node (lf 15944596496389) (lf 3539327) (lf 127556637229126) (lf 15944596496389)) (node (lf 16443220117) (lf 918820090991411228) (lf 16443220117) (lf 16443220117)) (node (lf 12839492374438441861196) (lf 1004393987374891044) (lf 12839492374438441861196) (lf 12839492374438441861196)) (node (lf 70926889492573) (lf 97865930522636) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 6107144219) (lf 11677491246) (lf 6107144219) (lf 6107144219)) (node (lf 1423205656064114716) (lf 1080987063388209192) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 7449944167) (lf 122609640865874) (lf 7449944167) (lf 7449944167)) (node (lf 3219847) (lf 909808495837659156) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 155659) (lf 3162383) (lf 765702102780821540) (lf 155659)) (node (lf 51129505521685) (lf 14362894422) (lf 51129505521685) (lf 51129505521685)) (node (lf 1564847) (lf 131953610063926) (lf 1564847) (lf 1564847)) (node (lf 66527500755017) (lf 909834889686761540) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 40133852274697) (lf 3440961) (lf 134151559610406) (lf 40133852274697)) (node (lf 303139) (lf 1008926176385433690) (lf 303139) (lf 303139)) (node (lf 99740291179273090748661770) (lf 8043699256020504772672) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1657395039200723048) (lf 6272559592575707807752) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 9731956875) (lf 3211625) (lf 134152767570028) (lf 9731956875)) (node (lf 11745452175) (lf 131951596797976) (lf 11745452175) (lf 11745452175)) (node (lf 12618104422856248573974) (lf 9127583752) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 70926621122665) (lf 8560172030501967134728) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 1237015) (lf 13087473688) (lf 14093615186) (lf 1237015)) (node (lf 9076653869361651925158) (lf 12214255656) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 140752589668512) (lf 1004410480183771174) (lf 140752589668512) (lf 140752589668512)) (node (lf 1007727) (lf 127552744914956) (lf 1007727) (lf 1007727)))) (node (node (node (lf 1597587) (lf 3522841) (lf 8560136017098110894116) (lf 1597587)) (node (lf 720662262378037388) (lf 918841538044854318) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 614467) (lf 131954281152576) (lf 614467) (lf 614467)) (node (lf 136355080093924) (lf 14966898758) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 1006739467) (lf 3375433) (lf 882798992701292586) (lf 1006739467)) (node (lf 30239724216359) (lf 7526974222785304559632) (lf 30239724216359) (lf 30239724216359)) (node (lf 59929625468997) (lf 1117005965339246664) (lf 59929625468997) (lf 59929625468997)) (node (lf 16846315731) (lf 7231862342004387381256) (lf 16846315731) (lf 16846315731))) (node (node (lf 1224996691971784712) (lf 3506545) (lf 945859283089244220) (lf 1224996691971784712)) (node (lf 32439284424723) (lf 981870486713860124) (lf 32439284424723) (lf 32439284424723)) (node (lf 136354475983000) (lf 9396019212) (lf 136354475983000) (lf 136354475983000)) (node (lf 141303956185273) (lf 9127690248) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 14429642887) (lf 10469269532) (lf 134148204101724) (lf 14429642887)) (node (lf 33539064487979) (lf 102259413696552) (lf 33539064487979) (lf 33539064487979)) (node (lf 1990887) (lf 11409285162) (lf 1990887) (lf 1990887)) (node (lf 1958079) (lf 91269397528596) (lf 1958079) (lf 1958079)))) (node (node (node (lf 13221568645) (lf 3326245) (lf 945846087875969060) (lf 13221568645)) (node (lf 1564833) (lf 918839888039215168) (lf 1564833) (lf 1564833)) (node (lf 1026932878448541828) (lf 136353133035596) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 68726792478797) (lf 1826908) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 1155085) (lf 3195219) (lf 103366038880306) (lf 1155085)) (node (lf 1035923583015338118) (lf 7896026197850478526480) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1071978770998051014) (lf 9298239989218691383372) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 2007283) (lf 9002758780282980319240) (lf 2007283) (lf 2007283))) (node (node (lf 10134659219) (lf 3375485) (lf 134153572876356) (lf 10134659219)) (node (lf 16443220147) (lf 136349911810076) (lf 16443220147) (lf 16443220147)) (node (lf 1126021967331803290) (lf 1004413777510744084) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 16846250171) (lf 666609716838957068) (lf 16846250171) (lf 16846250171))) (node (node (lf 88520954912905) (lf 1080971123422527516) (lf 88520954912905) (lf 88520954912905)) (node (lf 7010609527555859234970) (lf 927853678659469352) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 7315693605) (lf 945860937054306354) (lf 7315693605) (lf 7315693605)) (node (lf 17249050849) (lf 7748479269057321205780) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 9597689991) (lf 3326259) (lf 1098979475289178150) (lf 9597689991)) (node (lf 4362346521) (lf 963882483530252364) (lf 4362346521) (lf 4362346521)) (node (lf 8486466157489704943750) (lf 136355548954736) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 110620845065368920025317422) (lf 134155384815708) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 702640716170477700) (lf 3277149) (lf 1098981675520393276) (lf 702640716170477700)) (node (lf 837765199679471754) (lf 83567715876888) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1728709) (lf 860268901815189512) (lf 1728709) (lf 1728709)) (node (lf 7986896951) (lf 101164197314568) (lf 7986896951) (lf 7986896951))) (node (node (lf 1243006692703223812) (lf 878285499884830736) (lf 8560235114981610897478) (lf 1243006692703223812)) (node (lf 1098981675520901268) (lf 1134992876326420508) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 12839492374438441746460) (lf 1004406082002976804) (lf 12839492374438441746460) (lf 12839492374438441746460)) (node (lf 68726792364093) (lf 101164465750028) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 10537361547) (lf 13087719478) (lf 10537361547) (lf 10537361547)) (node (lf 12685107357) (lf 1135043453861691432) (lf 12685107357) (lf 12685107357)) (node (lf 7449927751) (lf 882810542942093372) (lf 7449927751) (lf 7449927751)) (node (lf 3293443) (lf 9932996628) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1106053) (lf 3490065) (lf 882806693040783396) (lf 1106053)) (node (lf 51131384569869) (lf 15033983072) (lf 51131384569869) (lf 51131384569869)) (node (lf 11806492703664705601568) (lf 12482838586) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 66527500738601) (lf 13154115652) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 79791760533807327459983364) (lf 3547567) (lf 9003056034351061729318) (lf 79791760533807327459983364)) (node (lf 1351843) (lf 1135026965952036954) (lf 1351843) (lf 1351843)) (node (lf 8634058124478226456770) (lf 9298086860234290741312) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 140753663541480) (lf 7231790284410349322248) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 11745222795) (lf 3178861) (lf 882808887232200764) (lf 11745222795)) (node (lf 96218744414351) (lf 8265006119719660945432) (lf 96218744414351) (lf 96218744414351)) (node (lf 118211661586583) (lf 74772965220360) (lf 118211661586583) (lf 118211661586583)) (node (lf 1693423836756623464) (lf 108860778528776) (lf 1693423836756623464) (lf 1693423836756623464))) (node (node (lf 5838675991) (lf 878304192119652376) (lf 15570108508) (lf 5838675991)) (node (lf 12953526455) (lf 13690830888) (lf 12953526455) (lf 12953526455)) (node (lf 827459) (lf 11140849702) (lf 827459) (lf 827459)) (node (lf 2105591) (lf 1044912086343974924) (lf 2105591) (lf 2105591)))) (node (node (node (lf 1409359877) (lf 3490077) (lf 882795694166409252) (lf 1409359877)) (node (lf 846764701413179532) (lf 837769597188259894) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 1663171) (lf 13825065032) (lf 1663171) (lf 1663171)) (node (lf 7449976939) (lf 1099000917913403462) (lf 7449976939) (lf 7449976939))) (node (node (lf 5033287691) (lf 3244363) (lf 891806191956049962) (lf 5033287691)) (node (lf 56628540203047) (lf 1008885487810969616) (lf 56628540203047) (lf 56628540203047)) (node (lf 12249052438445024641036) (lf 1080987063388209224) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 2007157) (lf 738665111853760520) (lf 2007157) (lf 2007157))) (node (node (lf 88520417976457) (lf 3277173) (lf 9003056046445689634876) (lf 88520417976457)) (node (lf 12550856883) (lf 1134992876326158364) (lf 12550856883) (lf 12550856883)) (node (lf 67626072694859) (lf 1098983321835044876) (lf 67626072694859) (lf 67626072694859)) (node (lf 2056315) (lf 945830695786921992) (lf 2056315) (lf 2056315))) (node (node (lf 13745439023113) (lf 878297595318222876) (lf 13745439023113) (lf 13745439023113)) (node (lf 67623924949035) (lf 963875879145439272) (lf 67623924949035) (lf 67623924949035)) (node (lf 1925315) (lf 122606955757610) (lf 1925315) (lf 1925315)) (node (lf 8658067577) (lf 93468420816916) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 11074183301) (lf 3162411) (lf 1098968476817260580) (lf 11074183301)) (node (lf 1564827) (lf 112163272884296) (lf 1564827) (lf 1564827)) (node (lf 47833655336967) (lf 136353267253326) (lf 47833655336967) (lf 47833655336967)) (node (lf 13429788193594314408036) (lf 1564780) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 9887580933094851559428) (lf 3342675) (lf 8560172053591711318066) (lf 9887580933094851559428)) (node (lf 57727112241189) (lf 1116971880478736400) (lf 57727112241189) (lf 57727112241189)) (node (lf 8781650092016033906830) (lf 9298167932724164952142) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16712114405) (lf 765686709618032648) (lf 16712114405) (lf 16712114405))) (node (node (lf 12013723795) (lf 3506557) (lf 107759388033092) (lf 12013723795)) (node (lf 12685090981) (lf 837755297430192156) (lf 12685090981) (lf 12685090981)) (node (lf 53332555816989) (lf 1004418175557320724) (lf 53332555816989) (lf 53332555816989)) (node (lf 68727732084845) (lf 7231862344203410636812) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 12416393365) (lf 1335336) (lf 12416393365) (lf 12416393365)) (node (lf 9224227823600260169882) (lf 1080976068271767592) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16443580645) (lf 105015978426428) (lf 16443580645) (lf 16443580645)) (node (lf 17249018049) (lf 107762072190996) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 11208351879) (lf 3506487) (lf 846767995585265702) (lf 11208351879)) (node (lf 6510092321) (lf 1135019264605519907) (lf 6510092321) (lf 6510092321)) (node (lf 57729259970569) (lf 918829986596061230) (lf 57729259970569) (lf 57729259970569)) (node (lf 16175194287) (lf 5460866824533992112136) (lf 16175194287) (lf 16175194287))) (node (node (lf 918820095354028164) (lf 3408225) (lf 13289062470) (lf 918820095354028164)) (node (lf 8633913991695749628042) (lf 1080947480969150488) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 14161584277) (lf 738665112055087112) (lf 14161584277) (lf 14161584277)) (node (lf 16712130803) (lf 7231970428395444469768) (lf 16712130803) (lf 16712130803))) (node (node (lf 10268876947) (lf 10939924496) (lf 1098987168514932806) (lf 10268876947)) (node (lf 1499191) (lf 8265060165114212745244) (lf 1499191) (lf 1499191)) (node (lf 778327) (lf 1004413778584485924) (lf 778327) (lf 778327)) (node (lf 114852675792886373586534460) (lf 846753701934104588) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 14698111123) (lf 13087801408) (lf 14698111123) (lf 14698111123)) (node (lf 16980123837) (lf 11677532206) (lf 16980123837) (lf 16980123837)) (node (lf 16040927463) (lf 12617244732) (lf 16040927463) (lf 16040927463)) (node (lf 3457287) (lf 81371108966420) (lf 3457287) (lf 3457287))))) (node (node (node (node (lf 1597573) (lf 3227925) (lf 101166076493860) (lf 1597573)) (node (lf 86322065875085) (lf 16107724912) (lf 86322065875085) (lf 86322065875085)) (node (lf 12953559201) (lf 136351925076026) (lf 12953559201) (lf 12953559201)) (node (lf 66527500509225) (lf 122608700588100) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 84122371432581) (lf 3260741) (lf 1044936280029069354) (lf 84122371432581)) (node (lf 1351717) (lf 1117024662070427760) (lf 1351717) (lf 1351717)) (node (lf 8634058124478159274122) (lf 9150666030031676768320) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7852679219) (lf 666607517815701512) (lf 7852679219) (lf 7852679219))) (node (node (lf 13892968591) (lf 3309933) (lf 8560181066288524214332) (lf 13892968591)) (node (lf 16174669969) (lf 9150503878454858579992) (lf 16174669969) (lf 16174669969)) (node (lf 1761433) (lf 860268902083624972) (lf 1761433) (lf 1761433)) (node (lf 16712130793) (lf 9002902895471056437256) (lf 16712130793) (lf 16712130793))) (node (node (lf 5838921751) (lf 927848735823216664) (lf 134155988795496) (lf 5838921751)) (node (lf 136902151184567) (lf 15033172008) (lf 136902151184567) (lf 136902151184567)) (node (lf 876611) (lf 1044926379995160614) (lf 876611) (lf 876611)) (node (lf 2056439) (lf 9003056020057410568204) (lf 2056439) (lf 2056439)))) (node (node (node (lf 2483134469) (lf 3473695) (lf 891802893421166628) (lf 2483134469)) (node (lf 516129) (lf 1116992774085738550) (lf 516129) (lf 516129)) (node (lf 11953940561512800755778) (lf 16107044936) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 7181262891) (lf 122609103372362) (lf 7181262891) (lf 7181262891))) (node (node (lf 10403029131) (lf 3391821) (lf 127554758180906) (lf 10403029131)) (node (lf 88859811120682653817520134) (lf 105562780467216) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 112713499443340) (lf 8043708269816829296716) (lf 112713499443340) (lf 112713499443340)) (node (lf 13724936103172250681444) (lf 6272640657369000624136) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 720655664502898824) (lf 3375481) (lf 891820485607211076) (lf 720655664502898824)) (node (lf 16308986035) (lf 105563585773596) (lf 16308986035) (lf 16308986035)) (node (lf 104576584825608357357961242) (lf 1004396185324437524) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8255135803) (lf 1044909887589253128) (lf 8255135803) (lf 8255135803))) (node (node (lf 1261021641035644936) (lf 107212853280796) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 103916399648923) (lf 1116998268757737512) (lf 103916399648923) (lf 103916399648923)) (node (lf 8929278100447367282850) (lf 860290894866645042) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 8658034801) (lf 7748434233061047418900) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 1105927) (lf 3408175) (lf 6936741474914936373286) (lf 1105927)) (node (lf 1826967) (lf 119859854393416) (lf 1826967) (lf 1826967)) (node (lf 98531217821732469624815622) (lf 138552827412566) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 13429788193594314358860) (lf 16375513183) (lf 13429788193594314358860) (lf 13429788193594314358860))) (node (node (lf 9887797112474236461060) (lf 3490135) (lf 11946262578) (lf 9887797112474236461060)) (node (lf 1333122667058069512) (lf 702645107438092312) (lf 1333122667058069512) (lf 1333122667058069512)) (node (lf 12470512453668972421186) (lf 9150666047623862812768) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 2072821) (lf 6936777487219280986120) (lf 2072821) (lf 2072821))) (node (node (lf 14161436819) (lf 3408255) (lf 111063962566726) (lf 14161436819)) (node (lf 16443187365) (lf 7527136358968959959068) (lf 16443187365) (lf 16443187365)) (node (lf 68725987057741) (lf 81371108728852) (lf 68725987057741) (lf 68725987057741)) (node (lf 68727732019261) (lf 738667311950757900) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 12416393353) (lf 10939334696) (lf 12416393353) (lf 12416393353)) (node (lf 68723570860061) (lf 1135024762163740712) (lf 68723570860061) (lf 68723570860061)) (node (lf 16443547813) (lf 1564856) (lf 16443547813) (lf 16443547813)) (node (lf 9482761497348356702400) (lf 891794096254402580) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 13356032135) (lf 3440955) (lf 107763280150566) (lf 13356032135)) (node (lf 15100813469) (lf 1080977173353726030) (lf 15100813469) (lf 15100813469)) (node (lf 1663051) (lf 918836583665827898) (lf 1663051) (lf 1663051)) (node (lf 16040911023) (lf 6936606350433440595976) (lf 16040911023) (lf 16040911023))) (node (node (lf 1140973575) (lf 3514795) (lf 1507420) (lf 1140973575)) (node (lf 61026049810447) (lf 100065759117336) (lf 61026049810447) (lf 61026049810447)) (node (lf 2007189) (lf 1004400582565707784) (lf 2007189) (lf 2007189)) (node (lf 16577880279) (lf 846751502910849032) (lf 16577880279) (lf 16577880279))) (node (node (lf 86321931657349) (lf 107212047974416) (lf 13556744266) (lf 86321931657349)) (node (lf 11437512784544503480342) (lf 8043744272225569259548) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1827031) (lf 1004418176631062564) (lf 1827031) (lf 1827031)) (node (lf 1153060609606975676) (lf 882782498953134092) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 8043618171440365453450) (lf 1597512) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1564735) (lf 136351119769646) (lf 1564735) (lf 1564735)) (node (lf 16040911047) (lf 105015977672764) (lf 16040911047) (lf 16040911047)) (node (lf 3293449) (lf 6936723459416915230756) (lf 3293449) (lf 3293449)))))))
set_option maxRecDepth 524288 in
private def p33409 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x46d621b91b48b1f15ec2c752f5886a4bd2955c29b255547ee20691fa8cb70a6432d530b837a4c2647c8829928620a2983c04508894c160b8929908894c0e0a492d490cf219c4a589330d85214e4a18852a60321dc46fc8ff11bd21ce4a18872a5ff1b0c22292fd914224e297dc14725a94be618780c505e54bde41189388c0b18142fe8734a5eb01fc303846e8e830a743a3874106814bce08d8117006111162158444a5e315cc3e48588a5df1d143c052ed852e013496185a305554bae0f2821aa5d307ec08782629073225c41c52e784ee4902972c28103c14b8e3a383d08b1b15cc2c652e18bfa18ba96fc6730ce216fa96ec40d034a0e3273fc8f91283250c4a04e779cfe4b7410a82171ced4b7674f82111d094b6e2fe862a9cff3a5473f82131dfd4b6618682f0a52f178494b52d78f2e1e7c3be52d5885601140b792990889307e60f8b4ea48315cc3e4858924821062969c4370c9216fa60fcc3107b6307a968c05101550f4e20583d2a59f092412981e0a59b4afc13c825304614b2e00f802701414b2696092c2a58f008c05052c5868200c417581f907a94b0e03982d0a583181430087b286670a5419952bf84f2078295ec74707a548c63e69230a5771f4421352b98136244e48987ff91e61ffa95bc04b03aa029a95ac393034a06b405352b3886a17ec23552b1853217f416652af88120a0c1fb8426a55b040418443d588160f52955c649019a0bd2952c0b10c76035c95292a88cff19fc33d85bea5530a4c05882e8a54f11dc2e38444a54b474440152a38082111a950c29301760ba2223c5cd088d1f8e25985cd0c7610ac14980b100821f8a450c8f311414a7e0a4804323ea4a768f6816e904723cc411529b8d2a1a4c3d95299914620964448824a52f016c15552958b5a16bc3a952938b4a169c3a951bb8c0e46ea948c7a50f420b1c18c528f88121f741458426a51b1f742c7528b8fa21e0a944c669080e040418344178f7a105a2c5c5730f8a162a943c5cb00724822942c5cb0ed61972941c5cf0c760a4c058921105ce4a068e88844a4ff49743e587b2a4fb1c8439787b2a4f702ec17352799296219a93bcc4b0ca631b293ac28124e7045409f5069a0d20b5480b5039a072174c2e7915ca07340dc2e59038a4e349c48a685d1234149c62e585cd229d49be0af84ec86fb10141be526d8ff6226a91cc401247149ae01d8442a49710d42c0924b1b3149a60618498a4cf07cc0f78498a4cb15fc0d7803103da098a931c88b10bb257442e5261849e098409f525f91ee20ce4a98832a46f1bac91b525d8e861d042df40f98aae312207ac0f5003203e2167c299059d4946061849aa3770a648dd44a7894e45349289142894f497425384a51f2149768c184b31f11496e16a904aa4b3175c394862aa4af090c09652558e8a1e0a929c1e70a81494625684a51ef9493e334868e89a7160408f84d2a49b030c24e524b80fe11ba924cf0b1e5e12cc7415247a48e45342588f90a48f12bc25a8f7ca48b3e348cc84b32291490e2b982772472162c920c89311fb23fc47e523f8bb648f602982aaa477101491cc277083548de20282af0cd20c24122837ea46b1cfc0f583b8a467102c3a792318ce21eca917c059089d08de3698780846b08d41248236a42b168490a865ca45b051c0b842a78b920a9a915c5f500d6117a914c2a5244f0264912c8470ff725343fd5223836a026a910c7470f65487e3e6877ca43b246c424521b85b60a9290cc769096a197290bc8a5113110fe215843ea42b245c4a58902a4271da43625211851e00fc154520f8c721962906c049027203ca905c20102e1482614782a8a40f10ac22352058c761962901c4430cba480644e891b927a246a8ffc685064d04de114813701dd47f62d585a505e5215e3b586c4839f073c42b47ed8fda24dc36247e385d2215c3f18899088d47ee38381b1072122d645a81cf929622620e2c1cf038a098a8fcc5d1008a111a8fbc14902e147d62e982a8a3e709ac12385891076257447a51f188621a740a484e4a3df05c48f6c84b1043249441051eb916a252c40147258e361c943d951e980aa113a8f3c213096a037a8f2c1970dd2478e0e091e18e2e477e41688ff128d477620281950dd60dfc38b887112ba24fa055c0c101dd02a605580170151214638f872d0f65197e21b88508cb717f41c1807b05a1164e32f85930cb5474e31c84a90cb9214632480cd09350546060830d05e5053e0a8814f04c51e1e8e9885089a71a0426947858f0a1e543c351db834a0e640f051d98b02134a455c8f3115522ee45d8856a3af1e4c347895b12ba249a8eac94b116922963f188a4a3a7252c486500b8c7618e480551d19296215a003c007000618ec17348d38fda234a8e7c5eb08b9243e2f082aa8fcf1f9c487486b8fda21aa453c7e7114d47362ed82aaa39722d445dc94b122d1fc63f888baa3931efc38942ab852e0aaa8e3c94b10a147164348859927a21628e1c8fb102b24b440a41af835606bc01841a9835a06a401851c18346068401851bf8e8a07cc2a651bd820204ba8ddc07f05a146e62be849309a5253e43d895d129d10662008418a36f12bc79551b583de07cc24e42a5851e0a928d9c07700f6098a220c42b08813d168d991b5006a00e47a251b5a3663a2c01f8e76a36700dc01e80431cf1) (ReplayFast.packedGroup 6 0x4ba402c7e71009490613b83d924814e4e2c693090381062e076818b045d4e463f38918a71f1f3c996538d9052204a9c5c2a52713213c451532b811e4caa9c3c25b03c14e1639f84810a814e0e20c9381a64607029bfc1a907254df608584cca6f709a42b192408aa31d442a853798dea067c28746f38e7a079420185630f7609ac2b988f511ee21ec419892507760ee410d821d0eea1dcc91d80b10c761a7c0a380d50cb2245c8e8927910820b9c19986f30cd6240a9bbc1a50721256620c9347025920e63ba883912b11b36366877ca6eb07ac2a05373834a0e4a9b8c5fd26df01cc167536d8fb24cb29b5c6770d2d4da62fe82cea6cf077c0545365832e07029b1c1f30a9d4d86048812ea6bf181c236535d845e4d6e12a813ea6b3079c2ae873b0a814d5e16d8f2ea6ab173c9a9d21126a3487432e534f84f2060c117534d8926134a9a5d3270d19490e0fe87510a9d23a692189568d2320bc474468b8d221e2c34553498f8e10629a3c81711254d1613b93438f9210649a0c893267f23f42c6533d8f92106299dc815025d4ce608a91b8a66f175c317533592561a3a999c0c301ed4cc610e925f0b114cbe3338453099924c644a8930a65b0a242c7532b82624ca640a88fb0b194c9e98d858ca64b09fc2c75323905a224a990c45308f54c7e96480a4a63b199c347531b91fa24ba98cd2ad025d4c5e4608810a62b187479653138cda0c22988c12f255a1a3a987c8d3113d14fe39d853ea61b249447b52f9a38604ba974c8a110794b663fa88f4a59301bc0388262a58b1fbc41e5257a4ae087295ac247120d4ab640c8930a54f19d426a52a3809203bc94fc02101414a362e892fea4f70394018526b8cea1a5a929c73b126d492e081812ea48f1eec922c5630b11490e47e85889107220c480523b8ee6172c3ba5231853a4b128f9c57323e5480e2159202a45b103495a521985324b228f3c03d23cd484e2e59212a3eb174c42b51cf8b9648624b3c40124852596923924492c715f4974496189664a8a4afc03b254d25763a1923092b70a6496c4953880e4ab24a8c57b2519105e2008416929b0a3c94f44478856111a4a5c57f2495250e215926a927b18fc93d49378aea494a496c42d239d23fe02191f4854f0a3c15348f38f9248ea09bc049026d239e022922c846f1f2c11b415185360542150c28f0541106e200841a860f101c18342e585260b92174c29305d10b9e14982e688b710b422d445f885a117a1bfc40506fd0afe14882be857b0a4415e42bb85220aea160c29105810c2620383088607101c181448f885e123a185c40706150c16203830485470a3c1514335852a0cd220ac4010829104e2008412888710ac2214897808a1102271c43109c51176216845c88c310b423044df8862137a270c43109c115062ba8540899715e4265480f912e203a44ac8971129220e44b888290f3225c43c4865912e2192417c897105d206644b8818848f23fc123483791fe20da464c8ff1191222647f88e6902f23fc40b482d91fe20b200ac8890029213e444884e901b2224406480191122002437c88910dd1fbe47987ee91e323cc478480b91e6202a46ac8f311a91fce49687f2925724b449548c7925a231a459c92d11652186496886091b7250c46d48b1928622c2492c95312a123964a988e4917f254c45f487d92a621f2481c95d12051fd64ae87f491c7257447148d992ba2362460c95d118121ee4ae887a90e325744384923924a24da477c92511dd221e492888691db24f447648b7927a22da442c93d1109201e49e88068cdf2534337484192962102086c94b02191f864a587e0919b252c466479392c61e4a485c9670f2524264af8792920f25943c9490592c21e4a481c95b0f2519be491866e8b43241c2d04843920a1682420c9030b4120fe48585a0907b24242d042479082091a41dc83f048d203e42182468fef20f412347f59076091a086c80f021901b63fa806c8fe71fdc03640158fe600523f7c7ef00291fae3f580148fd31fa400a47e58fca00523f0c7e100290aa614785cb05510ee620183b88777100c1dd453f8aea14fa286c5770a19142e2bb850a8a1f15dc28744cd8af21332246c42f091912462178490891710bc24544e5886213922c4c5730b1116162b985848b0f15cc2c352f185364be2971c27725e14b4e20592e2a577102495d52c385324b0a95ec29b25a54abe20592bca5430e8c957458b84ea162a91cc7c924714a4631f92a08237046c9485267886e499a934c43724d149be359926ea49b10dc92651f9885647e2908c5cf242148d62019234a4a310dc928522b885a48aa917c433245d47a621991e88633103c18c44d78b02135a177c29b05dd0bce14d82f285e30a6c178444f8866113a2a4c57d0a91127e21b849e893310dc24c4497886e125a268c58109a1133e2c084ce89ab160426a438f881a0e3a1c9c40d07250e56206839487af102c1eb43d188160f421e7c40b079d0b4614c82d0859b0a6416642d385320b4a17ac29b05e913b621c84ec85970a64165446d886a11b228cc57f0a310e36206838c872310341c84341853a0d0217bc29b05ed11be21a846e88d710d42354467886a119a234c43508d1126e21b849a893b10dc24e44278812109a8dcc675237115462be85508a9b15f42a6454b8afa152a2a7c57d0a9d)) (q (ReplayFast.packedGroup 6 0x377a348cd511c2a011c2158d950bda0b5c3598291054e2114426884b104622844918d0d23f2257c72288cd02921a748fb816f1082138c27286c504ca065c241873b0ab624dc34881c09a1b34b4686949b1b5934360238d9505ae0a9c42688a1104639cc7348141085605c4903895f040212846864e73909a2284411842b1b2a17b4205840d029205c4903895f0402128473983411a1b006c01480f102723432739c6990d5210ac6ca8291108a210431d8e72a9eb18ec8e754f38a661242a78c2a328ef487432c4d958f5e1e746ca9476a9df03742ae91d2922702644898620a9430ebca5054ed8bc248f2a34c5eb0c41489691294689bdb1dbca5c4dbb9bda0d546dd4e698816103435983410d5239a2936d26d088953ae34e870b0d8553a605880b31b52532c70748ab915620f2a73c899088922a63f688a8a9cb06240f054e381a61f82a70c017055552ee205840d081e0bc4a5d82eea9bf21cc3fb54dd881e102419154db88161034a6cc1530681535e8ef81bca9ab019404d54cd808e5332a69c40b081a103c1658023068216bc16654d181620362a67c7e70c4153369e782a4a997102c2078649019a0bdaa60d4c109c55326a3d9212a7634ec431054bd8c7621026cad4bd1b29531e00b844ea67f4cfc43b54c589c6234c45453b38b924ecc15354c38af2042c12351ed828e47b2a60c8d5109952fe3d2825709de1532a5ec40d081e4ac2a5dc5ad00420b4aa5cc5cf241248748e954b78166213440580dc88b717ac22d54b580ea11b231fc0bb0c7e1242a54c201295152ce1088170a9630f7c60a5477881e1024a3b54af9096248c35f54ad87f62cfa359c40b081a057e0af86b3068152ae027844ea9531d541fe54a78bb247a2a52c91b0cad528e40380d8a943000c00282e9238a0cd2a4fc5df0555527609c8322a937102c207948ca9330bc417785a500320aaaa4bd23f28ed52569df80dca92702c406e5491875e523e31d92a8900f201c4245301a602512aa46c0c105dd47b60b791ed054d522e23a85eb2913019422f5487808605bc8f682a4a90b13ec39a5443808e510aa41c5fb08d95206a3e82a4a8ff4824a3ec6c328f7248c42554798d3e1b0aa3bc697064951d6206840f28e701cc165547188061cf4481546f90e2222a4acc27312b151b6023938b087d1ab635886aca8d71cf43ba546980860a82a33c10b276d502613a810328121632a32c0eb04f608caa31c09b28c34894152545f80c600ec04d926d088151760fe87510a994c363dd930ca8b7043c0888030a8b307bc0f69457813e02740185455a68e106aa29c1e528a31cf41dc544f8aa612048bf53d184ea4f42a26c2750b19512e37a819f06fd51260cb86e90a19511e427883ea88b0cb435b8372a8871754222483987be20e2344c7170f221a2243cc87912010ce60d4803106720e4293bd27718d1510613581e70aae4cc29d1c87b274550fe0ca86eb06fd50f630d910ca87718645f353c3927e07941ef873d278550e63749431128e23f446f858d04761432a1bc5550ac62d225f7c61917dd4c7630d931ca86b06c428c4aeb8aaa2baaa19c271038150c63748712981706540cb8c0aa85f0654a13542d8b5a0bd2a15c1ed045905660ae815904c550a630e847a970b157c2b085531709509e3e0939384e24e4aa12c3a303c1508e0f883ef0459508620581f104c5507e0f883d4a79303b422584c48317023c9e4417b831605ec018541d8d02047c26a53fd833e4ff299ec27726794f0e43d83baa6eb1cfc9ba463392064f0a318c6310b4618ca92bc267102e20dc92b541b8206099c9239419a38604b2a0bc179030e00c29e2d3c50259505613a9329a65204baa09c04901dd4b662b9819725b21632a08c063057d503e04781c0a81b191c17a540b8096028aa04c4cb280f231c47d417b83da05ec1175405832e091a986c589261a1dcaa01c8791215500621c84370a954ffe0f88230a4f7094c0d181a1269e062c93d53fd8dea0df29fcd3f903814e669cc88c4a7f707dc131483983ca1cf441c821ca7f320a43fb53f780c617b496253f580a203ba9f9c2550a9d4fc640688a2a7df1fbc42d53ed8fce226a9ecc0eb27b14e069c0841aa7d7012c9648030a7d34b2405053e79052223c20d53e59e0641ec16a903092a30a2c4a849678f92259a9f1c5010f094f860fe83d2a7bf1f3c2c753dd8f9a1e0a9edcf2d1d6a0b5c76453d9846a1e1428084c491cb239447b53d784fe4e7a9eac26d011a04ba9e9c419043a20dc44953d1820604b29e7d38908894f362ed862ea4cb039c932419383260644199886b0fd54e860f293a0a79707b40f78030a7430f7c9d053c9832a07029e3c263070e0c629e2c8151075230e47288c2a787249c34653118c3a0244988538da71a04ba9e0c58d2612070a9dfc80d12414bbe97784f904614ef629480a8a7771d1c3c146ff8dfe1eca9dcc481276f19b426546ad8d5a1eca9dac66d060d4ece31193b18fce211a9d7c64705ed4eb60f283db0439105e1f08416a62f4c5c09653ab84ce491c379c3df0de54ea63d38318a74f1eec2c453a591f624ac40a88f510ba0404334924f12a60b6409753a383ca4e8639e83baa73f1f642c748b388321dd4446c925111905fe45988fa82eb05fc0ba8030a73b2324483539b920a4e6646d850ea72f1f3c9925395811e) (ReplayFast.packedGroup 6 0x54146a088451096082c93c88cd1082248c19a833309ca138c362873f033e15d43b081c10de24e8c413410780663a94027929d1e7501b633582b90ba6016c027806d020e16b431a869d089a10c446b893b107e138c361870b0fd217ac3178f3e8fd3005c2d6850508da013c78e466b8572016c027806d020e213c47f43b5861a0b3a15cc05b009e01b475d419d816612aca794107851e3aea036c14b009e016c019806d051e041a036c5cb0c6a1a74218819d00da21020cec0330296013c02d884511fe041e759950b1d6d01b603680330b96373c0a585ad0d3a112c027805b002e10c446684e509c614142368107033a1f8422c8f152a063c6a0cec0b31d663b8477d8ed31e2a54141de845501a631fa083c57523aa100c91a873f03d6220444481070fc202cc759854104265412083c19d08b23ac478a95051ab6082c084824680db00cc2e58dcf0c6a1a742188293020e01b44204107852618d442288ff020d01b6058829323a24aa403682e6829718d434e804f00b601640198017086219241da832d02963a2c75d8ea70292172c14980b11b9e235495482e7020e01b4420410780b6013c48b881e80db10c446687e109ca138c0ce81070572116491a887d00d9052e1da832d0066016402786490c6a1a74218828f0ba61fa49048149029621144258cf119da3a8c74791d11082248c8fa928325521b14361866b0e7a1edc373890910fa0ee21dac04f00b20ed43f4814d02923a423f4c5d3002e00cc027869d0c92482442589230d861b143db884912360a3c31a8431108a210446685ad09ca138c2ba85050e7611b43f491cf1dae1bc6378828f01624a0c3f084070cd6067408382b908b21fcc3c947e99db23c7405884590fc10ed600b803300b2016c02786490c6a1a7467b8e8b19ea3aec7538ea90292172c14980b1238a0ed446a82e70fd2246c40fd1cf1d6d1fa60a4869d0862234440f88430fd2138c8fb819d020e0ae422c820b2a0d23562d686350862216c42c88d50fde210c271850508b254328e2c335238a523aa86c46d1d61542642292109d4b013c01980591d4a052402d8ebd1e865424a82550b8166052410984ab0a6605c440d91d5119a12442ce84e4aa13084c79e55078fe620eaa82d1ef2421540e34e8149042614cc8fb84e52a03233440d54ff88da3a62a7ece7311aa21b2a7dc7a70d2d53e61de82f4a9ef1d142a454a9842247bc904529d851e084c8fb8821109623fa731c6490939388605984ad01b137ee0ee81cd04c5356e05986391ab537462f5847500ca11726e7c857042224e441191f69b930e041684dbf8bda50426bcc5eb08ea188a6adc4ad091d351e412816e9a834a7490846dd8f3e1e5c36e877e910b1c1ca1a43e7a4120f9c44288489a0300fc01c8e8099d3053419a8e21241131d66bc80b719d234041b98d410baa011c63a8d472412051c422884d119a208c4508171240e13c46fd8dc91bfd31d602385d5241221344509207104621144278d411ab61b7c93c842b081e10240a38171042a13c473186a3066a0ccc1d783df07b636d47348c749a8317540238d411b7e482442688231b9e08546e84de59246354619a88e707be1b12680cce91af202dc6a883710baa011c72e884d1142481c6ad80471cba2134411840b081237946e782011a01373e0b8814909e2373a72ec5d51bd3011c9044de5828e17540238845109a233441188a102e2481c2788de51bd237262ad8e729aa335e467480b71aa135863e184191c2a1c4a6a8cd5106b6372472e81470baa011ca544d5b9ab612bc6b04ce99af202dc6a48ddb29ee33a4a7c835b1c4d53e602180b71b82051ca54d2090d3e52a2a7bcd491bb6010ca7b8ce9241153de6e08d49028e010c426882302de06d4206840907561b641b94e21a4f22112683cd9505ae0b546ed8e2119ca341aa6dc13901454f4e13493d2a953102c204884d1096208c491817129521b12a4ec941106939ce0a686a309c939c6a618906856f0adc4204e699b2a0a44205840f056e0ad441f87e10c6a02b417b4e45801e0cd270ac8951291375e491891c90df0cd4437883e9b7709bc20d4d378f86106a699c3e11841349e14880b500ce005268fc53309c9346e0ea80a89a031b7c1fe40b7816e34046bc4d13840203da686c7e1103534061a28dde99df471c15e40b7816e1754674c5cf1c4502de05b94dc99c700840794691a40e480432c43ff803600a407b40b787fe34343488ce3008e1acc6a88ddf19d239141528845119a052405b869d0aee138a674c3491cb902de05b82a499cb103420481df0e660eaa671cd9505aa338c68f813919dd338e6ca80470d660a446718ce51a66349c1a48d37016e23fa671cd9505aa338c09c8d010692346a671cd9505aa011c35992090272338c05b8d1287ff343434886b31b2a33a46958e1b1a92010ca6e8dd7016e0a9416a8dba816f1a740a484311b2a0a441ff8845109a212c46688231246138c27291f702de1b0c36286e9032e1cec2ae81e704ca1edc38b91e5128e018c44482470fc202dc2a04dd79c4e0d246ed4dbb8272341a42bc69d10ad343634883471bb60d1c2078409008e36ec49d884f054a3434a4e8d269b770d341a394db065a38546dd8dd70d321c2c8fa85a70b5e18bc7384e15868e536c34c832d0d8636ea686cd9505aa3402348c691068e))) (q (q (ReplayFast.packedGroup 6 0x378a3aec053293d0da60a686a310dd0d4602b82aa833b0d446d88d39033a3bec69f8dbd1ca6357445c85c306d2359427884fb1aae352c68c86a306a6350a1b4c4b50c760a4ca8687691a9613bc6ab84310ecd0d466de8db1033a0d447298efb1ad2360c1b484fd1ae50da625a863b0162170c21580412a1a36242798d7f12c22264451889d119a203448d835501ba19746b5855d1ce50d460ce8dbd09fa394c2e18efb0eba0d446db8dab085613cc6d98961113e248c1b4869d19a50da677d83691b71334e3b486bc86a313f472984f319a60d4427f8e2886a3394c27e84f319a6369c2e18d1909fe39ac35183511ba9369e72985ed0bd613fc6d14d19885618ec1498d1899a718ec14985c319a610aca868d9d1cca1a7468cd2e912c1334e31d82930b863874a7f8cd31c3d1d7627e8e530b863bec27984ff0eba36ac70e94ff1c3e38a4149863b19a710c425a87690ecf1a7490a475d8e163bec23f87670eba0d746d3475d9a321d74a8747678af615fc23884771d5214bc0ea8d0a8ebb18ec05884b30082170c2bd85710afa1604901950b08861d9c3ae86e51132228c44e91d1101a246ca4782e72926534432c84030aba158c080868719a64e749db550f86d239ba68cc4b3008213cc385950d1cca346434e950aaa1b10aca7a920112c1542e31d82930b8610ac2218899113a210448d860d0cb136f66d88d631b7a361aa83c69d0d8536f61ae8dea9b63396c6aa8db11ca61eb43cd86971b7a12d47274dbd807e1724908884d10162284a498dbd2a0e38646fc863b016200fc727950d122e247c8e8880b2a155436a7a85011cc1542e17394d105f204846f1841d0651541e10b8e4e9b63067477d8db0aa0b4fb42225503a7e20372a54c477128538fe2f6806305b20af2715c5c9243536f62218d9388ee11c47178d031a212db62f685eb1ace4bd46ba4b1b883a0caa53bc1df0a5d06760ce8d54917315fc2c085ed0bd634f497a8d4c916b2db42ab8cb8833b13f472794a9019e394c3d1879b09e622e421585c7008212c458d819d1c7a390434e9207113222d4420877d098638fc3b48a76916b15fc2c085ed0bd6364c97a8e2a833b394c2e38dbd096201040ce88b5240d36f62798e48963713cc58d8e3d0c72399a58dcb1b1c75340e2bf858111a92c6ea5486391cea1674a548e4f117212c40208e530b8e481c44c88cd0a66139426f819b001a227c4918dbd1636340c36154278b8e11dc16d86229a07171c90388a31002509c0da81d71a0611dc16d809aa84f1c2c2bd857f0a5d2c6e067857b0afa020c0ea86c3097a3314a138b1aa9e7040ca0a4dbda952393c45c84b10082394c2e3920711322334a778d7d06a20d746de48b989e6394c7088e291c3a171434e94ff29e6004e299842f033a22e43f888d3107a004c27254ff8afe16042f685eb1b1e4bd470654f38c7238920e9c04b03a638ce03980a69b4715fc2c08da325ea38da0aac57f0afa055268cc57b0afe11dc29781d51a3136762bf85810bda17ac6ce92f51c6552a627f8d5d1a9e52a46b154ef8a6639caa54c0b30956394c2e1863929de355c27a8d4b0082481c44c88a3113a4754406891b29521242a77c639085e06748ea889912c213ec6a554a9816653ba963c01b258d4ed6a4993f1088d4e8e388935f928224129adc06b0bea117299ac69d164247da98dc27125ef1f042c492af9cfe1c5a954c19704e21eec9858588a53b1c2c297526f894a18e446888d3116e227c2488003088d48d63f6889e82d705240b55221a40e4e246f451c58b6a13b26a3cd4711453bee2be858109930334324849e898f142428384c9098e4ad2084c02101dd041608281090fc13b864a087169da715fc2be89549d5315fc2be858108ce11a42d68021093d3a963d1879b0ef93a462ab8b1a9d1f011c9c592069bcb12c49034d4185aa517a592c6df0f012c8e0b78b21a5ee1b1222cc459164a2c842b18b22964b155c2ae8b249a2f042c9da4cf792aa140a67ad29902d52bae575841a99e34c6c3474ced8476163263fc7ad0f361a5a575d33511212236446877282ab05542764ae78d3e051c22288991146227c93c88251bc9255621c926e91ab01d423447778f761dda459c6e9032e1f0c20d888f1052236c4a081c10a1e11d438b483f8ea207f41ea481f8f7a1cec45947f38c721a462e686908fd31a8439e83348eeb157c3898e7f0b111bc603f935e8cd70fc4957445995ce2bac574444d8f9a4882083d3ed0c4101b6124935a80d3013c02d8eb5020e01b4034804f006654141098f2a80d300cc0838ea50ba601b4a54828f0d3a013c21888ff129a2114426884b119a208c49184e509c647dc36286c30aea065c105820304261edc39d86e90eea25544ab88db1112143c2a080b30fde01a468b824685730eb417a406d820e3a942e9806d0d3a112c0278059006600649048845119a1394298849d1d3614cc74f414b8e6618ba083cea50d3a174c0198059009e0524904884b1246174c3628ea30ed23a7a036cea5009e016c02c8635029601b40a48e8b1d36041c42291d5033a3a7a036cea502961a74027805b00b200cc00b806d1d163a6c14785d301660ae44228106857316b431a8431119a21043f084e30a0a1164a7f4107a4223a8a036c04f00b63ad4752806d052a18d434e80330862174ca5481072422) (ReplayFast.packedGroup 6 0x4062aaccb992ab22e520bfc17f0b19117e44c88a508bd557e01b8eaeaabb24fc4a48871112a0dfc11d8418aab70f0c17a555988a62e6aaabc26f26854c2e985858caaab114c287555388ea11dc89f555182b213b2957c18906e9037e957858c81b71bac38b400381be000c06d554fa5d247e2aa6c0752565552e73f858caa932504494554797262e941ee8b90aa8b0304079554398a230641ee8c249a1b34340b85541807611dc3fcc0631c7e1fe404c553f809203caa9ecb2704f608b2a9dc0450d3e4a32a9cc07508d50cd634f8147066954de08384428fe701043f9553582e2003c06e4dd9828e3762a99cba5164e54c61f08b92aa5f24fc38954f180420bcaa3ac5a70b460e046e480230681025601c809486d310c41b453fb8b9e53c2674c6a319d14f0613893c0a5b309c496c532b84da4caa285c19f0a15334e2e58cd29b9f172c6e747f3894a1fca8f6c04323d9062e136818aa4f7092c93d5219a8ea48629dbd3fb276d268e13589a2aa5b04e4a09552b807e0a925c0c5c717011136205844c9bcb01046f254ad87ee52b2a61c407298550961419424a773042c9dc538583d64e12a91c5d52a454e6e383939a9c5700e47154dbf85b236fa680c0471a01514e1ef9452aa5309a420b552784d6491a4b0c42b12c1257e215895e927b0a4c49e48ff851e23faa92c04d23994a9e08a92a6a5431f4495051bf8afa46faa91c047088554862f585ed210552a62e394a8aa3f015425c9332a4431754910551d816218ec17352b780ea4adaa8dc5d70e4e4b82a8cc5f70bf21eca1dac5fd0769545e2ec94aa86fb1bac1be551589ce544e0f9854caa23024ca19550f8f4e1e8435a92deaa17127c25d54ff8b6216a431454db80fa11a2a5ec253049608baa59c641093d52062ff846aa8f701e4131546384f604441314f079e0e518c9fd84752295518e9db8f0a9e0f518c9db8f06a8c74fec89e546187360b32a1aced51d063cbc9418eb4857b17b415e53fb88ee11cc8b353b79e5a11c478b409585aa518404a53ad8b020454131539d84de06f29cdc4f12869268e2ab8588934326844d185bea71723b446853018cf216fa97fc1030cce1332910c04724414bd606082f4a4371e643d0877ca3df0a044b194570afa4fea737c27b01d649ca735c27d084d37ae8e081e0900709a49d640d98206041440180d89bd31f04a184de780864cd26ecc69f0665330e2bd857d19622da42b18cb4970311c49834b7f8afe15f42b0855719852dce2bd857f0afa2dcc5bf85531701347e0a48d1e9a6b23342714d29808647bc152419d833a13ec70c4d2184564b420cec19d06b6067427f8d55008a340c23885c7088a228c42788251a6a39ac6f48149008a0d7c69094b31add067669a8e6b1a0611c42e3860b1a52067401e8149088a228c4128dd90c1639ac694819d007a340c23885c7088a228c42792111bd537666b683652966376269ace6b1a0611c42e384f10c1634d40ce803d088a228c4278e6f1bcd480e46c893e9cdf171c278835f1bd235fa735cd031cd622b402284710b8e1114451884f1b3213c4737875d243635fa737cde716da3452735c8ad1a0611c42e3814925aa06d42bd857f0db214ba6d1c0491b45399642086351b4d36e63e0944096db01245b64da380e6536a009c63900253676014801b01dd363614788ff250224f22efc5df19d5340e2bf85811b324bd4717450ba602142a67ec22b27e933ae02682aa857349e414a8841066a18d415c4ce7809204e40524b6d80e6252e09c861183be02822c8c5eb0bda17946c6861129fe252c6c8861319fa164427e8d548c27077c2cdc04f1c6516462f585ed0c26368c30894ff19ce17a42f385910b3615c401b8ceb16da486c422884d1096233441189231a0613bc6dc4d038292138c0b784e50d861b140cb870f0e764e6a675c5eb0bda1844a7f84ef1b7217b42f58d8d0bca252c67586131b4616443ad8d9c929715fc2c084668eb708543b693348c27184427d94fe8c23184c2f585ed1b1a17a42c8859b0afe16043088da31b261d6c97a8d0319fa252c1a48d8a8eb7184c02285911b1a17ac2f686111b46364c222889924f217a42cd85e51b221d6c9618cfd12960d246e24e3180460b424a5c045088a22644669279028e4b5419981b706fe21dc27888df1b72143c271475b86ee0e046e281470665184630980450bd617b46c685e50afe16043088b6d0eb611dc2338cfd1b22077c0268e328eb7184c022861116da17ac2f68d8d0bd2179c2c8859b0bca4bfc387875b129636423adc045088a227c49186c525fe339c2bf85710b024bd43ad890510e637cc1a28dc49be70114222889924f2051c199943f25a91d6e2c0857f25ea1d6c675c3571be5339e2bf858119d64bd467346118b22166c30846138bd617b42c8859b117235545b684ff008e368c308c61325fe1114308938a8c2716442cd860f0c26520270fd47b054920763fd881c9c17010c0b74ddd913a36f648d86549b1b17b42f58d8c9b7315fc2c08d9b25ea38c26dbc049014d33f62bf85811a164bd467e4d8d8afe16046ee92f51b191fe68e387f89b670b5c16d8cfc96db15fc2c08b6c9b63030417948ad89fe3552400c801115936ae03194629b4f15f42c080c3093d360e31c88409abb0a4c2e194bc9a3339d4737876f1c1522e66aa876786ba)) (q (ReplayFast.packedGroup 6 0x59b62e485cf0baa4562b35c601059d59a616b8ec2aa830b64aa05667909e4822b32c69f0d8941e634e86c49d8b41e47808ead05ae3b1283cd079205e0b647ff507985aa0b6c83c5663973e4b9c5c94b2587ee2c92b30d06b20360b54775565fa20241ac16c8eeaacbb0eac1a195c6a7b7595c9ed565ba1e23bac23b9100acb32ecc9a28bc8999b187c30e8cccacaf595c16c82db2001595e82482d521155726ae48ed4acab3bf4893847722294a36022928c9d2f010c74b56538b9e0a92b28c5cd20715936032806321052c5eb268c2295d32ba458b564f8f8a33c2b26cb4107b6305aaecd5d90a5d2c5e5718b16ac7b1f0cb1e841aac971ba4abc5649ab62186467856478c321a3a548c5d30426379a4e6d2e7139a155c548546d8f8e106a9a0c5d528d91a363e3868c90eb4d0491c430586fe21d4182534b8f8a4d2ab22c8db10695906b208b4aac871b5439a564187b6306ab1fc0e301d206a2640c24b04b604fa574cae304de09a45744b5999020f741f08b58990332041ed8b869107549c44193a0aa971f04aa58de8ac7b385438a563b831a08d2922c7b7248922be04786190dd2065c457494f929e4e8243ac86110e958e613b858cac6f1f0437480de9b07360c4225635a29e45ac2398f30ac43588428c52bf83024afab0dc3372c360f4ab19c6eb2af111860358460ac6309d4ac04acf8dd22b3a366c7a10f321b32185c10b061558be238946891d309a4abc447b8ac623a20bfc17f08f531ee3e1841896c32d8463d83df19392d5e1ee8b56abab15dcaea562d822a134264dc7c10f86326aabcc7c32af148a601c9228aaf71f0cabd4ae384ee09ac1388ae2ac5717fc23346838b461a0a63ed18d094645625b1cca116c60f7c63e4b17962e09945b046838b4a1a0ab14c5650aba331236dc6db2435589e320849aa2e7186479c917308e64552676c453099a231446088db11ea33b4aaa5625817e02f4131562380aa03bab10c07908d556be37484532b5e143a321c64305e5587e0648262ac0b4704b028030ac230d2c1eb419f833e5842b0ec21f01ed586e1298390ac33005c01080f6ac2f006417956158f6e157c2c4494f929e51aab09c18f072958462ab81e723e5583e21c945d152d5836aa48714a9af1ba40cb94d70e2d4cfe02980aa8ff309c4ae788f912821f040ca933f0ff250bab05c9ff13f616faa03c453280e1632b04c5f70c59501ea03937cac0f0094235560582ee0782af6c3992bd92fee0808bfaac070e441c781ad059d580660591f2abff4c242c455fd83e20fbc19b83d2abf71b7c90d55f985320a741c755f78c8636c29f0c33727c1489e01c92271c554c0633e93008a7b14f426541bba61206eaafac01f005a03daaf9d1df273945868b095b6abe3306c1ee8c6c93df10e421a8a0f110a27ba3fcc7f901b557be4c6898f0b7d288e5108a230b7d285e50a8a170b7d57b619d9376a2c31ba446c893f0e2d1c6630c861f17411c5638c87890e2944ee1f58b909e2b3c548b084772275579e3dd95e6abd703acaf4c1f3045d579e2af8584abcb031417948c3a70a230c9dc5511832a54429ccc10b033e4e62af1c197270523a6474946aa733114c37a9398aba7574c29755e1832e577e3dd9392abbb440487b847121e1576e0a48d28abb313bc28c55d787c22d2aaeac73d2b79574e2738884aba3535c38955cf8f821632ae6c0d51681572e19b91faab9342fc23b90a8ab8f06c41ca55c585164f7a3bbc2650f6e158c4748776a9170234a1747f98ff24c2a55bc39f0e692006138826d156d0266032948b10020262ae1c3eb06820dc2ae0ce831f1e11dc7be55bf80ea1342adec4050dea500ca2555bb832a569a9ccd39909994cbe2b183e125cd20b646f882d0a1a06fc26c88dd82c6140a417c19508a61bd428788dd11c2231c417932f047a0702adcc195272556de0cb95b68cd70cdc33587fb84a60e521bec19506f91f9604c87fb0fc956de22995b58dd2143aad9c271267d56c63e2858cab5f0914266533fa67e50faad6ceb5206611dc8245597808e481a370d5971e5d178e37085e2ab571f249c955a98dc211242f155a5822a56928f1c6eb032a478aad3c7c52725569605f80c3275a55d4268510b8ede1dac88555a389ce14ba6f5c5ab0b5237aa230c5f508c1568601c8e2b08ea0194913559f8f8207048ef8712ab3b06c41c9559b808e0a92677ccef10895666797919d08ea45a28bccf3f22b211cc8bc54a5a94a2122003c9171242474442780070549565e8a6847322d156568788eeb2b2711cc87b50b3a15242cc2398ed4ab2321c41bf558f8e6618c2ac6c3bd06e1070e02182a4837f070c11d81beab171f0c9c155898f8a5102ac3c07b05a14e0e1379382aad302fcab45585897603caac1c0710a3156063e080deaaff07f41eb556380fe0b3a8f0c07b2ac5062e37591e1031555f62f68e3f0f0f1e1c310546f8f8609bca37557b84de55e6abb8418a6433ad49909032aaef385438b4f1f9e3e3d042388f12aaeb01f428a846c8ff300dc3fc55738032008405355718dd6065495a556f80e601c41ca556d8f8255ae138858c8213005c0845019a02e40647555569844603baab3c4a5128555969008446aac70e0c1685561817e088c07b529f80324a7a990c473207522be22993210a1e2364457546fa87e51bc20c501988e6) (q (ReplayFast.packedGroup 6 0x5cfe01e821101b95cf62e794772d455cee20592ab2936383c2568d2aadcb17b431055918e4e4cda9ccc7c12dc924fe336939881bf1f0430f82af01b6037c49f823b2b215ce631d865cae6f4efca49405780ae4732b9ac29301621f82b99c57f0b025c9a70fc5d31c3e41e2b98c69d09c95cbe25c805501e133be67782a4ae5b1f6c34b572b8ac609ac98653c583e609fc11846d782024f12365c6d70d9616fa998c26b26615ca61a791faae4f17ec233571f83f65c7ab92c397251d5c8e0fe875107a50ea61d48283084d5c862fd94b488c719f423184d4ae3f07dc018571d8cea5822b69d6d30b7d5c6e26784d10f4e096c28c53f3899e13443d093f28aa307f42a847498e921d342df57198cea4762b8bc5d30eda41e26f2c5d11bc95c5608a84d4ae2701d4b7f5711861a558ab87c05301dd5be60ef96fe8917122cb7c8566ae1b19d4b85c7d30d2d5c2603a80a6ae0f048407a57058d0a2c6ab81c0c301e55c0617c8326adff013405344df8d3a15d42bb84dea71715d42bb869d0ace4e2c26f45678aea15cc3b48566adfb02f406191d8891715e42ba86390915116e2bc857708b54c3e98784e0adf7084c2b444e18aea15dc0a484e0891b1234b7cd1d511d507a68e880b905d207a43f043338d460ccab7bc63909215bd63b585cb0cad0c260858308ade7103437e87b2ade309b404691e49cc7033473156e980fe5ba2b77c3fb0f095bb631386250b7d5bae37d8734a367007401580f285a746cc16956e98c0e11aa940d281241151fe21c84e925e550361e2940c9fcf16b42d2862e9fb7174ca3f4cd59fee3f6c2518fe68d5f32d42298cd48d571abc35587b295ab17f416846a796322b540468bc28d4b1a9c35287b2adcf49343a7864907a94d861399360a627042c98948758f9221d2b72c89311fa513237cc6f90dee16fab71c41b048a223c414940eadc31f5c1d28e6aadbf114428756d784e65b5ab6ec6e90e2d5b6e1d38630a3d70e849b94e219c4247ac6ad56d984e60234b6bd455025d5b5604695aaab6b065cada56478d02591c2694e6b87ea39aa993d327249d503e136940eab4f024cad356d18f8a5132737c7cb0ef925763df944d11f223ec4a0892b0e221d0e3c8868e8a7719b42038575111e224c44588db2986240c29d850c8e37549409f45178f9a19d495385170e361d0c34b84c50bf61764a5a851d0c5d1d0e33a87cd0d2e045438d92a70a2e01d421a867523b216043e685fb296a39bcb6887430bae18bc37d872512ba49fc3a296d380561272b68c04b014e0714a2c85b923691d0e13d822f0efa1d0c8da4e6f8f4a1df42eb86d30c5d1c6e09c8517822a19d48ec92a70b021f3413d813f1cde039c28b871b239a1a5a38dc5810cea5b4c3e686970f9a529cb6845178f56180c38d91b5249a098c28b91be8e371e7c3e685a50d2e18bc38d877cada71f344ae87b30e8a4932b68c0cf0f4a31d411587828a2f145c03e846cad9f1744473869f16415b361f7941ea76b12cc9da56cb88ce58acb64c6030f655b1e14c8318ac8f4aac18c560d8c3258345c553a9a7520e525c5c7bf2c8d0c26336946717160c22ad7c6670f7e18643478929125e236cad756c5a8aa04b2b61c1a503c156be46495aead8310dc21984baad7f19a448156bd8c321c5ab03c5b32c0d27fe0c1823093f727ec4ff8030ad771aa41a056b9814a01bc03a84d4ad6f0bd418c56b588ce01e6236807923b15ace03a80a4aaef55dc20d56b18c8a125a8eec61f23b95abe1fa83a31cd55ab63d087950d2d59263df9648ad571b7c3c253498f8621d613b887490bf189c312925c8473217c42e887d11160eec11c9348971723244314173833a394a0b6c173000a05b25b0c3dd17152d665ac8b6099431f143dd8ca0ad532fac2ae8b30ad4f187434556a585020604a2c822c9bcf174c6f348578b96215a6e7c03d1b9d59be2ea966e99371efc64d537d8cda4df2b51c5cf2a5557b638095ecad431d149b1559d8e0e5672ab1c6072ac5131e2bc84c681b302bc06c486f852a21ba3bac7b70ee94f1e20793c6832706540c9558380ea560ab4fc6810cea0c92b27d64f2b615a76880906b05ae406ab4dd1031eda12cc87856998f821622b4bc6552d2b480421f41bb84e206eab49c1f328c95a462588f6cad1f006c01180a6ad1b312c9738c24ad1717dc2ec862cad13007401280a6ad0f01d4a4056858392098ab41c7c9177d5a0683a902905ae449a991c1c12646104ab3fc0732cd559f62b388ed113959ee065854503fd0b0603582c0acf340cc8b1d07f05ae452a848d19122c611d47945003851249ca765cecb20060b6c16a90908c03180416656778bee496e2ed862ca12b308c4b38c3ca00b0d241ca4f3fa11a496c7974ecd9d9a425482c82d51e7d3b368028ebb05ae3b32802c2db20095906b208c2caceb0a0409f468d8d1a4d22a91c27704d62ca28bdc09303813d965c99345173d24c623b847322f522ce13788b28d1b24c43464ecb9d963adc16b8f389ebb3d7416a8f64a0df0a1c1fb92ba9d0f0b548374e7b9cf60b5c7434f539eba0b647a95003a0a60b6480153cfa3824b9272ece5d0baa011c9e75005a00a0b6482c53899cba4e24a91567386ea0e041b956698b9246c280ecffd1d563bc6b348ef09ffb59c47fe82d9203959c616d82d520d959be2e685c720b1) (ReplayFast.packedGroup 6 0x1524129879f0e6e1464b9595d084331eec2c18435086e10e410c8fcb1f9235147e78fd10ac6272c4c594010a9209c40f1825304aa1e7c39b87a10a32135c4e284c7138508663dd86b70b0610cc21b8a4b153a3f647f28219075a0d4c4c589c704e21cec2c488f7124a1dc425284bb13810d4e21a8fdf086e3f942198fd908723fcc3dd86b70ae609ac2c488f511ee24941a987710e76284a1a9cd590ebe18e42e684a524423e9c1a98fc1052a0da42f785f3120508662198583153a3f643dd86b7005a16dcbd889971376291c13881e707c2268c54788f705ee20cc4928fb904321f8cbd657b1886e160c54e8fe508663f643dd86b7005a16dc1ef83dd1316274454782712d320bdc47b8fb9124a0ebcbd68fc1094a0d4c9108fa694971eec21a843708721544a00854904a61e7c28c8a4b07be57464c589d12ba22712525c7bb1496265c52295d18dd2065c13895d0af5f0f8470757ad8ee25eae39e873b148d5ea6229937caf4f06241d1836aaf4b00fcb0f52538902494abd1c73b0f7a1dcabd0c2590f65566e2ea959a90cf174434f886706655e7e37e838eaf3b07c41e75447851e173c31c944724115e6e2ea8e8eaf3300e42e7947705495e5e5478a2c9c370cdc1c7838d0f3e386a9c0c26f0f864e02ab3c5cd2acd28be3348667145e5da45364a33aed228cabcac5cd0cb248044a157938f3e1dfa520ca41110a2a2abc8ca0b021627a2514c405080e28a2461c55311855e3e13a812ca83309d4a0c8588abeb10cc21b95f5094d5e3621a84372ec52a764e58a9d13a52a3e547831b13ed5e2e21984372f1303ac26157878ca6281abc2c5bb0b5216dc2d895ee9ebb26942a889969ea73d4c16d8f5caf0716ec2d485b70b62285abc0c249084d5dfe4c3897f0c3226040138433003e10d48b38f0708a6028c28f8982aefb16ec2d485b70b62288a547c02d003e2a3cb6080f2aef312948bf4a9daef22a72bbdc9b9110a2712bbcc557152d5dde40b812eaeeb0e9494757738f7e186cb7854f7886e10e4a7b4a8f886610dc26184a7140d272e4e5855d0ac62a3a4e5c9cb0aaa271abb8c18d0a0512f69eb802d0866007c21b80ef09795dbe40b812aaedb0f7ca354f358a663cd2bb5c275025e205447d96d0aed31a0421a8437023e135abb3c253049608c2bb2c435086e19d426b57638cea133abb0c1f3280127fe13c89fe8c0b1bf41c786052c055d7e13e83f504615636ac68374a84309e4a10575d89424882af4c2792bd15d6e91090f0929f0f7c4a7575987265d5e301870729695d561ce92dc81bf1bac06f41c5838a08baba9c0cb093d150e2a18502990719d4b434b63832a50ca5b0cb9f17262c9c9978ba496b72d8c5b08b5b07c2320a5b0c3db16c15d460f98752acdb23049be5037894a43ea81ad66d2cde40dc2e19034ae9f1b2436885bea99f211c2cc94ce820f17b40834bf197e23e3aba6c04508855d2e08a810f09355d2602097478b8e17b4a9b4e45875e391417454cd8baa5332b8cc1152e315d162fe9740a85356c447c88b128515d0e30e93278f8a4c9aae7c2752b9d5d060d29586ae775cecba08ab101262a92ba0c091011e2bb2b9dcb951582023458255c78e0e571ab63c2832d855736ae68ac0ad7b033432482f2ac3f1a747ed55f3896a436a8f5c6fd23d54d1e9a3812aab431ba4b5e54df832a537c1be550983ca0f7c10e43a98fae0ea2a78c2db2b4153a6369877ca92352449f6d1d12a114f9e68988e6a6a716bc2d3862e8dff15fc37f51ed8d5a0d020fbc1f709d6152a734c313059d389e1df8340826309ec118412b825608f409847438f7e223c448894112561d0c38b4e23880a06544074e1b84a60f4a707c7bd03ce15749e94def8aa612042a048e58e020cec1ca45418b1223942a04ddba7da257a0cfc7c1033d370616c87169b531d1c9454d71859a0b2c2d694f09ab70bbc062961e9a930e5cace4d2b8f8a33c4b684bf3855e47724cecbf31f25266e4ce899b00610b7630d82dc9a0f06fc601c26f27cd0cce0a6833297e7453c25991a097e3452c259919c93db17342e385d12361201e259904a81af00fc904880701ad279e2d985ab0c551c6e14d96c6866317642fd862e865f1f0c0cb95f32db90ad69e5822c8567016c158c5e1089d098616b91ec84731c6c1308bf31b8208e46958c7529360ad46d4423984c235c411c92111c4508e6a748409081a0acc602840f17e22fcc6e0871b04c235c420588451092475448d82b1028e35241978da925560bc47078e230c6a5cec2e78d5b26a65bdc32c8d1707ba1cec11c432f97e6370438d82b5875e37bc1ac8dda856321141308d71007e53a420682b313da103c5f88d9505221f841588b8e85672fcc6e0871b04c235c46ca840f065e376c1988def06b20d6c6a48c751c4e010ca7488ff108a0acc4f382af13b10ace6ca8291081e1f8415a82b317190cc638d8331065e09846b8840b081e10241d78da92556526c1788e0f1c4634ac31a842f2e76173c908803f26a6211442783dd1cd22fd25f9cbf31a920d1c6ed4bf3881a2fcc5c782611a0e35c25f9c2611ae2341c206840b02be386c21882611ae2365405b803f29d20524148840f054221143f082b517191c6e38d8d950816103c5f982af17211c6e205840d180509863d782610f3a093c2078409064a1a5c91f871b0645))))) (q (q (q (ReplayFast.packedGroup 6 0x4a6013801f0146146c1028369082e53fc10c8433087206342818129087a09bc4a889f6887b10cc21a8f07133108663dc87b7153d04a6bb0843d086a10dc2f982550252198426b8a7f133e260453d8a591502186404791e482535d8410c85890aa210f435b8129090a115c9d184c3130e18644bf44c38202130cbb48a8f133e29ec4598a58898728c430c8a2c890b26245408101146504a6bb082190be6078c2c485510a72130c11a80cf08ae26ac5328a891312065c04787f5102204a222bc027003e028ca7f85bb0b5216dc2d884370dd226844c18a8714b6121422b44c3886610dc11184a7098629d43748a6e8be709fc0168433003e10dcac2822e8bdf0fbc9ff45898802100c2038a8f13ee131c51545518aee15d454242198e6e1cf439d97ab2bfa086452f898515262a5451d8619031514e6bb0843d04fe10d421b8903111614e40f18255256a13444cf819714f514e6baf823113ee0f6420c443d804e007c05194ff0af210f44cc8a6514c6296c4bf8a5f032e1edc3748667020609b439d84dd120e4ad446f88c9289214e426544dd8802101cbcb443d886610d421c843d090a114c26e85510bde023c4c38589131117be2198435087226ac4d385898c3245cc299916e8aa310d421c8f1b0a663c6226ec985152626944578a94890b16ec2d485b7086616c421a843913422a244c18a87150a023c30c8f3522e510f62dd85a90b6e16c421b843d08a626845448983150e115e04786191e4910f62198435086e3c5220bc41726da4f5c4b84417882e4f5c4c5441782425e3401384290866007c21a84370872028c28d8417138629ec4b58a59097a5d840c6808f14da29f42ac8f231e663c6c74f8f0d090a120c26e84db08aa115c022843d2589105e20b93d7137d105e21a808f082e15062298f16882f146c9eb89c486d308142198439135a2a8c4e9818d0a061adc28d8a6915160da49eb8aa086d31ba43df86190e22251c4a288df125656dc5419769249e28d2102c201005a007c10296c101ed08161028433086e130c5034219886e10e47ae420584021284afa414d8c365b72078c98f144e053407882050432284a1a9c3df25d508662b187bb04d6162447b8833086610d421b84390aa2140ca00854902c6078c129879f043614641ef92a9148908162b187bb04d616244808895040a54a44fb420588222a3c2b1873b0f76079cbbe83530ac61eec135858911fa15cc2088a8f12f2081410c435384d61624480857313d2101c08091f31c46065c4f742198642287a102c9e9080e19a42f78906829b263c078843308720534bb889d0829b053441488f92ad905360788433086a10e40a688852ee209c42198439138a065c46e81bc829b09c421984390a06058c0c681bd032a26e2078c6b701e226b455182710f820534bb08a97040a16242a996c114f105360788aa3135a1adc0a689d2840b23e44a08204829b05345478a350432251c10242198f8209c421a8437087223f44d18a97280215249f981e304a61e7c54194c30a32065c54542058f8210d421c8204829b1f04138843508720534102c7131bd21bac520414d928e252447e889513461064b0783db149903c610c80f1151e4cbc4da40f1829a08643dd86b70b0610dc21c83690a922a7407889f715c64b8c47c88f7120225044928895040a274454a83e12f45081620b85410e2503c621c84370a921eec35b857306a60f6407887970fb608144d589a5131626444d3873b13460f7c203866911ea240c37486eb0be6264a102c7db07b210e421b85490f7615cc2dd85a90b6e16c4138858911ea08141ef8a2304e2162447c89410fb61e5c6f487150e261bac2f9875f947a186451c45f3886a10e444283972c362912102c9d1136e271c4e78541080e1cecb5f40f1936a1adc1a9898f07b21eec1ef82050ebe4b2c07885f312ea276c080840723e517ce96580f104e2162447c88290be625ec04681c08ebf00b42db8287084e0bcc4f9834907a117ce20382710b1223e44a086b7259603c48f980fb0202042c4c489810e2a5d9430d898681e3058c0168433003e06dc7778e771e1a0d7c078975d1d6d0da62c1836928022a744c785bb0b5216dc2d88a230f761adc138858911f2250438985ef8dd21bac4f74541886a10e437486eb2ef50da63d087370f3e1eec2b98435086e10e40f1825304aa146426b83690ac6262c4e889b7138a270c1388407032e1ba42a04369886a1e8421b825509ae1e7c21c82530a3209240f187950e6e1adc1b485ef13ee4b8c1f088f913a227144a08de88bdf0f643dd8427072e28a42dd85a90b6e16c44da95ef2f2258022a0c66d1ce10d4e219843708720da439b873d0e761ce42a48a47152a271c4d283eb0eee059488b9121225a49bc2724219829a1adc21984372ec2086425d8352898f07c4baf4219aec2058c3dd85bb0b5200b42db85b1003e10d4af78a1304e21cec2c4930d11ee0f6449282350ee25b04bc380f3140e287c953827b141608c424081e30a8105360a6818d2ec21adc50982190aaa0d7c7e343538aaa157c53842198f7616ec2d485b7086616c421b95ef142609c439d85550b123f647f28fa711ee488449284a50ee1053635b8583087213fc10c83d9069e0d4c54e8ff31f8205341b4873b29fa1fa21b4d72b261a09c44c543538f7610d421b84392802) (ReplayFast.packedGroup 6 0xac24d8297053246cc19584a7083a5984a8b898e931712a425a8f888eef0714501461193ca16e44bc802b038a126c14b85ab05320074308877727b604e4501844f094d1dde0e285b913ca25e4015849b0c222644089871b0f421e6418d82850b66182c92c877f1316264c93b897f14d61ddc5394993852e0a6479f4991852e0a64b30898f131704e4a8b84a714051846308898f1316279a4c7c29705325a724c5c29d052e261e36c836c8c23184439989e68c23009414c8297003a18449ed497b82065b5a3bbc777149d07160e2897b130e262c4c783a513cd263e0128297053200749ed83a30141262e01282970b560a642d9801d2cc202841d4862b2d39261e0e28a1b12f6107414289e512f20a5c14c9661010625dc5048a150f8a53ca4bdc32b038b25ec4c389e50636262c14281c513ea26c4512937b142907164f281130e361eb420780eb04f607cc0e2813e93170f64b49862893130634117498793ca044cafd871a838b009400e81c5014d25ee4f2831b005616e44f28979093e13044f281130e360a1406780eb0c5225ec4c389cd1531261e142898713124d144e449898f8e00ac2dc89e512f2127c142826913124d0c5464989a8822a6c25d84fb243525ee52a89bd14a25624529428593ca25ec14249879362383c508498584de04a24b6c5bd0b5616e42d9960a8c530f6431489f5115f26c41ed89f08fbb0244049896c850b0a144f287dd130a0caa142c28513c918a614e829b079e0f4412a87a10e350a164c285ab0b660a142938628850b25e414e82990536163c125824d05160a149d488af2c0e0a7414b89871e0e149c27d84fd07560dc24c3c29705324f6c4ef498585320a6c33b87d9063209342c74983804a007405249819ea639ec73c497b822625ec38d497f9436194c512497b8f324cb24bcc11f0d021c6a4bac0a1011a3ab24b8c9e70c3640ba4b7c29d052e25ae0c48370886707f4219467b8cf60c624b4c7c32dad25161cb8e6a91bb0994a298563110223f49d348c98f3e1e5c1f5978107a5133622988c111b213343c89554915f007401280a291531b4cb77488d803e01b407393ca910b1f0406d4713803e04e4b52437d8dd606544148873128206f41be871302c651123fcc3f925151f8e28886f08f1f0f4c1e786471b611dde13b875f8cce04a23a7d6dd240656d22ddc30d064916de2cc8ddc8b6332ec5b5855d196116a6022814919ea11122c2c04f014914de3de888d0829135e00f874b0e9e5bb222bd1950d46438221acf75224a084c7e64433853a0a6c3a883d682531f1c575402d805a3bdc23a9118805b11cc2388f00804f1744222401f88ae04a40da8027003e14dc0168433086a020c783873309ae11cc878453d8f8a16ea29bc0a70a6d137640a84dc8a6f00b421984351e0e1ccc77544dd9122104a26bc43521ed12f60468eea890b03ec26b4457805a14ac4c744398f96590a21bc6fd0725086635d86b92a9d03c63758712813309bca36402daefa00b428f8219141d00be30f9630805b16a42d8862f097a10d42db843708725c6c078802d2d821a1444297830f820864a7b80270866007c01780a30eee3c1c47c88f5133225fc52f8a3914b2295c4a088c10dd6522cad980db285e4ee438985c52af900be0138433003e10d4090848513320264ab6402d886a10e42db8885097a5e0c10c80f129ee10dca7f971b09ba04843e094f7005e009c016801f08ae55b42c289a50aae154c4c5978b1335115e3e0857329ee10cc21a8437087223e447a882901323c1c041853d134a264c22b89a7133e101430c86672322460429b89028a7b53dc21b843916c628ec3af9191230214cc8cb409991ea230447c89410f82266451c8a59032a1bacad980db285e16ec6e080370ff202649be44dd8f8215cc0138433003e10d405187772efe3c1c47a82751332298c52f84dd1472296446081950dd6199c08187f50a7a240a3bbd56d2b9e25ba2ddc271261516de25e852e8997171c5c085eb25d1130e3c784ca897b086407894f70b76009c2d485b70b62007c21b85290a362a1452d89a109864db4bc68983014612f453d808f14de120479044c3843203c4294851b14b653fc9ef80270866007c21a828909850fce1f985388c2b11d4287421984321854bc247718f82268a388c197270118563888829111e18543e18dba8e2303c436f8197086610e430a88dd2739185607886df13ee17ce1fb87848b134c24b4c45518b8a22a449645398f9a4eea261c0a31e0d12160538f0688af16ec2d485b70b6210d421c86e90dd626844428992887b09c4b0a442980824ed220bc41d1d890da6336940681e303c410cc5a90b6204a43178433086a08640ef8f06843310cc21a95dc825300bc013802d003e27ea078c0f102525e0a102c7db1cd504a61028369082e04a4a7f851b043227444df89cf0c32273c21984372d8227043298c7d23550866a7f8289043210a42198435086e10e4bb0818d0a061624b6085ef0d6e5eac50f843d14ca25a452d8a5f14ae15643298cd5235645d48ab91a32312183430a8b8109b6120c974443d8aa212143298433087a45648ab86190ab22a5221ec43508ae10f2242ca7514de28bc30c86e92745115e21b855909462a5430c918c887b46ac2389174825308141b48417004e10cc00f843529fe028c0948f07137d)) (q (ReplayFast.packedGroup 6 0x14da182c20905ff4f5c50a42e392ee275c104814d060a1f3492a830306f20b8c5108a110aea07acb5781c50202101c012801d01420bfc4c642e3838a0404203829d053228444f5857503d6571c4bc8a0d05c62632181c29d0536053496989f085ff09b4a6f83af05fd0b8e0cb826d011a4fe2142d56d06fa23e2104c9b1050a08249c7814c841325dc10489510509082617189f504120a140f38575038a099c080840706060a7414c87dd13d6571c506819706fd1f760ca837f8a522632171c285029a0b8c50843038fea222c20942e38f9e4952104c20905c60f6c4fa42e3853a0a6c0a692d3041222bc5214209850a099c0e2810102420a7414d814d25a6101c0128299003a5c941bc92a101420b8c51b89dd1492265437582af011a06541bf8cfb10ee205c1238209024d0b8e0908025003a0a140a692a101420de4b928267038a0a7414c81e505c628fc4f189a9055e023417f83af1d810b8e142972513d60484012801d029a4a8405082e3075e25644eb82ff838a0a6414d82af011a3afa171c5bd0b5616e42d995ef038a0404203829d1b96537a142c303142a0a142b989b104d60a7414d814d25a627c40f281c5080e0a5c45783af076627d49508379131a28843e082e3072e27ac375837d29be0bfc48242e3829a0a7414b8990850b28542b989b104d60a7414d814d25a627c40f28303038a101c14b829905c63ffc80982fd05f61f7450d87c5050a27ac4c5897f13ae25c451047dd853a0a6c0a692d313e20a5c80983b7038a0a647ff82fb05fa009400e87dd13d6218c4fa832112f225dc4eb89751319218e2b981c5080e0a7414c87c9267a224c44582471326240a3eec7dd03890b8e50a89b104d60a7414d814d25a627c40f2830305320b8c4319065076e263c83b814d0aae2664508498f9362071414c89f5267a224c445888910ba4c4c504811513165c6423f8937142246e4501856120ed24de2ab893690c707144cb829d0532571c506886314361f144c5897912fe275c4c68a2105aa0b5c8f24863864227d44eb933d05ae224c4c7964b14410b8e50a89b104d60a7414d814d25a627c418181c505c6218c4b9c1c512e6265e3ee89ea92e7071417c8323053a0a64ae38a0d12f225fc4eb898d14420b5416b87c123c9218e00e802b01de25dc4d8814d0eaa0a647b080d526aa41ea182d70103890c0e4cb814d038a0a7414c8305064228544eb8977020225cc431830706061e2c33082af13d6571c4bc897f0c2228344c68a210c165bc24b9c9d7064225dc4b981c5020226c41359776860b0c144eb49998e8a4a2a182c997029a071417c832714360a1c33492bb029a07149508379072e2634510830513d5265e14e829b029a4b4c0e282f9053227d450a89d706460c9445787c920be1054157888b13d62174ae38d17132e4a9c5044305855e0654375830493231b7c1b64537838a0be4191438f852e0a6483a902905ae0b548938efd2a2e44a42529114829b264429b814d038a0be414c89f5144a275c4f88a150f7a0f7499e888b13160c8c1c79074932f00942d9846c871f21740e2829d004a0a642d982af13d6571c1c78d17141211b4953438f853a0a640e282af13d6571c5068a150ae616f42d585b90b660bf4a3886e30dd20e3c1cd8a2293271b8cb094991829a071417c898b26da0c8a4c7c1c5080e0a7414c82af05f627acae391eb141a26342bb94049317071417c83248a6f289414e829b079e07c429b89b0930f0104a494537829a14dc1f089f48ff71a8ca508ce88a6f07143fd85370fbb0abc4eb453785320a5c7ff829d0536417c1e781f107a21cdc21983ad029a27d450889b10aba09a47078537103e00fc2e99281291d053614e829b0fba0c844c3814d144a1ee44c583d10e6e0dea4c5c9870fba28943dc814d064227c439e837b838a275c1578669080e0a641bc837b13ce28844c6861b0dd650fc6cf9402829b05343fdc7fb13d505364f581c5130e19a4203829d0532571c4eb8a2513e228343dc873d0aee25fc51086e9120a25040a6497f853a0a644bf49878fba0c8450d47fb853a0a6414d83d1079e1e7c3fd49838496109a4bfc39f2f3d25f60cb87bb0dd2567ca19876d2bfd25e614e82992ea925ce04689598b7a16ac2dc85b306f657ba3eec5bd0b5616e42d989590fba275c048960a8fbb25cc4be837b0fb925664ac8a15144a1eec0e28977020250524b6c7bb0b1925665128959130625b420b89d692db4a3c2d585b3029525664ac897913ae0714947829d05320a6c4f883d1079e1e7c129839506f20e8c4f58a21131a0abc3db91dd12d925e61ef89b092b3071417c93d7064d1dde17c91fe8d1b0a0c95d46298c361a3a20bc2970532105c80e437b853a0a5cbd34379853a0a5c1d28986838b07144eb4285876e0de41bd92b4838b0a1450a868d13ca07143bb829905360c7433b831901f616f42d585b90b662564314933d1126205c9b0960a92b30a6414d867706321f2407d96d904aa16f42d585b90b6657bc4bc8959019e4d3a4bcc3d913fd1dde4f281c5063a27d238dcf2b208e0b54844468d93ca071418f89768c231f3434b41c5850a27940e286110eee28541ec85b912f200ac24d8297053216cc4c7831b02261c6c4c886610d1a04e49ed899324b2486c4bf468d943627d4973827713161a324c7c5b912f2) (ReplayFast.packedGroup 6 0x27a65ab8b5c93cb0d6cb944983a70a238c47a95e691930e5c464961b07221e544c149e3874a41ba4f0c0190042032405081d92d09277634f85cb0ed618ec362893323a249e472249db8ba212bc3b49235088d275e1a08343107d274e2368f0693a31f1434749cf803a27824e6d739239618fa4e5c01d13ad01f603e947a93931f4459249c784f603ac4e2c999045d270e3ca87a109ae1a5a4e0c2ad258217f40b949bf80ca4b124dec27d0fa20fe40f992ef237d26ee08e8030937309e4129822d136f0384073821a936b07cc4ff49adaac6134cb744001800200340b748ab91561172272c14909c926ae2d985fd0bf6020401849a9879a07fa185c85d061521964328948861719b418549a78f860bfc375955c934b02fcb0e49a38f4e1e6439a49a184da023c98c8b8a8bff17fcb64401f803e5d3a365c01f0d951d2600f8748933f007cb8f42b5803e0ad24cdc01f24c9266600f93ca90bf007c42f46f9803e1be24cbc01f26fd265600f96ec931f007c9e7498d803e58fa4bbc01f2c0924de00f93009113007c8f7481f803e543a404c01f28ad1cfe00f94588cff007ca2d4339803e0ce20bac01f02e918ae00f941682f7007c0bd45bf803e19fa2dec01f24f516e600f93ea8a6f007c96f4433803e48c220bc01f24fd0de600f925c8353007c0d4421b803e47020d7c01f035d00c600f80308413007c2df402b8ed2164a012d1e70ed22024406892312421b142ce91ce803b007404a81c505f20c8c20e802b053241aa00ec02b024200944f8801d038a025410483f70642289450d85b90e7a19a43dc83790a3a2832104c02b024200944f8801d1b2a02541ec81c505f20c944fa8209133626c43e695fb04d2104c4478893111621cc444885d28964c4c5068a090afe4a9cb8c821b0e8a144c3d9421b88fe284439f938f126e2852012c09507b207141f783f108660fac4d88a25142227d413495290aba5ebc40f81e71126222c41b888910ba086c9ac9313007a388200ec299053a27acae38a0d0056071417c8095004a007429b89950c5628842dc8417064625dc050841d011a3b0a20bc41713e21ba40cb802b012a0f640e2829d052e0a641048321133626c44fa875504ca079445987c32af6562c20a82db010e223c44986df1ff6401c46d94c30d3e1544ada45b9944200ac0e282f9012a0a6450d832513ce186c20e906c882f1ba40cb809507b2071417c85bd0b5616e42d983ef07e210cc1f589b1144a284419189f504ca54a43db932f2f5e14ecac58a17019e2824041900280570714157802b13d6265c4c7402b933200ac0e282af012a0f6414e82990a6e105c19089eb132e27d4315838d1442063c64080832b15105e0e2841705f2025419183f7144914de2de85ab0b7216cc4f589952bdd105e4cc875513360714157809507b20a740128299003a14dc1fa89eb12ee26c4ae389950c56099c506898d0142288404684170f6e182c8f2453793321d5429b899b812a082419083fc9333071415782f9012a0a7414b829913d6265c50d83252b8e265431583f5141a263451089e7136209943df861b1ffa4792315c29d05320e6cbcf42e385ae4672015c09505320a740e282af13d60be401585b3003a26544c689972f3e580c37182e306460fd407742e3812a28841ec82970b560a642d98139203a182c315957b05c5265e14c829d038a0abc4f595c7141a26544c68197012a0f6420e839b13ea2884137958b0dd20b64abc4995853a0a641cc92dc90df051c34f886e931f071417c829d053216cc14d898e932757ec308499184de4c8a4c7c38d2c06094c3cf83d69317095cbd0497fa6da14ba1bfc26b06fd25e62ac9252805f1bac01749758f7e56824b9c2712e8525c63a2877c92b3040c9b048aface23bc243bc7c92c71218e0ad8e26905b0e74b6347dd81865cba3bac7c9194111ee060940c876f007c17c81c525e50ec60cb882c871f1014ab8437f8f7611ea1bec2710ee9064e14a819286f70b6c91343798aee56f2003c5cf000d0c163e094388607099492242ff8f86036a17dd06105aa3b52104c2ff04120b8e19089f48413082404a83d925ce09ec51285550abe2844501818d2bd5082604a83d907f208249b689f5268a2852104c09507f214da0a6c5cd0ca902564eb801f029a0bec1718a030f9a02542de85ab0b7216cc92a96d3071e053410482fb06064e5c50a851712ee09d404a82970532409c4b990728607053410485b905c600ac24d96a1060607145018a091422230c9cb8a1485c70bec1718977060a09d404a8297053240a44b9907485f7262c17d8a1b060602540e2829d05320a6c4eb82af20be41941db837906f61efc51042fb829a08243e8894513d50b8e10493d9029902561718209029a4f64501837f053a0a6c0a692d313e20b8c0908209038a101c14b802b05324e5c50a85730f8a0df41d883af20ce437c80a82fb0b9e57cc7b3920d1dc6018c04a827125b2163450689012b8e388c4f5437d940616e410482e304f605341be829b052e403414c90610056483476a82d513ad0dfe104814d272e0b8c1bf80eb053a0a6c96981c5005616e44f88a1b1406285428b849b14125a844618a1086ff0dfc1718209029a00ac2dc8a1b0f9a145c50184c124aa127a1bfc209029a0b8c13d85b906fb128411a8233236a4f8c25342e385c6))) (q (q (ReplayFast.packedGroup 6 0x83e0ce87671ca505ae0ce8e530ece0674729816b036a1aba0b5c8ad0f5208f40ce8e530e5203e42ea843b1ca61adc27f84f102d6366c69e85a90426348c7f3830482d703e425085d5087e228c4128899114a011c215828f0af615c42be922b26b635046708cf31a2a05ac0a485090402081c10781050fee250438a88b4915b1ea40ce8e532e6603e42508d910ece1abc68581b51a8105ae679816b1a291ea60ce8e532e6638bc0ce8e530ece1ea470c84731a211ea627d823c833b08f427d88ad047a067412f857b0afe1cac29781b50f520d2450747a98b92067416b87a8915b22b411e48b5916a32ca50ac555165d283e6b982611b8527ce2bd857d0b62330c2ab855516dd1fe601f8fda8ecf077c357c57b0afe1ccc297423d8ff21abc11e97331c6d08f635787670ff208f44f9973309fa35324fad6f7001e5cc24f9d7331c1908f635787f9047a1da4b998e34847b03e4250823d0ba6565c44f892308761abc3fc87ed13e6248428149f39da65ccc6e247ed8ba65992357c23d0ece1fe407c84a10d5e1fb44f985d31242352c28195971da627d434f8d4282fb05f401849f58ba648d24f9c7f90ece3594490c57b0afe1ccc0eb852e8fdb1d9c3f68d6506b234623f6c23d0ece1abc3f685d501f212840239207113210b414787691b42358c2fa84f31cce1a742628e6509751fb671487691c491abe35784fd1ac51abe216828f0f361e8c3be857f0afa16042e784fd09de359469e8d570ed217d434e87ed0d5e336a3f6cd5701f212842998d4f1df634fc31d9214847b1d9c3fc825f1b12359c6c38d390b96055414889210fda35dc4fa842f108224cc669870b0af615fc11e852e8fdb36246c3876902aa172c07c84a10fda3aa46ba47ed92420a4450747678ff2097c07c84a10fda36246b38d870b960a443b489210ece27cc6bb8ea91aea283e21685f5242927ce6c487670522361c4fa89f28ecf1a7434f87671afd27d62fa97331ae927ce21789211b12172c42089332425248631c863b1aee3bec6b447ed8fda173c2e98e748fdb39843fc857b0afe1fb4399852f036a25323f6c0430fda366c6d08ed31b161a7c909893b109e0aa23f6c04302c61fe407c84a10af615fc2be89210a061fb4399852f05aa4d4c0da81df09da34240a089f09243010c3fc80f9094227cc3b489f524261b1c2ce870b0c621a1432a9667124127ee2bf857d1b8e255471e49f58086599c49d49f389de399a3fcc25f01f212847298d9913ea1fe416b89fb008639845078a150eb61db44f98a12942b283c6fc83431b99284e2bf857d1ba625547334a0f80860b5c152884b124615ec2bf82610d3e280e0da929d0d851fb607c84a10a063b4c74782a51c5238946e1884b0ed21a7c3f649fb84be394c4fa8d990ff20b5c4fd8d5506b21ea427e8df093f735541ec8a0309fa03e425089fb1d1e38a24fdc0f909423a3c71289f38546212c4248923123627a6362859d25091fe612f8d7c82ab1a6434e81551afd1ea607c84a11d1d1d9e7698d6a87a700a4276425f86be0d5c3fc89f30ece0d143d1825907a61e6c3c08251046222e4729825f18fe37e410a8b5b13d2116630c861d1669097e3d182590f361e04128876704621ea412f839511723664729857b0afa14ac22c92970f4609641e98df90f461e6c3c0821513d2364c4fd49e993d22dba501c76d1a3127ee3d1879b0f0215ec6f88e2916b208543b68b3716aa2d9416c87c92b7127ce399835d06be4a5c2bf857d0a064d4c276801b239927c68fc80451a8d1fe62bd857f074a0e8c297478b89da00a4a85453b88ee517a29ac2ad1b660b6467c43059b4e12ea11fd4a70d2d03e62bd89f301f2312a11ec5351a7103e64f987a30f3615f407c823d141e27c411f83050efa1adc3698a15198d0c164f9823d0aae2d0a11fce9115c908f64f9857d14061e8c3cd94e9047a27cc627423d847a27cc5cb423d8afa27cc11e8305140508f64f9823f01f208f413b857f0f8215f42c08c47188a312458386e9032e5b54561831f17f214ec91c423d93e6309207cc9f304a2096407c8183142608c41ec9345184903e611e878b01f208fc4f989fb0cda2d4c3fc831d16bd1fe691c889311fa513418f8aae847b1fe4509825104b2060c11883d913e615fc2c0852b268a32346458bb5190a324c30f87c10dd258dc11e8cec943704e40248ce30149285e64785551929284e1288259030608c420e8de294232f6c2aa8bd2940f008405247f981f227cc5a1453583ae35b207cc9f30afa03e211fc9f30afa08fc501857b189508fe11f84ff1d490c163d187f8847f27cc3d1879b04a20964503822f13f6283c5098a1116f2199c3e2877d0afa27cc5ba89f1141e15c435b86d316f61ba4182954b286214d411f935e942b09c4aa54a11940e28446aa4a139aaa09641288a07045e27cc2bd8b771423084c6984a0f93e615ec2be8a0d9412332c662855d16ed28265058b7d0aaa2dd2503c57b140e282450692771cb528365038a090afa27cc5014a0b8aae158c6644a098f461e6c278877c940f281c2be858124d238ea503ce4913e615f42998c48940731242aa8c5093f727cc2bd857d0b0232fc660855716e127de00b8ce293eb17142e48d8893e727cc72d84a91c7527ce2be858124d2396c25a8d3093e32dfc5b949ef8da64b5a4f5c55f12cd) (ReplayFast.packedGroup 6 0x16b417b4a578ede1db48d04a558e5218bc1d585f920092936399897f0c6126262e981c28f4b2e3c5ca8b99173624fc5c6402ba43a00aa26dc69d28f912269b991eb0bf218ba1e0c3c10042545c51e813d0272293434c84891fce1304a5f849e891328f409e83c1149a1a643ce87a50816102409c95170a3a13ec260877d2a4a136c4c48a55091234b252ac7a50f3a1df4206840f1c1237fc7028769147d26264c483fc89131e943ce877d081610342078409024212841ec94650912085c51f8b3f07ba2cf2244cdb51cda3604058848894a7151c5274a4d84ae17645288a4d0f3e17e43d88a1294a31a4cb044a4d84ae29343ca86950f6218c2526c257147a04e41e080212a2e15c452684c1149f191424f4a4d84ae15c42a384c0947b02a40ef8a3c94971dbc2c94a49879a0bd2523d4dd0ecd28f61e08073009e1764520862f0bf248b451e86930d2a02a401194dd2a4a1af427d84fd03b61d9c1b883cb0f45291687f90e90ede440a521d04b208e1dbc8144a418a5602a24f7c9ef082d28fe62f8c4318b2300449f8c12947b28cc0544a3b879a0bda51cc7490a75135e20584d70ae127d634e8d1e916f02cc24448438b9618e421785330d3a210c2d088b711a627d24e3c183138d28de06584c0946b411c1098f58892b12542a543c189f6013c05383c1146714ac31843c1809e029c0ef83c083f3158c2aa8b6883eb07e40fa80308783545c2c2804f146616cc0538189138e17e42fe85af245a0f041408321239a1a5409a837106ea218c131840b0f4a1df41fe43c184ba06848e686af06e20dd41e083409467013c053852b142528862ec971d009e2882518c0cb093928be3769618945b19fc09f4a2b849a4e1a514c40d034a098a513c271012650a2512c177030a0eda511c2810226098a510d7152d71232619b83eb1191287e273945c942717643174a0f8baa565a504c3b70631280e18696bc93f701ec03b82628cf3095493391b50cf213524f9c03d042647da4f0c13d04c527062ea92fa9243174498348b991ce4a6401348b5843e098a3c0c74707da1e02456c7c101b6477c5b148978dfa2ada428c73d07be5caa410c1030cce4c423fecc3f186a194c62140f989361264322854c80fb03e403e47fb81f24fa22ffc0f90bfd1fde07c89e08f6703e4a1047b181f221423d6c0f91bf51ea607c8d5a8f4703e48f6479b81f25892352c0f90d491e2e07c96ca85a703e4169476781f24c7a392c0f92de51bb607c94628d7b03e4a8c46af81f24a6a226c0f908991ab607c86ac82b303e40ac45b981f216e2355c0f9278d1a6607c92c88b2303e4960458181f248622bfc0f924f9105e07c84168afb03e4392457b81f248ca0a7c0f9029d15c607c87b284c703e4131453b81f21aacaa8453581f201f42354509970a282226dc0f92d7a044ca6580cd053604fc131804f2592086c05344cb89b61bb42864309855e0c2206bc21101ad1226908803f294510fe2fa8840860b09c437492f684bf211c3f3946884b310741d5425180720b546d5423d8ba24bea107c02905e903e672780f91bc506760228d47112d05ce2fe862c82d70ebc3fd4155a38a127a07cc16b01f20554309807303be36dc262415582d60ab40ce8e531a0605cc07c87a30f3615f40aa84fd09de344423a820f09721df47308e491c76396c29987691969083e3d1879b04a2096429d415582d60ab40ce8e531a0605cc107823d0b8e055468e830502c6097c2818ed319fd0c160b58173033a394c1568d03041e08f40aa8d1d01f212842e3843f113e248c6aa88b909e633e468a971706b234120aac0f90942067472985c7087e226c3f3889f124616440b581730af615fc1828d551172075c297870b284e36240aa86bd0eda0d646b74305807605ac1568e531a06019407c84a10b8e10fc451884f113210b43d1879b0afe094412c857d02c6140c26c8ed3060a38ac6b584890a121f840a084ed0d3216d426585350a7708bc3be89f28a6b369c4fd8639142514263d1879b0af615f452e8a610aaa1df45334489815a12244fd80bb01663694692923d0b4a0542244cdd50afa160477d849f1b4a284c2d2950d247a3492182c1631ca605ac1568d0301f212842e3843f113222946e8803b00ca10b42c882990f5a1e8c3cd857f04a209642be8295028e1f8412f830510821a64276801b00461df44f98231138e1a5c58d4305815a15f42c086350912127c720425f81f2128421f889f1246228c412869f11ce1b14100875513e508f60ce8e5302d60ab4681820f02e615ec2bf8e291a121714032823d1ae622e41a280371b860a540a3869f04be206c4998a0302dd097e21685910afa160445287e1108224b405686350912127c708423d9ca60b6c01c85910af615fc15393b3109a1c2c3ff92230a5d083e23a84711a1106760b5817301f215fc2be85810e66248497093531fce17643c5850282e70ab43d887a30f362704ac8817282d715ec2bf823d02d61cac53b416b82d6097c67c8d67047a03e4250857b0afe13fc27d84f10e5614bc69c8d731afe06d40228149033a394c29a853a833b35cc2158d6719f2018c14880f9094215f42c097331aea11cc22088990fc23f9c056950a82d708f40ce8e532e661ea40b5820f09fe13ec27886af1a96363c7068d091c3a06d4021814905aa53543fe88211c15)) (q (ReplayFast.packedGroup 6 0x297e036813f0a6a5d2c7838d8e877f272c19083bf0756297c0278d0916af34fc68543bf877e55cc09c813d06420c7c3e98a5f009e358c05392a707821a5c6a186430d32364c6508b569b2707cc5abc4990981297e1df8a0d8272131224cc69724d652ca1dfc9cb06421264a8b804f1a7e0efc68583aa877f04f424c95171a86013c05386991ac64a9c69f808306420c7c293851d141a0efcab78a3f14be302caef8991185928361cd8b56893355cc09a8139027a0c8418f8d9307fa0d0c2058da1075625fc0d895c707864dc4ab1967f19424a9c34b84990fb2129c506968c9b430c846c983fd13960e6c6cf851d0fa60c841fe840b2d1e55cc09a8139027a020c54081fd1b224a9c24c84a71b15367e3e986930e42135a6c9c135027204f4190831f1b260eac1a1840d12fe06c4ae382632ac619e49b68d9b894e366661293451895364e28e839b0fa61ccc6c892a70642020c18f83ef0a4e2d5e51f8b5714be1eec60593929b23320c34b4d8f894e30d25abcbfd18a619b46c7430b95d2153c1858c2d184e3094a278c2a8617104c5ab888b17fa0c2c6294d8f98da30b45fe8b9f18b6303460d87bd055e5752182cc2d185230c41828b029b172c1c6238197160e2644612439584b60e546404d899dee0b648384d8783a659ca2d8c4751d6907e62d881f916de155c65a4a61859e00845304d81979a2f242b18b2a9aff0a2409f41f5814e07d4537499f933e152a6bed02d1dfe0b6c8984d77812a2234118439581c2039c1ca4d658abe35924d2c9a514fd35d61e58d7382b60d021cac40d035200c4131815b072928c64cf8a309adf038c376cc8125c9142e157850a82f703ac13d9261190201b409f86ed02f52dfe0368b7e9adb06544c84c7f80da49849398c7e95031a645404d6b855e4c4a3d4c7a90cfd35a64b38bbf16521f049984c79802e31e403e4ca78ab6155c653498d931a32026b3c2cf002e31e44fd41ad881a005c0d68c79071a1bb46594d658aca2cc263cd56100d926964d2806c98ef2f0c63c8c769ac7013cb844d5ba65a14ba6acd69121fd355e0cb958a9aab19dcb3f4d4f9a4628a26a6cd4d1a9e0b648388fad20ca54ec83e4d4fa23244dc868953b1fa535367828ef71d2a54ec76f4d4b8da639ba6a3c7cd1a8b1a5c3d087828f1749ac3c54d438f3a1ebc34b47878bda1e1c6df4d418c860084a404d3f8f2e53ea69ec017004247f41554d398b4616b4b0b82aa9a6b0abca37446f8b5a11ba698c337072934b6282929c9a4b53c48ce491385b2244a685ce331a15348e04e873f1a3b07d41fe4d198982113a68bc4b9294d32861fe8343194134563bc83fc9a2317343b496969a1755cc0d48b6a98f30abc63c4d0987820cc45104705881a082438286ad2c05341691c8e1511092f3e5d9887517910c26240830897572fac9a28bc0974f2eac5e78ba7127e2f42681cbd5268a2ed2539c07d14e6098a664c70703620e4c1a295c6963f446c7818477226911a62338469163b168ca704b159992024c58f8b1d26922c5267dc2cd19f60b2a67fc46708d233ee2d194c699f313f41ba4cf597aa21d45da4cf386960d5c1c84ced879a262a674c5f90e11338e9a28a1699c31f343bf46a58d4a1ab41b94cdb8d620db2664cc8510ea329a663d61107f93316064955a85a74b3cb6182d284bb093c12e81e087af0f5c1fe4cc381920bd2660c5fd13f62a2a65fc62509ae105c1fe40e98f7e1c5a071c0e901c6263a65dc5d10baa594482e42d38bfa0b4a4d2c051134932ce19b83fc947328e42b8417b821e05ea3d4c34306b20582381c40b0ae215ec38143c387861ea21ebc34307ad05660ac84ec933703844cd4c7d8c8e31f2658c15f0a0532863a8957e991f1e6c07b41b3804206ca63fc07d08dd31f61e282f0912f1f5c44b4c5f80fa11b25c2c9fb05952dfe13d822e96fb1d14b5884a681f303e42534b75a9760934af285ad05a52dce0738a8a96d70e4c1a1839496cb4cfc91e83ef15d52d8e2b192a896bf0e649bb4b5d8b220b425adc3850ae11c0e3a582088dff1bfc381820896b3014caa249838abe260a5abc50925cd2c2e2d68b0a96ab50742644b539dd6440423a90f68e0b1c143808208966b267c2a74b2f85ea16d41a04b258c8a15c20ddc1bb2ad52c863ea858e961716d43844aeb8b4a4bd20d9c02903650f0e1e1826295cb1c8c398857095c736c42d2923c944b093412d8a2503c12ade3d1836e954709e41164aa18082076254fd115224e11c488e4a9d964205c254dd1792aa63c442388f1c95333bf454c912694ff071c0e88262805b00b453f9110953311d488e4a97a3b25ba47834a958cbe129a21cc2370f3e10e2549c0ad05711e3e060878f05dd2a3e05f80ee951b1f2c3bf4a8b85a226640d48262951314743784a8784aa09341184a858f3e1e5439a4a8381821924955945d093d2a060d9826294ff447c23b8ef894fb1b3c1ba4a7ba23a3bf423991148df31be420b4a7984361eca53bc5c91bb651a253ac0370eb529ce28a846883b3171ca9b41c983b207243cd4a718392098a489c0630bda244a537c1cb03b6098a536c79b01e529ae4cc826282a7054c0184a69827604cc1314a6780de56fa532c25504b60582531c3790ef929863a48a4e94bf2bfc57e8b05161224fc5854a5d909a00f4411880b2a69296e69a881a94b3) (q (ReplayFast.packedGroup 6 0x4dc404e809f071a28a49b9873f14621b8c2538c25189e23a45a1438d863e04e430583212d362fe46128c4f0d9a302211cc395035a07f4190831f04721b6c206838d0bfa359c144813b2d362c54775438d863e0c840fe81ad072a08e41c686dba5621ebc2ed96608473020c09c93712d361b6c11c49998b9a5a5432c498da1ea488480f438dacc248fc1a58c81071925fe91f84c48f5f08e4b4d923d2cc10e560d681fd13960c8418f87a913260e545c98ba3172a1ebc4bf899902f62e6c45988c315d905eeae5817b07f91ebe0d6839517461ea44c981fd06420c7c4bf89990f5e2bb414081a529c91ebe0d68321072a2e8c5ca8b9311661ebc28d8b9a92ff2e54b2d8b930f862e544e58083027a04d44bf8aed270657740c78591aac65d621cac7a9132606b40fe89cb072a16444cc898d11860c7c94b901d2ac64db429787072bb116461ca899303fa272c190859126da596c6118c43187a4cbc0bd8b408b230e549b6832113961ea44c9813d026a25fc0fe81ad0a5e5674ae58e3327920ff21cac7a9132610340fe8321063e0e5494b8999203a558cb56859116a608fa4ccc9cb064204f409a804f12fe2d5a1cac99303fa0c841ca936d127f596c61a8c43187a157c84a43958f52264c0fe89cb06420c7c041813d027204d44bf893f0fb20e54ace967f0d2d25fe04f8d4e927f04d409c813d0f52264c20681ad03fa0c8418f852f2b3a572c0d8956307fa098c95395dd1b4230d22c8c31f05121f642c88d66918706246b7488da03a2d8240fcbff2626315a3d7cb9f172e598c2af8561174a0fec59347a9835a0c8418f936d0f39142e6118c071ada2c121cad69b1b150c264cc8d1c84732fe46128c4f181234d458341ad83fa272c190831f0fa6142c34986270c4a08e420687250dfa1c1442f9603197e19141a69719035a0f040bd827b061106b6bc4827b0dfa10344e587a91ace10dc0d683948f53020c09c936f094e47ac36dd59d1b1508e628589cb04721b5636a885f1cdd10a6a52920884734db428586930fa6272c190871f09ae0ff411c89cb0c4a1474075817b296a131495383c084731474190850b0fa61a4c4e5871f09ae0ff4295827b0a16063411c95170613529c9ae42398a16063413d87d30d26272c38f84d70e4e189431381fd06420c7c11c86db254e0c243a4935d08521ec236dc46d18fe31e4214c0cf292e31d211cc2010d260c7ca9295732d1e0dc417787a318ea08e472b84291b59142e0fe83d793961f4c34b86710ce61b2c4d1430986124d145fa8c15184e30ac4618c24845f1f3434b86db0a1507f69b6822f03fa0e641eb860b06420c7c06f8c2d17fa2e7c6068c6b0d9b0abc4d3453b855a0b341dfcd950b2107f6190835b03fa1f3418f95fb068608bc1d5840d0d2e0efc9c789710a5e06c438395c70d5e558c9b492a72bb215ea1dfc1fd2bf61f34190822f07561a5c2068343077e0c7c29d81b10e0e571c357956326d24db495395d92c322df45838c252aae312a29dc7cd149a1a5a285c6cd0a6d112e09c8d0909890f5e4c981fc877f0fec0fe423f98464d1461e422f83fa1cac39996ad1cdd07f61178529045e147c117823f06b20d5c190835b074e0e644e583fd08161ebc0e681fd05020c7c1eb8cfb0a1628fc22580cf14d2078c1df9437185a2d2cbd78c60877f0efc6168b4b0f7a4f4a225c06d027e1314277844b0f51142e1408321063e0454b8c92a70cea49d49d684b908a2558c06781e30a06136429d8695103e2ff45cf8c0d0a16316a40fc81f286e2d446398db918cd207e7658d6883fb0c841fe851f06420c7c40f840b05025c649539275275a31e423681fd0b5a493240fc0df187a2ff46068c5b127e314a3d7c281026a027c6918a70847f08bc4e5823f03be05ea1dfd2e7077d1e7606f8c3d185a2ff45cf8c0d18d60abc30f89a681bf21d46028c2318622e4c06f8bf48a9f088c534423f845e075c0e681df05020d5c9ae80cf044629a463a879d0f5e08fa1dfcc291b263012184cc4b17fa2e7c6068c5306123182185c5ff18bd08be9b6832106160ff4205822f077e272c18f854f0756263429787072cba287cab18cfb254e576478386af26d215ee25d8021149d153e28e8321139608bc18583fd1b3e0d0c1ad8357077e0c7cb8683d719f65c2cb1595a91e0e13bc40f43d787fa32840fe87512d7a153a185c22f077e272c0bd422fa6da08ba164cc4318462d04bd78c3a845f0efc185822f06420eac18f852f0e0e59740d89563254e574caec8cfb1e0e3f9c9b484972c32129c164422f86420c2c1ac83ab077e25fc383822f2cb90b26b468ce3189508be18f897f036209ec20689cb1ace0b244468a69045d0c2e1df830b0af60f5a67dc1f921290f5e18f8321073633ec4e583fd1b3e4a5c9b683d698ef10bca234a5f9606024c5c9457b86160efc399827b252e1f4c190831f0d2e350c3398d670a4e0f5e9ed8f648617272c1908d8f07fa367c1cd83570fa60efc18f869724d619cc300830b2c3211ac7838c43172a30d45a085651d950c2e4e583211b1e0ff46cf87d30d2e19ccb56926b0e4615ec205839b077e0c7c0368a5f07ae0a2417096bd1a820c2c2538f0718ed363e1df87331b1d368693384a69b272fd449f8c269b1f09ec3e9831f0d2e49ac6a186710ce6359c52f8357044614d478393db1729) (ReplayFast.packedGroup 6 0x2c0c28e95e1185103c69b680f083f3187c88040f182ee0f646a383210d9a2ba429f810b02ee0c7c2bd86db047207f420d8967111e222c4a0885d0da203c438381b12b3a558caec95d32cb607e2368c32102160c7c9539563203a4a5cb2d893f267233ea366c17707b2351c11946c990ea2c3229fc10b02ee272c190847904662ba428e81fd8d961b6c91c889311fa07f40498c43248e2d0223cc7d31a7e1cd436486d10a6e1a5a119c177046609ec43a8c3d18da024c3de83dd1a0e306c0b185ee84670f6458686cd12ce07c4a328232860b0c846148b03185a09c4618831f17ea5a6418288f9184e236c95384512b69102e0bb83d91a8d0c165818c29032e30b41388c312d320c1447c88f5105221740e082d92625078e15682af2b3a3012078c1e301e2300462c8d6b182503c61f0876d01e22cea119cb130abe2c1a0f1cbff18220abc40f410ba6da0c84085840b1862308c30f8b0301260eac2068c2d0f8209c48f28c290e0e06c40f18711167d078e1908c2d1862308c0bb83d903c6064423c41e384f606fe53482328323024c138861f0f8247940f181f3185615549d3931b11f223d4372882910a625044719433037e0b7c38a853f0322530447f471188f20c0e18f832117ea2c0c618817706060f7c47a8c1510ba34c4156956326264a9c6134479932630ca205c40b0a3611e2366cb1307ba2c0223cc10b0642102c0bb831f0d9a264c574857b0d96106c44788b1047211e44b386dbabae31b223cc3ab03621c1c23c95d32bb23c1c0fc4479875606c438384512ac61444ae38d31068e0d2458b8c1f0a06024c30f843b08f108e6365857b010604f409c8d070472259c10a8b4f16a22d0430f876d2c791b364c9827b02ee06342f788752be108e6586823918d9102e9b6840a8af71f0c3de8c728817042c43a831f18d62ff45868c5b08161f0c13786e90836223c44588db12822174ada8dc108a24c4c9538c52881731ac586871118b507f691c888f1052259c3e48d0703fa50ca085c10b0642102c2938c2c82171474085423987c21ef41ee8b4b1a0e15ec60d410b84724a9c205831f0a4e30f4586809302151b2e58983e115c1042e61e8bfd161a316c629826f021508e628e82388af7058ca11454190ba4c4a292c27b01d604fa205c51d0642102c11c92a710ea308c52f8c290a82309a266cc4307c22d0211cc7d31a8608e2205c321063e020c2bd92a710ea308c5818bf51852309c138810b832e042c0e084cd104d08e6b56878a83fb065c10a8b46831f10346ca82af181905de205832103fa2e4c0c7860b0a4a2e8c3e186cd111e25040bb87170dd22e6c9a28523173d05de0fe8321172614945d186cd1116217411c887b111e25043e1818f0c1605dc1d596dd081a2e6c38b81b10e0e571c3c68d31065a0d1c5c883b903c60794534953c8a4b1ccc0c7c1fd031e2e8c365832103fa0e869a48b92831f1b6c1d081fd0a5a2e7c1908b93171e4cf444788db031e05dc5ca8a9908a24de42928b9a8db70c840fe8b9315da1b6c5d187c30d960c840fe8b9304de104c44988fd2ad51b6e0fe8aed0db61cde2938b9e8db70c840fe955717251b2e9b68b9e831f102c0ef8083064207f45c98aed031e26440cb93450c2f2e6c2908b9e831f07f41908b9315da09bc209888b10ba08e443d817717460eac3e1958b2bc6063c1208b9b0e0e571c698832d06922e441dc87370e7a33845d2444b9d5a4e2477b41fd83fa102e0bb90e883fb07f41cc840b064207f418f85290f3907f6365840b02ee0c8418f81fd08960ab4ab192e1254e176453d86da8897102c0fe832102ee4db41d5840d0a5e1d4cae383310a220d1c1a4850283fb102c19083ab0d9605dc0fe8ec5252e0d74664834506be595461c844b18462c1437481970f861054abd8991111e362430b82d910e641f47d690650d3e37ca366c7c308291b2e205817706420c7c36593710d9a33940ef83ab26da1d4e7f393530a5e574c38381b12d561abc69887528d9b1b2c2058fe726a60c7c9b88135027a0c84aa685fb2e425c6467281df2aea144c13183ab2ae65a3c3578d310a8e1d4c28b81fe8d97102c0bb8321063e1b2c95381df07561ea436683452df234fcab747a9855a184c54f86db9882308c5fb8c370f864c4c93184148d9b05dcb4046cb82ee0c7cab180752df25a02205c3a7081515ee3e98d9088171ccc205450b987a310c61d85552129102e385817708161cac22581fd82ee0c8418f82ad2ac64a9c54c81fc88973b1422592972ca9112e762929706ba0d146a6440b8736020c3e9817706420c7ca39850b0d2e320c54f92972d010e5634b86710ce61b2a11cc31f04722e321c6c875173d07f66118bf7160a30dc137931324c6104a0d6c9a30d2d05de0bb81fd035a0e543058ba306422e4c3e1831f171a1054447888b12822174b6e8b9b01b62e3cace8239855a558c98992a7173107d625384bf172d05de1ca81ad03fa05dc94b8d0902f71764970966082ef07d40bb81ad072a07f44e587a91186103434a89cb06420c7c6ad959d0e0e27940bd956326d21abc4b892a70af507d60bb81ad08960e520c2c40b03e905de1ca81fd13960c7c11c8281071a1b3436d840d2d8606140bb867f13491b6e95896608d9b48fc1b186ec871b08e414081ad072a3f9c30581fd13960c8418f8139026a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x184c3cc84c10352239418c8609257908ce369878483a70e6c054813d026a5a3cab986d904661f2c45481d307e225c40ff851d1501074eb4780a9026a04f406f8325046657ec37d88a90f961b64ab9968906e616e40e9831912e226a411b42338db202a406f8325026a55cc11983590a1646ec58c8a988a1708cc1a1835907b202a409a851d0e461b6429380df064a55ccb448083283a1604277861315321e8435a85bf0892589c2a486c9105e142a2c0c0830152147411980df064a50741ec85270cf61b2441782ca846702a409e81352d1e147454087310db2037c19295730b0208cc58c92b7153108ce054851d0a4e037c192813901065074b1d86c90596302c119882e8b03074c2c087a906e508ce119877527252a6654c8ae497372c64bab80a901be0c9409a95732a725ba42d68d312d6d2c66b4f96868cf70d641cd80a901be0c9409e81350272508c58c91bb2c8e55cca9c942d0cf52c6605480df064a55cca0e867b281a0c44572467b815204d409c80df2ae6020c33d84c5127f126c253893e8df71f2c3a087a30b0215c418c86fb078e2a0249bccad19562c646428ca3126e32b464283e116cd2e26644861b190d2df68aa922120a52de6a1d8be895d32ba423642e385c642325bac0491b4628225b5c4c512ca1d4a1eec3dd17612d868a49389208d2d7e0418d8a96af174c8d8467b8b5a4b0c33d4b259f5e3fb416b8fa4952b2a541954b1d81be0c9258bc15708652c5658a8f7f042a3d2a58ac21704223f624bec97d24112ba694a85fe953314fc18c4a95a6d60c8a538c7970e0e356a526c8b9160e31146279161188d28fe3bc86bc946308a4111826282b70114982415782ae056a4d5c4bb09aa5d4a45bc8b71355288e5ca8c410c3630fa45cc8b9199a2f5c30c8bd89443190424e4a1fa066201c7ac47d18f961cd20fec7d103f919063208b24941759fcb8a4a07a52608224f2d75b203526e66b1849492fb011c4be48b78c3e22dc64f49ab916e2ef2266c4cd1845269e8928f8d04223faa4d2d7231cc5265e5e68baf179221445954993aae638cc365499186ea32cc1b8453f8c8e503429f82f492fb00fc0218f4a8d931b24581482f981626446028c2f184e20bc614493f960e313460495bb18951d7e137875e926f1edcaf148e991d22c9a22cc4591712187c59948e9973e2e9417f8b90918724dc26a48b9978632ac30d8ca8916f187430c8bbe9117092c5b5486599a2324c1f08b7a90c72de466783e11921207e69882f489af1f4c26b479d89661e7215ac09505690c5e18b8b748fef011445c474b8ac2282a19fc74b067d125651083c083f707ec24a47af881e288a3c0c7d10f011ea63588d74877f0ab41df479d8c765e520f4c29303d11e2e3df931c833f10140cf478385b255f219cd5f906711d4e625887518491ca6a9086208e2f313c6258ac3188e09d4b1b471389422a52388d03722051c0e9fd9016818b03143fb46ff86e2218c1ba46e38032281a36dc3912bf206a2368c7e129cd1b362d68021059d1b2eafc89968aff440c87884af21fd13a62fc85fb0a5e06bc28c84e91355056e0ad8262867f0cfc1e8457d84d258ccabc86e91759150665883728a7f0f241b945178b6a191c67485708817568c28143db895a22da1bfc85f19c10c860d7851101010c7e795914908ee465a182c6ff0ae10c0e42f857e85ff0f7c1bf42cb9682310c61e932f18450abe83a902905aa3bf2119c6db1859078e1668b1d0595063e61e8875184506061b883f1068105fe381834082ef27ec167410b8ed63cc2078c6cb1605037e9b680df173e0c8443a8b9281bf03c4294810b0642037c619817707b25aaa06fc321021605fc0788177063e30b4140818101be06248ed418187b2272c09a809d013e1c4c0c294b1167d042e11986950d26182c0bf80f1050205dc1ec89cb06420c7c08581e30a2e060438991db10ea2ff46358c0d031e314a0f1c1e304ee14fa119c40b0215078e61e9641169631ac22682690f86187c3719576831f0abc17f88652625042e0bf80f102ee15ec0c786db037e09dc20d8967111e2504266861f05fe1c5438b876d0dc62d446098b5f07b6042a0c7c0f1050205dc1ec89cb063e06044dc887517fa31b40c783dd183607c45349422837f2d3c1f08c7283230f6c699417f8a5603c2085c337184103c69b6817707b20c8411980f12d5630ca078c321046630b458180f102ee272c0bf8b3f0ac60f7c60a8c230216367c1d583050e0e06c4181417f864208cc6118a5f185a09ec3dd8b0304e20c7c5fa80f10c1605dc1ec817f186206445f991e5180a30a420681b1037d05fe3dd8271063e0c845fa817f184e1ccc0f1417f8f76182c953845102fd14fe1ec87830f0a1d1c35b963d183d0da642f872719c108ce11980f102ee0f64349860b13960da4364826f10ea31acb1e84798d6e1e121b4c85f19c208e63948ddf0af908ce0bb823310ea1b6a0fec7450ae107e643a8c6a81e34db4078410b84e20c7c1908bf502ee0f643dd924707be078c47c8c15184e20a495395112ac6386c60240f1864203c4611810b139607f423c81f9186107f619080f1160630b41388c2314be0c7c5fa810b02ee30cc3dd81e3184e4a9c0fe956318622fcc4be8c052b3a30a20f1c27106d255ac61488f503c615020fec0f1064230cc6168c2314be) (ReplayFast.packedGroup 6 0x74a05bc0b70a4e00ca145c6df243d02de01980b705e20a2c9eb851b01be03d44b28bd9176a2bc45e188b317a10a2e262923f006602dc3ec84c509764f5c06f86931fce163c127824d139604240e9870505150bc601993d70ea60bc47f380b701be1a140e996610bb6473431780190bf6507424d91032e7616da3a9c2f101be03d2178c0330fb21a4c7f380b701be272c262858f049a093c91f82f10212074c382c31908f605f41cac6bd2b210bc601987d90b1e093425d84c5016e037c349828ba47e030c9fa81d305e20dd418c941d09e22a0a0d6c8bb240902de01987d90516163a019c033016e1f4c0d68033016e1f4c4e583948e071a742a846b1992a21d466546aba216443c3b69108888f492c5fd812e882f2d041ef8c1684571eec99540b780661c7c34987d3139608dc2b880b703a608acbcf84370d5a094c125825b132a191c355422b816e00cc115969b098a1d4a115c71f0c4e272c3498625046e105c26b87d30e4e15c422383fd247e08ac65883708d232acc5e48bcd04ea4e9a223c447239a015c00d8ab6888f336c57240b780661a4c4e5871f0fa608dc18e86270c4a1c9c34280b70c0a10dc382824b2aea18d432084270e220d2c2239103203259849fd44478e221a1438141b38c762c6205bc0330c4e037c4e586250d261f4c38f82370ae21d2420b96e1016e5a6c262973b18963144a1b8eee816f5b8434987d30e3e08dc2b880df1396135c393923f01ea147405b841f088e1ac41b88cfd03661e6a223c0df01ea08dc4e5871f0fa6265432084ba816f02dc572414d829a111a2dbcee71cfa1fcc77444339a7211aa083d65b220243c48358eeb0b8e041c4af433d957e21d456343218c761a42019c03317e600ccb56852f1002037c4e5875d00a62ff40e98a950cee1f34190836316ca0c64a3f8502864320040e98677247a169c2d2875d0a5e567401985b7031a0dbc1908a8706310c860c680531396030417a92f1067a140c190843297fb200406f87db1cd65c3c360c6c101e900ce4008fe70bb6272c9a98209247e5a6c8e68033098a440c5fe909d1a720c743a94bfd81be1a1431d973b0d223b9a5f9c6852cb65a6c5f9480190020e86b3083a090030c7406f966110012fd6900844287bb2ed45ed941f07b92fceb2f910121e241acba48f6c97af1f04a794bb189d6544a5d7d3992471223627984f106e916de06f888d267e5c3c08b831883b3110c2db81d8816f1b3c1b684c50d5a033c05b414da40205325cdc63b21390e361c68b9296d733d432f8710942b158c50a48a9acc222a20c0c18106e92d7e8798ee705b6405a58ed2b90c412c662e7947724111c0eb30870295cb0db4a6c83748057173c01582a480f301e4b934999a1f6440c25490fe931b529415247118e2243c2381c98d13321c0a54fc61d18dd2a665d08ba50ca62e5a540c4ad21f529c61f5949882ef0efc0bb4a4fa81a1af2526c1131afd0e4eb748392941b1f649b549a985061f6c21343a1973e0e845d149918cea037cb7e93f4927f0b0c0e949378c765cf2472c5fb18bd235673e8f7105b63d52454c9d5173e27645588865964e2e949d58b9090035cec5cf8aed156220045d18b8d2ada040497c486389aa04749b446cda13a4a0c7b6417d81824bd40be958c8c0708ac07a4393ab3a119ca6d86030725047e340811f06310bc608485fb256618bcb7e85d727ea0dd2177c30d0f96074c46482f10d9a0bba417c31903a5207e25d80c3149d207618e89908f970c346b845ff8ae217fc384477583a60cac08983188e63580c9584723a83a0c9a04bc03b012d1bee01d80451d251b760ab834080fb07fc03e46c7818203da360c0c3097505f6028817c8b2b1b1c2ca86c08d6b20740b6467b8bb64b6a335c31d2ac519168808eeb05b6406a321d2ff02064c5a309c0c10c130c4432145e39d0e408211bc409046d16fe334934a8b7317ec316450b850e1f5c213432583520d1467585a503a601348e6929706ae020cb89941d064a0eac05480df0272142cab996ff1c66126cab78cc9094e1b74b1d8937153e219443187bf149905660ac85028a1706a4273d297141a02a2192c1a92e2633ac2d2804d239a4a5c398839b064a149c54a813903a64daca0e80832ae624fa192c1a9009a47343988a95027206a4191d297098906a60d48237881e074e58e83228353074c1d580a9027a04d4b47957303521b7c9ef852f0e0e06c4131823706b20fec1f8965d03fe184c2738502846f0eac054813d27be14bc0d887072bf61b7c06f8325026a361c11b866b06322e6c231d2ab09a506a60e983ab015204e40d484630e0e146cb2e861316d5118e1ec80a9027214bc28584c508c516064a089748a175a24054804f1a161e5c996446396be02a409c89648353074c1d580a901be18c4192813d026a5a240d487070362146c13187df046e358c58c92b7173615c435284d308c619142f18208846f146c1d581b10e0e02a409c968f2ae6574c9cd963b03fe361c69841a983a60eac05480df064a04d409c95730a5e4cb43da87970f2a1e640d4941d09a6358ca5a86f1098a16b418c849d27c20bd20d4c0a9027258ec1d580df064a04d4ab996890106235411b850b009e184c22781a90632169440f450b92ca293449b4237875602a406f8631026a04e4ab99689098a56a45388d5b009e)) (q (ReplayFast.packedGroup 6 0x14ac27e84ef0c622e243228954853b0a0409f8c8102c313f40f0413f82c204e40b0809f050204fc0c1809d053a52ac2d589c4856b08dc131429d8502060c15a89c7038a107417c81d282c304fc0c182810f9603ac0b0829d136e47a42d381330f660d0c11881ed07320d02111c41d03a5058609f87cb01d6060c27d81cd09de47a415985ab06e6039c11181610cfe288611b8a308f9704fc3d7c18316fd119e03f84672c5616b417a8a648e9b17242e285c320b9192eb0c899e83af08dc647416b8c7605aa09fc1d7027d0cfea2e92ab05ea1d342a442c7944221d45b2413f81be5b6c1cc83a309de077c0e6852b0a52147c27d9297175a0dcc5db93db29a6025414081d30f960c5408987af027e055c3d480bf00aa547c018854901ee192c16381ff08920cfc1044bb781be2e545cf952310ea2edc5df88b72c6d2eb694b84ef0a5614a428f84fb07b2037cb6d8399074606d42be8b8914424d145b24b89a33e4644824894d1fd915f61ec80df0af92de61408b5796ae04fa5b2c8b7171128864428a211815221630f861b196d15f65ca88850afa326cb414b578226074a442cb950afa548c9a288b7110a2efa2becbe916622eec5f386190af900962e5802492c721d45bc495597461c645ca46b3854a594c5ab456f842615ba24ac5d9092913ae35984ea9013288c38c8b6508b113ae14e8955050213ac4b18808892b16e424a4b0b986a30ec2ac8c429443187465c48858b1a58dc47c8bad128222120f7c1ef236a2c2c5104acf8dd62b3a5a1cba50ac62e7a2aacb9d173e15545d2437986f20562502c26d0dad28066288b43158628045028c192756312a0cfc19f168522a6454902298ff3ef47db89dd1fe131e67c88fef042244a2632d0af01623e0a624c2d92101311e4ee8ed098133d0c2578f3c894b12bc2528fe496cb31ac2ab8c64942f285c2af8b6487a70f4c24e4261a1a640cc83f914b04c23f5a4e0d04921ba27047f6419f98123124627819f188d318677e82111d05307e60f8502970f3e5c74282db1eb52e0e7f59197208e422413090da96cb285c2a98c988e9735945b28b368a131d2c2848b77170e15645c1412784e651540934b658ac22faa532c31914ca2822063c0c711851ffe15385c9276100363ff800d01350b4e9b882d2945f28bc4fb48438952210a53bc47114ed1d2e3a58b6483fb10240fe4c5f83be5c4a18bc255062d294e0658a5282a70a740a944e98b6613a25b9c27b16e5316e14c8cc095170a6454540f9894203e252ac5d714a922ae21688aa843310ac10c4c5984f635da530c29914c10b4e12e82d294ef0b6c53b4c2b895e3442614c6630cca2102613cc1b042e08547a44c219d060b6c7c749a78c1215c221ac435134d307e11881ed03e613b260dcfc321d6084c7b44c17a0364e248784c1581aa2e5a608c1070ae11c062d787012c05302e66f8875193d0c163cb830497ff0104a814bfda08e466c7c697a5231d2fee8268e5d229d2d96b148b6480d33a0c0348f288cfb11d48b244d1a3b2134433e846c97eb01cc2c24ae589a6558c5724bf388b215943f94b1d963a00f40218f58963b3e9401f8f4c886b2c7421a4befa22e5e6c81649bb937613525e8c69f295e0a8a5b5c82502d92d96665855b19b92c7610a82171e99020604080308d6b1ad404d45418a82490c4bf428584e20a1258cd3f129512ba601d80451d152b9626884cf023a59aa55bc6190d1655240744ab39e820b5484b4a8385b60b5c7674a4f8f564a52524c2d71d19291675a8e5d1e15119629784f308ca14624ddc119137528fe79882d5211d26568cf914f08ee3cc23d1c1570f4525fe67b837292631e5cbc948e5a06641fc16a8f0a91530b54838483f8bda33ba417c2111f2d1d0e3a1809890030b6c77e47f397de2fb23d5c1f30a951d4ea6982cd170a1ea41df471782ba59ea389cebd20b60b6480346d7880e1b5a382c88707d106a61d283a703511ac60208f58860b1e7c3d387ab0609197ea0e91bb023d16de1cc83970649145e30d915289af2fd432c43c99e3e24c48a0847522b5083e0648a48820f191c1e4820f0f4500ce083852b00650e5634984d686f320fc32f9242829b018c2f68b1c80fb2ba4010802300f9041e0a6965f0d0a041a1a8ca3f2b21069e1bc877e8103086c040414d806614a40a6417daaca164a0a6c693006605340be81a7072a176c1a881d30c5e28ac1e285fb09aa1c4c127cc4f18964d2461241a782fa037c07a8033030600cc349824f247e05f40a681e1259e28ac12e81a711ca1354b308b6b105d05f61278033139616dc2628033049e1a4c4bf814d02fa074c1e2ca25063105f606f81090d2a1a4c4e5949b25a207848ed81a70a2e05f41e28704874336f44244395829a0e82127c693049a05340e98319006607447f38279049e1a5435883d9072a0f1438b85db239a18bc00c8a4e8e2f563495584bf1b350f16ac886bd078a34521cad23f25ea11ec1ca958c8d63093c7f381d1049a074c18c87052d360e842ed91cd0c5e006435e82f50e8e131452286b08e0b48fc97a837506d60f241ca45bd81da039410d414d829a00cc34a80df0a3e182cb5780f52d361c5a0a6c033254205322dbc1830b7a0782178c1c70f364fd20a6c03313520fac34a96af01be1a14262923f115102de3b4814c806700cc05b8a0d12a2) (ReplayFast.packedGroup 6 0x4bc03185ed0c7600d4058808f0c4624348e387e103d250440cc880e8f5f23ec40a808d274a492c3afcb390d022d1239fc0df155a1f04a79808d164d1bb603e8aad04ea2c9c30d86ec8e132ce4080812f01222d02376d6370a3e2d1a367c7c10f7631ca2c4c951173d06f61388589037914f64a88163072e14f224ac287092a28b229ec07d01be2bb45d08b8f173e065429e462b894e2e5a20bc4170ae1177e212932c8afb15f4b9080df0a3a18c22bec07d01be15f4ac789b90272182cb4d862b03a650742ef467fa81a269a315c0df00fa18c418d8c4d160e2e5c61a8bf912e617fe2938c4a8bbf01f406f8c45189a2c1c3af8c248b3f107419245978c760ba22bec13900fa26e42624545a29a450c25491488a8712bcbbc451981f613521dbd1c30255086e14d821b05e70bd417983b70f6514560ef83248037006c01180a4870b2dbc2068b66859b0e1416642858f820a12268c7690b2a375c8e944339a7a10ca249cb8f17462bb41428b9e88df145429744678b4a126a1ffc7c107fd016602c83cc88c719a4b0644178c8e0bca206c5650ab22da21ffc7c518dd0f6e3c89580879b1764227422d81d601b613d806d045909867c7904904c246721e3cf31233e11d48b5439d88ea3e1a1bcc51b19fd07e60fc8c3086130a3c2f588428223044408a846f2e950c16a588c32858f10b403287e4857f167c2cb865c853b0a4c42142978bda0afa140c1d3073a0b32131c2c704c62f3a07cccc30631032e06580f913150326064898b0c8e28ea131c8b7058e258a130c3db2301097631d809e83df186438a41cd8f460dc20e5c4630cbd0716ae18374833f32ec81c4185a2d23cbc692904a82b3067c625413f8196126a08fc7270c6103e62a3849c81cf03240ab83c7165d027618a8b5a812f0c1428c407d812e08dc09a807d14de272c39f409780fa027407080e70502060c28f813f012e0a5c4c782ab06ae0d7c2d38c1e812f14ac03e809d01c2039c14081830a3e04fc06f809703c2263c0d185b313ce00744e989de812f0274099813f019e01f40c18c750a5614a407080eb01ce147c0da80df039a563c3d68a310f6607cc62c805f07320e8c4bf81d309e20d2436f90350fbe07bc26984671e0e025c5e7409d8f5e01f604e8139031201f414091da80fb027409c807c81c727b4071915b0b964562071c5c30b8a457204fc5cb0cba48048fc409781be04841638a45012e452a03ec09f012a027409f828101be147c294852b031201f40718a2b04ba4b3c1ff96190c6203e4029875d055625dc1b785a30b4e56941bc834081f358641ff8a7d06d60dd41a0888d0dbe5174b73850909a229cc78387fd233101f629585290a3e027c04e80df039a5b6c1d1807d00a60d7c15585a30b4e1c2404e813f01be04cc11b8a690f0a1f7c07c8f07059503e60e9805305561694234811f2d3e33b497a407d839a0a0404e813f019e062463a879b0746037cb6d852b0a52147c04f813303a629a403e8f07053a1b7c165407d823e182414e84f10d9e1b7c19f87df00fa0f342ff409f8312027409c809f0a564b9407c809d027e037c1fb8159052e014c07186310556168caba8f070ffa440a0acc09f0a520a0428f80f9063614ac06f8631259e10245c2901d172a0fdc1f592e503460684515813f036a10847838b850c62536caba830b00fa13442d784930a860d0435b8997172e2e0c1308bf3095e4672087cf07172903e604e8139013e027414080df25ca4b3c0d180f9052e014c4bb80c1021e0aac2d195870ee9043e3d095fb198d03e604f852b0a520f6409f80df0c62596c3229658812f025c01d926c813f0274099809d0272062406f851f0a5618c41ab8529083a0d0c04f85bb27b615f204fc1d301be18c428f813f036a047c2be8f07058e27048a5409d8a8a03e404a809d04b6043c088862b026a4b9204ed67501f202540e5809d081a2224af6851f03aa04fc140809f0bbe056204fd67501f202741408a290a525aac184409dacea027c07c8095013a06142a281d5046e29bc0e28a7d1ae60daa0e2c5df19d60dbc2d38d72830f105c62140f981f2071409a8179846e29ba07cc1c5027e0a0413182370dda061c0bc81c709e629fc9d6810f0cfe03e44e747199792221465c46ed8a8a1bb20e2c529038913ae2758954838b0624036852b038a0d2c1b285450a3e027c15585a3296a037c318813f036a44147e295dd21e208f486641c5838a01b4950830889d7288c38c8a9e8613037c129852b04ae095409f82631396222418441c58a8a071403643098c6214244b288b916f9071604f809d04a6074c17c81c506121b7c0c4851f027e25ac27585029013467c85f919d21ba2774893454583be15123e5c0df0c61047e3788319023e58aa2a2c3a316f115062e89234892b107404a429d8a0625fc2a2854082bb1dac54d415582ba0552131c13f09890556065854502a904fe131829d01c203ac0738183027e0a048f481391bd50a76140813f04c6058404f809d0306272c4e24161830652f40b04263853a04e414e813504c60acc27d8189295616ac06f84950a5214ac27787cb036a2e244048a230e322ff2131c29d0892098c04f82aa8f97072ca5f888884c713f414e81cb013e027409f84fb050204d411b826312de0dc40ab8a3700610a7614e8055121e04fc27d81b501be))) (q (q (ReplayFast.packedGroup 6 0x1efc31449dfa45e0dd24e9c92323e927467c784b5232d273e2e7966711ad05ae2e7816a801b010c4c49487001a21324e6d1810952465a4e3c1470d3e2c8a4e2d1f111ae270642788fe84af095412b42f1846e0bc24ddc5c72c5d041e3ca81069027013c40949b980ee39a21f6c3ed1b5126de2be80a880a3014407788b5844a08dc45a49ab84aa26aa207c40f162d1dee14c8b7283b3170c0ec43518ef60d4226bc5cd09ad266e13d899a9367174c5e840b7895e02da03cc5fb00f1041e3d08106834f02540d349b195da01f4558428985122c824d7c0dd182a2ac2063c49d018e125a3dcc7bf0f7232f22d8d0490b6240ea131c2632201269e6138c1b1ede08447e349a1825e4ab44e849978072010c74e498fa52e0dc20b0c27902c105ce2ed8172931b14cc25489cc917b172445e91d5109e245c153861d241d262e2be8a3c930f0124b81439d9d060e747c747ff8bda1ffa4bfcf6d04263f124bbd1571e7611cc8ba4975a16a3b5c23990aa8d8306349fa84fd0d8125ce675803292df168c16749638abe5e6a4acca09064d255619581d30cee0c62355c6ab21de43ac3b490ec92a70854494c04502e24a64903471f8e3e2fac2ac8bd48e3f154c50843c3a41e02cca4a43958e3e0e5212bc25304ae0f0a487c5d10d891c061438426886b10d406e43bfa2062a047b641cd8fae10244d1889703990cee19d8700859b1e7c3cb83bf059923664d4832691971f0cabb4369812a0da2458c7c101224ca2446c3f707552226014801905d62822442d297006501ce039804f0149214e03980a49087084406e482b8c624b840194827806e206616d8e1e902701d405148058afa5aca3f2c07319cd1ebe2be936685e30744178425f8b920b6c715847504bd070e2e4825f03850bc603e82f0873f0e7c0e940a78d2626ea052c0a500fa029a3c6c5db0b711e262be8d1a8297176c2fd814a8393072494f4767826a27823afc4b923d11d3e2e186212722481239fc63b0c7242ea384c0492ad21b8c09b87668ddb3a747418f311b9e3cba347c3af25491a2e06f92e10cc702a401944a5811e2ad223ec5cf131911562ec8172877333542528fd909523f5216ed3bf130d0ab601f94b72a550906a4993bf2e7107c64738ea281f309540f880f883df0134b5941e980fa0caa06ec1e915c214a45a581ef03d22b8403e8aad04ea09045a8896d11f6205406e8b4d063a1c24593424183d22b8495081ee81bb03745a781e90dda2b8206ec1e901b907be43a8b3e83d32d04045c1e9169a0b745a5808b16a21eec138956b120222540f78b2712e6106c1568b3883df2ab404782dd1696022c5a887bb03d22d34ab588fb1256205447c88b1164e18749ea868b265611f44b080fd0ca62ffa0f4c2dd01be2ab45a5808b16a21eec138858d11f62054593808d10ea2cfc18e81e881170b745a58271164e2d04049808b01be2ab40f78b4f0f8255b49c981fd91f6091499d41ef9362022c16e8b4b10ea2cfc1d294ad1392217c21c408b964e2d0404982dd16961d54138808b136626bc5a687c512e6289c30e95b1167223e447d8901105222c446d881512562254a88847d08362cec59f81ef169e1bf418d81fd0a3a2ab45a48b472d4e04acb27819708aa17342598663099648520f7c2dd169609c459387c52b62240444a841b167e2d0447c861d012622c423e88f510f625043aa958103de569c9e0878d0d6e0904b6787810f0a2cf41ec83b88c471a7c0a38a9c85bb2d0416e8b390c462ab4047810104da146c5a38197271a503a311cb270c46149c5a7462381be2d3430e851b168e022c3df91610e9e2d14228971485bb188c55682dd167e09bc28d8b47032e2c9c5a0940f104e20ac41488d9102a223c4ac841b168a1e24b6f941c8c470b7459f826f0a362d1c06f8b4d164e026444788291682065c8bd42dd85ba0c745a68527169e146c5a39773164d0b7618d8aac855b0c6c59f41e9a37a2ce20ccc26d011e1f0cb7196d681172d040cc8b4f03d22d3406f8675155a2d141568ae10116023c136924b1026236cadb851b168d0ab60f48b4d0cee2ce433a8b4501be2ab40cc8b4f16820b745a58523168e1ba422997a9118a232c46d88190a1e08ec156924a85bb07a45a68675168a037c5568199169e2d043e094f3055b024459341e983322d3c5a08661171624bc47e82ad155a0b7457081e92b5e2d1c29196d116950b761568aad03322d3c3308b41171624bc40b808f04da268492581010ebd0ab60cc8b4f16821864330807d15c20ab44c28b3e855b06645a7866116822e2c49489410c321efc03e8ae101b62cec4298b2701260b744ba82ad1a922d1a0ccc1990a4e2d2a2c0c01f1cdd06662c1808b01bb14ac570408b969616040cc8b4d01ba022c55641999696037c33a81988b032d2c2c08b4d0cea1cfc5a2458184e21984b248b4081d3186c07441e9968a2b842c081e91695160633a8b4d0cc2148c5a08b471716160449441e9968a1a0459c8675169a1efc13a95cf274a2c9a0cccaad168a2d0404794f30f821eec5a78b510da6486a06ecb2701be2d343e28661168255ac30e8cf0811709c43e28661136626bcb68934b11ea23ec480885d11822054495868f0b861ebc0cc8b390d022d14a79940925fe4f4404584ad016635e440280dc8333170c1388573080e04044a992892f1e) (ReplayFast.packedGroup 6 0x21f43b5887f2d9e0024412487f8402101473b487d9e263cf460485cd12a520d649986c48cdf0214159838f081600141ab835f1e863c0c78888351db219bcb67876d1e7520d61af840b1e86001404282b31e220e3c1ab8f03075e0cd4436882311ce20c610a8f3a8cdf080410884051d111506256920e89cf277476b4495808a009a004c76b0b960e3c042840b000a0d5c1a289dd1da248fc24a8008880b014c36343bb807a0844311438f800a0e3c2a08215068a436a1c7c38f06ae0d7491f8824871f0d7c1a28357000a102c87090df071e4a5c869438f8776433c2e590db095e0e3a1ddd0dd08ee3b8a1c7c4e72e9902d63fb823d04ca49e419a81e51bb21a7c0a38295008a10ac20283bb0c76210403089490bce0e3a030c061016a1f82202c6eb080a06540a38295008a10ac43f888110fa21cc4a08247121237cc06d81050bce1a1c31b83010cdd1a0e0f2946b1072253c4ab973500c2091a25fd279066902161af8683097e02141ab835d229e53b4412c23501b91a0e94b8357097e44540028831006e209434185c5097e02141a2876b0c46434a418c4bf08164a5c7854825a52e12fc8a64683897e289c341929722b11a0e25f8a2708161a0c94b8f0e8d07001401b85cb097e02145138357068a1a0c311876b252e4462341c0370b96435c868876b266a13bc87144bf868a001425f8085094247e4451882511ce437c3418005097e12848fc84e7913a246c44f892309cd1a0e00284bf010a12848fc88a3104a239c2a0c357068a433a25fca2706be27b4002843b010a102c1a290e1132a1a0a12ec3af0176165a042ca27000a0d5c1af825d010a44dc10a91ac810b09741af834506ae00142058a27252e28b404280cf01c6128486e91f9113e248c4518825113249e40a3869f1bb20cd424e947913e2243c89a87b704ca1da406d949d2a1109761af834506ae00142059297145a128412e8efd1e623b8c797876b23f21a7c2a0425d86be0d141ab80050816289c94b8a2d010a038c250825d14610b6623b82d884bb0014a54889f1246226493c88a308ee033c022842b04020d5c1a2825d1bee44a48678df5028e08f419a869f28f209940db83ad03ca276c91e821d0b4a20d441892f510e61fd48518d271be5097600294a9113e248c4518825113249e41a2849d21be097484c933f05de2b8c09084bf20cd28c61af8357000a44ac10a919a897f0be4aa042d985b25d1a042c4a1097e20bc6308045085652a423b8899114649e44068a311eea433c8958295028e08f419a8085075a4aaca6890a29463227c49188a3104a226493c82111f2612747b34a2d800a28c45164a37800a28c610a9148945b0d5c88a4a2988ee056a042c0d1010a0052004c2952d9e188c34f8009006e1b147888f091e1e248c4ee86391da216842f682ef1d8d1fce3f98bcc905f20bc10a82131ef120be417913094470844511425d8ed6277412e90d2944f176c91e832294473e643b58f9a89a3172c2684a1184e61bac46549499c46252406d49e98b96174488d49e19efa084488a49a584d234da273c76b0b9627a204fc5df0b3a027a24ec5d1028e1a7c6a8440b809a0d7c1ae9297055616942738c5f0a2a077c1d2936701ae55ccb16849d12a2102a3c5d20d02720722273c04d055616942db92ed064604e427383a30f1524d609c80a88f170294371801b00de042410d89548d07051c0ad465d865601f419240278a82009a315c76d1fed10ce2e284328a6b108c93980d688671db413042bf95d648f202dc5db00b6113a002c35d1fde0d7c1ae8ff108661dac15f8535000a177e2e586c525fa2582002c00506ba3d3229ad29706ba3f5a289d2ab2d7a5c8c5aa43b99cc65c8c95542bf800a0d7c1ae8ff108661dac2e583450b3a1a7c34e8f472be63efc32e891f114225842778fba8573474493c869f1c89001615c800529da12ea15cc35706be00141ae843329da1e147f8876b07723142098c0c300a60d5c1ae923d01e603dc2d291b502610016061835f06ba3fc4219876b0b960d1428984a109723ef434f89dd0d8a24cc49a891b057e19742cc8fb71fd63f5c4ed80050571144e1a28357092a10cc1af835d18fd125632489a525e911a603a80a4887f10b421f443386ae0d747e642618d8a4bf44af40d781ae0d7c204843300da107418d807d01be0e941cb834509d61e2c0498f2d101234f4b7f40d7881210cc036841d0636037c09083a5072e13ac3c591272092467404985cf1e5a04e4a3982611f1e5af485f80b12922035c86e8347164910ce18d85df074a2782204c0df2b1d043e1c18b8480db043c508806d247a168c14384090a6a037c18d86830b4e16940298345086611a424a835f252e107421285130ae2294c31584bb01ed18aebce87852ea101b603e8a11021e5c4c036410f892a284494b810f14460c8c67585a5093618aa511d29701be2e54ac78f06821f284494b8139247e043a24aca11252e0a1c03e8409003200a4ab991cd055612542d180bf0a6a043a036c53d083a01b2508c9511422107403e8b9f0f8a0e941cb84929423037c5d04927932e3e9401b8eb480db01b421a478b80fa1e2c588487192a231a23c5c07d01be04844d88b0f16122bf457f878b124e2174438923693cf2e945c88b9f10a203724f0c07d01be30f45828c3f17ee13ac13893268c53)) (q (ReplayFast.packedGroup 6 0x8dc54545b9846e29a2062c2370189165e11b879a8ae308dc35e4543846e1aba273c2370d5912fe11b8698829f08dc0a744a3846e15c224ec3152cfd11965578b7b16e22f5c5bb404b80964adc28a81df074a02a405280d72e2a01c43d3895108c912560258e3288e708dc3e687450d7910ce03a8ce687930cb435b816306e509ae2b1826b2a4e497ca84430584b658820c8c26d2729057606e8191060900b61e4815d0059105e5b288b71765102e11b87b087b7592430c83da880b172441f43e7846e09e453543bb846e1c221dcc04f08d1027e259876b013d0ed602183e6871f150c8c184a323310dce1b9800506dd0d7e33a941d10c50d7625c9702868b08dc1da830d00420b3420b43358bb216e212bc2370f1505de11b830d18fa074c20f842104ae05da170c61f11950b7601f85cf04810afe31b830684c3300c9ce42518ba6003211ec5cf04a108662e682dd240905be06f866282b70b540a5c5d5008e0a9442688a112c104c6a62948881c717f439840bf8afa5a7205ad5631415028e2be80a2810b1f4c9b5405b864a108c3fd40098d4e02440498aa6800b0214071805b016a001405f8a36800b02fc09880e3000a4a5c0a5913e800b4a5c071923f0012019421680bf0262001401b838f028e0a540428357068a34347c18c6501660ee48a240bf81c602fc05a8005001200dc1c7835706be17440ad958f01be05bc4e3808f01261e1455c416f81c600141c78009006e563c06f8147043221b4411816f036a5cea10cc0b5017e038c2ed8131000a0e3c004803702b611cc2e88147066a0f7c0b88823127251e4385862f0bf645a20adc5d115cd04c6002838f001202fc2e580b50ed6038c01b89c7036a1ccc31880df2e75038e1c780bf0d3e02d40028009006e021409880e30b961dac0ad823d043209843118201080a42a2130c76b0b961a7c1d7863b066a0ae443489171266216432b86bf0b2e1834008886e84bb037c03e8af6847b08f40ad80b5017e038c3b58131071e1a7c042840b000a1254b6789dd04021014ae4423d816a02fc071876b0b960e3c34f8005047a0cd493c8834847b056c09880b5071e0eb41d782bf2159056ea76813081c704c4a76813100a602fc1c78085000a0d7c071815b047a02b412e833510da208c9f3425d82620e3c05f869f016a002400283ad075e0afc865847704320f7c3fb423d817e001405a8009006e0e3c0a38295047a0974031826124f2376419a8377075e0b841d682be85c342dc8dd906284c300dc40d889902de0224490425d8856051c14a87e10fd6206c499886b093908f6215806508e61b420adc005017e0e3c098823d066a49e405a815b001108f605a838f075a0ebc15f90ae82b700dc0a3881b02e208548ab4131826200141c78009016a02fc94b835f01c6453411e8211028e056c494847717e108f634f8037028e3e747c184770866056c2228219041a22643b28839097d04c605a80bf0ed60d7c94b80e3071e102c002813107761dac34f8f812b82125210cc477092904c605a80bf06be4a5c071838f000a00241ae876b0d3e00dc3118261162902fe1af91a1252e04c40028009071e051c042835f017e26748a785cd15862e5c046809125a902fe94b8131016a0024002838f028e02142058357068a0d7c029923f16b2038c4ca823701e603d405f80bd04025e743d681cf02b642c20e7c3af157a2c040468b9082634a5c1af914f06be10240718005071e051c2058131040226540ad4131800a0e3c0a380b506be10240718219047a00240428405026246b4864918b08ee073a11ec35f016a001411e82111f2508f61af8005010a0e3c00480b5024210242058147047a038c12e8a291f3d097609084b3000620344518995128508f601b915b1f0a084434790b105de26746248b96843312bc4a941cfaace073c12e40db837206dc95a40b586ae0d7c895929706ae00141c78009016a27a410c91150d3e00dc0a384b312c2177c4f889291132227c3b092791246376419a94790cde10ac23b808901b65cd49e1421986ae44a205ac357016a3deca768357016a3dec7018e07071e1a7c0028009006e051c14a80850816446c4f4842b05c244d458f826112be1fdc11e928d0f6e226410081b9036e1c3493c8405066a1fa485381e50d0601842b292b50c7a179c10c42e186ae02d491f8f7a816b02d41ab8df700120e3c042840b000a016c0a5911514f6009a05ad297071e0014004840b06ae02d46fb9655004d02d61ab8005081602141c7800905c2080405a85cb0d3e3dcc88c84e700a64ccc1ab863b000a002401b838f028e0a548898809135a41c205ac02d016919be34f803713b6380401344e79ee6101485040b58b961a7c01b8147052a37dc0138f732232139c202863b2141009e2e5869f006e009c490928d0ec21d5c44c80b51135139e7b9911100a610b403285eb107a1fbc05680f685c302141ab84e705c218ec33782b32229202621780bb27ed19be2e5838f0d3e0014004829506ae0d141af842b11ce1fdc40d882308ee210449c85e528f21c2c9e6880889cf172c0028009006e0e3c0a3862302e21da440d9279066a0eb41ab90a5057e3dda004c3570012102c77e40098cde0214002838f08160d7c0048f3105661a7c623804513b6139a004c66f010a0acc002838f028e102c1ab835f06ba) (q (ReplayFast.packedGroup 6 0x1fae1fb81d28fcb0b3c40e8ad48f27176452844cfae3a133a051cd17247e46148d0919b209a1e4c27b8189232a028c79880390b9e4824a5c88450ede233489594ef069a4382051c0550782299c0514793a47e345c8c2919b1fe21e4c882904d008646842e7834321c2482442288cd29de1f4627791948f27468491f904d1fe2010c8958d17233637b48c2477795f62bdc3298af08e6309d44d046f5ae6e4812156c5cf05591b5e69684e28d9f48143bb951c814301340e98d3d14e2236405046bd8c3230d2346ca2b09fa00ca2bac0410076011c73c411189720154061807f0c0e0a64a8f80f30aea04ec08885d086df037c360875d06dd198e8cc876b233518ce06f85d90cc5188eb9d943488730acc4ef437f86fe24c43e8437f93960dfa1b4c3690871185600b8021127e1b2a2f7c85f081507060cb826f0dea0264447882911b618540e0459782061e8a006c5c505b60032160c5f5058115161398d608a6f0fbc1fd8a4e876f0edcae744b18abe2f82239c8950961119639a8a850dfa14ea230c5eb1e3505fe4e5853702fd014694f8461281601bc02843a18b9e26243b483a0871f1da423e4351895e411a178c0391d2d0746892912b2246046c814416182c24afc2de91e8838f23344fa411b8086046a0bacf310ed23cba0accf5f1ea23e847a28f95023726244268823108a233470f91f10aba47da07dc38f0a8901de0e381d10b2e272c178805100ee05d2053c4ff0f5e13ec39385d72b221a2c294811b014e17e406f854301f64a5406f8685077613144b295e9140103ee1ec86e307de0faca968965098a3662053c72726a6175c08d84fb0f5e1a2c29484f12b22147c0ed951b091219cc06f801b09fe0d44053836b0682517434a87eb148e05e402480fb12ca13140ac40a7809a175c39384fb09fe564408d83510f5e1a2c29485fb01be006c04189cb247e029c4b284c50c4611921a8c7af0d16076c2fc89b50bde07fe94a8542823713ec3d785d70e4e1a2c0ed95910bf219cc7f384ff01be1f341a88473089a15c434681ff046a046c0e941ff81be006c37181ff148e0124398462d8182504a311c97f21fd17862b8862c8af313ec019457582661af206dc9cb0a6d01d603a80da804f01d4013457380ea28122b7c0750dad15b603a86328ad701d48eb456980ea24122b3c0751075091e03a824689f301d43fa44f580ea203a26fc0750f2512c603a890a891701d4483447180ea240a230c07128150f9e0d283e6813b02741d5445b8e8a2722179cac700fa2c3208dc04919ce1b8c00d80a900e2046c17981088317304c6218c6d159a31cc58986cf031501d603a84b10916085e2fd959080eb118403a848b1ca211c46a984f509bd01d66f08d0f08b638b410b804900ea252a230c4611c2d13d6987895e89c3012440244b19c5a116e245845b09bd12ae3f282b088b7116c230c4fb0915116e70b845b09c211c46a9445b919e229c22d87f708c2122c728951b09fe34ea22dc45b119e229c230848b1b2e546c72842179cb212ac21d8e4d0ff612c46a98d2f0916258444f88ef042e37dc27a84f91c8d13d62558d2f12c22264466848b0aea39cc1a78dca8963122c25884df89e2391a258cd2f09561384469889f12c23962255ce171a5e122c2808d531c9a396410984b50aea15cc2b4848b11d6233427084f51c8d085e2ba8573042e1dbc2b6447189fe122a22dc47108b62e02246c07100de22d2245ce5f1cb2172c2468d2f1c9a122c70b84af0ace23bc44f920723f200ec6a98d0f02721b02245ce4d1cb2397c2468d2f0956354c245857523d217846bd89c509de391a245c4a10972122a255c48d1a5e01547268e591cbe1da42ba857309ee391c9c584df094212a44688e3911da030c689856a8917122c71c448d9cbe39642558e471c9a1da42588e171012123471c8769096a15cc2b788ef123a53d46d780cd0c9223c449c8213007a172c90986230b3a372c94294f91bed15de1098a5d11fd12ae72684b5271511862bc857708c1123605985790aea12ac24685750ae612acb7d44b18aea15cc6f284b12cf9197620e865c901313dc6a947fb9a5e39342588e1688b7485c22d47f788e2116a3f5cce90f52128a3f4c02f18591ec63b487ec8f5b1e2441547a384e65b123cdc08f04da23e447d8829102a0704122819085c309cc170478ba39a0dd23bdc5cf26a20a92398c9a701b9112627d852908911ace15386b2889311243b3873088931dec224938f139657143e787310f0a1df4531858f10be17f427e824d111a4a5c4aa810706e11dee224873113961f3c3b3878525ae298c2c785fd11151d9e90d86108e6357149c7832a84d303741348267157d0ac6250804b046e286cb4d804d056108deb4e804b83be02a428a804b0e62037418d839728e600143d7823716491cc60ef859f027208d211bc0df0a2a077c2cf83a509d604e43d7882e821f08dc087405b846e016a36ec2370db9072611b81c88e1308dc3b3467f846e19fa073c23701cd027611b809c8df308dc60846d1846e1e8a1a8c23706a11afe11b8a6c820f08dc0834157846e055a35ec2371335190611b8640860708dc18146a5846e1a92185c2370615153e11b854e8d5f08dc62d46ad846e28e234cc2370ef51a3e11b8b5c8d0708dc4f7466f846e1be231bc23713f5177e11b8a2e8ba3) (ReplayFast.packedGroup 6 0x1fc3ee84fb0566004c27784fd01e201e402a91e90b8204340b085a32aea04640e8820102ff04ec0eb416182c201e203fc07f235e3fc489c821502fd01fe0ac818b035e01fc7d5821520a906be4188ea280ff1a743c2803900fe1acc70f88450c5623340a481af290d01fe76682db00fe46ac4cf850883a305fc0c58159a06244d478182db02b1062e0c58ff91f563a8c31580391031062e0c5905514ea3aea0c5c149008634a43ad91ab05b63cea0bfcf4320ba46c47f8816d85b6576a0acd1330e423f3208ec37900f247a42d1851b08da047401095750b4a015427e80f7144209fc9e2858f249a05fa086c013011713bc8c9407989de004c8c980130566412c15980130116062c07886f11d9a01e2045c0f109fa022c2778013056613ec1dc904b021a3e7474482db02b1043627d8013011613f428283b9056603c4825810d233a0b6c03c410d9d463d0c0a4869d14b627ca045c4ef00260acc27d8f9920aa46bc8d1869d09fa03c47fb91ab0292022c28284e311ae213c71589891e76012c884408b829210c41599055007e0a3c378818b21263b2c79d80631312211446697350fc247c486380b30a62398c8c4401387720acc27d808b209a022c1599047002647a42d1957500aa04642778013011604348f485c109fa0acc4938fa50eb640a208cd5610bbe16e423580f301ea0464510410d85664112045c01301e213f427784fb01150366218828f0d3a02bc7e68eff224235f48988dfd029238ac31c8827108a212c42087610eae233449185e70bd2138c2b488db290e56d4a8340afa3ea24ec427928711fe3a7a045c2b3015e3fa48ca8e431e52463c8c887691c560b6c426884b109243f44118923110e246c909808b0fda1674372869b0e1e43641a181d1042a5bd41f4816d0d0e11cc04c40af932e47a42d285c1019e114405780d91fe2467c798814905b644141528d29108a0854466912b0686115c68f84e5230a14c492640d988a20acc06791e90b8202bc4cb876901b23a7440c8fec81b3046c6f393db0402547c4d640af932e465c795919b1fd60b6c15288270d3a0524694884510961daca438265119a248c8f884e32a0e079cada96450439004e07884fd09de0acc27d84511e8a07dc12884310026465c8238f2b23363e347f58e4b0e9a38ac16d828f104e1a740a488451a5225345fe87610eae2334101820b036e1c34271850f0a0a238446d86f109ea15a48448123015e019c06c83010219004e00981fb1f1d004e7a2835d0b961a743b4802b20923e9451a82412e220cfc80090410bda004a120c24120190cfe066833f1cc500ae3b4869d15223a740158fec86bb41347f8919f1e62173c0a4821305b634a2015ce2b05b6212c01589230d7a334a182c8df09150946277918f09f60acc27784fd03ee3e2c7f490450aee46520fbc4ef03ee463c25a8f8a83ef13ec15980f109fa3d14218825103ee146c3788ecb1f1a411c14796a3108a213441190891e563fac8fb80630292538a128c9d1096a07ee7a68f931eb2046c16d8e8283ef13ec15980f113a21d3427e8f4503ee466c8238f2b0d3a1fe4385828f086213f416d8e2b108a23340fd85050de2387c32788410a5e17b430781b504a23ec20fdc4e302923faa0fbc74d1e8a3d3c7cd8b871eb6052434e9487139e06be7ed81b50dad062ea5585a3296905fe3cc91d882c347a42d194b50a3e04e440940f18bb217ec1e6862f002e1474a4140a3a362046c7fc407989f646848cc84ef09fa464c08d8fee80db01541ae40238046345c2ec971d099e01e428e83308047008c05187cb00da1e4c2ec92e100aa062c2a18222814701b4051847b00460f042ec8d1700aa1f2cab480f102c20fdc1f5862f252a13bc2a54161817a4b844aa40f193961e543cf80552c464c940b084ef0a5e14dc0d783051441028e01185d90c5e05fc3184023878248fc01180a30e661c2c27e84ef124e440c045893b109e594c80d408b8b96165436187690d3a463a036c793078248fc01180a300da449489490291dfa1da401c8e1f09de448a036c785004617648f4805503ee1154318852b08161e540fd80eb00da2e54078808b2a622e92036c06d0e0107ee193832b2dc2150a0fbc785247e008c05185d923d2015434a853f12a207dc24988c90f0a1cbc0fd449387464aba0fdcba50eca124a0fbc31d01be1e1491f85d923d2345ca46872f0c5e4d4c2b8929503ee07ec1ba8373072e275a0fdc4f7031a07ec9fa472f874a33e229fc0950a7e18bc20589c32a8d14fe0e9869501be17f42b8854301ca0634543853f12a91c86818811b225d18ae7e6876b0c551abe89486838ed24492011d23f0fea272c4c585d923d20154011966114a213f42fe92e108aa0dd434189b92ad21c8407282290d5d1c862fe81090fc9008e3fa80550bb2008cab4872114a2088c2a180230fea1ccc0c547218fee18dc11481088a8736740558a0883172c6c34a8d170bb218bc2b884ef0a6d008e3fa898b0146345c3c2818b031a249c1b980230ff505fe2fc8542804717642fe845525c251841c08dc90e5e1c8433b80230d4a05fa3fdcf3f055e1dac6218acd01223cac79094b91d69062e3fa898b00aa17643059623021202ac05e87f71e7e0abc4aa876b07460e941cb895103151fde970839b15a91fd64c585d901be48f422a958f2cc1))))) (q (q (q (ReplayFast.packedGroup 6 0xab203bc07d00ed0866259821885b3173c902425380760b62087c253021d0b26148843e8197190406542c782724a8a0abc15706490ace02382f084ab09bc63d41c982720722073c25501cd08be22484c4839b0e940e642218d1618c2070c0e10d31071616b840482f704e41dd40e78492039a0abc115015104fe36e837281472bdc57c861915dd00ae0158157027e2f0c06f8ab512a214a4051415782f6262c09f87d90d2e4dacb3f815682f700ac94b8160827f037c09f8cf5252e05ec4c58bf52d3905ee94b813f19ea00ac0b0c17b0c8904fe09f802b02c22e5c3ed929702f61a5a0b0c7db027e08820abd2972d3904fe34986770cea19cc3d087a71396037c277822f252e04fc027936f0b0a560c916969d174e2f0a09fd0ff0c8a04f65ea8bdb00f2158ca8980dc805700ac29585d90a4e13ec27e82b306e210e419683d91b325b841fb83eb01ba31445838c1911ba312a015c02b0bfe13f415984fb06ea0f649a2852b2956168c2d58a85009e05841b88c350a3a13bc2d389a3002602a4b8a8135027a04fc0ab8549058e225c0e242c7991a322c50b845322c900ae27d8075056613f400984ef163a30d4848839d078e56642d8802b21fd0a7611a8434819b503423d8019019a346214cc5d30b9e468213fc7eb2d55053e024862d1a4212340a742518afa2902120c241008e00fc7be42418d6240ca09fc44f0b4a125c09f854c844f15d46808eaf006a3d5a112c07d022a0c92110c98b0d2d087e9b4966b0d2d082e37e86ca826f008400b8137027255a425f4203985e037c55f41a98f3651320b6c7c30f7e30ba08ac00501af25441d281a900fa037c318816d126a035c08a831b072e080c9ed41a980fa037c5cf8b9515da2e8c5d0827107b505b629a81a90a6a25441cb807d01be13ac041804b02d9080eab1860109a9054e0ef936701ae0c920a7c09525a2030410f822502a600c43c7830f029d07ee2f593b283ef12e433c41d789b626220e8c0a7023d06e63998130835f17ecaba418b8ace21841834185809a214a0bfc0472c3d05b65768b9f174622b45c741618b4a16020acd72d03a5050e37287390d721edc238952e826317649704009ae8a01ec32d825b049617f414c814301be4da4168867706ee06c41c58387136e04c42ed923f252e1a54356969b098a564431780090e163bd476e8ee710ce3bb2098c5fd00f60b441c3865b026256441b8414382e617f4098807b0cb618c439382d1070e0dc2098d7450bfa125432d84fd00ae55d42bf9595182d04761108227056904660238ae881ef0114021955e80131a9c00484a515e103c613887c10b1a23e446d95b510521ba49b284752b01036620580bb8ae218ba04dc043244a026a057d4c91311028e5ec8af103322ed2044cf2b0cfa465a03cc71f17a612c45f240759436004c8f484ef0b4a01e403a87ab2a26030c24d87a12e2a01b203ac4fd09de01e4a538075040247a42e082b31e56463c7f5919702da411a03fd125231e411c8cd869d015d01d68f485a5249a004c27d84fd09de01e4b7780750566529c1008b0b212216c41e3876918ce379c2998fe280f347a42d184fd09f60154363807924361e1407a95612c3216e406f83f70eea0b448f08387131d01e6a8f91e90b5613bc02a864b00aa01d48f485c109de13f427d82b3294e004c03f807901763ccc0448f3d01463ada05dc07901ee02ec7f88ff31fbe3e9c7f2869d086217ac715828f1b0502ee03c86c7019e00dc05d80d922da4694862918700ca03c4006837b028605140dc856f1b1903de4e68c3481b3052401b8079019e03c48bb90f901b2107416440f185b60a3c07b80ad2e0e0b1a05dc037209e415c8299043201e402c81e843102921a742f580bb052626fa03fc07523d2170427784fd09f60acca53805500264244363807f011203c475b8eb91d7a3acc7538eb10bd60a72078c04301463cf47938f411db602ec2548533117a5bda051c0430d3a028c79c8f2308c231da051c69d2426270449d40899fe23a2c74f8e9b1d420c2474c407f8d8e03dc05685b1078e01fc0448fdd1fbe3ed43b4898c811311d47f6407f8862052414780372412211442687e11046022400040758566529c009807501ea04840c2407580ea529c009959880eb13f403f9767040247a42e085a309de0acca5380f100ea3a8c75d95db1d9a47847794075a94e0acc27d84fd09de47a42e0807f04025d9c07885a300ea41648d580a31d9a47848864075a94e0acc27e84ef23d2170403f82012ece03c42d180751d9a0b6c8f0901e80eb10c427e9767040247a42d285c109f60acc00983ef25ea04647d590551b0a417481f9011029200dc99a869d23ee17ac03282930ec61d64098881b0d6a34342838061108202e431e8074823300e471588451096211c45289230fce576c7f88d5f1fee3f8434e8e1f0d8617ac032845d28d21d8c3ac870d0cce15b2078d0511fea469c79b82db220e34a40a3834321c901fe8f485c109de13f427d82b3294e015400980f1040204340e89171234e3cdc23a878500fd04362a782290d7d01fe03f81d1234646a482891a71e6e1db416d8bcc81e301540bf80f480ff056489c407980f20e142ae855b195901e6652840d1969004e27d82b3002613bc27e80f100f201548f485a30b8216acaba810d023a04640b081d10402) (ReplayFast.packedGroup 6 0x41426141eb98d207a40788c4d0ac206940178b0f04ca278c56485870f3630fa0f4c0dd03d231bc0f596e1185d07ae0f48c6f045207ac638422981ba4e5c12a41eb83d6149c63441eb81e227ac62641e9835231740178b0f03d208a461741e981ba21c40d48c5d01e231340178b0f04e21f040f48c7103d630bc4de83f918c6154c23c817883d700bc0f48c7101e2313458781a918ba48e44b3888f0aa6236c6318245289107a63e0802f161e09c40d48c5d01e231340cb843d0abe240444a9239185e0fd40f48c0f046206f41e4817883d300bc58780f1189a10f44808895247230bc0d48c5d11f2236cada845111ea238c2af8271032e23244a28c1d0f32100c0f48c6313064dd40f58c5508fe121427c41e9835231740178b0f01e2313421e88f91202225491c8c2f128a1e5446d944909b2544a078c1e9005e2c3c0c68c69035231740788c3e845322cc61f41e9845231c463781e907ee08ca114cc6f045203740f4818d18d212843dd95270ac623d447b887b124a090c1ef873d28a6214417f93a124761a7c3618dd72409090e0d48c5d005e2c3ca9388f910521f5c0cb8c1d074a0fac3808ac917420234a194229adc207a60c6825c834b259c617418d987e00bc58781a918ba254461788b30a4e31ba017c529045207a49508c7107460a0c130818900fa2b2463482752b9e23d447d887b102a090c2138797005e303c0d2882d11920e440418c1d065a0634097402f80fa2b24634802f187d090e1fa824301b909861308c2f00fa2b240d48c5d0a5631bc3748c3f05c22e82130c3d9254231c463483a918de0ffc03e8ac9143a286461f944d04c21bcc60e88c9181e00be0178ba084c301f45648c6907b20ea463783a303120374b1d92cd019e020c1db41a98352147c58741a9835214741308c2f022a13ac318910084c3146c12a425d985e095643a8c68848f223c47c92390ee230bc22d8c628353146c5648c690a3a0ffc0d48c3e8487287450c93ab07d63072118d3fd10f25a62114c52b18dd081e8258f59201a411c826951d117653d20f9cab30e25035606a807907f65aac03cc07912a207ca03cc07903e7081c5d2418d8486514203cc07906564f5c06a40a384fa07cc0c6407981aa1284051807903e608c45f5807d15f609c406f8bed04522a642df831b175108a61148baa8463028c103c55f173d028e4a8807d01be149c5d180a317da2bec5e087f30e85028e06a85271746254403e80df0402156410380a3082e08c428d81f304520954447882911b625041238bc51796065c3748d57289247249ce803723ee54048f8424784aa223c46d861917ba355c23a95b484630ce45e342078a4e2e8c4a8807d01be081c5f18af50e862ee2103c5271746254403e80df0942146c0f982290462081c579877715de1ba455b825c840f1edc12a8207111e22445ee89411256194c344423181be18c45de8653233908a613d83d9031b063411842078dd209bc197957902c60f649e240d585161d2c06a80df00fa2544103856516662b7c5948b2b051211643a18ba2840f0a2c3a580d512a201f406f8b3717da2bec5e087c704ca0bd41448ba30dd21fccabc821529ad0356145874b01aa254418340d585161d2c2b28ab905ea03542938ab9174625442948bc12a662bec3e181970452098410382468453099c1144307965214a456f8527060e2e8c4598b2a845303fc08182550dd2355c44788930a8a55e404788db04521c0cada4247832e10041338247112609542938ba285170c245cf87cf265a0a2a19cc61917c50a2e4a883390ab60cac5ce874505150ce61848b3106724e3c4a88ba316562aac2948adf03322ca219cc3090a4e2cc2184c56101b90c1e28d8b2c85eb146c5ef42c7884a0c92122c4d9237d08ee369921f10be1d9a114c8df102e1434122823b02590816357912a839712a4b7b4179a86239fcb4c412787320e9c1d1852900fa0e34093817903962b1c5658d051575072e43a8c6b142230320bccabf180a1fa46184127871a187c0fc410da5ae1132072c4fb09fa0dca055c0ab01ca1d74b7740e581be014c07280f3017a030caa289f7247e00141eb80ab040a1b044e586852d5a5b3409387990fb253b43ae923d12aa168c16883e7253e2a5c29781b1021a1c44aa190e721da43ac87786fb0601049e06f80ab247e00141028a9481cb48fc00283d701ca05e491f8d4681cb072c91e85a70b46037c36081790eba0dcc94b8677015603949eb8005040a48fc0298d3f152a5ab43da812700660bbcb6682291c620d02114c6150671049e91e85a5252e0014029812704f2291c21981f31355049e04192970eba014c06780a5258e5c4c5ba941d0c2a12ec35584c92a2a049c56d8ad315ba2aa45678ad115b223cc1d88892824f08a464e8cd70206049a114d4f3192e2ebc66c41cb8156001410281d282f353b4055834b07de08a402980df2ad203940028205247e48f40e985a30b4a19dc17a81791412074c69f96ad09761b6c0e58bb1093d05e618986370ba102ae002805301be04240778a8f017a02ac18e923d252e25bc0198179058d02ae91f830700a6037c54780ab0612331c3ca8a948613037c91f87cd15290c1e91f8d4700a6037c07780bd021202ac002836f247a25542d182d1066e05748744301985616744ed42f1820609d445842ad895a)) (q (ReplayFast.packedGroup 6 0x14878411f86ee0e046ec90d2823b44f48a5818d03f5045e11d8fec821b31cc58982851825041e77e8e9d10863a0a02bc7d700d2015c399842704960934086831d022e05cc92d967706e610dc18c81070ae1045e399805700d20dd2086c7d70e66109c125805700d2043421b85fd059e005c3c5410d87521ccc4db850b01da03de9588033064d0256159920880af015c03483a52dc25dd407683a90e16025408680f702de0da43138625063a036c3a484c509e614245fe410d8a161b0207bc0690f0a01a41d2850b2dc25dd407683a901ba25942628b071586314462581970ac606a45219149011a023c9a040ed8e664a5c0348cf881971bb479440c7a0ea3d8c8468faf210e373c84740198042006405240bb826e36da053c27304ee2b1a04bc5cf0851020607b8fa280d307442eb872709f620ac034808106b60d2410b85130975020636f84f109fe13ec0e8809700d21c9c2eb86b7042e5644318882b25c20d241ad800501022544294939f04962952040c4c50976030c05380ed150e020427440a79fce17dc06586310d0a128430580a70176031c0c340cba8ba26ac1e740c78942097499040bb97461c544a388fd01764c84159979b0542212448d80c714961b82063c97512ee43540b591508177360434840a794f6029c6c08bee814f3f349f280f7089622a491084410b9a40248098fff2056409444c863b0d460b22034c069012f037c08f40698e4e025c1ad80690c61025e05387271fce13fc11a80bb018e494427887ab0bae56442d982170e4e3f9c27f976709e2025c36f80cb0a5e4f5c31840cb8bf21ecc0ff8630818f56442d985af042e175c46180bb89fe2a1a053c0f5048901a6ac885fd014d00a68db8f2e803f03548a44009805217f400489cb003e4cdc3388116801300a42fe80691372002412595872e8206c49ef852e80d3272c36a40098052037c00480690f9a03d497085d901760d7c4c887e30a0502ee4b8881f0ef901a601492e10bb2131403482b50f0a00a497085d90012037c20f81d312ca02ec37896e90306147c14640bb81be0d7c5618c45189e2e5c6128091020625a2034c693021a09243e6802925c217643498fe70012037c66180bb27be01a205dc15706be134c32f86f10e0e032a034c96501ba2b0c6228c4f172e312c13381031161002601485fd01be1d540de93971fce4b8499b89b90bb20fcc4ad800900d2031c05d8279056a047426291b515ca2b0c6228c4f172e0bc4625411d894246d425340bb8bb2176c2e0820101be1a1405482272e7602eca3a9249023a4824757817d1d75047642688491046246c2c98ee503e23c42063c11d0f0902ee881909d1cfa5a6c16e8eaa80d328843c2402980d200a420e96aa805300a43498069024e037c4e585ef1fce02ec97a8955049a096c52a93df0a5e1e1496b965c81770fc429c4069805201a40e8817b0f0901a6014803309f6008a015c397027d00a64e586930bde037c03480290bb200cc00d86330d2608e412389cb03fa1f3401589710a3e13b2015c0690052176401987890d2608e41238502805308e43e680bb0056131494b84c10c5e17ec349824700d213f4117879f13961a4c0fe80292bb214bc0d881ab030100a64c587450f3e3f9c4e5869303fa4dcc34684d5093e00a40c0402b8c5e17ec11c87cd01761d143cf8fe70d26091c03480df139607f4063802b006608843d6801b2a4a4dcc0c0402b877e00aa123c7cd0bae045c3bc80ba847301a43c280a7814e15e208bc9cb10be08e2034c247022e1a4c06f89cb06061f349b38261079a13bc96b878500d20f6420e8255067a02447b24261848e045c34989cb06063f9c0fe87cd0efa4b5c3c2874504aa0d6434980df04c217ec281851107a65ad2130d367083a0f644b283572642340c12ed22111c90956294858f11162232123c69313960c0c3e685d701761de4122c4ff0539045e26284fb0d26037c4e583030f9a13142ec80bb0e8e1304955874506623f9c3c2841d04fe2554a0e8117093d007e00f933683fb16bc2da85a70cde4d4a0ddc2752ad607f40dd424384e2593a11dd049233e464408d9196846740a477e9075224e00e403181c4846313bc8224229851e0a5480a420fa29641fc71f8f0a83db0e043a941eb82363e2a0f4d04105b64602044d197011251a48b241bd939608ea0d4c1751e55060ea0e851b0de1036e97092b10fa60cec06d87248103060c4e589ff150e07b404041a58206199c3984197946626da0bcc17926ce3c1a028c1d500a1063678380612bb905e678382252bb9055eab1835e820b0724a0940f18c8e083a069c5cf2cd101860ef8156805f06340178b0f03d209940788c4d035231740cb8a1d143231a42b081a5020a31c4a9387bb16c623e447a88f702ce0594414887b124a4d940698c6f0486100c39e885128a64e840f283df23e648eca3c80611265034e132952711f220a49b288f7117e23d4471894111b62d8c0b281670f761584374837d0d721aeca2495b52dba019423a85eb02f2139446b88d3002a227c2d080d3088a121c25b4179a6b225e424188aa820b31a40f480f1189a15840d281a918ba00bc5878265032e287450c875508b6318c0f381eb18de0ffc37481792d3206f4123931b11ea059c0b2882911b6171446093652b6a132c362806508ea154449984811bde) (ReplayFast.packedGroup 6 0x3b5200bd297002e088c32280e325621bf40b040178d6e4a5c00e83430c8a17642fe93692562005c1c4802306760314104405b801600c494b805a81373a747d282d51f5d016e1119660806300c4005805b013601a494b864481374a5c04d40c582621cb43208d188137440c8749105124e026c277807f9f4a172c49390450eb601fa04dc5cb2412212c491885709de43f202dc0310016001402d806901363cfc15780c5018e1dac51f904c818f001402d80690046074c0768423084a0e8c1cb80c7021a254463640c7855e1e043bf874102be50ac06380cb05aa3e944218f58818b01a41b9409b8372002a039c0b903a5019e03383810c0207b434b813b0651019e1c08423084a1d4a02dc05b000a0c9c06b81d280b700149ed96ad0097074c21283970a7500c6005804b13164a5c039969c8023074c3ed86090d2d002e09f90330136452c00582db1e16012c878400b806207d4005914d027e40cc0188f7d2d4621148e3805b002242a4b5e80670cba43c2005d14d027e40cc0188f7d2d4621344058845238e016c017809b206a452c00890a9222a03147eb89e1055a450cb5e8a0325560be483f83ad057a0ed400586532e7d03168789115229a04fc81980311efa5a8c42291c700b600bc120809b22960044854834706c2434c8a7876b0d3e26cc3068c7722865af428992b700cf026c00880f3215100c600890a9006204fc819809b22963c2c7158845238e019c32480c51096248c8a6914901f2453c90990f10d3e0d0c86940f9802242a4018813f2066026c8a58f0b1c5621148e380670c9203148a49143027e40cc04d914b1e1638ac42288cd069e434ca778180818b04fc819914d222a00c47858039228637b48a44067813600448548db102a2019a018c0112152030409c862d2a7e053c1008fd70062445425d813f2066453404d9035002242a49559149075a1dbc1da4031802242a409c814f1fae18b410080c1009204fc04d9035053640cc09b81410061019e17c820e80b7019c09f90330136452c02d8f0b05b61a1400890a903a65af43ed811d0c261a5a033c13f2066026c8a5805b1e160b6c01c9035002242a417c830d20fe17b40318cee80b7037c34280112152016c9558067023a030425d953e80cf026c00890a9027e59e4878830d26de031452c405b8106026c06f801121520a6c09f811f05f202141868311061e0bb4444831d20fe59e45d18067009218b407c8a7900b643c2033c09b229604fc819824117262ac40e2806712d1047e342809b002242a409f96bd03a61f6c34b86131aaa59e408ed14d228618e409f90331efa129cb9e40f385f20c34107409ba1e21ccc04d40b9883a015a04dd0f10f5e04fc8198069229e174c7858039017216b42f285fb0bfa593483f88e501360be467740b9827e40cc7858039229a01a48a786310d0a1a4c34a80b901e641fc0198063023a0be418e811f222a0d647eb8989108a471c15d8377075606d4093823c823f174c3b58cef0b3211f208ed14d00d2453c04d82230b4a44540d3876b174903ce00882ef215102e600890a9027e23941a290f08137004485496bd1b6207d2008d14d21e2026c88a8011068e0d8486989dd229d026e08f813f206605bc04d8f0b030e004204dd0f1027e40cc01c80110c76173c1ac9115068e0d8490490d3229e0ae4422401f81be00ba008d0f11fae04748a580f31e1604fc81982db1c56047c31d884523a20ba400582e505f202e4008948f1092246c2e78e130446445400f914f0e562e8c04d818d0c1e118cab18d5d0cae41fc17e81428137026c91481b70ae5007e00f9284823b047c31d813f2066173c3058069229e23fc422884b10924744443891b05ca0be411191150ed65bd41da83e50cd2083409440f3827e40cc7eb8043023e18ec2e790f101e644549048845109a212c42491d11046221c48d82e905ca003c17c811d0c1601a49b8914f20fe1dacb7a8e0b02e20bf41f282650251047608f813f2066010c2e79209108a4744a478f7d009218ec17282e90022002c94891c7114a452c0258b6d20fe0bf42f682971aba11a4377914b027e40cc0218e13227a04740c6892d2456070c3df9467118a231c43984df0d424ff2079c13f2066047c079816f9efa4fb4a4740f38b3e01f431d804903922c6c11180f30d0a0be425082e511760b6208fd0f102de0d1c0c1914f02de0eb409f90330b9e3f5c47f884b124606ac08f815f037a53ac8a3411f908a49e409f811f2cf21ebc47241bd827e40cc47f884b1246057c8a3894d10ae06d412c911483573f5c0c1914f02de0eb40de914702be0e6c5d18377027e40cc0c1914f11fe212448d863b02de0eb40de914706864454b7a87bf0766211493c815f023e41fc2db8f0b238e384c0d594110be21b9c2b541bd827e40cc47f884b1246215c1a19114835704fc8198183229e23fc4229279238e047c83f8dbf0b6e3c2a0c1c16f069243c20c0c4f1228d05be86983af222a05bc1ad90f082df04fc81990d302de3f5c02185cf030105be0b78f7d075e445409f9033030600e47858187826e06246db4183875e445409f90330b9e0d9c0c0d209229e212c491813f20661ec48a44141828234a20b7d0f102de453c0c09115075e0d24869418186b6453a0b7c13f206600fc2e792091092246ca7a914882d702c49f7951c827f))) (q (q (ReplayFast.packedGroup 6 0x5b9431085990bca19649b7908c81af412c2e180d712321f9ca3483b92075035e825920f01435af4820404180f602c4342811f014200fc0209049201a000406b40a181420004071900d218242fc2e482a7299e5cf2071c0d7209224dc8ce40d781ae412c3a785e50bda4dbc80040d78b9254ac424884712361f9c90294692dca038a050d66f0886227448d909d240a440a03dc0b101be1a1408f8129000a035c03d929700160104259813b01424a5c098800a82774a5c06f813a82632e6c26b407b8252001405880df1dd601ec1ec81d313525cea03dcd3f252e074c01987db03c6087c03d8cf321d1035e0029102816301640028059252e5a6c05880590252047c94b800b0cee1844506831d01be1a1406b82cb2206080410c909d05de25cc01985a5009a1b8c00d821b0151035e94b800b01b20be406f868508ee06340f788851e5e0bbcae481ad2a3902c602c8129000a4402039c4b30f3a4e24806405980b202c40a18059004210ec00089cb072a0c7433b840b10be551c3138073019a43a2039c0590cee050c128840b004210ec00089cb072a0c7442f954705f2053c2968f6480b301640a181491746035c0348677063a037c34a8ab1172a2e4c0cc8aed00e617640988a1309fa263c24483c50bf21be202cc14900b22e5c0a1898b09890526000843b01ae01644f2414181220cf206bc0d7000210ec0a1831d0a2a01ca06bcb95029214a40a487d90286002418e93d72a66037c08f89af0a2a0be40a7814101ae0ff20a7c0df0c45035e06b85f9142613120a4cba3063a2e4c9a48b9e8287050c506831d0719050e506808500b20c74000843b098a093a02cc677063a050c02c8611029e047c0008807096601ac28a910280b3050c250831d12ca10ec02c800101aa05220a7cb93173e27ac5d24149853a2e4c9208b9e8287128408f896501be10ec00093d7135d01ce094814300e6002a0a1c0df12ca13145618c3501222e5a09ec6852206406c0d9909c8043037c128802105f204f4019830d286a14acb9d4141ae763bf209ec3a70016037cb9d8073a492036a010c25100424ac4039803281b7488475a4021873e09440199369004201a431381412ac6055c31282410016272c342833b01b60cdc10493af14c218d42539103027a135a0a0c03310564ac43e98604827b002c19090b2825300142ed929712e617f4a92862f0a56037cb9d8eea823f047c0948f59087604f442688a112ca283a09ec11f02523d642ea843b0482482204bc2a9012e212c2ce89d2826f04a409e81411eda1ccc09b414180c23db209ec63109d63e3a09dc1ef031904de7ac811f087657046108f59023e10ec4b29340825300147b6411f9efa13ec7be811f252e3d6208fcf931efa13f47a680011efa13bc0f58f8c821f10ec00040c9821e032415a411d880e062a088d4f3195d043637194128217035409e41078bb21cb42f040f99fd6466c823918f0ba6075a069c5d301a500362e281490d3a0b6c7158827001a075c42288470f6e06dc38688cd0fce5cc427186210e76143c2f38304812f1dac04b40f3ab260002076cfef2326046c8cc40eb9eb2412c25a904681c745a4ab1908c81b310ec93885cd0b8e01a48ce40d785d619fa001cb190005032e29896a9142a155c59b40c78f8e05b461840c58c3218745d140b18e660212047c08f0375026e04386832255021e52b866280ff1d5c2b540658b86412a000c001006313f40054025a09a467c16d8f3080473cbc0858efc8003002c94b800b0002013c429800b0002262c11b40178b9e4822000c01705f2002c49380012cc2031418691032036008c84e85cb05f2482442291d1127a43ec25c807480471b348814001802e002c0188231000201a42ec8eb520963e9449382f909b210c40a48733066240ec03280250686008c1148f5902d64034188958f0d2a033406c4025a09a01fc8144001a7b60c3480682931d6a412c7d2892705f2009404d8f592a3a02c442d8001208a031c0438147202a0d2410340879046021c3f740c7a7b610b43f1903a810f021c51a81688003208c75a843102921fbc04380008137403482590490b8601d425084b9208e410449e91d1122e474c90797051485009618d80df27b60c34806904b2092170c17c802f0c361874012809b0ebe410449e885b23a21fc448b8075094203acb9c863f208e157406e409b96ae09ec51a80dc804b0c6c090904b0b4617748f0904d01363d6452680252129026e2dc904709a24104a8f811103ed00c6493801705f2002c01893db061a007403585cf0c76031c9049283108a30848e8893d05ce026c0f440c7861a0be49049435108a474449e82e71e42026e05684b90222507423391e880d74d5c8ce40318e66002c00b81b91e7e026c03482f9018e563c06f806b05f6032c16a80308197423c6c69283210a01b47b1406b85f201a40dc833101360a642ec828f124e01ac7649083211e593421688ff108a035c1a190670196179431740d780460a72035c33105320a3c16a8f311e2e23fc21685f500d621148e382c106ee0eac01180cb1dc60d0c0738aa3020d032e0a3869f15261f82063c017063a563a018cf311daa50d46c6806d1e41005e0058031002e013c42992971316088cb4e405ba17e0b5c8304017801600c402d9297002e088c062c64500d2441200ed0bf05b6) (ReplayFast.packedGroup 6 0x4305803700ca54ac42387e70112002a008c0030026047c04f8001006e0194008952b1092246c005800d0d0a48142c990bd0ed213ec86140158c16351c001800d006e0194b5680df0d0a005416c87dd09720f7485140138c1600dcb56802500264f6c025864480270094009800b0022000c006860b0d0a566c42688a1006a12bca21860b063d00d6acd884912364d0416c95c8804b182c06780830026009400586850006566c42387e71376037c0e98ab1171a1f6c095926b102259b45cc4025806e074c3ed8697093a08da009c4fb002500764e58b3526c6042200ad20f05b242e2009c0110006003406f8685002601b400a863b0876000403193fa802b10ec0008003001a1a14018801c80270054009800b004a002c00180df268212844c380fa804b000c023801500260044006860b006e1a140e987db0d2e127402d969d0c76095c25084d6802b004c0088003002a002ca6682db0052488200ac037002a249c001800d01be1a1421d806d0002007431d847d0352018cbcc401d9f6e430c85e90b90c7212a41d040158062000c006860b006e1a14023801505b600740128f2b0c7602da00ac003008e003406f8685002a18ec9a0847d0942180c04d4015a18642f4257876903b1004e00880df002601b400a843b006200dc4938001000600343428035008a46148cd8f310e7e12a4bcc40458876000402290bd0366018e2508074808b0e3c2ce80ae806b00dc4938003001a1a147f88fe31fd618e41c740158022004c21d803101be01b406b8fc5000600dc02189990279004e305818d001a10ccae4863b0006002c023800d0c161a144ca80b7063d0046305801301820042009d6bd0006027c342803700ca003408f80012a56212448d8541001600fc790825f22be130400940038c1600dc022803f00ce002c00185b1002613043058037008a00fc00185b100ce002c75a8013094200c47d2811f006a02c400680650d0a5af451a86f52019000e01b804501d600dc001806700623e940008045023e00fc75a803501620034032868500d6243448a891123aa246c902900d02ee5af480090410522018c48987870f06053421780b30c72123c00a81250246065433681450239019e0018037008a00fc75a811f001a1a14403847704a61e7480081772019000e022811f006e00fc75a8035001a0194342902900ce3e94108807b100e11dcba6800309ae228c2cc8aa1011a2daa03dc60b006e40a4022811f00ce3e94108803f1d6a00d4058800d00ca1a14005807b0b62004c25086f507860284806407b800200dc02280b100ca1a1403589111236290c01b8045001a1a14075859280cf00dc02280eb00ce00c2035d4692dca40ecab1900080cf00dc022803f1d6a0034032868508ee250c44e891b1486164a022c037008a3e9406f86c0808b00dc80d860b006e01ec822806b0156002c0228065088a227448d800d06a25ab406f80671d6a072412b810509760804a8985a9093206d41634067801a182c01b80650d0a094c80080670d2e1f6c0e9830d240a4032033c60b006e5ab406f87990ce619dcafb806704460a04806901507a2073c814407b806e411c278807a815700dc82384fb00f701ac006803700ca037c342904d0ed202ac005806d208218e4254807b0caa41140e3891681574134022830080f71da431c84a91856195400089190fce51a4b72903b0fc64002035c00d0c1600dc03280df0d0a01ac03d8eb52b5a11dc036803120823e9400984fb0c721284823904d0ed21954045c917119a27d4118407b886601ae305803701be06342d8806d2ec6054c80d400d806e00348254037815601ea006d10300d600340188fef00c23cbc094808b2119003603580611e5e0034846803701c50036035800b00c23cbc14f800d01c700c47f7406b853e04c4881904b013e182c09d806b01c504ee23b80611e5d038e30582e3211a011c0714131a096011c21d80650c161a140c69169220604c417195050e5104c604f868516da29dc797406b8cd6412c8818b6d2ac601ac506838c801b0194825800d09f64682006c0830c1601ac72a86851312211c3f3946922d200343f191928253020c305806b2b3211dc3f1800b232613ec8cc811b2341022e041860b00d600dc23b800b09f646648d0811b011500de041860b00d600dc071c6850ffd0226342803f0026022204fc11f007e01ec058843b013e038c32293db00d6558c25981792711038e08f814b013e00fc8ce8f2f08ee533204fc09f087600fc03d80b1023e038c09484b3244104a637095631e7d038e07185d5023e54ac42688a11bca052c8cc40e380d210ec01f80b1023e3cc48d0899d271258d4ab1815b211d027e9c4843b12c900fe01f878901c6037c01f80a9036a09447f386e300f6262c120800b00d202c408f809f24423e9204fc6852442412c826809f13e240a41908147201a40541de82f681c700fc4c58964807f00fc05880d783a6037c1d180a880cb1724032403f816200fc06b8d3f0016038c06f8001277a020c06f8ab117462e7c13a95cf11f62054223812f0cea1462071c7d32909035e1dc800a807f02c401f843b031a320c0ac403f807e3564020c001172900fe03d80b1023e010401f9389203500fe342800b000200fc824919d2e7a18e4b5e9180807f035c2e4803f054e2124423891b0fce)) (q (ReplayFast.packedGroup 6 0x139c1e58547140d00d603e846f0b2100ce2be818d283a2e5405a969c805301f4026971313261e9cb8a40278afa037c13140218042008e06f857d04c6007c2be831b28e6008c012c0c52201008e09c801d0afa037c5ca969d06461ff44b288b92339008600f801d0afa0e4c0c68b951882186c880401d887615f400f9101018a010200ac43b220a596ca9d90cc802702fcb30401182720432006c00f015a482c077400981ce33141b94007a09a3ad47d280272029000e00180df0022004c1ec800700125cec294801d047d001e00983d90022003400380df159a02345898529003a31b49a28c328027001c008800d000601a406f8785159a02446214011801a001c000800300d2037c00880210f0a2b34009831d12a20e8c05c80148027000c01b80070002004c06780df159a04ac40a889103a630cc1399239082631b401a80248043004401b80070002004c067800d01be0f6420e8021159a30cc095827309b900860018007000200dc009800902f6397475a4011806e001c0008013001a037c010801101ea008c1fd8c50804710ec06f80fb130e00a2010c003006e001c000801300d2037c1ba80511dd500566008c6d162600546394013807e027c75a4011806e001c00084a102f6036a006c00300d2004400681a902f600fa006c013001a160c00180690022001c000803701be00740a0802100463974825402388761da45fd40219cba411a00ec083000e000421d8003006e037c342831d07460a0c07b803322065b0cab1817700ee03cc039811e8027000c06f80690022004cb9d81a8802702ec01f4011810e0812006c003002201a40438755000e00340ba803f02f626dc0ed80132251003606f973b036a14a417980911879001e001806901be001c005898b001a00445cf80d50a522e5c224973b02ea2e92006c003000e00c44ec80df1562275434a8685001a007414e841d07ee39ac1f58864803b037c0018ab1001a0c745c6810104ea033cbc7881511f625b45ca800917490036003800b01be2ac401b81d3172601643e480cf00da134c2cb8b98800f00345d180070b121f0406f8ab1063a2e34080843b003a2e5c06a8965019e506200ec00301be2ac4003831d171a00345d18589002a2bb41d189a9050610ec34a84c50976030c67e82d3006639aca96401584da040421d80370d0a55b447a88fb10ba2054097978f032200ec067809f143e412c26b879d057d003600180070876037c5588037003a00845ca8951174a033c2958b9f04562bb2003c0df000600dc0e98b9300b2033c0038b9500122e943de8ab1172609cc20d8893102e04acb9d852d0719001e01b81d300b2033c06f8ab1172609cc5d187c30836224c40b812b2e7600dc0e9805901be2ac45c980cf17461f0c3d18103173210ec139841b1126205c095800703ba4e7c1c640078106074ca0e80df00661bc41c685232e75000e00680150cee1844506803700b20c7417c800320925ab40118045000e42fc186830f008e2e7c5d28b430aaa2e5c4b180dd26c612e40054047818200dc06f89cb00024f6c21d804904ae041419284bb14f24aaa003c003006e41248ce868505b2247c00388a1141e0002022c0032201005600180152201008e001919d139a000c8ce80df096a12bc7c7806d00150056001803720924674b5686850446449c006876f27ba005200ec069003a0fdc1bf4011806e037c00887cd0046074c54a8059001201149cb80f5094211245b04045801230f2011c01121fe0c743e68223003a01a46a2401d863a088c3c24011802243fc006919908460c7411180690027026c9cf8c6c8023074c0068069002230b400980871865004e5c980010d0a080c01b8059019e000c06f93d701ea0374250925710aa004c91082de802702446114011801a00dc02c80cf01be00440098b9f18da1ef402281412129004e34a803700b2033c06f89cb0026000421d93d701ea037413484a10826224c41b9257043a200c4f281e7157a14546cf8ac50ea214a404e871a802700dc02c80cf01be2ac45d282730f7a10644499257003900460088b9f27ae54ca008c3d9001a01a40098011006a31b41288022806b272c9eb839502b9004600980df002214b4b9d4013801a004c012c57b07b201a401b8059019e037c01a93d718da009401184e1283900d606e81bf134a0f84449976f1599004e06f8013158e2b341f0801da7ae0372009c09100224f5c2664011801a01a40438c6c801b465c001c0df0d0a182c01b800300220c7433b805926d6283430880cf0f6a00340098c2d173e2b1c053841b05b64d1a009c96700950036009860b002219dc3088003001a1a143b78015974a000402384af02f9004e009860b00224dac3da803700b2033c33b8611141a0c7417c800301be1a14031805b006a020c16d8e2b0466007403c8849061a002c48d8014806b182c0018011063a00dc02c80cf01be0214506936b0f6a00d4031cb9f05b6011202dd2e700972e4c1018c3305b604ac13a91c3274d004e305801126d61ed401b8059019e19dc3088a0d010a0c7400196ad01be0f64009800b003a0b6c01a8045985a2b1c9a38414806b1a149a28c31076e080a012cc2d158e25ec629401d97262e7c5d2896325cd004e1ec843b00aa01b4000801d17262e7c2aa92e68023004c08f800d002212d42508003013e) (q (ReplayFast.packedGroup 6 0x4b4293881700b63102006c00507d60034040818c805b00bc06e8021174a2e545cc800d0cce506c0408b9f005a149c35b960d17450036006837480eb0c3c011406187ea001a027c58b11ee20cc13a804f02ce0d4a02ac6eb01d101460098eea80872544003400d80d20632002c4fb09fa00147f891a1252e4134021843b00020154b298845109a4754411800d000a468403a84b9230a18e48cd84a1092214cc3e84005a9da13f403a84b9000a412c7d290472082172c3b4808b23a50016277843b000203b403a82990876000425c84a1005e00143b4807f011218e43bd899700c20142044cfe3023645f203fc769087600044c589271c3e52e48be4005851e03e48c78e4b22fe3fac15187bf08621a7431c8043108a30a4420877b0c1a1b9c03f400380060012043c003020d00be001802e810b000c54c40818006563a03ec0030c6101ee766876b00f31c4c54181f280571a940154077801601ce77584ef09fa13ec4c5805180020142036c177115d01ae259811e80cf000c275404f8ac6162c47b8925106623d443d89010f76100cbb6945303ca542439e888301a21dcc34f8193009e13e407f816a80cb009408f40238006008a031c2151445017e1d180078006001a02dc92f0c510166001819680a3002480d8fc50012045c2e4805121fa046c87f4051a32a466caed82010426004408f404f880e040427a404d944200da025c801224d009e08c82b3010100560018026800b001400a400d800a0032024c0051481011e0028602808b00143674041800a1b0201fc0052b9900ee4e585bc807300144fb4037800a042201ac0052e1d00ce002933e806300145474029800a5cea013c0051635009600280f4804700141934021800a2ac200fc005158d00760028aa4803700145654019800a2b0200bc0cb17ca28545f0400fa03a01a42f18ef48013004c0018009009a029402f81db0032291c0f7952503aa06d40c28017254214a400d82b1252e063461f87b9003e04fc06c8021003a46747f685052e9a4c0c44c88a3232247545b58155033a46048cb84bb001e329c0e54021987e006404187190c36044456b401f803207bc391401d827e459c7f6908b01b25d342fa845e8037549400c81ef252e06345ca400983b600640268a47003654940ef81d5030a47ac001949f0556268c2d2800912b1005e00c832a802b0c341668329072e108c21283170c020322009c0050151001e1958005802600140098007022a005a003c0130e66004c395801d000210ec00c80152b5a004c825801f07b20d64003401f803a006400a904d000210ecad6904b20521dac3c28c42800f0d0c003401d803a004c1d2801d05120e3200ec01d0026005400b841d0a7a007c06a9046803f005400c8fa520522e5c11680dd042a411a00ec0050025005600e80190636005414f80130046007c00093db276e46ec1cd8016803f008c010801d0636007c03e8aed002e297c04c889311fa21dc39b4023972a008400e80190636005414f8013003e01f49ed82db061a308c5828017130a0e6c333865f186d00860108e5d00810086009801d003e006400a8f2d018a0e6c30e831b00fa2bb45c78b93032a0704ad58616803b004c08a81d2802b1024009c019003e00540108013220219145a980c5004641ac00e86f10a420e32011c019002a0084009864520363bac01c9101054e21148e38b532cb611dc018801f018a36fc71f837705f2074c14384fb03a61f5c54287352dd60c2c37b86fe8027037c318801308765a2c19a80012e2a43dc28e95588027006406f86310e1601a488280150042406c005959500261f8c0bf90fc80270064aca81af001610ac30591032036173c7758039051e007c0908013086e26c41528845004a04cc2dc80230cc2090c39b4023971e41ac0349105081603c43d48319213a43345c6863b0d3e0ada010c01901be4a5cb2d878d2b29005600c8b95000210ec01180152cbe48fcb4d802080472e54000843b0afe305a00ac0df004605cc00a402381be19ec0119100802b006494b965b0016037c385802902260c6c013879f0e3a440c00a8a8d21d21ff429284cc802b00641b1834b002a3f12014c1d303c6142c1b28896804f006494b965b220200740e9818f149a1f543ae8734803b0064775860b02420c6c28587d708ca558c1b290f729e2406a00bc02301be00bc090801717462e4c3a189b0802f01f406f802f018e005c0fc86c90e86007461640178002074c08982f900fa006406f8a4d0c62440479680050756595c01d919d20920ddc1c083830b760b14161801721ba16e485f80e1108a18ec8e89279127a0b941999181075a1c5c8c8402381be13aa00ecc311606186cab682712c9e23e43c88ee080330894011801d1512008c03e9713017e01f40119713003204e4012c0df001604dc881814b2035008e2be8019031a04e44b28021898a30d200cc4fb0772007403e80210a3a15f402780190b36082c94b843b026a04e438589a3150a5c5427e84ef0002352c07c810b0982008cac692aa80470c643d240218a4e00760118021003a2e52010c57d004a007a00ec139003a15f406f969b195232aca1e80210ff9008e09c801d098900869c7802720de008c010801d0afa01f406f9689005200ccbab80350636134c34087df0c82128c1c6969d0c0e1bc40d891fb0e12) (ReplayFast.packedGroup 6 0x3803300860004001852b00f9000e00089b700190006018800b0002001400d80190036002401796d111f22504001800d80523baa002c001001200142958021005e00a498a8018800b0004004852b000a013c0178029262a2c12002c1b5097a013a000c0050036006400580050036000401796d111f22504006800380b6001c0178c4100aa301c0c4882c800300bc041801303aa310c0338c41003227e44fe80011a56000c0d295cf12ba0edc28f976b0ca219343c88665007a23e435c8c3901fa03fc46d808a800b012400780110a5600bc0028b04802314ac027400f836a004c006c645009d002e0058b0d0a56006c61e400b803e2e7c0da808d00a1001600e861d000900060009058800b000475c40039f5200060068003000a002c14f806906da001c1f583f707ea0004044800e80030004006807f000a0a7c001800b00d20dc41b680471a02067c9048849123621148e88027000a0a7c001800b00d20dc41b6804700fe000cb4d400d8022017c00680110006140402c401180060014005829f06d6008c17c80170096001c04483eb07ee0fd4007c08511d1003614f800300160dc41b68005008e008c17c804b0016000c14f896b009d000e01f8007074a0204003841d00a6002c00180e5001d000e0038397083a014c212802305f200140058001053e0c340729035000602541b9884523a20034012803900221b7c34782d101464a52006c0150059000e01182f900820034001400f9cba458a006c001006d00160058001053e008c17c8035000a0dac1b680410d6e01a4015800f061a0032015c007009e0ea402d4005806a1284005829f000a00ac020837100d200ec910804c80770a7c005800700820dc435b8011083e0004027808903c200ec1fb89e680570014000803500460be4250829f1a02011402580690055012e000806d00190116003842100460be402796af07d60fdc5d280dd172202244748b9f04d64a0c4414005806a001402e804f0a56016a001c0011a020a7c81a9209271221148b191d1000600b201ac00700670e941d1839700a600bc0338019188200a45828c070f7e09b48f1402b833e4824422884923a2246c013d22100890036000804b1dd5002e0058005001a002c03f8001053e008c003841100660d1c1a483a3084610947a280d3009e00d4904884b110e009c18a831300560eb41f1805707c9009e0698001053e3d140134033853e00ca02ec02305f201fc21d8001053e4074177805c804f482401a802700f6260442582110e09017e0c4804e80af31e4031876b1fe10036005807f087600041a1834d069e008c00382f9083e10841f58005001a015c0bb8313062a1b44416804f00bb012c039405780020a7c032400d800e008c14f89a3039a01d4189800c8097000414f88d505b64434941909e801b000445783c5009d002e006800b00ae001a01fc05f009d00d6000804a804f000414f806a801b0a7c01a903500460be4005800106920d1c04a884523a2001c2088423084a0e8c1cb83a5009e014c013800306260c54015800d1cba00b6000802d05b600fa01ac00b000e01bc1aa86a900c2008c0058001053e2894a128283105a06840d18427006a1e54006805d081d01be14f80010c8a0a7c957804e80d7021c16d8a48804f000414f819f012a212c4438923004e002c7628ecd00f601e41f283ad02be397404b859520f2145a030c04f00b3013400ac6d900dd002e1a6834f002a002c91084a1002f01840124015802a005a016ce811e2254747684017805a0a7c0cf897d108a213442491d11142246c00b969b008b0a7c02c90691ed643d40bb8045213501660008eea809b000414f8b5e805b002c14f8001004e067c152884d1142005e881806b141d000600b8001009e14ac00d8b948003001c038802f07ea0004026861d005a4e22026c0590002004c087804d0a56014c5f8938880e3004c1d1808300e201da01fd159007e3e02038c013075201be0298e5c809b001c02683a300250136673806f00e2013400980070752014c02b808300ee12ac9c4408b907a22ac3f7819b0a1d013e044808b0026001c0188aed005e2e545cf80dd004227544ec8ba500522d0c3e2932b011e033c0b18165042239dc027913a8117001c5ca96e100a50226293805a806300c400340879f523ecc16a8ea080ff020494b807d00d213f41ba80050bb2262c0438023019a0be42958029286901ee03d8ec480cb407402dcb9500a7014c294801a80a700a403e801300ce3cb201ac05306e9006e00d805b006a01f40939100803b0244049801c80b7004c00d803500fa00a4796401b804600bc0328ba318d6006c3e2805b10421144a0e8c5680cb31ac13a801a80b70244a144053ad760daa01fd283215900de5f882db249100d63858066806713ec67c40318dbe17ca016c4a1007e019200bc52900250046020800d801a48f402985a307d623242638037006600d401882d107aa02f43d083190045003601184c7002e003400883eb00ae4f6c46491ba802f0094016934d00220fac02b83ed000a25445ca8017063d015e02b807c805b003422880cf005a00bc06e80211732099c321402d801a00dcb7492b300224f6a006d41d019e00141f583ed002200b401780dd001a310c00c8c3704ce199ca0d8103187a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33409 : (runProg 6 (evenMask 217) (s33409,get4 s33409 0) p33409).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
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
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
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
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z729 := (m.upC 14 0 [15, 30] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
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
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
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
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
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
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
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
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3942 := (m.poolC true [38] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4279 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [35, 44] [16] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4617 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5875 := (m.poolC false [3] [30, 46] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 9] [30] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5961 := (m.poolC false [3, 17] [30] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6013 := (m.poolC false [3, 45] [30] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6153 := (m.poolC false [9, 45] [30] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6161 := (m.poolC false [9, 53] [30] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6225 := (m.poolC false [17, 53] [30] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6505 := (m.poolC false [29, 39] [30] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6517 := (m.poolC false [29, 45] [30] 0 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6525 := (m.poolC false [29, 53] [30] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6629 := (m.poolC false [39, 40] [30] 0 0 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6637 := (m.poolC false [39, 45] [30] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6645 := (m.poolC false [39, 53] [30] 0 0 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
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
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [20, 40, 45] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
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
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h28 h40 h84 h86 h88 h90 h100 h104 h106 h108 h110 h118
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u26 := (R u90 Z1288 90)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s33409 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3359,(R (R Z7181 u40 40) u104 104),(R u1 Z3 1)⟩,⟨Z671,(R (R Z4277 u22 22) u86 86),Z671,Z671⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5326 u22 22) u86 86),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2633 113),(R Z6519 u110 110),(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨Z139,Z3595,Z7361,Z139⟩,⟨(R u79 Z789 79),Z4644,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z1873,Z5704,Z1873,Z1873⟩,⟨(R u127 Z2852 127),Z6721,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u15 Z308 15),Z3764,(R (R (R Z7670 u28 28) u40 40) u104 104),(R u15 Z308 15)⟩,⟨Z1148,(R (R Z4940 u22 22) u86 86),Z1148,Z1148⟩,⟨(R u106 Z2182 106),(R Z5982 u28 28),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u127 Z3057 127),Z6836,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u90 Z497 90),Z4020,(R (R Z7800 u40 40) u104 104),(R u90 Z497 90)⟩,⟨Z1369,Z5179,Z1369,Z1369⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6218 u110 110),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R Z3226 u110 110),Z6998,(R Z3226 u110 110),(R Z3226 u110 110)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3417,(R Z7237 u28 28),(R u65 Z24 65)⟩,⟨Z703,(R (R Z4306 u22 22) u86 86),Z703,Z703⟩,⟨(R u88 Z1647 88),(R (R Z5362 u22 22) u86 86),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨Z2670,Z6558,Z2670,Z2670⟩⟩,⟨⟨(R Z188 u84 84),Z3639,Z7434,(R Z188 u84 84)⟩,⟨(R (R Z885 u22 22) u26 26),Z4728,(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,⟨Z1924,Z5751,Z1924,Z1924⟩,⟨(R u49 Z2930 49),Z6745,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z353,Z3817,(R Z7708 u110 110),Z353⟩,⟨(R u88 Z1228 88),Z5047,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R u108 Z2274 108),Z6036,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3106,(R (R Z6856 u40 40) u104 104),Z3106,Z3106⟩⟩,⟨⟨(R u79 Z539 79),Z4098,(R (R (R Z7832 u40 40) u104 104) u118 118),(R u79 Z539 79)⟩,⟨Z1430,(R (R (R Z5205 u22 22) u84 84) u86 86),Z1430,Z1430⟩,⟨(R u49 Z2524 49),(R Z6288 u118 118),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3254 127),(R Z7036 u118 118),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3465,(R (R Z7265 u40 40) u104 104),(R u1 Z42 1)⟩,⟨(R u15 Z731 15),Z4468,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1734 u42 42),(R (R (R Z5380 u22 22) u86 86) u100 100),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u113 Z2738 113),Z6628,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3680,(R (R (R Z7472 u40 40) u104 104) u118 118),(R u65 Z226 65)⟩,⟨Z943,(R (R (R Z4789 u22 22) u86 86) u100 100),Z943,Z943⟩,⟨(R (R (R Z1974 u104 104) u110 110) u118 118),Z5792,(R (R (R Z1974 u104 104) u110 110) u118 118),(R (R (R Z1974 u104 104) u110 110) u118 118)⟩,⟨(R (R Z2988 u26 26) u42 42),Z6766,(R (R Z2988 u26 26) u42 42),(R (R Z2988 u26 26) u42 42)⟩⟩,⟨⟨Z406,Z3860,Z7740,Z406⟩,⟨Z1287,(R (R (R Z5078 u22 22) u86 86) u100 100),Z1287,Z1287⟩,⟨Z2319,Z6118,Z2319,Z2319⟩,⟨(R u127 Z3151 127),Z6882,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R (R Z590 u28 28) u44 44),Z4156,(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,⟨Z1480,(R Z5267 u84 84),Z1480,Z1480⟩,⟨Z2541,Z6410,Z2541,Z2541⟩,⟨(R u63 Z3270 63),(R Z7103 u110 110),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3540,(R (R Z7300 u40 40) u104 104),(R u1 Z89 1)⟩,⟨(R u79 Z754 79),(R Z4573 u100 100),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1791,(R (R Z5408 u22 22) u86 86),Z1791,Z1791⟩,⟨Z2806,(R (R Z6652 u40 40) u104 104),Z2806,Z2806⟩⟩,⟨⟨Z275,Z3724,(R (R Z7617 u40 40) u104 104),Z275⟩,⟨Z1023,(R (R Z4905 u22 22) u86 86),Z1023,Z1023⟩,⟨(R Z2105 u42 42),Z5874,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u106 (R u90 Z3011 90) 106),Z6810,(R u106 (R u90 Z3011 90) 106),(R u106 (R u90 Z3011 90) 106)⟩⟩,⟨⟨Z455,Z3883,Z7773,Z455⟩,⟨(R u90 Z1330 90),Z5144,(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨Z2363,(R Z6162 u118 118),Z2363,Z2363⟩,⟨Z3188,Z6921,Z3188,Z3188⟩⟩,⟨⟨Z612,(R Z4218 u84 84),Z612,Z612⟩,⟨Z1516,(R Z5303 u84 84),Z1516,Z1516⟩,⟨(R u113 Z2577 113),(R (R (R Z6467 u28 28) u40 40) u104 104),(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3317,(R Z7143 u118 118),Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3376,Z7191,(R u1 Z7 1)⟩,⟨Z679,(R (R Z4282 u22 22) u86 86),Z679,Z679⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5343 u22 22) u86 86),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2645,Z6530,Z2645,Z2645⟩⟩,⟨⟨Z150,Z3613,(R (R (R Z7379 u40 40) u104 104) u110 110),Z150⟩,⟨(R u79 Z793 79),Z4688,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1887,(R Z5715 u100 100),Z1887,Z1887⟩,⟨(R Z2880 u40 40),(R Z6729 u118 118),(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u15 Z318 15),Z3773,(R (R (R Z7683 u28 28) u110 110) u118 118),(R u15 Z318 15)⟩,⟨(R Z1154 u24 24),(R (R Z4944 u22 22) u86 86),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2204,Z5992,Z2204,Z2204⟩,⟨Z3068,Z6840,Z3068,Z3068⟩⟩,⟨⟨(R u106 (R u90 Z501 90) 106),Z4044,(R (R Z7813 u110 110) u118 118),(R u106 (R u90 Z501 90) 106)⟩,⟨Z1382,Z5190,Z1382,Z1382⟩,⟨(R Z2477 u44 44),Z6232,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u63 Z3233 63),(R (R Z7009 u40 40) u104 104),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3434,(R (R Z7241 u40 40) u104 104),(R u65 Z28 65)⟩,⟨Z711,Z4320,Z711,Z711⟩,⟨Z1659,(R (R Z5367 u22 22) u86 86),Z1659,Z1659⟩,⟨(R Z2694 u100 100),Z6568,(R Z2694 u100 100),(R Z2694 u100 100)⟩⟩,⟨⟨(R (R Z192 u84 84) u100 100),Z3647,(R (R Z7446 u40 40) u104 104),(R (R Z192 u84 84) u100 100)⟩,⟨(R (R Z889 u22 22) u26 26),Z4750,(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨Z1932,(R Z5758 u100 100),Z1932,Z1932⟩,⟨(R u113 Z2947 113),Z6751,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R Z375 u40 40),Z3828,(R (R (R Z7716 u40 40) u104 104) u118 118),(R Z375 u40 40)⟩,⟨(R u88 (R Z1233 u84 84) 88),(R Z5062 u84 84),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨(R u108 (R u106 Z2281 106) 108),(R Z6056 u28 28),(R u108 (R u106 Z2281 106) 108),(R u108 (R u106 Z2281 106) 108)⟩,⟨Z3112,(R (R Z6863 u40 40) u104 104),Z3112,Z3112⟩⟩,⟨⟨(R u79 Z550 79),Z4114,(R Z7842 u118 118),(R u79 Z550 79)⟩,⟨Z1439,(R Z5221 u84 84),Z1439,Z1439⟩,⟨(R u113 Z2528 113),Z6310,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3258 127),Z7050,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3491,(R (R Z7275 u40 40) u104 104),(R u65 Z62 65)⟩,⟨(R u79 Z742 79),Z4506,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u106 Z1755 106),(R (R Z5385 u22 22) u86 86),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u113 Z2745 113),(R (R Z6632 u40 40) u104 104),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3686,(R Z7485 u110 110),(R u65 Z237 65)⟩,⟨Z963,(R (R Z4796 u22 22) u86 86),Z963,Z963⟩,⟨Z1990,Z5810,Z1990,Z1990⟩,⟨Z2992,(R (R Z6772 u40 40) u104 104),Z2992,Z2992⟩⟩,⟨⟨(R u1 Z415 1),Z3864,(R (R (R Z7750 u40 40) u104 104) u110 110),(R u1 Z415 1)⟩,⟨(R u90 Z1318 90),(R (R Z5083 u22 22) u86 86),(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨(R Z2342 u110 110),Z6130,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R u127 Z3162 127),(R Z6889 u28 28),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z599,Z4174,Z599,Z599⟩,⟨Z1491,(R (R Z5273 u84 84) u100 100),Z1491,Z1491⟩,⟨(R u49 Z2545 49),(R (R Z6422 u40 40) u104 104),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u63 Z3274 63),Z7119,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3557,(R Z7333 u28 28),(R u1 Z101 1)⟩,⟨(R u15 Z761 15),(R Z4588 u100 100),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1813 u100 100),(R (R Z5412 u22 22) u86 86),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u63 Z2815 63),Z6670,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z286,Z3741,(R (R (R Z7636 u28 28) u40 40) u104 104),Z286⟩,⟨(R Z1048 u22 22),Z4917,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u106 Z2113 106),Z5915,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u63 Z3024 63),(R Z6821 u28 28),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R Z480 u26 26),(R Z3934 u100 100),(R (R (R Z7780 u40 40) u104 104) u118 118),(R Z480 u26 26)⟩,⟨(R u90 Z1334 90),(R Z5152 u100 100),(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨(R Z2370 u42 42),Z6176,(R Z2370 u42 42),(R Z2370 u42 42)⟩,⟨Z3194,(R Z6971 u28 28),Z3194,Z3194⟩⟩,⟨⟨(R u15 Z630 15),(R (R Z4256 u22 22) u86 86),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R (R Z1526 u22 22) u26 26),(R Z5308 u84 84),(R (R Z1526 u22 22) u26 26),(R (R Z1526 u22 22) u26 26)⟩,⟨(R u49 Z2596 49),(R (R Z6478 u28 28) u110 110),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3321,(R (R Z7152 u40 40) u104 104),Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3392,(R Z7200 u118 118),(R u1 Z14 1)⟩,⟨Z688,(R (R Z4294 u22 22) u86 86),Z688,Z688⟩,⟨Z1606,(R (R Z5350 u22 22) u86 86),Z1606,Z1606⟩,⟨Z2656,Z6540,Z2656,Z2656⟩⟩,⟨⟨Z160,Z3617,(R Z7392 u110 110),Z160⟩,⟨(R u49 (R u1 Z827 1) 49),Z4698,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1896,Z5722,Z1896,Z1896⟩,⟨(R (R Z2885 u24 24) u40 40),Z6735,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u79 Z331 79),Z3795,Z7688,(R u79 Z331 79)⟩,⟨(R u88 Z1159 88),(R (R Z4950 u22 22) u86 86),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u108 Z2217 108),(R (R Z6004 u40 40) u104 104),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R Z3092 u44 44),(R Z6846 u118 118),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u15 Z513 15),Z4064,(R (R Z7820 u40 40) u104 104),(R u15 Z513 15)⟩,⟨Z1390,(R (R (R Z5196 u22 22) u84 84) u86 86),Z1390,Z1390⟩,⟨(R u49 Z2509 49),Z6260,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3241 63),(R (R (R Z7020 u40 40) u104 104) u118 118),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3451,(R Z7246 u118 118),(R u65 Z34 65)⟩,⟨(R Z720 u110 110),Z4360,(R Z720 u110 110),(R Z720 u110 110)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5371 u22 22) u86 86),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R Z2698 u84 84) u100 100),Z6580,(R (R Z2698 u84 84) u100 100),(R (R Z2698 u84 84) u100 100)⟩⟩,⟨⟨(R u1 Z200 1),Z3654,Z7452,(R u1 Z200 1)⟩,⟨Z923,(R (R (R Z4768 u22 22) u84 84) u86 86),Z923,Z923⟩,⟨Z1942,(R Z5779 u100 100),Z1942,Z1942⟩,⟨(R u113 Z2956 113),Z6755,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z3832,(R Z7727 u110 110),(R (R Z379 u24 24) u40 40)⟩,⟨Z1248,(R Z5069 u84 84),Z1248,Z1248⟩,⟨Z2295,(R (R Z6076 u40 40) u104 104),Z2295,Z2295⟩,⟨(R u108 Z3116 108),(R (R Z6868 u40 40) u104 104),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4126 u22 22) u86 86),(R Z7852 u118 118),(R u79 Z557 79)⟩,⟨Z1455,(R Z5249 u84 84),Z1455,Z1455⟩,⟨(R u113 Z2532 113),(R (R Z6324 u40 40) u104 104),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3262 127),(R Z7064 u110 110),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3498,(R Z7281 u118 118),(R u65 Z66 65)⟩,⟨(R u79 Z746 79),Z4534,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1765,(R (R Z5389 u22 22) u86 86),Z1765,Z1765⟩,⟨Z2764,(R (R Z6643 u40 40) u104 104),Z2764,Z2764⟩⟩,⟨⟨Z249,Z3701,Z7585,Z249⟩,⟨(R Z967 u84 84),Z4837,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z2025 u104 104),Z5816,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z3002,Z6783,Z3002,Z3002⟩⟩,⟨⟨(R u65 Z437 65),Z3874,(R Z7755 u110 110),(R u65 Z437 65)⟩,⟨(R u90 Z1322 90),(R (R Z5087 u22 22) u86 86),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2347,(R (R Z6142 u40 40) u104 104),Z2347,Z2347⟩,⟨(R u127 Z3166 127),(R Z6899 u118 118),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u108 Z604 108),Z4184,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨Z1495,(R Z5279 u84 84),Z1495,Z1495⟩,⟨(R u49 Z2549 49),(R Z6434 u110 110),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u127 Z3294 127),(R Z7124 u110 110),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3572,Z7343,(R u65 Z116 65)⟩,⟨(R u15 Z765 15),Z4604,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1821,(R (R Z5416 u22 22) u86 86),Z1821,Z1821⟩,⟨(R u127 Z2834 127),(R Z6702 u118 118),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z295,Z3747,(R (R (R Z7645 u28 28) u40 40) u104 104),Z295⟩,⟨(R Z1071 u86 86),(R Z4928 u84 84),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u108 (R u106 Z2165 106) 108),Z5959,(R u108 (R u106 Z2165 106) 108),(R u108 (R u106 Z2165 106) 108)⟩,⟨(R u63 Z3035 63),(R Z6826 u28 28),(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R (R Z484 u26 26) u42 42),Z3980,(R Z7785 u118 118),(R (R Z484 u26 26) u42 42)⟩,⟨(R u90 Z1338 90),Z5157,(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨Z2401,Z6194,Z2401,Z2401⟩,⟨Z3198,(R Z6979 u28 28),Z3198,Z3198⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4266 u22 22) u86 86),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u90 Z1533 90),(R (R Z5314 u22 22) u86 86),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u49 Z2607 49),Z6496,(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3326,(R (R Z7157 u40 40) u104 104),Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3399,(R Z7229 u28 28),(R u65 Z20 65)⟩,⟨Z693,(R (R Z4301 u22 22) u86 86),Z693,Z693⟩,⟨(R Z1630 u24 24),(R (R Z5354 u22 22) u86 86),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2664,(R (R Z6544 u40 40) u104 104),Z2664,Z2664⟩⟩,⟨⟨Z164,Z3632,(R (R Z7416 u40 40) u104 104),Z164⟩,⟨(R u113 (R u65 Z853 65) 113),Z4710,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1919,Z5746,Z1919,Z1919⟩,⟨Z2912,Z6739,Z2912,Z2912⟩⟩,⟨⟨(R u79 Z341 79),Z3811,Z7694,(R u79 Z341 79)⟩,⟨Z1181,(R Z5012 u100 100),Z1181,Z1181⟩,⟨Z2241,(R Z6016 u110 110),Z2241,Z2241⟩,⟨(R (R Z3097 u28 28) u44 44),Z6850,(R (R Z3097 u28 28) u44 44),(R (R Z3097 u28 28) u44 44)⟩⟩,⟨⟨(R u15 Z524 15),(R Z4084 u100 100),(R (R (R (R Z7828 u40 40) u104 104) u110 110) u118 118),(R u15 Z524 15)⟩,⟨(R u90 Z1423 90),(R (R (R Z5200 u22 22) u84 84) u86 86),(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨(R u49 Z2514 49),(R (R Z6268 u40 40) u104 104),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3250 127),(R (R Z7032 u110 110) u118 118),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3458,Z7256,(R u1 Z38 1)⟩,⟨(R u15 Z726 15),(R Z4432 u100 100),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R Z5376 u22 22) u86 86) u100 100),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2706 49),(R (R Z6603 u40 40) u104 104),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u1 Z211 1),Z3666,(R (R Z7461 u40 40) u104 104),(R u1 Z211 1)⟩,⟨Z936,(R Z4783 u84 84),Z936,Z936⟩,⟨Z1957,(R Z5784 u100 100),Z1957,Z1957⟩,⟨Z2966,Z6761,Z2966,Z2966⟩⟩,⟨⟨(R u88 Z391 88),Z3848,(R Z7732 u118 118),(R u88 Z391 88)⟩,⟨(R u90 Z1264 90),(R (R Z5073 u22 22) u86 86),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2313,Z6104,Z2313,Z2313⟩,⟨(R u63 Z3125 63),(R Z6878 u110 110),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z576,Z4140,Z576,Z576⟩,⟨Z1470,(R Z5263 u84 84),Z1470,Z1470⟩,⟨(R u113 Z2536 113),Z6348,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u63 Z3266 63),(R Z7078 u110 110),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3521,(R Z7290 u118 118),(R u65 Z70 65)⟩,⟨(R u79 Z750 79),(R Z4560 u100 100),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1785,(R (R Z5396 u22 22) u86 86),Z1785,Z1785⟩,⟨(R Z2776 u22 22),(R (R (R Z6647 u40 40) u104 104) u118 118),(R Z2776 u22 22),(R Z2776 u22 22)⟩⟩,⟨⟨(R Z270 u22 22),Z3716,(R (R Z7612 u40 40) u104 104),(R Z270 u22 22)⟩,⟨Z980,Z4893,Z980,Z980⟩,⟨Z2083,Z5837,Z2083,Z2083⟩,⟨(R u106 (R u90 Z3007 90) 106),(R Z6791 u118 118),(R u106 (R u90 Z3007 90) 106),(R u106 (R u90 Z3007 90) 106)⟩⟩,⟨⟨(R u65 Z447 65),Z3879,(R Z7766 u118 118),(R u65 Z447 65)⟩,⟨(R u90 Z1326 90),Z5134,(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨Z2356,(R Z6153 u110 110),Z2356,Z2356⟩,⟨Z3183,(R (R Z6910 u40 40) u104 104),Z3183,Z3183⟩⟩,⟨⟨Z608,(R (R (R Z4191 u22 22) u84 84) u86 86),Z608,Z608⟩,⟨Z1500,(R Z5283 u84 84),Z1500,Z1500⟩,⟨(R u113 Z2570 113),(R Z6452 u28 28),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R u127 Z3298 127),(R Z7133 u110 110),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3579,Z7350,(R u65 Z127 65)⟩,⟨(R u79 Z785 79),Z4620,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R Z1842 u44 44),(R Z5608 u100 100),(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨(R u127 Z2846 127),Z6714,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R Z299 u86 86),Z3760,(R (R Z7656 u28 28) u110 110),(R Z299 u86 86)⟩,⟨Z1129,(R Z4935 u84 84),Z1129,Z1129⟩,⟨(R u106 Z2172 106),Z5964,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u127 Z3049 127),Z6830,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u106 Z489 106),(R (R Z3988 u22 22) u86 86),(R Z7794 u118 118),(R u106 Z489 106)⟩,⟨Z1355,Z5162,Z1355,Z1355⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z6206 u40 40) u104 104),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3210,Z6989,Z3210,Z3210⟩⟩,⟨⟨(R u79 Z658 79),(R (R (R Z4273 u22 22) u86 86) u100 100),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1542,(R (R Z5318 u22 22) u86 86),Z1542,Z1542⟩,⟨(R u113 Z2622 113),(R (R Z6508 u40 40) u104 104),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3351,(R Z7170 u118 118),Z3351,Z3351⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3372,(R Z7184 u110 110),(R u1 Z4 1)⟩,⟨Z676,(R (R Z4278 u22 22) u86 86),Z676,Z676⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5340 u22 22) u86 86),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2634 113),(R Z6525 u118 118),(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨Z141,Z3596,(R (R Z7363 u40 40) u104 104),Z141⟩,⟨(R u79 Z790 79),Z4648,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z1879,Z5706,Z1879,Z1879⟩,⟨Z2855,(R (R Z6724 u40 40) u104 104),Z2855,Z2855⟩⟩,⟨⟨(R u15 Z309 15),Z3765,(R (R (R (R Z7671 u28 28) u40 40) u104 104) u118 118),(R u15 Z309 15)⟩,⟨(R Z1150 u24 24),(R (R Z4941 u22 22) u86 86),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R (R u106 Z2187 106) u110 110),(R Z5984 u28 28),(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,⟨(R u127 Z3061 127),(R Z6837 u118 118),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u106 Z498 106),Z4028,(R (R (R Z7801 u40 40) u104 104) u118 118),(R u106 Z498 106)⟩,⟨Z1375,Z5183,Z1375,Z1375⟩,⟨Z2454,(R Z6220 u110 110),Z2454,Z2454⟩,⟨(R (R Z3227 u110 110) u118 118),(R Z6999 u118 118),(R (R Z3227 u110 110) u118 118),(R (R Z3227 u110 110) u118 118)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3418,Z7238,(R u65 Z25 65)⟩,⟨Z705,(R (R Z4308 u22 22) u86 86),Z705,Z705⟩,⟨(R u88 Z1649 88),(R (R (R Z5363 u22 22) u86 86) u100 100),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨Z2671,(R Z6562 u118 118),Z2671,Z2671⟩⟩,⟨⟨(R Z189 u100 100),Z3641,(R (R Z7437 u40 40) u104 104),(R Z189 u100 100)⟩,⟨(R (R Z886 u22 22) u26 26),Z4732,(R (R Z886 u22 22) u26 26),(R (R Z886 u22 22) u26 26)⟩,⟨Z1929,(R Z5755 u100 100),Z1929,Z1929⟩,⟨(R u49 Z2932 49),(R Z6746 u118 118),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z354,Z3820,(R (R Z7712 u40 40) u104 104),Z354⟩,⟨(R u88 (R (R Z1229 u84 84) u86 86) 88),Z5050,(R u88 (R (R Z1229 u84 84) u86 86) 88),(R u88 (R (R Z1229 u84 84) u86 86) 88)⟩,⟨(R u108 Z2275 108),Z6040,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u108 Z3107 108),(R Z6859 u110 110),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u79 Z543 79),Z4100,(R (R Z7838 u110 110) u118 118),(R u79 Z543 79)⟩,⟨(R u90 Z1432 90),(R (R (R Z5206 u22 22) u84 84) u86 86),(R u90 Z1432 90),(R u90 Z1432 90)⟩,⟨(R u113 Z2525 113),Z6292,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3255 127),Z7043,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3467,(R Z7268 u110 110),(R u1 Z43 1)⟩,⟨(R u15 Z732 15),Z4470,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1735,(R (R (R Z5381 u22 22) u86 86) u100 100),Z1735,Z1735⟩,⟨(R u113 Z2739 113),(R (R Z6629 u40 40) u104 104),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3682,(R (R Z7473 u40 40) u104 104),(R u65 Z227 65)⟩,⟨Z960,(R (R Z4790 u22 22) u86 86),Z960,Z960⟩,⟨(R (R Z1975 u110 110) u118 118),Z5802,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨(R (R Z2989 u26 26) u42 42),(R Z6767 u28 28),(R (R Z2989 u26 26) u42 42),(R (R Z2989 u26 26) u42 42)⟩⟩,⟨⟨(R u1 Z408 1),Z3861,(R (R Z7741 u40 40) u104 104),(R u1 Z408 1)⟩,⟨(R u90 Z1315 90),(R (R Z5079 u22 22) u86 86),(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨Z2338,Z6120,Z2338,Z2338⟩,⟨(R u127 Z3152 127),(R Z6883 u118 118),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R (R Z591 u28 28) u44 44),Z4160,(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,⟨Z1481,(R (R Z5268 u84 84) u100 100),Z1481,Z1481⟩,⟨(R u49 Z2542 49),Z6412,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u63 Z3271 63),(R Z7107 u28 28),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3542,(R Z7305 u118 118),(R u1 Z91 1)⟩,⟨(R u79 Z757 79),(R Z4580 u100 100),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1808,(R (R Z5409 u22 22) u86 86),Z1808,Z1808⟩,⟨(R u63 Z2808 63),(R Z6658 u110 110),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨Z277,Z3733,Z7620,Z277⟩,⟨Z1038,Z4910,Z1038,Z1038⟩,⟨(R Z2107 u42 42),Z5875,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z3018,(R (R Z6811 u40 40) u104 104),Z3018,Z3018⟩⟩,⟨⟨Z459,Z3884,(R (R Z7776 u40 40) u104 104),Z459⟩,⟨(R u90 Z1331 90),Z5145,(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨Z2364,(R Z6164 u118 118),Z2364,Z2364⟩,⟨Z3189,(R (R Z6925 u40 40) u104 104),Z3189,Z3189⟩⟩,⟨⟨Z618,(R Z4246 u84 84),Z618,Z618⟩,⟨(R (R Z1521 u22 22) u26 26),(R Z5304 u84 84),(R (R Z1521 u22 22) u26 26),(R (R Z1521 u22 22) u26 26)⟩,⟨(R Z2593 u118 118),(R (R (R Z6468 u28 28) u40 40) u104 104),(R Z2593 u118 118),(R Z2593 u118 118)⟩,⟨Z3318,(R (R Z7145 u40 40) u104 104),Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3378,Z7194,(R u1 Z8 1)⟩,⟨Z682,(R (R Z4284 u22 22) u86 86),Z682,Z682⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5346 u22 22) u86 86),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2647,Z6532,Z2647,Z2647⟩⟩,⟨⟨Z152,Z3614,(R (R Z7380 u40 40) u104 104),Z152⟩,⟨(R u79 Z794 79),Z4692,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1892,Z5717,Z1892,Z1892⟩,⟨(R (R Z2882 u24 24) u40 40),Z6731,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R u15 Z320 15),Z3774,(R (R Z7684 u28 28) u110 110),(R u15 Z320 15)⟩,⟨Z1155,(R (R Z4946 u22 22) u86 86),Z1155,Z1155⟩,⟨(R Z2211 u44 44),Z5996,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z3071,(R (R Z6841 u40 40) u104 104),Z3071,Z3071⟩⟩,⟨⟨(R u106 Z503 106),Z4052,(R Z7814 u110 110),(R u106 Z503 106)⟩,⟨Z1387,Z5191,Z1387,Z1387⟩,⟨(R Z2478 u40 40),Z6244,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u63 Z3234 63),(R (R Z7016 u40 40) u104 104),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3436,Z7242,(R u65 Z29 65)⟩,⟨Z714,Z4324,Z714,Z714⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5368 u22 22) u86 86),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2695 u84 84),Z6572,(R Z2695 u84 84),(R Z2695 u84 84)⟩⟩,⟨⟨(R (R Z193 u84 84) u100 100),Z3649,(R Z7449 u110 110),(R (R Z193 u84 84) u100 100)⟩,⟨(R (R Z913 u84 84) u86 86),(R Z4751 u84 84),(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨Z1933,(R Z5759 u100 100),Z1933,Z1933⟩,⟨(R u113 Z2952 113),(R Z6752 u28 28),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3829,(R (R Z7717 u40 40) u104 104),(R (R Z376 u24 24) u40 40)⟩,⟨(R u88 (R (R Z1234 u84 84) u86 86) 88),(R (R Z5063 u84 84) u100 100),(R u88 (R (R Z1234 u84 84) u86 86) 88),(R u88 (R (R Z1234 u84 84) u86 86) 88)⟩,⟨(R u108 (R u106 Z2284 106) 108),Z6062,(R u108 (R u106 Z2284 106) 108),(R u108 (R u106 Z2284 106) 108)⟩,⟨(R u108 Z3113 108),(R (R (R Z6865 u40 40) u104 104) u110 110),(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R u79 Z551 79),Z4116,(R (R Z7849 u110 110) u118 118),(R u79 Z551 79)⟩,⟨(R Z1445 u84 84),(R Z5238 u84 84),(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R u113 Z2529 113),Z6312,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3259 127),(R Z7051 u118 118),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3493,(R (R (R Z7276 u40 40) u104 104) u118 118),(R u65 Z63 65)⟩,⟨(R u79 Z743 79),Z4508,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u106 Z1756 106),(R (R Z5386 u22 22) u86 86),(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R Z2750 u118 118),(R (R (R Z6637 u40 40) u104 104) u110 110),(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨(R u65 Z238 65),Z3688,(R Z7486 u118 118),(R u65 Z238 65)⟩,⟨(R Z964 u84 84),(R (R Z4797 u22 22) u86 86),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z2001 u40 40),Z5813,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u106 Z2994 106),(R Z6775 u110 110),(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R u1 Z424 1),Z3866,(R (R Z7751 u40 40) u104 104),(R u1 Z424 1)⟩,⟨(R u90 Z1319 90),(R (R Z5084 u22 22) u86 86),(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨(R Z2343 u110 110),Z6132,(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨(R u127 Z3163 127),Z6891,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u108 Z600 108),Z4176,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1492,(R (R Z5274 u84 84) u100 100),Z1492,Z1492⟩,⟨(R u49 Z2546 49),(R (R Z6423 u40 40) u104 104),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3291 127),Z7120,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3559,(R (R (R Z7336 u28 28) u40 40) u104 104),(R u1 Z104 1)⟩,⟨(R u15 Z762 15),Z4590,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1814 u100 100),(R (R Z5413 u22 22) u86 86),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u63 Z2824 63),Z6672,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨Z288,Z3742,(R (R Z7639 u28 28) u110 110),Z288⟩,⟨Z1063,Z4920,Z1063,Z1063⟩,⟨(R u106 Z2116 106),Z5918,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u63 Z3025 63),(R (R (R Z6822 u28 28) u40 40) u104 104),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R Z481 u42 42),Z3942,(R (R Z7781 u40 40) u104 104),(R Z481 u42 42)⟩,⟨(R u90 Z1335 90),(R Z5153 u100 100),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨(R Z2371 u42 42),Z6184,(R Z2371 u42 42),(R Z2371 u42 42)⟩,⟨Z3195,(R Z6972 u28 28),Z3195,Z3195⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4262 u22 22) u86 86),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u90 Z1527 90),(R Z5309 u84 84),(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R u49 Z2597 49),(R (R Z6488 u28 28) u118 118),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3323,(R (R (R Z7154 u40 40) u104 104) u110 110),Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3394,Z7216,(R u1 Z15 1)⟩,⟨Z689,(R (R Z4296 u22 22) u86 86),Z689,Z689⟩,⟨(R (R Z1627 u24 24) u28 28),(R (R Z5351 u22 22) u86 86),(R (R Z1627 u24 24) u28 28),(R (R Z1627 u24 24) u28 28)⟩,⟨Z2657,(R (R Z6541 u40 40) u104 104),Z2657,Z2657⟩⟩,⟨⟨Z161,Z3618,(R (R Z7393 u110 110) u118 118),Z161⟩,⟨(R u49 (R u1 Z830 1) 49),Z4700,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1899,Z5723,Z1899,Z1899⟩,⟨(R u88 Z2892 88),(R Z6736 u28 28),(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u79 Z334 79),Z3799,Z7689,(R u79 Z334 79)⟩,⟨(R u88 Z1161 88),(R (R Z4951 u22 22) u86 86),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u108 Z2223 108),Z6006,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R (R Z3094 u28 28) u44 44),Z6847,(R (R Z3094 u28 28) u44 44),(R (R Z3094 u28 28) u44 44)⟩⟩,⟨⟨(R u15 Z517 15),Z4072,(R (R (R Z7821 u40 40) u104 104) u118 118),(R u15 Z517 15)⟩,⟨Z1392,(R (R (R Z5197 u22 22) u84 84) u86 86),Z1392,Z1392⟩,⟨(R u49 Z2510 49),Z6264,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3247 63),(R (R Z7021 u40 40) u104 104),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨Z35,Z3452,(R (R Z7250 u40 40) u104 104),Z35⟩,⟨(R Z721 u110 110),Z4364,(R Z721 u110 110),(R Z721 u110 110)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5372 u22 22) u86 86),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R Z2699 u84 84) u100 100),(R Z6588 u110 110),(R (R Z2699 u84 84) u100 100),(R (R Z2699 u84 84) u100 100)⟩⟩,⟨⟨(R u1 Z201 1),Z3656,(R (R Z7454 u40 40) u104 104),(R u1 Z201 1)⟩,⟨Z925,(R (R Z4774 u84 84) u100 100),Z925,Z925⟩,⟨Z1943,(R Z5781 u100 100),Z1943,Z1943⟩,⟨(R u113 Z2958 113),Z6756,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u88 Z382 88),Z3842,(R (R Z7728 u110 110) u118 118),(R u88 Z382 88)⟩,⟨(R Z1259 u26 26),(R Z5070 u84 84),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2300,Z6078,Z2300,Z2300⟩,⟨(R u108 Z3117 108),(R Z6870 u110 110),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨Z562,(R (R Z4127 u22 22) u86 86),Z562,Z562⟩,⟨Z1456,(R (R Z5258 u84 84) u100 100),Z1456,Z1456⟩,⟨(R u113 Z2533 113),Z6328,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3263 127),Z7065,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3510,(R Z7287 u110 110),(R u65 Z67 65)⟩,⟨(R u79 Z747 79),Z4538,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1770,(R (R Z5393 u22 22) u86 86),Z1770,Z1770⟩,⟨Z2767,(R (R Z6644 u40 40) u104 104),Z2767,Z2767⟩⟩,⟨⟨Z256,Z3703,(R (R Z7590 u40 40) u104 104),Z256⟩,⟨Z969,Z4858,Z969,Z969⟩,⟨(R Z2027 u104 104),Z5828,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u106 Z3003 106),Z6785,(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R u65 Z440 65),Z3875,Z7756,(R u65 Z440 65)⟩,⟨(R u90 Z1323 90),Z5093,(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨Z2350,(R (R Z6143 u40 40) u104 104),Z2350,Z2350⟩,⟨Z3175,Z6901,Z3175,Z3175⟩⟩,⟨⟨Z605,Z4188,Z605,Z605⟩,⟨Z1496,(R Z5280 u84 84),Z1496,Z1496⟩,⟨(R u49 Z2550 49),(R Z6444 u118 118),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u127 Z3295 127),Z7125,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3575,Z7345,(R u65 Z117 65)⟩,⟨(R u15 Z766 15),Z4610,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1822,(R (R Z5417 u22 22) u86 86),Z1822,Z1822⟩,⟨(R u127 Z2837 127),(R Z6710 u118 118),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R Z296 u86 86),Z3756,(R Z7649 u28 28),(R Z296 u86 86)⟩,⟨(R Z1072 u86 86),(R Z4931 u84 84),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u108 (R u106 Z2166 106) 108),Z5960,(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨(R u63 Z3036 63),(R (R Z6827 u28 28) u118 118),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R (R Z485 u26 26) u42 42),(R Z3982 u84 84),(R Z7791 u110 110),(R (R Z485 u26 26) u42 42)⟩,⟨(R u90 Z1339 90),Z5159,(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6196,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3200,Z6982,Z3200,Z3200⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4268 u22 22) u86 86),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1536,(R (R Z5315 u22 22) u86 86),Z1536,Z1536⟩,⟨(R u49 Z2608 49),Z6500,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3327,(R Z7159 u110 110),Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3412,(R (R (R Z7231 u28 28) u40 40) u104 104),(R u65 Z21 65)⟩,⟨Z694,(R (R Z4302 u22 22) u86 86),Z694,Z694⟩,⟨(R (R Z1631 u24 24) u28 28),(R (R Z5359 u22 22) u86 86),(R (R Z1631 u24 24) u28 28),(R (R Z1631 u24 24) u28 28)⟩,⟨Z2665,Z6546,Z2665,Z2665⟩⟩,⟨⟨Z165,Z3633,(R Z7424 u28 28),Z165⟩,⟨(R u113 (R u65 Z856 65) 113),Z4718,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1920,Z5747,Z1920,Z1920⟩,⟨(R u49 Z2917 49),Z6740,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u79 Z343 79),Z3813,(R Z7695 u118 118),(R u79 Z343 79)⟩,⟨(R u88 Z1216 88),Z5024,(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨(R u108 (R u106 Z2269 106) 108),Z6026,(R u108 (R u106 Z2269 106) 108),(R u108 (R u106 Z2269 106) 108)⟩,⟨Z3099,(R Z6852 u110 110),Z3099,Z3099⟩⟩,⟨⟨(R u15 Z525 15),Z4086,(R (R (R Z7829 u40 40) u104 104) u110 110),(R u15 Z525 15)⟩,⟨(R u90 Z1424 90),(R (R (R Z5202 u22 22) u84 84) u86 86),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u49 Z2515 49),Z6272,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3251 127),(R Z7033 u110 110),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3460,(R (R Z7258 u40 40) u104 104),(R u1 Z39 1)⟩,⟨(R u15 Z727 15),Z4452,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1712,(R (R (R Z5377 u22 22) u86 86) u100 100),Z1712,Z1712⟩,⟨(R u49 Z2707 49),(R (R Z6604 u40 40) u104 104),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3668,Z7467,(R u1 Z213 1)⟩,⟨Z938,(R (R Z4786 u22 22) u86 86),Z938,Z938⟩,⟨(R (R (R Z1971 u104 104) u110 110) u118 118),(R Z5785 u100 100),(R (R (R Z1971 u104 104) u110 110) u118 118),(R (R (R Z1971 u104 104) u110 110) u118 118)⟩,⟨Z2976,(R Z6762 u118 118),Z2976,Z2976⟩⟩,⟨⟨(R u88 Z393 88),Z3849,Z7733,(R u88 Z393 88)⟩,⟨(R u90 Z1265 90),(R (R Z5075 u22 22) u86 86),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2314,Z6107,Z2314,Z2314⟩,⟨(R u63 Z3127 63),(R (R Z6879 u110 110) u118 118),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R Z587 u44 44),Z4144,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1471,(R Z5264 u84 84),Z1471,Z1471⟩,⟨(R u113 Z2537 113),(R Z6402 u28 28),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 Z3267 63),Z7097,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3524,Z7291,(R u65 Z71 65)⟩,⟨(R u79 Z751 79),(R Z4568 u100 100),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1786,(R (R Z5404 u22 22) u86 86),Z1786,Z1786⟩,⟨(R Z2777 u22 22),(R (R (R Z6648 u40 40) u104 104) u118 118),(R Z2777 u22 22),(R Z2777 u22 22)⟩⟩,⟨⟨(R Z271 u22 22),Z3719,(R (R (R Z7614 u40 40) u104 104) u110 110),(R Z271 u22 22)⟩,⟨Z986,Z4900,Z986,Z986⟩,⟨Z2095,Z5856,Z2095,Z2095⟩,⟨(R u106 Z3008 106),Z6792,(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u65 Z449 65),Z3880,Z7767,(R u65 Z449 65)⟩,⟨(R u90 Z1327 90),Z5135,(R u90 Z1327 90),(R u90 Z1327 90)⟩,⟨Z2357,(R Z6154 u110 110),Z2357,Z2357⟩,⟨Z3184,(R Z6913 u110 110),Z3184,Z3184⟩⟩,⟨⟨(R u108 Z609 108),(R Z4196 u84 84),(R u108 Z609 108),(R u108 Z609 108)⟩,⟨Z1503,(R Z5284 u84 84),Z1503,Z1503⟩,⟨(R u113 Z2571 113),(R Z6454 u28 28),(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨(R u127 Z3299 127),(R Z7135 u118 118),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3589,(R Z7351 u118 118),(R u65 Z128 65)⟩,⟨(R u79 Z786 79),Z4628,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R (R Z1843 u40 40) u44 44),Z5659,(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨(R u127 Z2847 127),Z6715,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z300,Z3761,(R (R (R Z7660 u28 28) u40 40) u104 104),Z300⟩,⟨Z1141,(R Z4936 u84 84),Z1141,Z1141⟩,⟨(R u108 (R u106 Z2176 106) 108),Z5967,(R u108 (R u106 Z2176 106) 108),(R u108 (R u106 Z2176 106) 108)⟩,⟨(R u127 Z3050 127),Z6831,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u106 Z492 106),Z3992,Z7795,(R u106 Z492 106)⟩,⟨Z1356,Z5163,Z1356,Z1356⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z6207 u40 40) u104 104),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3216,(R Z6990 u118 118),Z3216,Z3216⟩⟩,⟨⟨(R u79 Z659 79),(R (R (R Z4274 u22 22) u86 86) u100 100),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u90 Z1545 90),(R (R Z5319 u22 22) u86 86),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u113 Z2623 113),Z6510,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3352,Z7175,Z3352,Z3352⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3373,(R Z7186 u118 118),(R u1 Z5 1)⟩,⟨Z677,(R (R Z4279 u22 22) u86 86),Z677,Z677⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5341 u22 22) u86 86),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2635 113),(R Z6526 u118 118),(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨Z146,Z3601,(R (R Z7370 u40 40) u104 104),Z146⟩,⟨(R u79 Z791 79),Z4676,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1880,(R Z5708 u100 100),Z1880,Z1880⟩,⟨Z2859,(R Z6727 u110 110),Z2859,Z2859⟩⟩,⟨⟨(R u15 Z315 15),Z3769,(R (R (R Z7672 u28 28) u40 40) u104 104),(R u15 Z315 15)⟩,⟨(R Z1151 u24 24),(R (R (R Z4942 u22 22) u86 86) u100 100),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2189,Z5988,Z2189,Z2189⟩,⟨(R u127 Z3062 127),Z6838,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u90 Z499 90),Z4032,(R (R Z7802 u40 40) u104 104),(R u90 Z499 90)⟩,⟨Z1376,Z5186,Z1376,Z1376⟩,⟨(R (R Z2475 u40 40) u44 44),(R Z6225 u118 118),(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨(R (R Z3228 u110 110) u118 118),Z7000,(R (R Z3228 u110 110) u118 118),(R (R Z3228 u110 110) u118 118)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3420,Z7239,(R u65 Z26 65)⟩,⟨Z708,(R (R Z4310 u22 22) u86 86),Z708,Z708⟩,⟨(R u88 Z1650 88),(R (R Z5364 u22 22) u86 86),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨Z2678,(R Z6564 u118 118),Z2678,Z2678⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),Z3642,(R Z7440 u110 110),(R (R Z190 u84 84) u100 100)⟩,⟨(R Z887 u22 22),(R (R Z4735 u22 22) u86 86),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z1930,(R Z5756 u100 100),Z1930,Z1930⟩,⟨(R u113 Z2940 113),Z6747,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z364,Z3823,(R (R (R Z7714 u40 40) u104 104) u110 110),Z364⟩,⟨(R u88 (R (R Z1230 u84 84) u86 86) 88),Z5053,(R u88 (R (R Z1230 u84 84) u86 86) 88),(R u88 (R (R Z1230 u84 84) u86 86) 88)⟩,⟨(R u108 Z2278 108),Z6052,(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨Z3108,Z6860,Z3108,Z3108⟩⟩,⟨⟨(R u79 Z544 79),Z4104,(R Z7839 u110 110),(R u79 Z544 79)⟩,⟨(R u90 Z1433 90),(R (R (R Z5207 u22 22) u84 84) u86 86),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u113 Z2526 113),Z6300,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3256 127),(R (R Z7046 u40 40) u104 104),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3488,(R (R Z7272 u40 40) u104 104),(R u1 Z44 1)⟩,⟨(R u15 Z735 15),Z4492,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1736 u42 42),(R (R Z5382 u22 22) u86 86),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u113 Z2743 113),(R (R Z6630 u40 40) u104 104),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3683,(R Z7475 u110 110),(R u65 Z232 65)⟩,⟨Z961,(R (R Z4794 u22 22) u86 86),Z961,Z961⟩,⟨(R (R (R Z1976 u104 104) u110 110) u118 118),Z5807,(R (R (R Z1976 u104 104) u110 110) u118 118),(R (R (R Z1976 u104 104) u110 110) u118 118)⟩,⟨(R (R Z2990 u26 26) u42 42),Z6768,(R (R Z2990 u26 26) u42 42),(R (R Z2990 u26 26) u42 42)⟩⟩,⟨⟨(R u1 Z411 1),Z3862,(R Z7746 u118 118),(R u1 Z411 1)⟩,⟨(R u90 Z1316 90),(R (R Z5080 u22 22) u86 86),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2339,Z6125,Z2339,Z2339⟩,⟨(R u127 Z3153 127),Z6884,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z593,Z4168,Z593,Z593⟩,⟨Z1482,(R (R Z5271 u84 84) u100 100),Z1482,Z1482⟩,⟨(R u49 Z2543 49),Z6416,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u63 Z3272 63),(R (R (R Z7111 u28 28) u40 40) u104 104),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3543,Z7321,(R u1 Z92 1)⟩,⟨(R u15 Z759 15),(R Z4584 u100 100),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1809,(R (R Z5410 u22 22) u86 86),Z1809,Z1809⟩,⟨(R u63 Z2811 63),(R Z6660 u110 110),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨Z282,Z3735,(R Z7621 u118 118),Z282⟩,⟨(R Z1045 u22 22),Z4912,(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨(R Z2108 u42 42),Z5879,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u63 Z3019 63),(R Z6816 u118 118),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z460,Z3885,(R (R (R Z7778 u40 40) u104 104) u110 110),Z460⟩,⟨(R u90 Z1332 90),Z5147,(R u90 Z1332 90),(R u90 Z1332 90)⟩,⟨Z2368,Z6168,Z2368,Z2368⟩,⟨Z3190,Z6929,Z3190,Z3190⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4254 u22 22) u86 86),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R (R Z1522 u22 22) u26 26),(R Z5306 u84 84),(R (R Z1522 u22 22) u26 26),(R (R Z1522 u22 22) u26 26)⟩,⟨Z2594,(R Z6470 u28 28),Z2594,Z2594⟩,⟨Z3319,(R Z7148 u110 110),Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3380,(R (R Z7195 u40 40) u104 104),(R u1 Z9 1)⟩,⟨Z683,(R (R Z4290 u22 22) u86 86),Z683,Z683⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5348 u22 22) u86 86),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2652,Z6536,Z2652,Z2652⟩⟩,⟨⟨Z158,Z3615,(R (R (R Z7381 u40 40) u104 104) u118 118),Z158⟩,⟨Z810,Z4694,Z810,Z810⟩,⟨Z1893,Z5719,Z1893,Z1893⟩,⟨(R (R Z2883 u24 24) u40 40),Z6732,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨Z323,Z3793,(R (R Z7685 u28 28) u118 118),Z323⟩,⟨(R u88 Z1156 88),(R (R Z4948 u22 22) u86 86),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R Z2212 u44 44),(R (R Z6002 u40 40) u104 104),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3073,(R Z6844 u110 110),Z3073,Z3073⟩⟩,⟨⟨(R u106 (R u90 Z504 90) 106),(R (R Z4058 u22 22) u86 86),(R Z7815 u118 118),(R u106 (R u90 Z504 90) 106)⟩,⟨Z1388,(R (R (R Z5193 u22 22) u84 84) u86 86),Z1388,Z1388⟩,⟨(R (R Z2479 u40 40) u44 44),(R Z6248 u28 28),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨(R u63 Z3237 63),(R (R (R Z7018 u40 40) u104 104) u110 110),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3437,(R Z7244 u110 110),(R u65 Z30 65)⟩,⟨Z718,(R Z4332 u100 100),Z718,Z718⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5369 u22 22) u86 86),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R Z2696 u84 84) u100 100),(R (R Z6575 u40 40) u104 104),(R (R Z2696 u84 84) u100 100),(R (R Z2696 u84 84) u100 100)⟩⟩,⟨⟨Z194,Z3651,Z7450,Z194⟩,⟨Z917,(R (R Z4752 u22 22) u86 86),Z917,Z917⟩,⟨Z1934,(R Z5760 u100 100),Z1934,Z1934⟩,⟨(R u113 Z2953 113),Z6753,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3830,(R Z7719 u110 110),(R (R Z377 u24 24) u40 40)⟩,⟨Z1235,(R Z5067 u84 84),Z1235,Z1235⟩,⟨(R u108 Z2287 108),(R (R Z6074 u40 40) u104 104),(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨(R u108 Z3114 108),(R (R Z6866 u40 40) u104 104),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u79 Z555 79),Z4120,(R Z7850 u110 110),(R u79 Z555 79)⟩,⟨Z1447,(R Z5241 u84 84),Z1447,Z1447⟩,⟨(R u113 Z2530 113),(R (R Z6322 u40 40) u104 104),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3260 127),Z7057,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3495,(R (R Z7277 u40 40) u104 104),(R u65 Z64 65)⟩,⟨(R u79 Z744 79),Z4512,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u106 Z1758 106),(R (R Z5387 u22 22) u86 86),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨Z2755,(R (R (R Z6639 u40 40) u104 104) u110 110),Z2755,Z2755⟩⟩,⟨⟨(R u65 Z239 65),Z3697,(R (R (R Z7571 u28 28) u40 40) u104 104),(R u65 Z239 65)⟩,⟨(R Z965 u84 84),(R (R Z4798 u22 22) u86 86),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R Z2002 u40 40),Z5814,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u106 Z2997 106),(R Z6777 u118 118),(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R u1 Z426 1),Z3868,(R (R (R Z7752 u40 40) u104 104) u118 118),(R u1 Z426 1)⟩,⟨(R u90 Z1320 90),(R (R Z5085 u22 22) u86 86),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨(R Z2344 u110 110),Z6136,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R u127 Z3164 127),(R (R Z6894 u40 40) u104 104),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u108 Z601 108),Z4178,(R u108 Z601 108),(R u108 Z601 108)⟩,⟨Z1493,(R (R Z5276 u84 84) u100 100),Z1493,Z1493⟩,⟨(R u49 Z2547 49),(R (R Z6424 u40 40) u104 104),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u127 Z3292 127),(R (R Z7121 u40 40) u104 104),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨Z113,Z3560,(R Z7340 u28 28),Z113⟩,⟨(R u15 Z763 15),Z4592,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z1815 u100 100),(R (R Z5414 u22 22) u86 86),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u63 Z2826 63),(R (R Z6694 u110 110) u118 118),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z291,Z3745,(R (R Z7641 u28 28) u118 118),Z291⟩,⟨Z1064,(R (R (R Z4921 u22 22) u84 84) u86 86),Z1064,Z1064⟩,⟨Z2135,Z5957,Z2135,Z2135⟩,⟨(R u63 Z3030 63),(R Z6823 u28 28),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R (R Z482 u26 26) u42 42),Z3974,(R Z7783 u110 110),(R (R Z482 u26 26) u42 42)⟩,⟨(R u90 Z1336 90),(R Z5155 u100 100),(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨Z2372,(R Z6188 u28 28),Z2372,Z2372⟩,⟨Z3196,(R (R (R Z6975 u28 28) u40 40) u104 104),Z3196,Z3196⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4263 u22 22) u86 86),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1530,(R Z5311 u84 84),Z1530,Z1530⟩,⟨(R u49 Z2598 49),(R Z6490 u28 28),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3324,(R (R Z7155 u40 40) u104 104),Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3395,(R (R Z7220 u40 40) u104 104),(R u1 Z18 1)⟩,⟨Z690,(R (R Z4298 u22 22) u86 86),Z690,Z690⟩,⟨(R (R Z1628 u24 24) u28 28),(R (R Z5352 u22 22) u86 86),(R (R Z1628 u24 24) u28 28),(R (R Z1628 u24 24) u28 28)⟩,⟨Z2658,(R (R Z6542 u40 40) u104 104),Z2658,Z2658⟩⟩,⟨⟨Z162,Z3619,(R Z7395 u118 118),Z162⟩,⟨(R u49 (R u1 Z831 1) 49),Z4704,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1906,Z5724,Z1906,Z1906⟩,⟨(R u88 Z2903 88),Z6737,(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R u79 Z335 79),Z3800,(R (R Z7690 u40 40) u104 104),(R u79 Z335 79)⟩,⟨(R u88 Z1162 88),Z5003,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u108 Z2224 108),Z6008,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R (R Z3095 u28 28) u44 44),Z6848,(R (R Z3095 u28 28) u44 44),(R (R Z3095 u28 28) u44 44)⟩⟩,⟨⟨(R u15 Z518 15),Z4074,(R (R Z7822 u40 40) u104 104),(R u15 Z518 15)⟩,⟨Z1393,(R (R (R (R Z5198 u22 22) u84 84) u86 86) u100 100),Z1393,Z1393⟩,⟨(R u49 Z2511 49),(R (R Z6266 u40 40) u104 104),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3248 127),(R Z7025 u118 118),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3454,Z7254,(R u1 Z36 1)⟩,⟨(R Z722 u110 110),Z4368,(R Z722 u110 110),(R Z722 u110 110)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z5373 u22 22) u86 86) u100 100),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2700,(R Z6596 u118 118),Z2700,Z2700⟩⟩,⟨⟨(R u1 Z206 1),Z3661,(R Z7457 u110 110),(R u1 Z206 1)⟩,⟨Z934,(R Z4775 u84 84),Z934,Z934⟩,⟨Z1944,(R Z5782 u100 100),Z1944,Z1944⟩,⟨Z2961,(R (R Z6757 u40 40) u104 104),Z2961,Z2961⟩⟩,⟨⟨(R u88 Z385 88),Z3845,(R Z7730 u118 118),(R u88 Z385 88)⟩,⟨(R Z1260 u26 26),(R Z5071 u84 84),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2301,Z6080,Z2301,Z2301⟩,⟨Z3119,Z6871,Z3119,Z3119⟩⟩,⟨⟨Z565,(R (R Z4128 u22 22) u86 86),Z565,Z565⟩,⟨Z1464,(R Z5259 u84 84),Z1464,Z1464⟩,⟨(R u113 Z2534 113),(R Z6334 u110 110),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3264,Z7073,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3514,(R (R Z7288 u110 110) u118 118),(R u65 Z68 65)⟩,⟨(R u79 Z748 79),Z4542,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1773,(R (R Z5394 u22 22) u86 86),Z1773,Z1773⟩,⟨Z2774,(R (R (R Z6645 u40 40) u104 104) u118 118),Z2774,Z2774⟩⟩,⟨⟨Z262,Z3704,(R Z7593 u110 110),Z262⟩,⟨Z973,(R Z4859 u100 100),Z973,Z973⟩,⟨(R Z2028 u104 104),Z5831,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u90 Z3004 90),(R (R Z6786 u40 40) u104 104),(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R u65 Z441 65),Z3876,(R Z7763 u110 110),(R u65 Z441 65)⟩,⟨(R u90 Z1324 90),Z5126,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2351,(R (R Z6144 u40 40) u104 104),Z2351,Z2351⟩,⟨Z3177,(R Z6905 u28 28),Z3177,Z3177⟩⟩,⟨⟨(R u108 Z606 108),(R (R (R Z4189 u22 22) u84 84) u86 86),(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z1497,(R Z5281 u84 84),Z1497,Z1497⟩,⟨(R u49 Z2551 49),Z6448,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨(R u127 Z3296 127),Z7129,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3577,(R (R Z7346 u40 40) u104 104),(R u65 Z118 65)⟩,⟨(R u15 Z767 15),Z4616,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1828,Z5463,Z1828,Z1828⟩,⟨(R u127 Z2840 127),(R Z6712 u118 118),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R Z297 u86 86),Z3758,(R (R Z7650 u28 28) u118 118),(R Z297 u86 86)⟩,⟨(R Z1074 u86 86),(R Z4932 u84 84),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u106 Z2170 106),Z5961,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u63 Z3037 63),(R Z6828 u28 28),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z486,(R Z3984 u84 84),(R (R Z7792 u110 110) u118 118),Z486⟩,⟨(R u90 Z1340 90),Z5160,(R u90 Z1340 90),(R u90 Z1340 90)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6200,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3201,(R (R Z6985 u40 40) u104 104),Z3201,Z3201⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4270 u22 22) u86 86),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u90 Z1538 90),(R (R Z5316 u22 22) u86 86),(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u49 Z2610 49),(R (R Z6505 u40 40) u104 104),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3342,(R Z7161 u118 118),Z3342,Z3342⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3413,(R Z7235 u28 28),(R u65 Z22 65)⟩,⟨Z695,(R (R Z4303 u22 22) u86 86),Z695,Z695⟩,⟨(R u88 Z1643 88),(R (R Z5360 u22 22) u86 86),(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨Z2666,Z6548,Z2666,Z2666⟩⟩,⟨⟨Z172,Z3635,(R (R (R Z7427 u28 28) u40 40) u104 104),Z172⟩,⟨(R u113 (R u65 Z857 65) 113),Z4720,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1922,Z5749,Z1922,Z1922⟩,⟨(R u49 Z2920 49),(R (R Z6741 u40 40) u104 104),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u79 Z344 79),Z3814,(R (R Z7698 u40 40) u104 104),(R u79 Z344 79)⟩,⟨(R u88 Z1217 88),Z5025,(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨(R u108 (R u106 Z2271 106) 108),Z6028,(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,⟨(R u108 Z3100 108),(R Z6854 u118 118),(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u15 Z530 15),Z4088,(R (R (R Z7830 u40 40) u104 104) u118 118),(R u15 Z530 15)⟩,⟨Z1426,(R (R (R Z5203 u22 22) u84 84) u86 86),Z1426,Z1426⟩,⟨(R u49 Z2518 49),(R Z6280 u110 110),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3252 127),(R Z7034 u118 118),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3463,(R Z7261 u110 110),(R u1 Z40 1)⟩,⟨(R u15 Z728 15),Z4460,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1724,(R (R (R Z5378 u22 22) u86 86) u100 100),Z1724,Z1724⟩,⟨(R u49 Z2713 49),Z6608,(R u49 Z2713 49),(R u49 Z2713 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3670,(R (R (R Z7470 u40 40) u104 104) u110 110),(R u65 Z221 65)⟩,⟨Z940,(R (R Z4787 u22 22) u86 86),Z940,Z940⟩,⟨(R (R Z1972 u104 104) u110 110),(R Z5788 u100 100),(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,⟨(R Z2986 u42 42),Z6763,(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u88 Z396 88),Z3854,(R (R Z7734 u40 40) u104 104),(R u88 Z396 88)⟩,⟨(R u90 Z1267 90),(R (R Z5076 u22 22) u86 86),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2315,Z6108,Z2315,Z2315⟩,⟨(R u63 Z3128 63),(R Z6880 u110 110),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R (R Z588 u28 28) u44 44),Z4146,(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,⟨Z1478,(R Z5265 u84 84),Z1478,Z1478⟩,⟨(R u113 Z2538 113),(R Z6404 u28 28),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u63 Z3268 63),(R (R Z7100 u40 40) u104 104),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨Z87,Z3536,(R Z7292 u118 118),Z87⟩,⟨(R u79 Z752 79),(R Z4569 u100 100),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1788,(R (R Z5405 u22 22) u86 86),Z1788,Z1788⟩,⟨(R Z2778 u22 22),(R (R Z6650 u40 40) u104 104),(R Z2778 u22 22),(R Z2778 u22 22)⟩⟩,⟨⟨(R Z272 u22 22),Z3721,(R (R Z7615 u40 40) u104 104),(R Z272 u22 22)⟩,⟨(R (R Z995 u24 24) u28 28),Z4903,(R (R Z995 u24 24) u28 28),(R (R Z995 u24 24) u28 28)⟩,⟨Z2096,Z5865,Z2096,Z2096⟩,⟨(R u90 Z3009 90),(R Z6806 u28 28),(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R u65 Z450 65),Z3881,(R Z7768 u118 118),(R u65 Z450 65)⟩,⟨(R u90 Z1328 90),(R Z5138 u100 100),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2358,(R Z6156 u110 110),Z2358,Z2358⟩,⟨Z3185,Z6914,Z3185,Z3185⟩⟩,⟨⟨(R u108 Z610 108),(R Z4206 u84 84),(R u108 Z610 108),(R u108 Z610 108)⟩,⟨Z1504,(R Z5300 u84 84),Z1504,Z1504⟩,⟨(R u113 Z2575 113),(R Z6460 u28 28),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨(R u127 Z3300 127),Z7137,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3591,Z7352,(R u65 Z129 65)⟩,⟨(R u79 Z787 79),Z4632,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R (R Z1844 u40 40) u44 44),Z5660,(R (R Z1844 u40 40) u44 44),(R (R Z1844 u40 40) u44 44)⟩,⟨(R u127 Z2849 127),(R Z6719 u28 28),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u15 Z302 15),Z3762,(R (R (R Z7667 u28 28) u40 40) u104 104),(R u15 Z302 15)⟩,⟨Z1142,(R (R Z4937 u22 22) u86 86),Z1142,Z1142⟩,⟨(R u108 (R u106 Z2177 106) 108),Z5968,(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨(R u127 Z3051 127),(R (R Z6832 u40 40) u104 104),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u106 (R u90 Z495 90) 106),(R Z4010 u100 100),(R (R Z7797 u40 40) u104 104),(R u106 (R u90 Z495 90) 106)⟩,⟨(R Z1364 u28 28),Z5164,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z6208 u40 40) u104 104),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R (R Z3224 u110 110) u118 118),(R (R Z6994 u40 40) u104 104),(R (R Z3224 u110 110) u118 118),(R (R Z3224 u110 110) u118 118)⟩⟩,⟨⟨(R u79 Z660 79),(R (R (R Z4275 u22 22) u86 86) u100 100),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1550 u86 86),(R (R Z5323 u22 22) u86 86),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u113 Z2624 113),(R Z6517 u110 110),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3355,(R Z7176 u28 28),Z3355,Z3355⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3375,Z7187,(R u1 Z6 1)⟩,⟨Z678,(R (R Z4280 u22 22) u86 86),Z678,Z678⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R (R Z5342 u22 22) u86 86) u100 100),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2636 113),(R Z6527 u118 118),(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨Z149,Z3602,(R (R Z7377 u40 40) u104 104),Z149⟩,⟨(R u79 Z792 79),Z4684,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1881,(R Z5714 u100 100),Z1881,Z1881⟩,⟨Z2860,Z6728,Z2860,Z2860⟩⟩,⟨⟨(R u15 Z317 15),Z3771,(R (R Z7676 u28 28) u118 118),(R u15 Z317 15)⟩,⟨(R Z1153 u24 24),(R (R Z4943 u22 22) u86 86),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2203,Z5990,Z2203,Z2203⟩,⟨(R u127 Z3063 127),Z6839,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u106 Z500 106),Z4040,(R Z7804 u110 110),(R u106 Z500 106)⟩,⟨Z1381,Z5189,Z1381,Z1381⟩,⟨(R (R Z2476 u40 40) u44 44),(R Z6228 u118 118),(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,⟨(R (R Z3229 u110 110) u118 118),(R (R Z7002 u40 40) u104 104),(R (R Z3229 u110 110) u118 118),(R (R Z3229 u110 110) u118 118)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3432,Z7240,(R u65 Z27 65)⟩,⟨Z709,(R (R Z4312 u22 22) u86 86),Z709,Z709⟩,⟨Z1655,(R (R Z5365 u22 22) u86 86),Z1655,Z1655⟩,⟨Z2684,Z6566,Z2684,Z2684⟩⟩,⟨⟨(R (R Z191 u84 84) u100 100),Z3644,(R Z7442 u118 118),(R (R Z191 u84 84) u100 100)⟩,⟨(R Z888 u26 26),Z4742,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1931,(R Z5757 u100 100),Z1931,Z1931⟩,⟨(R u113 Z2943 113),Z6749,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R Z374 u24 24),Z3826,(R (R Z7715 u40 40) u104 104),(R Z374 u24 24)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R (R (R Z5057 u22 22) u84 84) u86 86),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨(R u108 (R u106 Z2280 106) 108),(R Z6054 u28 28),(R u108 (R u106 Z2280 106) 108),(R u108 (R u106 Z2280 106) 108)⟩,⟨(R u108 Z3111 108),Z6862,(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R u79 Z545 79),Z4112,(R Z7840 u118 118),(R u79 Z545 79)⟩,⟨(R u90 Z1436 90),(R Z5213 u84 84),(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨(R u113 Z2527 113),(R Z6304 u28 28),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3257 127),(R Z7049 u110 110),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3489,(R (R (R Z7274 u40 40) u104 104) u110 110),(R u1 Z45 1)⟩,⟨(R u15 Z741 15),Z4496,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1737 u42 42),(R (R Z5384 u22 22) u86 86),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u113 Z2744 113),(R (R Z6631 u40 40) u104 104),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3684,(R (R Z7484 u110 110) u118 118),(R u65 Z233 65)⟩,⟨Z962,(R (R Z4795 u22 22) u86 86),Z962,Z962⟩,⟨Z1989,Z5809,Z1989,Z1989⟩,⟨(R (R Z2991 u26 26) u42 42),Z6769,(R (R Z2991 u26 26) u42 42),(R (R Z2991 u26 26) u42 42)⟩⟩,⟨⟨(R u1 Z414 1),Z3863,(R (R Z7748 u40 40) u104 104),(R u1 Z414 1)⟩,⟨(R u90 Z1317 90),(R (R Z5082 u22 22) u86 86),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2341,Z6126,Z2341,Z2341⟩,⟨(R u127 Z3154 127),Z6888,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u108 Z595 108),Z4172,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1490,(R (R Z5272 u84 84) u100 100),Z1490,Z1490⟩,⟨(R u49 Z2544 49),Z6420,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u63 Z3273 63),(R (R Z7114 u28 28) u110 110),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3553,(R (R Z7325 u40 40) u104 104),(R u1 Z100 1)⟩,⟨(R u15 Z760 15),(R Z4585 u100 100),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1812 u100 100),(R (R Z5411 u22 22) u86 86),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u63 Z2814 63),(R Z6668 u118 118),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z284,Z3739,(R Z7633 u28 28),Z284⟩,⟨(R Z1046 u22 22),Z4916,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u106 Z2110 106),Z5890,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u63 Z3023 63),(R Z6819 u28 28),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z470,Z3886,(R (R Z7779 u40 40) u104 104),Z470⟩,⟨(R u90 Z1333 90),(R Z5148 u100 100),(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨(R Z2369 u42 42),Z6172,(R Z2369 u42 42),(R Z2369 u42 42)⟩,⟨Z3191,(R (R Z6964 u40 40) u104 104),Z3191,Z3191⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4255 u22 22) u86 86),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R (R Z1525 u22 22) u26 26),(R Z5307 u84 84),(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨(R u49 Z2595 49),(R Z6472 u28 28),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3320,(R Z7150 u118 118),Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3382,(R Z7198 u110 110),(R u1 Z12 1)⟩,⟨Z684,(R (R Z4292 u22 22) u86 86),Z684,Z684⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5349 u22 22) u86 86),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2655,Z6538,Z2655,Z2655⟩⟩,⟨⟨Z159,Z3616,(R (R Z7382 u40 40) u104 104),Z159⟩,⟨(R u49 (R u1 Z821 1) 49),Z4696,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1894,Z5720,Z1894,Z1894⟩,⟨(R (R Z2884 u24 24) u40 40),Z6733,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u79 Z328 79),Z3794,(R (R Z7687 u28 28) u118 118),(R u79 Z328 79)⟩,⟨(R u88 Z1158 88),(R (R Z4949 u22 22) u86 86),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R Z2214 u44 44),(R (R Z6003 u40 40) u104 104),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3082,Z6845,Z3082,Z3082⟩⟩,⟨⟨Z512,(R (R Z4060 u22 22) u86 86),(R (R (R Z7819 u40 40) u104 104) u110 110),Z512⟩,⟨Z1389,(R (R (R Z5195 u22 22) u84 84) u86 86),Z1389,Z1389⟩,⟨(R (R Z2504 u104 104) u110 110),Z6256,(R (R Z2504 u104 104) u110 110),(R (R Z2504 u104 104) u110 110)⟩,⟨(R u63 Z3238 63),(R (R Z7019 u40 40) u104 104),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3439,Z7245,(R u65 Z32 65)⟩,⟨(R Z719 u110 110),Z4336,(R Z719 u110 110),(R Z719 u110 110)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5370 u22 22) u86 86),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R Z2697 u84 84) u100 100),(R (R Z6576 u40 40) u104 104),(R (R Z2697 u84 84) u100 100),(R (R Z2697 u84 84) u100 100)⟩⟩,⟨⟨(R u1 Z195 1),Z3652,(R Z7451 u118 118),(R u1 Z195 1)⟩,⟨Z922,Z4759,Z922,Z922⟩,⟨Z1941,(R Z5766 u100 100),Z1941,Z1941⟩,⟨(R u113 Z2955 113),Z6754,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3831,(R Z7721 u118 118),(R (R Z378 u24 24) u40 40)⟩,⟨Z1247,(R Z5068 u84 84),Z1247,Z1247⟩,⟨(R u108 (R Z2293 u100 100) 108),(R (R Z6075 u40 40) u104 104),(R u108 (R Z2293 u100 100) 108),(R u108 (R Z2293 u100 100) 108)⟩,⟨Z3115,(R (R (R Z6867 u40 40) u104 104) u118 118),Z3115,Z3115⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4125 u22 22) u86 86),(R (R Z7851 u110 110) u118 118),(R u79 Z556 79)⟩,⟨Z1452,(R (R Z5248 u84 84) u100 100),Z1452,Z1452⟩,⟨(R u113 Z2531 113),(R (R Z6323 u40 40) u104 104),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3261 127),(R (R Z7061 u40 40) u104 104),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3496,(R Z7279 u110 110),(R u65 Z65 65)⟩,⟨(R u79 Z745 79),Z4518,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1761 u100 100),(R (R Z5388 u22 22) u86 86),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2761,(R (R (R Z6640 u40 40) u104 104) u110 110),Z2761,Z2761⟩⟩,⟨⟨Z247,Z3699,(R (R Z7581 u40 40) u104 104),Z247⟩,⟨(R Z966 u84 84),Z4832,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z2024 u104 104),Z5815,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u106 (R u90 Z3001 90) 106),Z6778,(R u106 (R u90 Z3001 90) 106),(R u106 (R u90 Z3001 90) 106)⟩⟩,⟨⟨(R u65 Z434 65),Z3873,(R (R Z7753 u40 40) u104 104),(R u65 Z434 65)⟩,⟨(R u90 Z1321 90),(R (R Z5086 u22 22) u86 86),(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨(R Z2345 u110 110),Z6140,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R u127 Z3165 127),(R Z6897 u110 110),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z602,Z4180,Z602,Z602⟩,⟨Z1494,(R Z5277 u84 84),Z1494,Z1494⟩,⟨(R u49 Z2548 49),Z6426,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u127 Z3293 127),Z7122,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3561,(R Z7342 u28 28),(R u65 Z115 65)⟩,⟨(R u15 Z764 15),Z4600,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1817,(R (R Z5415 u22 22) u86 86),Z1817,Z1817⟩,⟨Z2829,(R Z6700 u110 110),Z2829,Z2829⟩⟩,⟨⟨(R Z294 u86 86),Z3746,(R Z7642 u28 28),(R Z294 u86 86)⟩,⟨(R Z1070 u86 86),(R (R Z4927 u84 84) u100 100),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u108 (R u106 Z2164 106) 108),Z5958,(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨(R u63 Z3031 63),(R (R Z6825 u28 28) u110 110),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R (R Z483 u26 26) u42 42),Z3976,Z7784,(R (R Z483 u26 26) u42 42)⟩,⟨(R u90 Z1337 90),(R Z5156 u100 100),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R Z2374 u42 42),Z6192,(R Z2374 u42 42),(R Z2374 u42 42)⟩,⟨Z3197,(R (R Z6978 u28 28) u110 110),Z3197,Z3197⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4264 u22 22) u86 86),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u90 Z1532 90),(R Z5312 u84 84),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u49 Z2606 49),Z6494,(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3325,(R (R (R Z7156 u40 40) u104 104) u118 118),Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3397,(R Z7228 u28 28),(R u65 Z19 65)⟩,⟨Z691,(R (R Z4300 u22 22) u86 86),Z691,Z691⟩,⟨(R Z1629 u28 28),(R (R (R Z5353 u22 22) u86 86) u100 100),(R Z1629 u28 28),(R Z1629 u28 28)⟩,⟨Z2662,(R (R Z6543 u40 40) u104 104),Z2662,Z2662⟩⟩,⟨⟨Z163,Z3620,Z7396,Z163⟩,⟨(R u113 (R u65 Z847 65) 113),Z4708,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1918,Z5731,Z1918,Z1918⟩,⟨(R (R Z2906 u104 104) u118 118),Z6738,(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩⟩,⟨⟨(R u79 Z340 79),Z3810,(R Z7693 u110 110),(R u79 Z340 79)⟩,⟨Z1167,Z5008,Z1167,Z1167⟩,⟨Z2230,(R Z6013 u110 110),Z2230,Z2230⟩,⟨(R (R Z3096 u28 28) u44 44),(R (R Z6849 u40 40) u104 104),(R (R Z3096 u28 28) u44 44),(R (R Z3096 u28 28) u44 44)⟩⟩,⟨⟨(R u15 Z519 15),Z4076,(R (R (R Z7827 u40 40) u104 104) u110 110),(R u15 Z519 15)⟩,⟨(R u90 Z1421 90),(R (R (R Z5199 u22 22) u84 84) u86 86),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u49 Z2512 49),(R (R Z6267 u40 40) u104 104),(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨(R u127 Z3249 127),(R Z7031 u110 110),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3456,(R Z7255 u118 118),(R u1 Z37 1)⟩,⟨(R Z723 u110 110),Z4422,(R Z723 u110 110),(R Z723 u110 110)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z5374 u22 22) u86 86) u100 100),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2701 49),Z6600,(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R u1 Z207 1),Z3665,(R Z7459 u118 118),(R u1 Z207 1)⟩,⟨Z935,(R Z4780 u84 84),Z935,Z935⟩,⟨(R Z1946 u40 40),(R Z5783 u100 100),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨Z2965,(R Z6760 u110 110),Z2965,Z2965⟩⟩,⟨⟨Z390,Z3847,Z7731,Z390⟩,⟨(R u90 Z1262 90),(R Z5072 u84 84),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2312,Z6098,Z2312,Z2312⟩,⟨Z3124,(R Z6872 u118 118),Z3124,Z3124⟩⟩,⟨⟨Z567,Z4132,Z567,Z567⟩,⟨Z1465,(R Z5262 u84 84),Z1465,Z1465⟩,⟨(R u113 Z2535 113),(R Z6336 u110 110),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 Z3265 63),(R (R Z7075 u40 40) u104 104),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3517,(R Z7289 u110 110),(R u65 Z69 65)⟩,⟨(R u79 Z749 79),(R Z4556 u100 100),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1774,(R (R Z5395 u22 22) u86 86),Z1774,Z1774⟩,⟨(R Z2775 u22 22),(R (R (R Z6646 u40 40) u104 104) u118 118),(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨(R Z268 u22 22),Z3706,Z7594,(R Z268 u22 22)⟩,⟨Z974,(R Z4866 u100 100),Z974,Z974⟩,⟨Z2029,Z5834,Z2029,Z2029⟩,⟨(R u106 Z3005 106),(R Z6789 u110 110),(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R u65 Z446 65),Z3878,(R (R Z7764 u110 110) u118 118),(R u65 Z446 65)⟩,⟨(R u90 Z1325 90),(R Z5128 u100 100),(R u90 Z1325 90),(R u90 Z1325 90)⟩,⟨Z2352,Z6148,Z2352,Z2352⟩,⟨Z3182,Z6907,Z3182,Z3182⟩⟩,⟨⟨(R u108 Z607 108),(R (R (R Z4190 u22 22) u84 84) u86 86),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1499,(R Z5282 u84 84),Z1499,Z1499⟩,⟨(R u113 Z2569 113),(R Z6450 u28 28),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u127 Z3297 127),(R (R Z7130 u40 40) u104 104),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3578,(R Z7349 u110 110),(R u65 Z126 65)⟩,⟨(R u15 Z768 15),Z4617,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1834,(R Z5464 u100 100),Z1834,Z1834⟩,⟨(R u127 Z2841 127),Z6713,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R Z298 u86 86),Z3759,(R (R (R Z7653 u28 28) u40 40) u104 104),(R Z298 u86 86)⟩,⟨Z1075,(R Z4934 u84 84),Z1075,Z1075⟩,⟨(R u106 Z2171 106),Z5963,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u127 Z3045 127),Z6829,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u90 Z488 90),(R (R Z3986 u22 22) u86 86),(R Z7793 u110 110),(R u90 Z488 90)⟩,⟨Z1341,Z5161,Z1341,Z1341⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6204,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3203,(R Z6988 u110 110),Z3203,Z3203⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4272 u22 22) u86 86),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u90 Z1539 90),(R (R (R Z5317 u22 22) u86 86) u100 100),(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u113 Z2621 113),(R (R Z6507 u40 40) u104 104),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3345,(R (R Z7168 u110 110) u118 118),Z3345,Z3345⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3415,(R (R Z7236 u28 28) u118 118),(R u65 Z23 65)⟩,⟨Z702,(R (R Z4304 u22 22) u86 86),Z702,Z702⟩,⟨(R u88 Z1646 88),(R (R Z5361 u22 22) u86 86),(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨Z2667,(R Z6556 u110 110),Z2667,Z2667⟩⟩,⟨⟨Z178,Z3637,(R Z7431 u28 28),Z178⟩,⟨Z864,Z4724,Z864,Z864⟩,⟨Z1923,Z5750,Z1923,Z1923⟩,⟨(R u49 Z2921 49),(R Z6744 u110 110),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u79 Z346 79),Z3816,Z7702,(R u79 Z346 79)⟩,⟨(R u88 Z1218 88),Z5027,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R u108 (R u106 Z2272 106) 108),Z6030,(R u108 (R u106 Z2272 106) 108),(R u108 (R u106 Z2272 106) 108)⟩,⟨(R u108 Z3105 108),Z6855,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u15 Z531 15),Z4092,(R (R Z7831 u40 40) u104 104),(R u15 Z531 15)⟩,⟨Z1427,(R (R (R Z5204 u22 22) u84 84) u86 86),Z1427,Z1427⟩,⟨(R u49 Z2519 49),Z6283,(R u49 Z2519 49),(R u49 Z2519 49)⟩,⟨(R u127 Z3253 127),Z7035,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3464,(R Z7263 u118 118),(R u1 Z41 1)⟩,⟨(R u15 Z729 15),Z4462,(R u15 Z729 15),(R u15 Z729 15)⟩,⟨(R Z1733 u42 42),(R (R (R Z5379 u22 22) u86 86) u100 100),(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u49 Z2719 49),(R Z6624 u118 118),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3672,(R (R Z7471 u40 40) u104 104),(R u65 Z225 65)⟩,⟨Z941,(R (R Z4788 u22 22) u86 86),Z941,Z941⟩,⟨(R (R Z1973 u104 104) u118 118),Z5791,(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨(R Z2987 u26 26),Z6764,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R Z401 u104 104),Z3858,(R Z7739 u118 118),(R Z401 u104 104)⟩,⟨(R u90 Z1268 90),(R (R Z5077 u22 22) u86 86),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2318,Z6112,Z2318,Z2318⟩,⟨(R u63 Z3140 63),(R Z6881 u118 118),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R (R Z589 u28 28) u44 44),(R Z4152 u100 100),(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,⟨Z1479,(R Z5266 u84 84),Z1479,Z1479⟩,⟨(R u113 Z2540 113),Z6406,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u63 Z3269 63),Z7101,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨Z88,Z3538,Z7296,Z88⟩,⟨(R u79 Z753 79),(R Z4572 u100 100),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1789,(R (R Z5407 u22 22) u86 86),Z1789,Z1789⟩,⟨(R Z2779 u22 22),(R (R Z6651 u40 40) u104 104),(R Z2779 u22 22),(R Z2779 u22 22)⟩⟩,⟨⟨(R Z273 u22 22),Z3722,(R (R (R Z7616 u40 40) u104 104) u118 118),(R Z273 u22 22)⟩,⟨(R (R Z996 u24 24) u28 28),(R Z4904 u84 84),(R (R Z996 u24 24) u28 28),(R (R Z996 u24 24) u28 28)⟩,⟨(R Z2104 u42 42),Z5869,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u106 (R u90 Z3010 90) 106),Z6807,(R u106 (R u90 Z3010 90) 106),(R u106 (R u90 Z3010 90) 106)⟩⟩,⟨⟨(R u65 Z452 65),Z3882,(R (R Z7769 u40 40) u104 104),(R u65 Z452 65)⟩,⟨(R u90 Z1329 90),Z5139,(R u90 Z1329 90),(R u90 Z1329 90)⟩,⟨Z2362,(R Z6161 u118 118),Z2362,Z2362⟩,⟨Z3186,(R Z6915 u118 118),Z3186,Z3186⟩⟩,⟨⟨(R u108 Z611 108),(R (R Z4214 u84 84) u100 100),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1510,(R Z5302 u84 84),Z1510,Z1510⟩,⟨(R u113 Z2576 113),(R (R (R Z6466 u28 28) u40 40) u104 104),(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3316,(R Z7141 u110 110),Z3316,Z3316⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3593,(R (R Z7355 u40 40) u104 104),(R u65 Z130 65)⟩,⟨(R u79 Z788 79),Z4640,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1871,(R Z5663 u100 100),Z1871,Z1871⟩,⟨(R u127 Z2850 127),Z6720,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u15 Z305 15),Z3763,(R (R (R (R Z7669 u28 28) u40 40) u104 104) u110 110),(R u15 Z305 15)⟩,⟨Z1145,(R (R Z4939 u22 22) u86 86),Z1145,Z1145⟩,⟨(R u108 (R u106 Z2178 106) 108),Z5980,(R u108 (R u106 Z2178 106) 108),(R u108 (R u106 Z2178 106) 108)⟩,⟨(R u127 Z3056 127),(R Z6835 u110 110),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z496,(R Z4012 u100 100),(R (R (R Z7799 u40 40) u104 104) u110 110),Z496⟩,⟨(R Z1366 u28 28),Z5178,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6212,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R Z3225 u118 118),(R Z6997 u110 110),(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨Z669,(R (R (R Z4276 u22 22) u86 86) u100 100),Z669,Z669⟩,⟨Z1553,(R (R Z5325 u22 22) u86 86),Z1553,Z1553⟩,⟨(R u113 Z2632 113),(R Z6518 u110 110),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3357,Z7177,Z3357,Z3357⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33409 ok33409)
