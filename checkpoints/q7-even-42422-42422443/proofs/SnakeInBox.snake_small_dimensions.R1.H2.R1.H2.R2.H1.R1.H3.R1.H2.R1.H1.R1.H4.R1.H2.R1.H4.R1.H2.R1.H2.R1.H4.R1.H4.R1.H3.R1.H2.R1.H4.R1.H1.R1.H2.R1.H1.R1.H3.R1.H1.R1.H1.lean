import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s38596 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3522875) (lf 8117414159328276348964) (lf 57349)) (node (lf 1826977) (lf 83571205570584) (lf 1826977) (lf 1826977)) (node (lf 68723570810909) (lf 1116998269026631744) (lf 68723570810909) (lf 68723570810909)) (node (lf 16040911015) (lf 111063493050442) (lf 16040911015) (lf 16040911015))) (node (node (lf 110510650499205) (lf 3285391) (lf 93465468338218) (lf 110510650499205)) (node (lf 32438747504683) (lf 918844285615964188) (lf 32438747504683) (lf 32438747504683)) (node (lf 13490503816) (lf 105012488110088) (lf 13490503816) (lf 13490503816)) (node (lf 16577896691) (lf 9002812823478508863496) (lf 16577896691) (lf 16577896691))) (node (node (lf 7600842263877932630150) (lf 12215148598) (lf 103359999246396) (lf 7600842263877932630150)) (node (lf 8929061900174174208146) (lf 113262583201856) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1728595) (lf 1004406082002976804) (lf 1728595) (lf 1728595)) (node (lf 8255135803) (lf 846753700323491852) (lf 8255135803) (lf 8255135803))) (node (node (lf 48930482233365) (lf 136349106503696) (lf 48930482233365) (lf 48930482233365)) (node (lf 35737953558553) (lf 927853678659469356) (lf 35737953558553) (lf 35737953558553)) (node (lf 1810525) (lf 1004418177570586674) (lf 1810525) (lf 1810525)) (node (lf 3195149) (lf 945859281344233492) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1335443) (lf 3211591) (lf 1098968476817162276) (lf 1335443)) (node (lf 2214797329) (lf 981894680130830360) (lf 2214797329) (lf 2214797329)) (node (lf 1581247) (lf 1080983770759037018) (lf 1581247) (lf 1581247)) (node (lf 1925291) (lf 12818645080) (lf 1925291) (lf 1925291))) (node (node (lf 9597722763) (lf 3187075) (lf 1098976173398458418) (lf 9597722763)) (node (lf 24741897609229) (lf 13690830892) (lf 24741897609229) (lf 24741897609229)) (node (lf 120410416439435) (lf 122604942295052) (lf 120410416439435) (lf 120410416439435)) (node (lf 13724936101522781798452) (lf 1098953083654373384) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 10805715081) (lf 13422321708) (lf 6979977284) (lf 10805715081)) (node (lf 31339638464533) (lf 131955086458956) (lf 31339638464533) (lf 31339638464533)) (node (lf 1999058) (lf 1098983323445657636) (lf 1999058) (lf 1999058)) (node (lf 1007727) (lf 8117477196528920117260) (lf 1007727) (lf 1007727))) (node (node (lf 101165808427144) (lf 8043645186436697161744) (lf 101165808427144) (lf 101165808427144)) (node (lf 136902151184565) (lf 927851486078681134) (lf 136902151184565) (lf 136902151184565)) (node (lf 1827035) (lf 105015709204536) (lf 1827035) (lf 1827035)) (node (lf 3391773) (lf 6979977236) (lf 3391773) (lf 3391773)))) (node (node (node (lf 90169349832837) (lf 3227987) (lf 828753596807315494) (lf 90169349832837)) (node (lf 352291) (lf 1116976278794076184) (lf 352291) (lf 352291)) (node (lf 565315) (lf 1080977168588996686) (lf 565315) (lf 565315)) (node (lf 7584211023) (lf 630578719991365640) (lf 7584211023) (lf 7584211023))) (node (node (lf 24740957888517) (lf 734172510832263184) (lf 909828284765208632) (lf 24740957888517)) (node (lf 16040452239) (lf 11677958190) (lf 16040452239) (lf 16040452239)) (node (lf 51132727140365) (lf 122606686879764) (lf 51132727140365) (lf 51132727140365)) (node (lf 16712130775) (lf 6936714439023520940044) (lf 16712130775) (lf 16712130775))) (node (node (lf 29139004465171) (lf 131954818441328) (lf 1098999263142838352) (lf 29139004465171)) (node (lf 134702859460773) (lf 819750793317302316) (lf 134702859460773) (lf 134702859460773)) (node (lf 1108007568553951430) (lf 945860936248999974) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1958079) (lf 1098968476816801812) (lf 1958079) (lf 1958079))) (node (node (lf 8043618171440365453450) (lf 981863891926204432) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 138001394393267) (lf 8043744285419708792884) (lf 138001394393267) (lf 138001394393267)) (node (lf 942187) (lf 105015977771068) (lf 942187) (lf 942187)) (node (lf 3309863) (lf 765702101170208804) (lf 3309863) (lf 3309863)))) (node (node (node (lf 11208417415) (lf 3375457) (lf 828755794488393770) (lf 11208417415)) (node (lf 1026919682161262724) (lf 109961632120860) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 12027736546106338197510) (lf 860278797419986952) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1657395039200723048) (lf 6936714436824497684488) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 918820095555379332) (lf 963877532842246168) (lf 990893079266000952) (lf 918820095555379332)) (node (lf 32439284424723) (lf 113261912113206) (lf 32439284424723) (lf 32439284424723)) (node (lf 131405532684431) (lf 122609640030228) (lf 131405532684431) (lf 131405532684431)) (node (lf 70926621024345) (lf 765688907835981836) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 10268893331) (lf 702640709660016656) (lf 10268893331) (lf 10268893331)) (node (lf 101717107859607) (lf 918836583665713196) (lf 101717107859607) (lf 101717107859607)) (node (lf 12765696388745191309338) (lf 1004411579963850794) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 3162371) (lf 97861903990804) (lf 3162371) (lf 3162371))) (node (node (lf 846764701413228684) (lf 112160387203096) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 35738222026781) (lf 918836586887086138) (lf 35738222026781) (lf 35738222026781)) (node (lf 7852597349) (lf 12818645060) (lf 7852597349) (lf 7852597349)) (node (lf 3195187) (lf 9002812838871671652388) (lf 3195187) (lf 3195187))))) (node (node (node (node (lf 286727) (lf 3440961) (lf 90165322743844) (lf 286727)) (node (lf 1826971) (lf 7527091320773662916632) (lf 1826971) (lf 1826971)) (node (lf 103916399665309) (lf 1080976074177642572) (lf 103916399665309) (lf 103916399665309)) (node (lf 1108016365720617126) (lf 14965997648) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 7379382255801213173892) (lf 3506545) (lf 828760193340211250) (lf 7379382255801213173892)) (node (lf 90068884478223274941366282) (lf 1117002669220626460) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1663051) (lf 105012755857420) (lf 1663051) (lf 1663051)) (node (lf 16577880275) (lf 846751501300236296) (lf 16577880275) (lf 16577880275))) (node (node (lf 44531361898505) (lf 1638467) (lf 103361073053756) (lf 44531361898505)) (node (lf 31339638579237) (lf 136352327729216) (lf 31339638579237) (lf 31339638579237)) (node (lf 12470512453668770955282) (lf 909832139095752740) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16846250171) (lf 846753701665669132) (lf 16846250171) (lf 16846250171))) (node (node (lf 31338296188937) (lf 109960826814480) (lf 31338296188937) (lf 31338296188937)) (node (lf 66524816023605) (lf 963883575726948396) (lf 66524816023605) (lf 66524816023605)) (node (lf 68725718605901) (lf 122607492726834) (lf 68725718605901) (lf 68725718605901)) (node (lf 3457297) (lf 1098981670956531732) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1409359877) (lf 3342663) (lf 90166933520420) (lf 1409359877)) (node (lf 270353) (lf 7600977376260437671960) (lf 270353) (lf 270353)) (node (lf 1581121) (lf 131954818121840) (lf 1581121) (lf 1581121)) (node (lf 15772246187) (lf 122610311299164) (lf 15772246187) (lf 15772246187))) (node (node (lf 11476787339) (lf 3416479) (lf 1098976173398556722) (lf 11476787339)) (node (lf 1351112876580225060) (lf 16107044908) (lf 1351112876580225060) (lf 1351112876580225060)) (node (lf 8634004080183119200394) (lf 945860934504169484) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16443662517) (lf 765688905285664780) (lf 16443662517) (lf 16443662517))) (node (node (lf 5570207763) (lf 837768497676632116) (lf 6980042820) (lf 5570207763)) (node (lf 64325524299813) (lf 136353267253326) (lf 64325524299813) (lf 64325524299813)) (node (lf 48934106587207) (lf 860285396503117862) (lf 48934106587207) (lf 48934106587207)) (node (lf 2105591) (lf 76972793921548) (lf 2105591) (lf 2105591))) (node (node (lf 3959644179) (lf 963880281084444688) (lf 3959644179) (lf 3959644179)) (node (lf 1116998273120780468) (lf 7084387492795500675124) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 8657772625) (lf 122607895380024) (lf 8657772625) (lf 8657772625)) (node (lf 3359007) (lf 120953259130900) (lf 3359007) (lf 3359007)))) (node (node (node (lf 2617319431) (lf 3424599) (lf 8117414160427787976742) (lf 2617319431)) (node (lf 1400995) (lf 102265050841116) (lf 1400995) (lf 1400995)) (node (lf 1630403) (lf 122604673818632) (lf 1630403) (lf 1630403)) (node (lf 16175194343) (lf 9002641686692668473352) (lf 16175194343) (lf 16175194343))) (node (node (lf 81000834017453136196747268) (lf 819744752043212816) (lf 1098979471933341752) (lf 81000834017453136196747268)) (node (lf 16174669969) (lf 13423247412) (lf 16174669969) (lf 16174669969)) (node (lf 13758980237) (lf 105015708942356) (lf 13758980237) (lf 13758980237)) (node (lf 16577781975) (lf 7748371178268217606156) (lf 16577781975) (lf 16577781975))) (node (node (lf 83417800140907063963435012) (lf 119857707188314) (lf 1098999263142936668) (lf 83417800140907063963435012)) (node (lf 1098979476296319140) (lf 864790088797028396) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 9076798001593970114710) (lf 990896932522786854) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1056893) (lf 91264834125844) (lf 1056893) (lf 1056893))) (node (node (lf 51129237020685) (lf 7084252369413516525592) (lf 51129237020685) (lf 51129237020685)) (node (lf 102816351084699) (lf 900825490804703286) (lf 102816351084699) (lf 102816351084699)) (node (lf 1990885) (lf 108864469516356) (lf 1990885) (lf 1990885)) (node (lf 3309867) (lf 8117333094534983532580) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1122313) (lf 3490145) (lf 9002839863767970807850) (lf 1122313)) (node (lf 56628540203047) (lf 6862999529118679597084) (lf 56628540203047) (lf 56628540203047)) (node (lf 113812943986823) (lf 1004403881100640264) (lf 113812943986823) (lf 113812943986823)) (node (lf 1974511) (lf 747672310840082440) (lf 1974511) (lf 1974511))) (node (node (lf 5301723147) (lf 10940022812) (lf 9003002001051137835064) (lf 5301723147)) (node (lf 92487031319405306755432466) (lf 136351656640566) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1071978770998018190) (lf 14966128660) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 136905775554745) (lf 6789203536828359393292) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 12282159251) (lf 8855139796094808195088) (lf 12282159251) (lf 12282159251)) (node (lf 135801968418983) (lf 918839882200645676) (lf 135801968418983) (lf 135801968418983)) (node (lf 121510733439131) (lf 1004423674591936554) (lf 121510733439131) (lf 121510733439131)) (node (lf 3285391) (lf 846777889042399252) (lf 3285391) (lf 3285391))) (node (node (lf 990895282651873420) (lf 131951596797976) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 68723570860085) (lf 963880284305670208) (lf 68723570860085) (lf 68723570860085)) (node (lf 7852564517) (lf 1004413780866187334) (lf 7852564517) (lf 7852564517)) (node (lf 3326259) (lf 828752496758816804) (lf 3326259) (lf 3326259))))) (node (node (node (node (lf 1138821) (lf 3547567) (lf 1098968476817063972) (lf 1138821)) (node (lf 1564815) (lf 7527136356769936703512) (lf 1564815) (lf 1564815)) (node (lf 105565801365660) (lf 981897981886939214) (lf 105565801365660) (lf 105565801365660)) (node (lf 1621361843598311524) (lf 115461539430482) (lf 1621361843598311524) (lf 1621361843598311524))) (node (node (lf 900803498022609028) (lf 3277173) (lf 9002839868166017318962) (lf 900803498022609028)) (node (lf 129204361715851) (lf 927827293467426844) (lf 129204361715851) (lf 129204361715851)) (node (lf 99739700883462732043010058) (lf 860278797688422412) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16309182643) (lf 846751502642413576) (lf 16309182643) (lf 16309182643))) (node (node (lf 10035389081661512728588) (lf 14631067738) (lf 1098981670956892220) (lf 10035389081661512728588)) (node (lf 33538661834773) (lf 14362935382) (lf 33538661834773) (lf 33538661834773)) (node (lf 16309248211) (lf 945860936114782244) (lf 16309248211) (lf 16309248211)) (node (lf 14020102025499227619420) (lf 909804095509397516) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 84628054252200188107210760) (lf 7084360451406527102992) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 11511308769138242387992) (lf 117656066375724) (lf 11511308769138242387992) (lf 11511308769138242387992)) (node (lf 6241755165) (lf 105015709040696) (lf 6241755165) (lf 6241755165)) (node (lf 3195157) (lf 120952453627924) (lf 3195157) (lf 3195157)))) (node (node (node (lf 2483134469) (lf 3342667) (lf 1098968476817358884) (lf 2483134469)) (node (lf 12953329821) (lf 7896134288639582126104) (lf 12953329821) (lf 12953329821)) (node (lf 11806492703664705601568) (lf 8043744298613848326220) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 16108044516) (lf 630578715964833800) (lf 16108044516) (lf 16108044516))) (node (node (lf 13624500363) (lf 3539325) (lf 9003001997752602951730) (lf 13624500363)) (node (lf 11142112669538808283150) (lf 100067235512366) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 44535388921925) (lf 1004423672578670604) (lf 44535388921925) (lf 44535388921925)) (node (lf 16443547829) (lf 76970377510924) (lf 16443547829) (lf 16443547829))) (node (node (lf 12013723795) (lf 927843788759089210) (lf 111056580640842) (lf 12013723795)) (node (lf 101716973740197) (lf 14362312790) (lf 101716973740197) (lf 101716973740197)) (node (lf 47834326425623) (lf 860290894061338662) (lf 47834326425623) (lf 47834326425623)) (node (lf 2056439) (lf 801730896981164052) (lf 2056439) (lf 2056439))) (node (node (lf 10537361547) (lf 109960827469840) (lf 10537361547) (lf 10537361547)) (node (lf 1116998273120764056) (lf 864790092823658548) (lf 1116998273120764056) (lf 1116998273120764056)) (node (lf 1585337443753263136) (lf 122608163520572) (lf 1585337443753263136) (lf 1585337443753263136)) (node (lf 3522847) (lf 6567788577942053109796) (lf 3522847) (lf 3522847)))) (node (node (node (lf 4764917767) (lf 3277145) (lf 91265371340838) (lf 4764917767)) (node (lf 10773132750418740527108) (lf 117658213859356) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1459208065340948484) (lf 122609640030271) (lf 1459208065340948484) (lf 1459208065340948484)) (node (lf 16040943791) (lf 846751500763037704) (lf 16040943791) (lf 16040943791))) (node (node (lf 86321394720901) (lf 963859940119330832) (lf 909828285704781880) (lf 86321394720901)) (node (lf 16107552912) (lf 119858847760436) (lf 16107552912) (lf 16107552912)) (node (lf 44535523139655) (lf 122608163454996) (lf 44535523139655) (lf 44535523139655)) (node (lf 2039929) (lf 6272640659568023879692) (lf 2039929) (lf 2039929))) (node (node (lf 10182836931262867980292) (lf 7084234350616960499728) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 31339772796967) (lf 981883680853491756) (lf 31339772796967) (lf 31339772796967)) (node (lf 8120901657) (lf 1098983323579875366) (lf 8120901657) (lf 8120901657)) (node (lf 8658034753) (lf 93463052107796) (lf 8658034753) (lf 8658034753))) (node (node (lf 85837127663781805736280076) (lf 702645113075236888) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 7010609527555859234970) (lf 900825491073138746) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1892547) (lf 12818448452) (lf 1892547) (lf 1892547)) (node (lf 3457325) (lf 801730898189238308) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1188959098322862084) (lf 3309923) (lf 846770193803214890) (lf 1188959098322862084)) (node (lf 100617059360903) (lf 900822190524940316) (lf 100617059360903) (lf 100617059360903)) (node (lf 118211393151111) (lf 105012487815176) (lf 118211393151111) (lf 118211393151111)) (node (lf 8255348851) (lf 765686708812726280) (lf 8255348851) (lf 8255348851))) (node (node (lf 9731956871) (lf 927831143905607708) (lf 103359999148092) (lf 9731956871)) (node (lf 133602945179827) (lf 112162668904506) (lf 133602945179827) (lf 133602945179827)) (node (lf 7583965263) (lf 1004393987374891044) (lf 7583965263) (lf 7583965263)) (node (lf 1153058410315284664) (lf 6936804511016068513804) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 14429905047) (lf 100065222246416) (lf 14429905047) (lf 14429905047)) (node (lf 9076653869361651925158) (lf 105561438289964) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 120410684874907) (lf 1004403883919212594) (lf 120410684874907) (lf 120410684874907)) (node (lf 3350935) (lf 101160975794196) (lf 3350935) (lf 3350935))) (node (node (lf 221207) (lf 819738698689380376) (lf 221207) (lf 221207)) (node (lf 35738221977645) (lf 7600977398250670227520) (lf 35738221977645) (lf 35738221977645)) (node (lf 16443547813) (lf 108864469794886) (lf 16443547813) (lf 16443547813)) (node (lf 3522871) (lf 828752498369429540) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 1204359) (lf 3260741) (lf 945846087204864036) (lf 1204359)) (node (lf 2214830105) (lf 864774699660869656) (lf 2214830105) (lf 2214830105)) (node (lf 532543) (lf 981902379933450326) (lf 532543) (lf 532543)) (node (lf 7181262891) (lf 1098993770618060882) (lf 7181262891) (lf 7181262891))) (node (node (lf 5033271307) (lf 3424633) (lf 9002857882564526833714) (lf 5033271307)) (node (lf 1053937981793255562) (lf 12214255660) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 129206509478091) (lf 1004403881369075724) (lf 129206509478091) (lf 129206509478091)) (node (lf 68727597867061) (lf 74772159954952) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 9731956873) (lf 98960543219756) (lf 111057654333508) (lf 9731956873)) (node (lf 64324987412501) (lf 1638524) (lf 64324987412501) (lf 64324987412501)) (node (lf 16443482323) (lf 990896932388569124) (lf 16443482323) (lf 16443482323)) (node (lf 14020102025498824769596) (lf 76972793823244) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 87971199107208) (lf 9150404794865009737744) (lf 87971199107208) (lf 87971199107208)) (node (lf 106115288719513) (lf 6715425586424339398702) (lf 106115288719513) (lf 106115288719513)) (node (lf 14832853149) (lf 909832140437930040) (lf 14832853149) (lf 14832853149)) (node (lf 3375385) (lf 111057654333460) (lf 3375385) (lf 3375385)))) (node (node (node (lf 4630814725) (lf 3490127) (lf 9002812839971183280166) (lf 4630814725)) (node (lf 864779649611399312) (lf 8855401009271242670104) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 17248559293) (lf 8043744299713359953998) (lf 17248559293) (lf 17248559293)) (node (lf 16107995340) (lf 6567671468958578475016) (lf 16107995340) (lf 16107995340))) (node (node (lf 24740957888523) (lf 3473791) (lf 846777890384609336) (lf 24740957888523)) (node (lf 11745452175) (lf 112161863598126) (lf 11745452175) (lf 11745452175)) (node (lf 42336231399437) (lf 1099000914021089292) (lf 42336231399437) (lf 42336231399437)) (node (lf 8121147447) (lf 1098955282677137420) (lf 8121147447) (lf 8121147447))) (node (node (lf 14161436819) (lf 981890282822516800) (lf 120952453791824) (lf 14161436819)) (node (lf 134702322573477) (lf 136355548954736) (lf 134702322573477) (lf 134702322573477)) (node (lf 12618104419557713690646) (lf 1004411579695415334) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 2023663) (lf 909817289648668692) (lf 2023663) (lf 2023663))) (node (node (lf 14698111123) (lf 9150512881256066826256) (lf 14698111123) (lf 14698111123)) (node (lf 94905178124558541550665754) (lf 109963243388980) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 942181) (lf 1004418178241675324) (lf 942181) (lf 942181)) (node (lf 3309861) (lf 747687704002871332) (lf 3309861) (lf 3309861)))) (node (node (node (lf 11208302727) (lf 3440987) (lf 6936777505910978658346) (lf 11208302727)) (node (lf 88255274414894044026257412) (lf 10469998620) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1630279) (lf 105012487421960) (lf 1630279) (lf 1630279)) (node (lf 8855513644349823500462) (lf 74773770174472) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 702640716170477700) (lf 819744752580083736) (lf 990893079265935416) (lf 702640716170477700)) (node (lf 1466419) (lf 102266795671606) (lf 1466419) (lf 1466419)) (node (lf 12322920481182758551566) (lf 111063492804628) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 70926621122649) (lf 747674509863337996) (lf 70926621122649) (lf 70926621122649))) (node (node (lf 1677910023) (lf 7895891089861657165840) (lf 1677910023) (lf 1677910023)) (node (lf 93696104730988573316399126) (lf 1116992771199516716) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 67626206978123) (lf 860290894329774122) (lf 67626206978123) (lf 67626206978123)) (node (lf 17249018097) (lf 1098971775351734292) (lf 17249018097) (lf 17249018097))) (node (node (lf 103914654638221) (lf 100065759117336) (lf 103914654638221) (lf 103914654638221)) (node (lf 9224227823600260169882) (lf 918844287629230138) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1990851) (lf 12818513988) (lf 1990851) (lf 1990851)) (node (lf 3457327) (lf 7748434241857140441124) (lf 3457327) (lf 3457327)))) (node (node (node (lf 84122371432583) (lf 3228009) (lf 9002857878166480322602) (lf 84122371432583)) (node (lf 1035923583015338118) (lf 7600923335263932383260) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8486466154191170060422) (lf 1004418174752014344) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7986896947) (lf 801715505026449416) (lf 7986896947) (lf 7986896947))) (node (node (lf 13892706443) (lf 1335340) (lf 891816086218522684) (lf 13892706443)) (node (lf 133603213631667) (lf 136351925076026) (lf 133603213631667) (lf 133603213631667)) (node (lf 5436448785) (lf 860288694903832612) (lf 5436448785) (lf 5436448785)) (node (lf 2056315) (lf 828739303156154380) (lf 2056315) (lf 2056315))) (node (node (lf 48929945346069) (lf 113259361976336) (lf 48929945346069) (lf 48929945346069)) (node (lf 1515577) (lf 119860189937708) (lf 1515577) (lf 1515577)) (node (lf 8191345281055680184474) (lf 122607492431922) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3260681) (lf 103358656905236) (lf 3260681) (lf 3260681))) (node (node (lf 1319067) (lf 963853888912719896) (lf 1319067) (lf 1319067)) (node (lf 68723839311917) (lf 927847084676726848) (lf 68723839311917) (lf 68723839311917)) (node (lf 7047274535) (lf 122609103142986) (lf 7047274535) (lf 7047274535)) (node (lf 3391803) (lf 7453331372673524531236) (lf 3391803) (lf 3391803)))))) (node (node (node (node (node (lf 155653) (lf 3350935) (lf 846766896878944292) (lf 155653)) (node (lf 1269911) (lf 7084333434206809341976) (lf 1269911) (lf 1269911)) (node (lf 68723570745373) (lf 927853686846767180) (lf 68723570745373) (lf 68723570745373)) (node (lf 16577781959) (lf 122609103339594) (lf 16577781959) (lf 16577781959))) (node (node (lf 110511187370117) (lf 3375473) (lf 93465468403754) (lf 110511187370117)) (node (lf 25841543503883) (lf 963880281889751068) (lf 25841543503883) (lf 25841543503883)) (node (lf 13490503816) (lf 122604674154504) (lf 13490503816) (lf 13490503816)) (node (lf 16846332147) (lf 6936804508817045258248) (lf 16846332147) (lf 16846332147))) (node (node (lf 1187857) (lf 12483584058) (lf 990895278289190972) (lf 1187857)) (node (lf 8929061901273685835922) (lf 117660629778496) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 63228026216531) (lf 105014366863396) (lf 63228026216531) (lf 63228026216531)) (node (lf 16846315739) (lf 7305757406889440149516) (lf 16846315739) (lf 16846315739))) (node (node (lf 31337759285257) (lf 9664692240) (lf 31337759285257) (lf 31337759285257)) (node (lf 66524816023607) (lf 1080976068271767596) (lf 66524816023607) (lf 66524816023607)) (node (lf 6241869901) (lf 105015306551346) (lf 6241869901) (lf 6241869901)) (node (lf 3293453) (lf 103359999082516) (lf 3293453) (lf 3293453)))) (node (node (node (lf 7158066364012550996100) (lf 3227975) (lf 945846087607533604) (lf 7158066364012550996100)) (node (lf 4362346521) (lf 1080973871933161496) (lf 4362346521) (lf 4362346521)) (node (lf 1564859) (lf 1117012567778066522) (lf 1564859) (lf 1564859)) (node (lf 16040943787) (lf 14966128728) (lf 16040943787) (lf 16040943787))) (node (node (lf 10403029131) (lf 3219847) (lf 9002902918560800620594) (lf 10403029131)) (node (lf 33538124898317) (lf 13825065004) (lf 33538124898317) (lf 33538124898317)) (node (lf 129206509461643) (lf 1004411577950584844) (lf 129206509461643) (lf 129206509461643)) (node (lf 13724936103172250566708) (lf 9002956938666584981512) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 720655664502898824) (lf 113260637044780) (lf 134148203872324) (lf 720655664502898824)) (node (lf 64325255864357) (lf 136353133035596) (lf 64325255864357) (lf 64325255864357)) (node (lf 16376365266) (lf 1099000915631702052) (lf 16376365266) (lf 16376365266)) (node (lf 974959) (lf 909804097522712588) (lf 974959) (lf 974959))) (node (node (lf 1269787) (lf 9150449830861283524624) (lf 1269787) (lf 1269787)) (node (lf 136901614280857) (lf 1117002670428586030) (lf 136901614280857) (lf 136901614280857)) (node (lf 1827031) (lf 122607895248952) (lf 1827031) (lf 1827031)) (node (lf 3473693) (lf 134148203872276) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1105927) (lf 3277139) (lf 828753597881057318) (lf 1105927)) (node (lf 417827) (lf 10469343260) (lf 417827) (lf 417827)) (node (lf 581699) (lf 9150566962934502342742) (lf 581699) (lf 581699)) (node (lf 7584210991) (lf 630578720528236552) (lf 7584210991) (lf 7584210991))) (node (node (lf 42334217805837) (lf 10939924496) (lf 101160439021624) (lf 42334217805837)) (node (lf 8781505959233624260750) (lf 100067638165556) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 51132458639373) (lf 122606955347988) (lf 51132458639373) (lf 51132458639373)) (node (lf 16712130743) (lf 738667309266403340) (lf 16712130743) (lf 16712130743))) (node (node (lf 15944596496389) (lf 963882476215304227) (lf 134148204068944) (lf 15944596496389)) (node (lf 846777897163571364) (lf 837765192095219756) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 999917328870719638) (lf 1004418176765280294) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 9445859000902036996286) (lf 828753594659684372) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1286173) (lf 9150666003643397701648) (lf 1286173) (lf 1286173)) (node (lf 103916399583387) (lf 8855419039062914973748) (lf 103916399583387) (lf 103916399583387)) (node (lf 106994141370981130044981282) (lf 122608163815484) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3326247) (lf 765702101975515172) (lf 3326247) (lf 3326247)))) (node (node (node (lf 13355901063) (lf 3408225) (lf 828755795293700138) (lf 13355901063)) (node (lf 1026919682161262724) (lf 927827290380140572) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 12027736550504384708614) (lf 1004393985495842824) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1657386792662138960) (lf 738665111048454152) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 1171471) (lf 1116982327987077144) (lf 101162049798200) (lf 1171471)) (node (lf 92484965266054652776169490) (lf 117659958689846) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 1071978770998051014) (lf 12818513940) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 66527500640313) (lf 765688908372852748) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 10268893319) (lf 7084252365015470014480) (lf 10268893319) (lf 10268893319)) (node (lf 135802102669479) (lf 1116994970222805036) (lf 135802102669479) (lf 135802102669479)) (node (lf 12765696388194831515674) (lf 105014769614890) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3187075) (lf 97862440861716) (lf 3187075) (lf 3187075))) (node (node (lf 990879889489084556) (lf 113259898847256) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 68723839311931) (lf 981886981670387770) (lf 68723839311931) (lf 68723839311931)) (node (lf 7047258181) (lf 14966128708) (lf 7047258181) (lf 7047258181)) (node (lf 3227955) (lf 6936804524210208047140) (lf 3227955) (lf 3227955))))) (node (node (node (node (lf 155659) (lf 3473729) (lf 90165859614756) (lf 155659)) (node (lf 1237135) (lf 7084387477402337886232) (lf 1237135) (lf 1237135)) (node (lf 106115557138589) (lf 1117004871196672076) (lf 106115557138589) (lf 106115557138589)) (node (lf 13282196226605860044900) (lf 122610311200848) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 900799099506311300) (lf 3539313) (lf 828760193877082162) (lf 900799099506311300)) (node (lf 90068884532266470469812234) (lf 109961632776220) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 50033081294923) (lf 122604941901836) (lf 50033081294923) (lf 50033081294923)) (node (lf 16577880243) (lf 7305757404690416893960) (lf 16577880243) (lf 16577880243))) (node (node (lf 44531361882121) (lf 1638595) (lf 1098981670956761148) (lf 44531361882121)) (node (lf 31339638579221) (lf 12885917760) (lf 31339638579221) (lf 31339638579221)) (node (lf 14698602707) (lf 1004413778584485924) (lf 14698602707) (lf 14698602707)) (node (lf 16846119099) (lf 8117414146134136815628) (lf 16846119099) (lf 16846119099))) (node (node (lf 48932092846089) (lf 918813493921415184) (lf 48932092846089) (lf 48932092846089)) (node (lf 66524279119897) (lf 1080977167783411756) (lf 66524279119897) (lf 66524279119897)) (node (lf 51133398229021) (lf 1098983324385181746) (lf 51133398229021) (lf 51133398229021)) (node (lf 3490065) (lf 111055641018388) (lf 3490065) (lf 3490065)))) (node (node (node (lf 2483101701) (lf 3162443) (lf 1098968476817227812) (lf 2483101701)) (node (lf 532513) (lf 7896125281440327368728) (lf 532513) (lf 532513)) (node (lf 11806208975238779568160) (lf 136352864632952) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 16175161549) (lf 1099000919389798492) (lf 16175161549) (lf 16175161549))) (node (node (lf 13624270987) (lf 3441021) (lf 97863514914866) (lf 13624270987)) (node (lf 1351112876580225036) (lf 16643981356) (lf 1351112876580225036) (lf 1351112876580225036)) (node (lf 8634058123378647646346) (lf 1004418175020449804) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16712114405) (lf 801717702841499660) (lf 16712114405) (lf 16712114405))) (node (node (lf 3422773267) (lf 927840490224205876) (lf 134148203937860) (lf 3422773267)) (node (lf 64325524299797) (lf 13825441870) (lf 64325524299797) (lf 64325524299797)) (node (lf 48934106587159) (lf 1004400584578973734) (lf 48934106587159) (lf 48934106587159)) (node (lf 2105583) (lf 1098955282677628940) (lf 2105583) (lf 2105583))) (node (node (lf 6107127827) (lf 981894679593959440) (lf 6107127827) (lf 6107127827)) (node (lf 9150449853405433594008) (lf 837768495059386420) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 5973352481) (lf 1098983324787834936) (lf 5973352481) (lf 5973352481)) (node (lf 3408159) (lf 1098999263142838292) (lf 3408159) (lf 3408159)))) (node (node (node (lf 4764803079) (lf 3490135) (lf 9002857875967457067046) (lf 4764803079)) (node (lf 1466531) (lf 105563585773596) (lf 1466531) (lf 1466531)) (node (lf 1663171) (lf 122606687084582) (lf 1663171) (lf 1663171)) (node (lf 16175194319) (lf 747672307484491784) (lf 16175194319) (lf 16175194319))) (node (node (lf 86321394720907) (lf 837759150552727568) (lf 891813886658396216) (lf 86321394720907)) (node (lf 16174817425) (lf 112162266251316) (lf 16174817425) (lf 16174817425)) (node (lf 14832738445) (lf 122607894986772) (lf 14832738445) (lf 14832738445)) (node (lf 16577781943) (lf 738667310608580620) (lf 16577781943) (lf 16577781943))) (node (node (lf 10182728842672787832836) (lf 83572547584016) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1098981675319574692) (lf 109963242799148) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 8120901719) (lf 1004423674323501094) (lf 8120901719) (lf 8120901719)) (node (lf 8658067521) (lf 1098969576328445972) (lf 8658067521) (lf 8658067521))) (node (node (lf 51131384569877) (lf 900805697581842456) (lf 51131384569877) (lf 51131384569877)) (node (lf 138001260109995) (lf 7527136373262611120182) (lf 138001260109995) (lf 138001260109995)) (node (lf 1876131) (lf 122608834625604) (lf 1876131) (lf 1876131)) (node (lf 3326251) (lf 765702103586127908) (lf 3326251) (lf 3326251)))) (node (node (node (lf 13745036271623) (lf 3514795) (lf 846770192997908522) (lf 13745036271623)) (node (lf 10847144912193109418018) (lf 7084360458003596869660) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 127008023060679) (lf 846751500964691976) (lf 127008023060679) (lf 127008023060679)) (node (lf 2105585) (lf 6567806576947399835656) (lf 2105585) (lf 2105585))) (node (node (lf 5301723143) (lf 89620667007004) (lf 1098979471933636664) (lf 5301723143)) (node (lf 92487031319406406267060242) (lf 12214829110) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 8781650092016033906830) (lf 134153237331988) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 141303956283577) (lf 6936777489418304241676) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 14429642899) (lf 702640715028725776) (lf 14429642899) (lf 14429642899)) (node (lf 135801968418967) (lf 927847081589604396) (lf 135801968418967) (lf 135801968418967)) (node (lf 121510733373595) (lf 105014769811498) (lf 121510733373595) (lf 121510733373595)) (node (lf 3293443) (lf 101159633616916) (lf 3293443) (lf 3293443))) (node (node (lf 990895282853224588) (lf 136349643374616) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 33539064438813) (lf 1080973874617516096) (lf 33539064438813) (lf 33539064438813)) (node (lf 6778560549) (lf 1004418178912763974) (lf 6778560549) (lf 6778560549)) (node (lf 3359031) (lf 7748461263454904713252) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1204357) (lf 3178821) (lf 891802891542118436) (lf 1204357)) (node (lf 1826959) (lf 7600923333064909127704) (lf 1826959) (lf 1826959)) (node (lf 103916332548252) (lf 1080977173689270350) (lf 103916332548252) (lf 103916332548252)) (node (lf 1621361844068098150) (lf 122609640079442) (lf 1621361844068098150) (lf 1621361844068098150))) (node (node (lf 1138699) (lf 3309941) (lf 846774591849726002) (lf 1138699)) (node (lf 129205167022219) (lf 8043744272225569259548) (lf 129205167022219) (lf 129205167022219)) (node (lf 99740291179273090748661770) (lf 1004393985764278284) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2007157) (lf 8117414143935113560072) (lf 2007157) (lf 2007157))) (node (node (lf 10035389081661512728584) (lf 16107462768) (lf 111056043720772) (lf 10035389081661512728584)) (node (lf 64325524299827) (lf 14631370842) (lf 64325524299827) (lf 64325524299827)) (node (lf 14698569875) (lf 1004418176631062564) (lf 14698569875) (lf 14698569875)) (node (lf 14020102025499227619388) (lf 76971183210508) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 101715094462601) (lf 7600869285471334072336) (lf 101715094462601) (lf 101715094462601)) (node (lf 106115288719541) (lf 119855089664044) (lf 106115288719541) (lf 106115288719541)) (node (lf 8389369885) (lf 122607895085112) (lf 8389369885) (lf 8389369885)) (node (lf 3277077) (lf 6979878932) (lf 3277077) (lf 3277077)))) (node (node (node (lf 4630618117) (lf 3359055) (lf 6789167522324991524902) (lf 4630618117)) (node (lf 10805780625) (lf 8855364980474223640600) (lf 10805780625) (lf 10805780625)) (node (lf 11806492703664705568800) (lf 8855401037858544992332) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 131957100675276) (lf 6051162634893771505672) (lf 131957100675276) (lf 131957100675276))) (node (node (lf 7453250302387237781643) (lf 3359103) (lf 1098976173398753330) (lf 7453250302387237781643)) (node (lf 11142328850567594852366) (lf 102266258800686) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 51132727140427) (lf 105012756545548) (lf 51132727140427) (lf 51132727140427)) (node (lf 1117027414004498612) (lf 76971182817292) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 14161207443) (lf 981886984287633466) (lf 990902974870585418) (lf 14161207443)) (node (lf 134702591025331) (lf 131956025983066) (lf 134702591025331) (lf 134702591025331)) (node (lf 12618104419557713788998) (lf 1004406082137194534) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 2056431) (lf 828752495148040212) (lf 2056431) (lf 2056431))) (node (node (lf 12550643867) (lf 7896125277042280857616) (lf 12550643867) (lf 12550643867)) (node (lf 1531963) (lf 927851486481334324) (lf 1531963) (lf 1531963)) (node (lf 1585337443484827680) (lf 891817742196850748) (lf 1585337443484827680) (lf 1585337443484827680)) (node (lf 3178789) (lf 6789149506826970382372) (lf 3178789) (lf 3178789)))) (node (node (node (lf 4765048839) (lf 3293529) (lf 990883183661350950) (lf 4765048839)) (node (lf 10773348927599370608674) (lf 119857237147676) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 11953940561512599404548) (lf 14965997631) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16040911055) (lf 74771354255368) (lf 16040911055) (lf 16040911055))) (node (node (lf 112709673787525) (lf 981874338628845584) (lf 909828286778523704) (lf 112709673787525)) (node (lf 131954281660560) (lf 131953475846196) (lf 131954281660560) (lf 131954281660560)) (node (lf 61028331806795) (lf 12818350100) (lf 61028331806795) (lf 61028331806795)) (node (lf 66528440393833) (lf 6789149493632830849036) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 10182836931263069331460) (lf 900803498021683216) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 65424633159703) (lf 1080962874132037676) (lf 65424633159703) (lf 65424633159703)) (node (lf 1549304248486510616) (lf 1099000915765919782) (lf 1549304248486510616) (lf 1549304248486510616)) (node (lf 1056881) (lf 93463857414164) (lf 1056881) (lf 1056881))) (node (node (lf 103914386186381) (lf 10200907800) (lf 103914386186381) (lf 103914386186381)) (node (lf 9224227824150620029098) (lf 7527136375461634375738) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1892515) (lf 14965932100) (lf 1892515) (lf 1892515)) (node (lf 3506477) (lf 7305712384087305895972) (lf 3506477) (lf 3506477)))) (node (node (node (lf 1188963496369373188) (lf 3342691) (lf 846770194340085802) (lf 1188963496369373188)) (node (lf 127005875364007) (lf 9150422815860589019164) (lf 127005875364007) (lf 127005875364007)) (node (lf 8486466157489772093634) (lf 122604673859592) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7852679251) (lf 765686709349597192) (lf 7852679251) (lf 7852679251))) (node (node (lf 11745239183) (lf 981874339434151964) (lf 990895278289092668) (lf 11745239183)) (node (lf 102816485367955) (lf 113262180548666) (lf 102816485367955) (lf 102816485367955)) (node (lf 5436465169) (lf 860280998322323492) (lf 5436465169) (lf 5436465169)) (node (lf 136905708437688) (lf 828739301813977100) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 7896026202252887867526) (lf 102264245534736) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 9076653869361651925142) (lf 112163608428588) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 138003407855771) (lf 860290894866645042) (lf 138003407855771) (lf 138003407855771)) (node (lf 3482023) (lf 990893079265738772) (lf 3482023) (lf 3482023))) (node (node (lf 221199) (lf 837753097467297816) (lf 221199) (lf 221199)) (node (lf 35738221977629) (lf 9150503900445091135552) (lf 35738221977629) (lf 35738221977629)) (node (lf 1892455) (lf 122608834904134) (lf 1892455) (lf 1892455)) (node (lf 3211577) (lf 9002839860469435924516) (lf 3211577) (lf 3211577))))) (node (node (node (node (lf 1335431) (lf 3293509) (lf 90165859713060) (lf 1335431)) (node (lf 2214830097) (lf 918844285347528728) (lf 2214830097) (lf 2214830097)) (node (lf 516155) (lf 1080981571735781462) (lf 516155) (lf 516155)) (node (lf 1958123) (lf 1099000918718709842) (lf 1958123) (lf 1958123))) (node (node (lf 2885804043) (lf 3449251) (lf 97861904138290) (lf 2885804043)) (node (lf 1053944578863022218) (lf 12482723884) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 113813212455051) (lf 860290892316508172) (lf 113813212455051) (lf 113813212455051)) (node (lf 66528306044981) (lf 74772696825864) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 88520417976457) (lf 102265520603180) (lf 115454224498756) (lf 88520417976457)) (node (lf 33538930286629) (lf 113263388508236) (lf 33538930286629) (lf 33538930286629)) (node (lf 16376365266) (lf 1004423674189283364) (lf 16376365266) (lf 16376365266)) (node (lf 1056891) (lf 891789697402585100) (lf 1056891) (lf 1056891))) (node (node (lf 101165808427158) (lf 900825488254566416) (lf 101165808427158) (lf 101165808427158)) (node (lf 136902151184567) (lf 7084369475098456277038) (lf 136902151184567) (lf 136902151184567)) (node (lf 121510733389981) (lf 105015709139000) (lf 121510733389981) (lf 121510733389981)) (node (lf 3424537) (lf 1098989367538040852) (lf 3424537) (lf 3424537)))) (node (node (node (lf 9463472261) (lf 3211601) (lf 6936804525309719674918) (lf 9463472261)) (node (lf 1335331) (lf 963853891463200792) (lf 1335331) (lf 1335331)) (node (lf 12953526433) (lf 8855401038958056620110) (lf 12953526433) (lf 12953526433)) (node (lf 1957999) (lf 6789032397843495747592) (lf 1957999) (lf 1957999))) (node (node (lf 24740957921293) (lf 3506559) (lf 846777890921480248) (lf 24740957921293)) (node (lf 16040452267) (lf 113261375242286) (lf 16040452267) (lf 16040452267)) (node (lf 51132458688525) (lf 105014366601236) (lf 51132458688525) (lf 51132458688525)) (node (lf 7986667575) (lf 6125057699778824273932) (lf 7986667575) (lf 7986667575))) (node (node (lf 945853788618670227) (lf 1080969474624847936) (lf 6980042832) (lf 945853788618670227)) (node (lf 103916265447589) (lf 16107143280) (lf 103916265447589) (lf 103916265447589)) (node (lf 135804116164807) (lf 1004413778718703654) (lf 135804116164807) (lf 135804116164807)) (node (lf 2023647) (lf 90165322481684) (lf 2023647) (lf 2023647))) (node (node (lf 12550627467) (lf 927820696397660176) (lf 12550627467) (lf 12550627467)) (node (lf 94905178124558541550600218) (lf 918833288352202804) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 876647) (lf 105015977639996) (lf 876647) (lf 876647)) (node (lf 3326245) (lf 6567806592340562624548) (lf 3326245) (lf 3326245)))) (node (node (node (lf 13355786375) (lf 3490139) (lf 801734197529428010) (lf 13355786375)) (node (lf 98967120789636) (lf 810733698323677212) (lf 98967120789636) (lf 98967120789636)) (node (lf 56630687948871) (lf 122604673466376) (lf 56630687948871) (lf 56630687948871)) (node (lf 1974385) (lf 1098953083653881864) (lf 1974385) (lf 1974385))) (node (node (lf 918813498284261508) (lf 864780748853870616) (lf 101162049732664) (lf 918813498284261508)) (node (lf 32439284441139) (lf 105565330604086) (lf 32439284441139) (lf 32439284441139)) (node (lf 12322920481182758518798) (lf 122609103093780) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 66528306077785) (lf 6567806579146423091212) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 3691192343) (lf 8855121781696298680336) (lf 3691192343) (lf 3691192343)) (node (lf 101717107957927) (lf 100063880069164) (lf 101717107957927) (lf 101717107957927)) (node (lf 50033349713947) (lf 1004406082405629994) (lf 50033349713947) (lf 50033349713947)) (node (lf 17249018049) (lf 828760191729549332) (lf 17249018049) (lf 17249018049))) (node (node (lf 121506840682637) (lf 102264782405656) (lf 121506840682637) (lf 121506840682637)) (node (lf 1548349) (lf 927851486883987514) (lf 1548349) (lf 1548349)) (node (lf 1990819) (lf 14965997636) (lf 1990819) (lf 1990819)) (node (lf 3506479) (lf 801730899531415588) (lf 3506479) (lf 3506479)))) (node (node (node (lf 110510650499207) (lf 3260777) (lf 93463857627178) (lf 110510650499207)) (node (lf 1035927981061849222) (lf 7896071240443822080028) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8486466157489704943750) (lf 105012487979016) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 8255332435) (lf 801715505831755784) (lf 8255332435) (lf 8255332435))) (node (node (lf 11745222791) (lf 548908) (lf 909830484191166524) (lf 11745222791)) (node (lf 6863008549520194945170) (lf 12483264570) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 62127843418129) (lf 1004403882979688484) (lf 62127843418129) (lf 62127843418129)) (node (lf 8389615707) (lf 8117396131735627300876) (lf 8389615707) (lf 8389615707))) (node (node (lf 48929945346057) (lf 117657408552976) (lf 48929945346057) (lf 48929945346057)) (node (lf 35737953558581) (lf 131954818023468) (lf 35737953558581) (lf 35737953558581)) (node (lf 9224371956933029675162) (lf 1004411580500721714) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3293449) (lf 891816085010481172) (lf 3293449) (lf 3293449))) (node (node (lf 1319063) (lf 981868287690637336) (lf 1319063) (lf 1319063)) (node (lf 68723839311901) (lf 9150548936441364922432) (lf 68723839311901) (lf 68723839311901)) (node (lf 7986798663) (lf 111063492919370) (lf 7986798663) (lf 7986798663)) (node (lf 3440955) (lf 846766895268331556) (lf 3440955) (lf 3440955)))))) (node (node (node (node (node (lf 90119) (lf 3375425) (lf 9002857874867945439268) (lf 90119)) (node (lf 1269903) (lf 7527082313574408159256) (lf 1269903) (lf 1269903)) (node (lf 106115557187765) (lf 963882483865796684) (lf 106115557187765) (lf 106115557187765)) (node (lf 16577781927) (lf 1099000918181838922) (lf 16577781927) (lf 16577781927))) (node (node (lf 110511187435657) (lf 3457393) (lf 6936804531906789441586) (lf 110511187435657)) (node (lf 58827026571307) (lf 981894680399265820) (lf 58827026571307) (lf 58827026571307)) (node (lf 13490503816) (lf 1098983321566609416) (lf 13490503816) (lf 13490503816)) (node (lf 16443662547) (lf 828737103596027912) (lf 16443662547) (lf 16443662547))) (node (node (lf 9346855575561) (lf 12886237248) (lf 103361072988220) (lf 9346855575561)) (node (lf 1482805) (lf 119859653066816) (lf 1482805) (lf 1482805)) (node (lf 12470404365078690807826) (lf 122606552907812) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 16846315707) (lf 7453331359479384997900) (lf 16846315707) (lf 16846315707))) (node (node (lf 48929945329673) (lf 810727101253910544) (lf 48929945329673) (lf 48929945329673)) (node (lf 66524279136281) (lf 1117004865827602476) (lf 66524279136281) (lf 66524279136281)) (node (lf 8389369947) (lf 122607492595762) (lf 8389369947) (lf 8389369947)) (node (lf 3326221) (lf 990895278289027092) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1089541) (lf 3260743) (lf 945846088681275428) (lf 1089541)) (node (lf 270361) (lf 1117002668952191000) (lf 270361) (lf 270361)) (node (lf 1564855) (lf 119860190216282) (lf 1564855) (lf 1564855)) (node (lf 16846250187) (lf 134153237332056) (lf 16846250187) (lf 16846250187))) (node (node (lf 11476770955) (lf 3375485) (lf 9002920932959310135346) (lf 11476770955)) (node (lf 33538124849165) (lf 14362001452) (lf 33538124849165) (lf 33538124849165)) (node (lf 8634058124478226456770) (lf 909832137485139980) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 16712114419) (lf 74773770731528) (lf 16712114419) (lf 16712114419))) (node (node (lf 1204243) (lf 119857706909740) (lf 115454627168324) (lf 1204243)) (node (lf 64325255864341) (lf 13691224140) (lf 64325255864341) (lf 64325255864341)) (node (lf 1999068) (lf 860280998456541222) (lf 1999068) (lf 1999068)) (node (lf 14093889000144529899582) (lf 76971720179724) (lf 14093889000144529899582) (lf 14093889000144529899582))) (node (node (lf 3959660571) (lf 918844284810657808) (lf 3959660571) (lf 3959660571)) (node (lf 136902151184537) (lf 6863008549512073887796) (lf 136902151184537) (lf 136902151184537)) (node (lf 1827023) (lf 1004423675531460664) (lf 1827023) (lf 1827023)) (node (lf 3490077) (lf 6980042772) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1006706695) (lf 3342675) (lf 9002839861568947552294) (lf 1006706695)) (node (lf 1351843) (lf 95667980976156) (lf 1351843) (lf 1351843)) (node (lf 614467) (lf 1117010363654537302) (lf 614467) (lf 614467)) (node (lf 7449731119) (lf 8117197971152999383048) (lf 7449731119) (lf 7449731119))) (node (node (lf 81000833945388945089052676) (lf 89619861700624) (lf 101160975892536) (lf 81000833945388945089052676)) (node (lf 12953444497) (lf 102266661453876) (lf 12953444497) (lf 12953444497)) (node (lf 14832738507) (lf 105015306240020) (lf 14832738507) (lf 14832738507)) (node (lf 16577880279) (lf 7453223273088327909388) (lf 16577880279) (lf 16577880279))) (node (node (lf 29139004497941) (lf 113260637421646) (lf 120953259130968) (lf 29139004497941)) (node (lf 9002857885867424759972) (lf 819754091852234796) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1108007568553951382) (lf 105014501244966) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8658067577) (lf 846767993437601812) (lf 8658067577) (lf 8658067577))) (node (node (lf 15944730714125) (lf 1080943083728535568) (lf 15944730714125) (lf 15944730714125)) (node (lf 138001394393259) (lf 7084387493895012302902) (lf 138001394393259) (lf 138001394393259)) (node (lf 1892581) (lf 1098983325056270396) (lf 1892581) (lf 1892581)) (node (lf 3162411) (lf 7748398213060121411620) (lf 3162411) (lf 3162411)))) (node (node (node (lf 13356032135) (lf 3440993) (lf 828755795830571050) (lf 13356032135)) (node (lf 1368103) (lf 1116978477548273692) (lf 1368103) (lf 1368103)) (node (lf 118211393167559) (lf 860280996443275272) (lf 118211393167559) (lf 118211393167559)) (node (lf 1657395039200723024) (lf 738665111585325064) (lf 1657395039200723024) (lf 1657395039200723024))) (node (node (lf 3154255887) (lf 1116999920173121560) (lf 1098979471933505592) (lf 3154255887)) (node (lf 92487031319406406334308386) (lf 119858981978166) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 999912930287337614) (lf 14965997588) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 113643749955258445950812216) (lf 8117333081340843999244) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 12282175639) (lf 900805697044971536) (lf 12282175639) (lf 12282175639)) (node (lf 135802102669463) (lf 102262903357484) (lf 135802102669463) (lf 135802102669463)) (node (lf 121510733439179) (lf 105014769680426) (lf 121510733439179) (lf 121510733439179)) (node (lf 3219847) (lf 97863514603540) (lf 3219847) (lf 3219847))) (node (node (lf 990895282853224602) (lf 117657945423896) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 33539064504365) (lf 918844288031883328) (lf 33539064504365) (lf 33539064504365)) (node (lf 7047258149) (lf 134153237332036) (lf 7047258149) (lf 7047258149)) (node (lf 3277107) (lf 828752495953510436) (lf 3277107) (lf 3277107))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506497) (lf 990882084149559332) (lf 77978150488493595035746308)) (node (lf 1564823) (lf 837753101896597528) (lf 1564823) (lf 1564823)) (node (lf 864795044787683484) (lf 112163608821836) (lf 864795044787683484) (lf 864795044787683484)) (node (lf 13282196226605860044900) (lf 12818645072) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 900803497552822404) (lf 3178869) (lf 8117396152626348228658) (lf 900803497552822404)) (node (lf 90068884532267569981440010) (lf 7896134290838605381660) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 58829979639883) (lf 860277698176778252) (lf 58829979639883) (lf 58829979639883)) (node (lf 16846315731) (lf 7453331357280361742344) (lf 16846315731) (lf 16846315731))) (node (node (lf 10035172900632860393480) (lf 13825761358) (lf 990895279094595644) (lf 10035172900632860393480)) (node (lf 64325255864371) (lf 13691846732) (lf 64325255864371) (lf 64325255864371)) (node (lf 16309215443) (lf 105014366961700) (lf 16309215443) (lf 16309215443)) (node (lf 1130536563082215610) (lf 846753702739410956) (lf 1130536563082215610) (lf 1130536563082215610))) (node (node (lf 84628054144109948558278664) (lf 927820693310373904) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 66524816023577) (lf 113258019799084) (lf 66524816023577) (lf 66524816023577)) (node (lf 68725718605853) (lf 1099000916571226162) (lf 68725718605853) (lf 68725718605853)) (node (lf 3522833) (lf 5369266196) (lf 3522833) (lf 3522833)))) (node (node (node (lf 4630585349) (lf 3195211) (lf 990882084955062308) (lf 4630585349)) (node (lf 10805813401) (lf 8855355973274968883224) (lf 10805813401) (lf 10805813401)) (node (lf 11806492703664705601592) (lf 7896134317226884448332) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 16175112397) (lf 134153237332072) (lf 16175112397) (lf 16175112397))) (node (node (lf 11476885643) (lf 3473789) (lf 1098976173398622258) (lf 11476885643)) (node (lf 1351112876580175884) (lf 1015852) (lf 1351112876580175884) (lf 1351112876580175884)) (node (lf 8634058124478159274122) (lf 105012756414476) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 136905641205941) (lf 828739301008375820) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 5570256915) (lf 98966986260532) (lf 134148204068932) (lf 5570256915)) (node (lf 64324987297813) (lf 131955757547606) (lf 64324987297813) (lf 64324987297813)) (node (lf 65426915254343) (lf 860288695038050342) (lf 65426915254343) (lf 65426915254343)) (node (lf 2105567) (lf 76972793987084) (lf 2105567) (lf 2105567))) (node (node (lf 6107389979) (lf 1080973871396290576) (lf 6107389979) (lf 6107389979)) (node (lf 1116994424628740248) (lf 900825490670485556) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 1585317652275527712) (lf 1099000916973879352) (lf 1585317652275527712) (lf 1585317652275527712)) (node (lf 3473695) (lf 134148204068884) (lf 3473695) (lf 3473695)))) (node (node (node (lf 2617368583) (lf 3539287) (lf 91265371242534) (lf 2617368583)) (node (lf 1351717) (lf 13423050780) (lf 1351717) (lf 1351717)) (node (lf 1728707) (lf 122607492390962) (lf 1728707) (lf 1728707)) (node (lf 16175194287) (lf 765686706262409224) (lf 16175194287) (lf 16175194287))) (node (node (lf 112709673787531) (lf 864780748316999696) (lf 891813888269008952) (lf 112709673787531)) (node (lf 12886327440) (lf 113261777895476) (lf 12886327440) (lf 12886327440)) (node (lf 120960038027404) (lf 103358321360916) (lf 120960038027404) (lf 120960038027404)) (node (lf 16577650871) (lf 8117306059743079727116) (lf 16577650871) (lf 16577650871))) (node (node (lf 10182836931263069331474) (lf 6641512492847125954576) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 1098981675520925860) (lf 927840484519739436) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 5973401625) (lf 105014501376038) (lf 5973401625) (lf 5973401625)) (node (lf 8658034801) (lf 828755793682972692) (lf 8658034801) (lf 8658034801))) (node (node (lf 51131384569869) (lf 8043483061248158040088) (lf 51131384569869) (lf 51131384569869)) (node (lf 138001260109979) (lf 963880283634581558) (lf 138001260109979) (lf 138001260109979)) (node (lf 1925351) (lf 111063492804676) (lf 1925351) (lf 1925351)) (node (lf 3375405) (lf 6789203550022498926628) (lf 3375405) (lf 3375405)))) (node (node (node (lf 9739988966106397196292) (lf 3539297) (lf 7305757423382114566186) (lf 9739988966106397196292)) (node (lf 10847144907794593103878) (lf 810733703155580956) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 118210990497927) (lf 860290892048072712) (lf 118210990497927) (lf 118210990497927)) (node (lf 1990771) (lf 6936741458422261956616) (lf 1990771) (lf 1990771))) (node (node (lf 5301985295) (lf 837759151358033948) (lf 909830483788464188) (lf 5301985295)) (node (lf 102816619602099) (lf 105565599039546) (lf 102816619602099) (lf 102816619602099)) (node (lf 5436465229) (lf 134155384815636) (lf 5436465229) (lf 5436465229)) (node (lf 140754200477940) (lf 801717704855011340) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 12282159239) (lf 9664036880) (lf 12282159239) (lf 12282159239)) (node (lf 135801968320663) (lf 981890277923356716) (lf 135801968320663) (lf 135801968320663)) (node (lf 138003542139035) (lf 122606955855914) (lf 138003542139035) (lf 138003542139035)) (node (lf 3318163) (lf 909828284765110292) (lf 3318163) (lf 3318163))) (node (node (lf 270363) (lf 10201563160) (lf 270363) (lf 270363)) (node (lf 68723570860077) (lf 1117002671636545600) (lf 68723570860077) (lf 68723570860077)) (node (lf 2007269) (lf 122608834773062) (lf 2007269) (lf 2007269)) (node (lf 3424567) (lf 828752497295687716) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1335429) (lf 3195205) (lf 909817290051633188) (lf 1335429)) (node (lf 8191210140627507527822) (lf 7896071238244798824472) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 105565801316508) (lf 1117005970708299854) (lf 105565801316508) (lf 105565801316508)) (node (lf 1621361844068098148) (lf 1004423677276291154) (lf 1621361844068098148) (lf 1621361844068098148))) (node (node (lf 1812045835) (lf 3252619) (lf 8117414167024857743410) (lf 1812045835)) (node (lf 837765199679471754) (lf 11677319212) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 99740291233316286277107722) (lf 1004400582834143244) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 68727597867123) (lf 846751503716155400) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 10035389081661512712200) (lf 16644333688) (lf 111056580591684) (lf 10035389081661512712200)) (node (lf 29140480991253) (lf 16107765872) (lf 29140480991253) (lf 29140480991253)) (node (lf 133605092909203) (lf 105014367027236) (lf 133605092909203) (lf 133605092909203)) (node (lf 114852675792889672658288700) (lf 76971720081420) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 101715631349897) (lf 8855247882485865283600) (lf 101715631349897) (lf 101715631349897)) (node (lf 101717107974297) (lf 1117024657037197356) (lf 101717107974297) (lf 101717107974297)) (node (lf 68725718491165) (lf 891817741928415288) (lf 68725718491165) (lf 68725718491165)) (node (lf 3293461) (lf 134148203773972) (lf 3293461) (lf 3293461)))) (node (node (node (lf 2483200005) (lf 3408207) (lf 6936741474914936373286) (lf 2483200005)) (node (lf 12953329817) (lf 9150512885654113337368) (lf 12953329817) (lf 12953329817)) (node (lf 12953559225) (lf 9150548943038434689100) (lf 12953559225) (lf 12953559225)) (node (lf 16108044492) (lf 6124949611188743929864) (lf 16108044492) (lf 16108044492))) (node (node (lf 1155085) (lf 3383707) (lf 846777889579302968) (lf 1155085)) (node (lf 11142328850567594819598) (lf 105564793733166) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 44535388921869) (lf 122604942589964) (lf 44535388921869) (lf 44535388921869)) (node (lf 2023543) (lf 76971719688204) (lf 2023543) (lf 2023543))) (node (node (lf 12013756563) (lf 102265521143866) (lf 111057654382666) (lf 12013756563)) (node (lf 103915996995749) (lf 136354072559706) (lf 103915996995749) (lf 103915996995749)) (node (lf 12617969311018801217558) (lf 105014501081126) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 2056415) (lf 846766893925957652) (lf 2056415) (lf 2056415))) (node (node (lf 14698127515) (lf 9150503874056812068880) (lf 14698127515) (lf 14698127515)) (node (lf 33539064487979) (lf 963880283500363828) (lf 33539064487979) (lf 33539064487979)) (node (lf 843877) (lf 1004411581171810364) (lf 843877) (lf 843877)) (node (lf 3195173) (lf 6936723459416915230756) (lf 3195173) (lf 3195173)))) (node (node (node (lf 9597689991) (lf 3359067) (lf 91266445148198) (lf 9597689991)) (node (lf 10773348923200854310916) (lf 131951865233436) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1459221259480481796) (lf 14966128703) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16040911023) (lf 74772159561736) (lf 16040911023) (lf 16040911023))) (node (node (lf 112710479126669) (lf 89619862355984) (lf 9002920936257845018680) (lf 112710479126669)) (node (lf 131954281660560) (lf 136351522422836) (lf 131954281660560) (lf 131954281660560)) (node (lf 61028331806791) (lf 14965833748) (lf 61028331806791) (lf 61028331806791)) (node (lf 66528440295513) (lf 6936723446222775697420) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 1237015) (lf 7526956208386795044880) (lf 1237015) (lf 1237015)) (node (lf 93696104730989123407855638) (lf 98964368425004) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1794139) (lf 860285396771553322) (lf 1794139) (lf 1794139)) (node (lf 8657969217) (lf 93464394285076) (lf 8657969217) (lf 8657969217))) (node (node (lf 121506572230797) (lf 95667712540696) (lf 121506572230797) (lf 121506572230797)) (node (lf 9224227824150620029082) (lf 9150449853951027707962) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1990891) (lf 115461539381316) (lf 1990891) (lf 1990891)) (node (lf 3359023) (lf 7453286336677250744356) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1188963496839159814) (lf 3178857) (lf 8117414162626811232298) (lf 1188963496839159814)) (node (lf 819750800901554310) (lf 837755300919853084) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 7896134315035445444742) (lf 1004411577682149384) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7852679219) (lf 9002776794681489833992) (lf 7852679219) (lf 7852679219))) (node (node (lf 13892722831) (lf 1080953531236483100) (lf 103361072889916) (lf 13892722831)) (node (lf 133603213615283) (lf 117660227125306) (lf 133603213615283) (lf 133603213615283)) (node (lf 62127843434513) (lf 860285396368900132) (lf 62127843434513) (lf 62127843434513)) (node (lf 140754200477880) (lf 7453313345080875483148) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 1253401) (lf 13422952464) (lf 1253401) (lf 1253401)) (node (lf 9076653869361651826838) (lf 113263120072748) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 138003407790235) (lf 1004406082942500914) (lf 138003407790235) (lf 138003407790235)) (node (lf 3178761) (lf 101162049536020) (lf 3178761) (lf 3178761))) (node (node (lf 516111) (lf 864774695634173976) (lf 516111) (lf 516111)) (node (lf 68723839311925) (lf 918839885421969472) (lf 68723839311925) (lf 68723839311925)) (node (lf 7986815079) (lf 1099000917913403462) (lf 7986815079) (lf 7986815079)) (node (lf 3277113) (lf 846766894463025188) (lf 3277113) (lf 3277113))))) (node (node (node (node (lf 1204363) (lf 3342661) (lf 990882084149657636) (lf 1204363)) (node (lf 4362346525) (lf 927851484602286104) (lf 4362346525) (lf 4362346525)) (node (lf 516151) (lf 1117010368754810966) (lf 516151) (lf 516151)) (node (lf 2056427) (lf 120959097602136) (lf 2056427) (lf 2056427))) (node (node (lf 5033287691) (lf 3506553) (lf 97862441009202) (lf 5033287691)) (node (lf 8633913991695749628042) (lf 12885426220) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 129207314784459) (lf 1004406080392364044) (lf 129207314784459) (lf 129207314784459)) (node (lf 13724936103172250681396) (lf 74772696924168) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 9731940489) (lf 102259078152236) (lf 5906235460) (lf 9731940489)) (node (lf 33538930286613) (lf 117661435084876) (lf 33538930286613) (lf 33538930286613)) (node (lf 1802450) (lf 105014367158308) (lf 1802450) (lf 1802450)) (node (lf 1056879) (lf 909804095912099852) (lf 1056879) (lf 1056879))) (node (node (lf 101165338640520) (lf 7527136352371890192400) (lf 101165338640520) (lf 101165338640520)) (node (lf 136901614297241) (lf 9150449847353957941294) (lf 136901614297241) (lf 136901614297241)) (node (lf 14832738461) (lf 945860937456959544) (lf 14832738461) (lf 14832738461)) (node (lf 3490073) (lf 5906235412) (lf 3490073) (lf 3490073)))) (node (node (node (lf 11074084997) (lf 3244369) (lf 828753595465138214) (lf 11074084997)) (node (lf 303139) (lf 9150566928849641881624) (lf 303139) (lf 303139)) (node (lf 17248559289) (lf 9150548944137946316878) (lf 17248559289) (lf 17248559289)) (node (lf 7584211051) (lf 6936606350433440595976) (lf 7584211051) (lf 7584211051))) (node (node (lf 42333143965709) (lf 3539327) (lf 846777891995222072) (lf 42333143965709)) (node (lf 11745419407) (lf 131953073193006) (lf 11745419407) (lf 11745419407)) (node (lf 51132727140421) (lf 122606552645652) (lf 51132727140421) (lf 51132727140421)) (node (lf 16712130803) (lf 6567779557548658819084) (lf 16712130803) (lf 16712130803))) (node (node (lf 15944596496403) (lf 105564056027200) (lf 134148203937872) (lf 15944596496403)) (node (lf 134702859493557) (lf 16644014200) (lf 134702859493557) (lf 134702859493557)) (node (lf 118211661586583) (lf 105014501179430) (lf 118211661586583) (lf 118211661586583)) (node (lf 2023615) (lf 90165859352596) (lf 2023615) (lf 2023615))) (node (node (lf 14698111115) (lf 8855401004873196158992) (lf 14698111115) (lf 14698111115)) (node (lf 103916399648939) (lf 8043708256622689763380) (lf 103916399648939) (lf 103916399648939)) (node (lf 942183) (lf 122608163684412) (lf 942183) (lf 942183)) (node (lf 3162407) (lf 6789167521225479897124) (lf 3162407) (lf 3162407)))) (node (node (node (lf 11208351879) (lf 3539291) (lf 9002812842170206535722) (lf 11208351879)) (node (lf 125356406513826) (lf 837755296490553372) (lf 125356406513826) (lf 125356406513826)) (node (lf 47834057990151) (lf 860277697908342792) (lf 47834057990151) (lf 47834057990151)) (node (lf 62129856913489) (lf 6272631650169745866760) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 918820095555379338) (lf 109961363611672) (lf 1098979471933440056) (lf 918820095555379338)) (node (lf 30240126951443) (lf 13423263798) (lf 30240126951443) (lf 30240126951443)) (node (lf 131405532717255) (lf 12818448404) (lf 131405532717255) (lf 131405532717255)) (node (lf 66528306077753) (lf 6789167508031340363788) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 5838675991) (lf 9150269686876188377104) (lf 5838675991) (lf 5838675991)) (node (lf 101717107957911) (lf 864793387331960876) (lf 101717107957911) (lf 101717107957911)) (node (lf 12765561280206010400794) (lf 105014769516586) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 17248952513) (lf 846774590507466772) (lf 17248952513) (lf 17248952513))) (node (node (lf 121508719763613) (lf 105563317338136) (lf 121508719763613) (lf 121508719763613)) (node (lf 35738222026805) (lf 1117002671233892410) (lf 35738222026805) (lf 35738222026805)) (node (lf 8929278100447367282850) (lf 120959097602116) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3522863) (lf 8117369123332002562084) (lf 3522863) (lf 3522863)))) (node (node (node (lf 110511187370119) (lf 3309929) (lf 93464394498090) (lf 110511187370119)) (node (lf 8486322024707295297670) (lf 9150449837458353291292) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1646790) (lf 122604674023432) (lf 1646790) (lf 1646790)) (node (lf 8255332403) (lf 7748434226463977652232) (lf 8255332403) (lf 8255332403))) (node (node (lf 13892706439) (lf 11678277678) (lf 909830484728037436) (lf 13892706439)) (node (lf 8929061901273753084066) (lf 13423345728) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 7583965201) (lf 846766894127480868) (lf 7583965201) (lf 7583965201)) (node (lf 8389615675) (lf 828739304229896204) (lf 8389615675) (lf 8389615675))) (node (node (lf 18143619751945) (lf 119856431841296) (lf 18143619751945) (lf 18143619751945)) (node (lf 31339772813337) (lf 136352864600108) (lf 31339772813337) (lf 31339772813337)) (node (lf 9224371956933029609626) (lf 105015306485810) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3326217) (lf 909830483788398612) (lf 3326217) (lf 3326217))) (node (node (lf 1319055) (lf 1080947480969183256) (lf 1319055) (lf 1319055)) (node (lf 33538661785629) (lf 963875881695756352) (lf 33538661785629) (lf 33538661785629)) (node (lf 6912794663) (lf 122609103208522) (lf 6912794663) (lf 6912794663)) (node (lf 3473723) (lf 7748479277853414228004) (lf 3473723) (lf 3473723)))))) (node (node (node (node (node (lf 155655) (lf 3408193) (lf 909817289648930852) (lf 155655)) (node (lf 1564827) (lf 7896017195049270280216) (lf 1564827) (lf 1564827)) (node (lf 106115557187741) (lf 981896882375311436) (lf 106115557187741) (lf 106115557187741)) (node (lf 15503777959) (lf 12818514000) (lf 15503777959) (lf 15503777959))) (node (node (lf 684626317392527492) (lf 3482023) (lf 828760192534904882) (lf 684626317392527492)) (node (lf 90067113590792198824411146) (lf 1080973872201596956) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1646728) (lf 1099000913752653832) (lf 1646728) (lf 1646728)) (node (lf 16443662515) (lf 828737104132898824) (lf 16443662515) (lf 16443662515))) (node (node (lf 44531361898509) (lf 1638563) (lf 1098981670956695612) (lf 44531361898509)) (node (lf 33538930286643) (lf 131954281152576) (lf 33538930286643) (lf 33538930286643)) (node (lf 12470512451469747699730) (lf 1004411579561197604) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16846250203) (lf 846753701128798220) (lf 16846250203) (lf 16846250203))) (node (node (lf 48932092846101) (lf 864770297587662864) (lf 48932092846101) (lf 48932092846101)) (node (lf 35737953542169) (lf 112158508154924) (lf 35737953542169) (lf 35737953542169)) (node (lf 6241869853) (lf 1004423675128807474) (lf 6241869853) (lf 6241869853)) (node (lf 3375377) (lf 103361072824340) (lf 3375377) (lf 3375377)))) (node (node (node (lf 872488965) (lf 3293511) (lf 990882084149723172) (lf 872488965)) (node (lf 4362346513) (lf 109961364340760) (lf 4362346513) (lf 4362346513)) (node (lf 1564847) (lf 1117024662405972080) (lf 1564847) (lf 1564847)) (node (lf 16846250155) (lf 134155384815704) (lf 16846250155) (lf 16846250155))) (node (node (lf 13624254603) (lf 3391869) (lf 97863514849330) (lf 13624254603)) (node (lf 11068316684945203691532) (lf 14630469676) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 8043708269824413548682) (lf 105012756348940) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 136905641320629) (lf 738667307118788620) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 3422724115) (lf 10939760684) (lf 120952453791812) (lf 3422724115)) (node (lf 33538661720085) (lf 131955220676686) (lf 33538661720085) (lf 33538661720085)) (node (lf 1761367) (lf 1004396186532397094) (lf 1761367) (lf 1761367)) (node (lf 2105595) (lf 990868890010124300) (lf 2105595) (lf 2105595))) (node (node (lf 6107144219) (lf 927851484065415184) (lf 6107144219) (lf 6107144219)) (node (lf 864792845495992472) (lf 7084369478396991160372) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 6241853521) (lf 105015709335608) (lf 6241853521) (lf 6241853521)) (node (lf 3522845) (lf 134148203937812) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1543577607) (lf 3359063) (lf 846767993974652966) (lf 1543577607)) (node (lf 1368227) (lf 98966515908636) (lf 1368227) (lf 1368227)) (node (lf 680003) (lf 1117024657305698416) (lf 680003) (lf 680003)) (node (lf 16175194347) (lf 630578721601978376) (lf 16175194347) (lf 16175194347))) (node (node (lf 81000834017446539126980612) (lf 810737552788455440) (lf 101162049634360) (lf 81000834017446539126980612)) (node (lf 16174817455) (lf 105565196386356) (lf 16174817455) (lf 16174817455)) (node (lf 121509793849485) (lf 122607492284436) (lf 121509793849485) (lf 121509793849485)) (node (lf 16577880247) (lf 738667310071709708) (lf 16577880247) (lf 16577880247))) (node (node (lf 29138736029701) (lf 1117010366271782998) (lf 1098999263142838360) (lf 29138736029701)) (node (lf 1098981675520925874) (lf 837768490630152236) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 1108007568553853078) (lf 122606687289382) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 8658067569) (lf 891803990382395412) (lf 8658067569) (lf 8658067569))) (node (node (lf 33537050976269) (lf 85772107743256) (lf 33537050976269) (lf 33537050976269)) (node (lf 138001394393243) (lf 9150422830154240180278) (lf 138001394393243) (lf 138001394393243)) (node (lf 1925349) (lf 1099000917242314812) (lf 1925349) (lf 1925349)) (node (lf 3244331) (lf 765702102512386084) (lf 3244331) (lf 3244331)))) (node (node (node (lf 7305658333200028598407) (lf 3473761) (lf 828755796904312874) (lf 7305658333200028598407)) (node (lf 30239724199943) (lf 85770228826140) (lf 30239724199943) (lf 30239724199943)) (node (lf 127007486189767) (lf 1004400582565707784) (lf 127007486189767) (lf 127007486189767)) (node (lf 1657395039200673872) (lf 6936723444023752441864) (lf 1657395039200673872) (lf 1657395039200673872))) (node (node (lf 5301739535) (lf 10469269532) (lf 990893080071340088) (lf 5301739535)) (node (lf 92487031301390908245950482) (lf 131953610063926) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1071978770998050958) (lf 122610311200788) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 113643749955258445145505848) (lf 765688909446594572) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 14429659287) (lf 7600761199080276983824) (lf 14429659287) (lf 14429659287)) (node (lf 100617327796375) (lf 109964048203820) (lf 100617327796375) (lf 100617327796375)) (node (lf 138003542139091) (lf 122606955724842) (lf 138003542139091) (lf 138003542139091)) (node (lf 3260675) (lf 1098976173398310932) (lf 3260675) (lf 3260675))) (node (node (lf 8117414157133615939724) (lf 119856968712216) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 33539064504349) (lf 927851487286640704) (lf 33539064504349) (lf 33539064504349)) (node (lf 7852564549) (lf 134155384815684) (lf 7852564549) (lf 7852564549)) (node (lf 3309875) (lf 7305739405685070168100) (lf 3309875) (lf 3309875))))) (node (node (node (node (lf 1106053) (lf 3522881) (lf 90166933356580) (lf 1106053)) (node (lf 1826967) (lf 900825488791437336) (lf 1826967) (lf 1826967)) (node (lf 105565801365684) (lf 963883583377424462) (lf 105565801365684) (lf 105565801365684)) (node (lf 1621357445551800420) (lf 14966128720) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 900803498022609030) (lf 3195253) (lf 828760194950823986) (lf 900803498022609030)) (node (lf 102816082649227) (lf 8855364982673246896156) (lf 102816082649227) (lf 102816082649227)) (node (lf 50033081278475) (lf 1004392886252634124) (lf 50033081278475) (lf 50033081278475)) (node (lf 16846315699) (lf 846751502105542664) (lf 16846315699) (lf 16846315699))) (node (node (lf 10035389073414974177288) (lf 14362632278) (lf 9003002003250161090620) (lf 10035389073414974177288)) (node (lf 33538661834789) (lf 13826064462) (lf 33538661834789) (lf 33538661834789)) (node (lf 14430134419) (lf 122606553006116) (lf 14430134419) (lf 14430134419)) (node (lf 68727329235005) (lf 9002857861673805905932) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 84628054252200188107210772) (lf 1080943082922672144) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 11511308765289750364184) (lf 1117010363385823276) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 8389369933) (lf 1004406083345154104) (lf 8389369933) (lf 8389369933)) (node (lf 3178773) (lf 5906137108) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1409392645) (lf 3244363) (lf 9003001990056021557284) (lf 1409392645)) (node (lf 10805813393) (lf 9150503878454858579992) (lf 10805813393) (lf 10805813393)) (node (lf 96718788228421268288241696) (lf 9150512914241415659596) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 131957100675276) (lf 134155384815720) (lf 131957100675276) (lf 131957100675276))) (node (node (lf 13624369291) (lf 3506557) (lf 990889781536456754) (lf 13624369291)) (node (lf 1433647) (lf 98967723868206) (lf 1433647) (lf 1433647)) (node (lf 1679437) (lf 122604942458892) (lf 1679437) (lf 1679437)) (node (lf 16712114357) (lf 846753699786293260) (lf 16712114357) (lf 16712114357))) (node (node (lf 5570453523) (lf 864793393975787578) (lf 909835981749305414) (lf 5570453523)) (node (lf 103916265447603) (lf 136353804124246) (lf 103916265447603) (lf 103916265447603)) (node (lf 48934106488855) (lf 1004403883113906214) (lf 48934106488855) (lf 48934106488855)) (node (lf 2105535) (lf 765702099425329172) (lf 2105535) (lf 2105535))) (node (node (lf 10537361555) (lf 1117002668415320080) (lf 10537361555) (lf 10537361555)) (node (lf 1116998273120780440) (lf 7527136372163099492404) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 1585337443753328672) (lf 105015977476156) (lf 1585337443753328672) (lf 1585337443753328672)) (node (lf 3490079) (lf 6272640672762163413028) (lf 3490079) (lf 3490079)))) (node (node (node (lf 4764852231) (lf 3211609) (lf 891803991053746214) (lf 4764852231)) (node (lf 55528894341157) (lf 112160655638556) (lf 55528894341157) (lf 55528894341157)) (node (lf 1459221259950268482) (lf 14965833791) (lf 1459221259950268482) (lf 1459221259950268482)) (node (lf 16040943823) (lf 801715503818244104) (lf 16040943823) (lf 16040943823))) (node (node (lf 112710479093899) (lf 927831143100301328) (lf 909828285167910968) (lf 112710479093899)) (node (lf 16107700398) (lf 117659824472116) (lf 16107700398) (lf 16107700398)) (node (lf 1695823) (lf 105015977410580) (lf 1695823) (lf 1695823)) (node (lf 9150697582724241866934) (lf 738667311682322444) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10182836929063844724740) (lf 6715299469142098378768) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1499191) (lf 963869282075574316) (lf 1499191) (lf 1499191)) (node (lf 66526426882073) (lf 122606687420454) (lf 66526426882073) (lf 66526426882073)) (node (lf 1056889) (lf 846770192460890132) (lf 1056889) (lf 1056889))) (node (node (lf 85837127663781805736280084) (lf 9150287705672744402968) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 138001260044443) (lf 9150503894947532996662) (lf 138001260044443) (lf 138001260044443)) (node (lf 1990887) (lf 122609103093828) (lf 1990887) (lf 1990887)) (node (lf 3391789) (lf 6936777502612443775012) (lf 3391789) (lf 3391789)))) (node (node (node (lf 9739988966106397196292) (lf 3162467) (lf 7453331375972059414570) (lf 9739988966106397196292)) (node (lf 10847144912192639614982) (lf 7084387479601361141788) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 127008023109831) (lf 1004406080123928584) (lf 127008023109831) (lf 127008023109831)) (node (lf 7986913395) (lf 765686708007419912) (lf 7986913395) (lf 7986913395))) (node (node (lf 9731956875) (lf 864780749122306076) (lf 103359462277180) (lf 9731956875)) (node (lf 100617462112403) (lf 13423296570) (lf 100617462112403) (lf 100617462112403)) (node (lf 62127843434573) (lf 860278799299035172) (lf 62127843434573) (lf 62127843434573)) (node (lf 1153058410315284664) (lf 9002812825677532119052) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 14429642887) (lf 98965710602256) (lf 14429642887) (lf 14429642887)) (node (lf 7010591510958326464662) (lf 1116998268757737516) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 138003407855819) (lf 1099000916034355242) (lf 138003407855819) (lf 138003407855819)) (node (lf 3326211) (lf 101160438923284) (lf 3326211) (lf 3326211))) (node (node (lf 270351) (lf 810731499300421656) (lf 270351) (lf 270351)) (node (lf 68723570860061) (lf 109964048695360) (lf 68723570860061) (lf 68723570860061)) (node (lf 1876133) (lf 1004423676470984774) (lf 1876133) (lf 1876133)) (node (lf 3506487) (lf 8117396144929766834212) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 1138823) (lf 3227973) (lf 909817290588504100) (lf 1138823)) (node (lf 1318945) (lf 9150449835259330035736) (lf 1318945) (lf 1318945)) (node (lf 1564735) (lf 113263120449614) (lf 1564735) (lf 1564735)) (node (lf 1925227) (lf 122609640210514) (lf 1925227) (lf 1925227))) (node (node (lf 2885787659) (lf 3375481) (lf 846774593460338738) (lf 2885787659)) (node (lf 1053944579064422562) (lf 12080021548) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 120410416455883) (lf 860288693293219852) (lf 120410416455883) (lf 120410416455883)) (node (lf 68727597867109) (lf 9002857859474782650376) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 9731956877) (lf 1335420) (lf 990902974870536260) (lf 9731956877)) (node (lf 64324987412517) (lf 16644636792) (lf 64324987412517) (lf 64324987412517)) (node (lf 8929206034056095482002) (lf 122606553071652) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 14020102025499227422780) (lf 990868890010025996) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 828750302635278472) (lf 7084369458605781860368) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 136901614297269) (lf 136347764326444) (lf 136901614297269) (lf 136901614297269)) (node (lf 14832853197) (lf 1004411580903374904) (lf 14832853197) (lf 14832853197)) (node (lf 3326229) (lf 1098987168514752532) (lf 3326229) (lf 3326229)))) (node (node (node (lf 4630683653) (lf 3457359) (lf 6789203551122010554406) (lf 4630683653)) (node (lf 12953329809) (lf 8043744270026546003992) (lf 12953329809) (lf 12953329809)) (node (lf 12953559201) (lf 963882478765523020) (lf 12953559201) (lf 12953559201)) (node (lf 15705342156) (lf 6272523563778688778248) (lf 15705342156) (lf 15705342156))) (node (node (lf 15944059559947) (lf 3408255) (lf 7453331383668640809016) (lf 15944059559947)) (node (lf 11745452199) (lf 13423198254) (lf 11745452199) (lf 11745452199)) (node (lf 51132458688581) (lf 1098983321835044876) (lf 51132458688581) (lf 51132458688581)) (node (lf 8121147479) (lf 76972793430028) (lf 8121147479) (lf 8121147479))) (node (node (lf 14161240211) (lf 927847087293972544) (lf 111057654448202) (lf 14161240211)) (node (lf 134702859460787) (lf 14630748250) (lf 134702859460787) (lf 134702859460787)) (node (lf 12618104419557713788950) (lf 122606687125542) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 2056383) (lf 90164517175316) (lf 2056383) (lf 2056383))) (node (node (lf 12550627475) (lf 7896134284241535614992) (lf 12550627475) (lf 12550627475)) (node (lf 94905178124558541550665770) (lf 1080973873812209716) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 876645) (lf 1004413780195098684) (lf 876645) (lf 876645)) (node (lf 3260709) (lf 747687703466000420) (lf 3260709) (lf 3260709)))) (node (node (node (lf 10134560903) (lf 3391835) (lf 6789203553321033809962) (lf 10134560903)) (node (lf 10773348927598900822020) (lf 136349911810076) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 11953940561512599404548) (lf 860264503768612872) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16040714415) (lf 990866690986377224) (lf 16040714415) (lf 16040714415))) (node (node (lf 112710479093893) (lf 10939990040) (lf 101160975990840) (lf 112710479093893)) (node (lf 16107700368) (lf 12080611380) (lf 16107700368) (lf 16107700368)) (node (lf 44535523106831) (lf 122608834625556) (lf 44535523106831) (lf 44535523106831)) (node (lf 66528440295481) (lf 747674509326467084) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 1677910035) (lf 7600743184681767469072) (lf 1677910035) (lf 1677910035)) (node (lf 93696104730989123407757334) (lf 864791188308672556) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 51133398278219) (lf 1004400584847409194) (lf 51133398278219) (lf 51133398278219)) (node (lf 1056833) (lf 93465468026900) (lf 1056833) (lf 1056833))) (node (node (lf 121508719730843) (lf 98966247473176) (lf 121508719730843) (lf 121508719730843)) (node (lf 9224227824150619963546) (lf 864793391358541882) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1925283) (lf 122609640030276) (lf 1925283) (lf 1925283)) (node (lf 3408175) (lf 801730898994544676) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1188963496839159812) (lf 3211625) (lf 846770195413827626) (lf 1188963496839159812)) (node (lf 1035927981531652258) (lf 900825489059872796) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 8486430125394151096454) (lf 945860934235734024) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7986896979) (lf 6936777487219280986120) (lf 7986896979) (lf 7986896979))) (node (node (lf 11745222795) (lf 89620667662364) (lf 891816085681651772) (lf 11745222795)) (node (lf 102816619585683) (lf 131953878499386) (lf 102816619585683) (lf 102816619585683)) (node (lf 7583965261) (lf 1004400584444756004) (lf 7583965261) (lf 7583965261)) (node (lf 140754200461496) (lf 828739302619283468) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 13745439023113) (lf 112159850332176) (lf 13745439023113) (lf 13745439023113)) (node (lf 9076653868811560468630) (lf 117661166649388) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9224371956933029675210) (lf 105015306387506) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3211529) (lf 1098979471933243412) (lf 3211529) (lf 3211529))) (node (node (lf 10551816850932691550222) (lf 109961363685400) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 35738221912093) (lf 8043708263219759530048) (lf 35738221912093) (lf 35738221912093)) (node (lf 7047274567) (lf 111063492853834) (lf 7047274567) (lf 7047274567)) (node (lf 3359035) (lf 7305757420083579682852) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1335435) (lf 3162439) (lf 90166933454884) (lf 1335435)) (node (lf 270365) (lf 963880281621315608) (lf 270365) (lf 270365)) (node (lf 516143) (lf 117661166960726) (lf 516143) (lf 516143)) (node (lf 1925323) (lf 122610311200856) (lf 1925323) (lf 1925323))) (node (node (lf 5033517067) (lf 3539321) (lf 990889780730953778) (lf 5033517067)) (node (lf 33538124898341) (lf 1638444) (lf 33538124898341) (lf 33538124898341)) (node (lf 120410282221707) (lf 105012756250636) (lf 120410282221707) (lf 120410282221707)) (node (lf 13724918087124272316468) (lf 990866690986868744) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 10805715085) (lf 105564055535660) (lf 120952453726276) (lf 10805715085)) (node (lf 64325524332597) (lf 119860458373196) (lf 64325524332597) (lf 64325524332597)) (node (lf 16376365266) (lf 122606553202724) (lf 16376365266) (lf 16376365266)) (node (lf 1007735) (lf 909804096448970764) (lf 1007735) (lf 1007735))) (node (node (lf 828750302635278472) (lf 7600923328666862616592) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 106115288703129) (lf 918844286823923758) (lf 106115288703129) (lf 106115288703129)) (node (lf 121510666272924) (lf 1004418177973239864) (lf 121510666272924) (lf 121510666272924)) (node (lf 3375389) (lf 120952453726228) (lf 3375389) (lf 3375389)))) (node (node (node (lf 11074117765) (lf 3162451) (lf 828753596270444582) (lf 11074117765)) (node (lf 319523) (lf 981868289972715544) (lf 319523) (lf 319523)) (node (lf 9445602264933595545760) (lf 9150666037728258162766) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 7584211047) (lf 630578719186059272) (lf 7584211047) (lf 7584211047))) (node (node (lf 42334217707533) (lf 1335363) (lf 9002857885863061717048) (lf 42334217707533)) (node (lf 16040452263) (lf 136351119769646) (lf 16040452263) (lf 16040452263)) (node (lf 44535388872717) (lf 105014500835348) (lf 44535388872717) (lf 44535388872717)) (node (lf 16712130791) (lf 6789140486433576091660) (lf 16712130791) (lf 16712130791))) (node (node (lf 29138736029715) (lf 117661166649379) (lf 120953259130960) (lf 29138736029715)) (node (lf 134702591025317) (lf 810743593928343596) (lf 134702591025317) (lf 134702591025317)) (node (lf 135804116066455) (lf 122606687223846) (lf 135804116066455) (lf 135804116066455)) (node (lf 1958111) (lf 90166933094420) (lf 1958111) (lf 1958111))) (node (node (lf 14698373275) (lf 9150548910053085855760) (lf 14698373275) (lf 14698373275)) (node (lf 103916399648923) (lf 8855364995867386429492) (lf 103916399648923) (lf 103916399648923)) (node (lf 843843) (lf 1004423675799896124) (lf 843843) (lf 843843)) (node (lf 3211559) (lf 6936741473815424745508) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13355835527) (lf 3318163) (lf 6936804527508742930474) (lf 13355835527)) (node (lf 125355399856260) (lf 864776894657429532) (lf 125355399856260) (lf 125355399856260)) (node (lf 12027736550504854511682) (lf 1004392885984198664) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 70926084153425) (lf 6567779555349635563528) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 918820095354028164) (lf 963859940656201752) (lf 945857083797553208) (lf 918820095354028164)) (node (lf 63225610018867) (lf 112162400469046) (lf 63225610018867) (lf 63225610018867)) (node (lf 113813078204559) (lf 14965932052) (lf 113813078204559) (lf 113813078204559)) (node (lf 66528305946681) (lf 765688907030675468) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 5838921751) (lf 85771570872336) (lf 5838921751) (lf 5838921751)) (node (lf 135802102669491) (lf 109963645501484) (lf 135802102669491) (lf 135802102669491)) (node (lf 12765696388745191374874) (lf 122606955561002) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 141303889133760) (lf 909824986230177812) (lf 141303889133760) (lf 141303889133760))) (node (node (lf 121508719730829) (lf 13423018008) (lf 121508719730829) (lf 121508719730829)) (node (lf 35738222026797) (lf 109963646042170) (lf 35738222026797) (lf 35738222026797)) (node (lf 1876069) (lf 122610311200836) (lf 1876069) (lf 1876069)) (node (lf 3162419) (lf 801730900605157412) (lf 3162419) (lf 3162419)))) (node (node (node (lf 84122371432581) (lf 3342697) (lf 93464394596394) (lf 84122371432581)) (node (lf 1400875) (lf 864776898684125212) (lf 1400875) (lf 1400875)) (node (lf 13490503816) (lf 1004423672310235144) (lf 13490503816) (lf 13490503816)) (node (lf 7718199347) (lf 801715507442368520) (lf 7718199347) (lf 7718199347))) (node (node (lf 13892968591) (lf 12080930868) (lf 8117477222917199183932) (lf 13892968591)) (node (lf 8929043885775664726162) (lf 112163071557696) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 12396716465226540220432) (lf 860290893927120932) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 8255332443) (lf 9002839847275296391180) (lf 8255332443) (lf 8255332443))) (node (node (lf 31338296188949) (lf 131951059927056) (lf 31338296188949) (lf 31338296188949)) (node (lf 66524279136309) (lf 13422788652) (lf 66524279136309) (lf 66524279136309)) (node (lf 9224371956382669815962) (lf 122607492530226) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3178765) (lf 103359462211604) (lf 3178765) (lf 3178765))) (node (node (lf 1564833) (lf 1116976278525018136) (lf 1564833) (lf 1564833)) (node (lf 68723570810925) (lf 1080969472007602240) (lf 68723570810925) (lf 68723570810925)) (node (lf 16040911047) (lf 1004423676739420234) (lf 16040911047) (lf 16040911047)) (node (lf 3506491) (lf 846766895805202468) (lf 3506491) (lf 3506491)))))))
set_option maxRecDepth 524288 in
private def p38596 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x112c25545418b4615022a1c5a30a8510fe210843ea503192c8ac457f8b4215fa2bdc5a10af515e62d085788afb16842be514d88964532931c44924c549fe2f791c6a4630924918519d8b4646720f5c24b03d5469e21291a6a4fb0b9c8fb8150a4f721842d8479b91361e6a13cc60704f11eae3d581f6a4f300dc22a5277a412115293ac1291ccd492e0b3924b033149ce3f7884b90d6212a3f6c89b0fd949c6935869e84c309d413b800f0b8a0982937c03724db1a7c22a926b9036224a934c1271ccd499e15c80a9053149963ca8892a4c70194303847aa4c303ec07b802288ab110422a525f8eae16ba92ecafd13be0e0456e524d82ce493292dc245007a490492cc5c522d9495e0de80ef04291e9e40887a6a47708ac91d52558c92191c2ee5253884a05941b74e9590ca226644d88989caf395c4ee838313b1395e1c6838515b5391e74a8e47038e3962722d2531c8a072c0e68e309c8b395c0e38e44a4a7394471e81c91d25494615b8296a49f1f7c4094e67888200dc0a7920908a92d8e73389ea94e72d8c53e8a7307be2992926c5a30d9211ac2a3524b8b46456c92086c90a8d48ee3ab85af239245525b1d23b16de0f845b143d588460f52924c03d00b2021a3e5c8030f95399e584838115d138d67338e4b038e38d2923d23f2481491600c8086a4870c0c011828f03760f5a920c05904f548fe30286010e850b9e12182e6a47b08b40cb523b87d60fdc5ea52398bde45b291bc87d0ef7217c3bd517f8466067a3ead17f0fa948d607282b487af108c1eb52338366079a918c62901620a6a917c7450d321c52131c2450be20ce4131522d8bc61842143c241012e0a1a915c6550ca21772914c5290aa5489e120809705152a064d28a8101762dca75aceb5031606147564eb59df2060c75a52258bc6115288bc4c1097e12d488b52238e621c9c37a52218e8e1c5290fc1670a8948760fc82030331486e21186830d0e0f4a90cc241013e0a2a907c245241d485e342851c9037217c40d521583f2080c0cf52138be21aca908d197029d1e5642f879484b700fc12d520f807e098a906c5ed0d65482e22084c3039246948de9209903a1e5e4018796a40f17342e7870ca40b171c2e4870ca2b7181c8ad52038e6e1ccc398827306ee082c16152018b0a279a8a9c64322a547fe321841f01ca0aca218c749083208ac1fc8430a3fb190c33251fb8e9610ba8fcc75309fa16c28fbc7df0f1d47d622485a50b4611ea8f9c09f05111f7e45087dea3e308cc0d0c0f5024506760ce81fb034147be09c851686ab10741aa4453805a114c03791ed8dee20528e2c419238947ae0168452a3d3112402f80ff08f509e61238065057e09e28f3c35b22b5129e05384a6a3cb06d40d884a6a3c7168c31c8023035e08528f0c80523bf22d43ea51dd83fe084409151db90c61e8645487a0a3b3059c0cf40e1a2fe20ca06ec0dd002203828ebc24704f1475605384a8a2b7091c8ad51d3834e1582273c5a501fe139a8e8c0a70955473e30f8632a39b08ac8e291cb8b624726406886990d621a28e3c03f22d947161158432a3871c040d683b8a383108c38486470e8546fe2d084230e161d0a0f5c69102720bfa0f4c1e903f207aa8dec319024e05428ddc5e504ad46e62fe805308c546de12a91b580e21dde3da86f791461dda379c6f70e521bca3ccc847116a1e628d9c763102546ae25890d6889f1104227476d8bda43942f78fed235a43148d987b90eda206c2f78fed007211048d551b38bde3fb401c823d0bbe095a8d8c03b023a036a22bc44108ad46be116819a8237076408d80d8a35b0cb47b851ab8bbe11528d4c5cb0b8e0a623b4c76911221a828d3c6cd02e20dca415c82b1142204a8d2c5e7006e115a8d1c68f0e160c028d0c12902a1467e2f4832d04b1467636681710a89466e10f81f70b5e1ea445a8860a33305448cbc7b70f2722043c9519583ee215c45487aaa327057435b81910dce46463ce886b1139024605280d8811f0244007808ea31f112c31480b1095146368c68f89067e3da28c6c34106763dda8c5c341066a3d9a8c4c70907a5461e05282b7053145e629f86ce8f7b45e43de425f848a00942f7825e89cf195c27351858b4a195c275518380c6008a8c0c165072a065a3e1c5a509cd1dc63b887c2904f1f0442f8826a2ff22d4441517d914220aa40fc5f122d51d8e3b1881ea2f7207c8bcc8a110e91f1645087c4a2ef10d41d8517582ce085261cc5570a5230e2421c769108545ce2fb846090ef18443b2c76510ed1f963b487e490431d9441047e1905e225442047bf8f7e228c3f05171848a096a8b7c74d0dc945b6122825e8fc722843de47c78fc622543e3516b848a098a8b4c5f90c21459e2d8811522cb219c3c4c8870f11458e11780d103c518e60b5816f004518d631c85c70c6945860b681690045457e0b18161004545760728112a2b7019413d51598b42125c27341f583ea07cc37e83bb0e2e455e3fb88b51149455620c8430a2a7219c3b9c773110a19928a8c0bb0219453e8a7838906f62ba28a7cb0906fe2b6a61aca2f0a9a30d28a6c1b1036a12aa12ac23d04a9452e8a6914b229e40141849098a29b453418f830706363f828a7c30d06463f3a8a5d14b229b453418983291f9945367f9830f2121452e7f19085062e42fa228c44108a1) (ReplayFast.packedGroup 6 0x48ca99fc611267b1d943da533b901a21a42d953398e120f5a99bc50b0af61cc42a2533581ca190c3c652e987f64ba2952d2a502214c0610d933107de4c02999c0e502214cc62c987490b614c2e1fd930aa65f1ccc1eb532d834a4cae37e83baa653188414b51758b4645d2993c74b264b4554991c71726432244403531f85020eea98ed281092e03f407c85790a26008a3c0c7650f014b760da92dca57f08ac95f52a7a54e1992942c0d703c547e63a9928523f14c5e05d9316a6371eec40e5319a2ca16ca98bc0e5050204448ff9315a3be1e1a989c70109161582988c42f25660642987d16106e94c3607684daa58b164c962530b843a164c97f53098e1615fa962c21f09fa02ec8fc92c510ce07cc3c48110a60f142c2bf53058d764c0e0af8538a6031bf42c9874925094bfe27e92bea5fb05941b952bd8c824af297dc0e525f345549658110a5ef1c5c3d3c7a711614bd60d6870107754bce0fe820b03314bc60b28374a5df01648eb52ed8e92163c95852eb82ba0642974c74b22a94b9e0da857ca5cb181c23c52e38366103a970c20502454b7e40188aea5bb125c2be52c5843e4b1296dc22d03c54b6624d80b2a5af125c27352cd8e8e4b348fc52d58dfa45743218281255f220c8ef87f7255e0aca0fac6fd0e2e07d445291df05654b4e24b8667837e1c2c2be46638cce1c7433152d1843a4b3a966c86310ce224444292cca59f1d548aa52cd8e2e1c8433252cb8f162032964c75722a94b1e01e916aa58b47e4961d1db03a14b063b0878f029d4afe3ab91cb22a94af607384d8a57703d494052b9834a074295bc1d123b616c2445c80f11154ad63b08812a54f4a9c2d952b38f3a2032958d2850b614abe0f983baa55b015c04552ab8dfa1c5a954c5b1254f21a444452a590661e1a951c64505691e8e3c487a2a543210c40c529f8df6157a94ec4b920114a6e40a87650c164a6632d82d6a52f132c06e52959122218a949c43508294a4637d87168f97206c3d747b18f961ec2947c5ef04b94a364378860a51702a405887c2a2cf08a427c80bf22cd015e02a805704294a2606a81e2a50f1d242d7928590c6224438b52838ed61eba92bc1f710e11e3608886650f1a222a928c64b09d1492e01d80d9248f005c04352438bce49b291ac22d033148960678022a417039c08951fb807a45c28f9c74923d7164c2d751cd900221b28dec1390d220c028ddc8910e3146de1259242a33f091c9255193848e491a229c44108a5461e01591b6a2e7153c8c9515d8e8e47f28a8c4192399395e10d915096c7168492b48bd805a489245dc24724a122e620f9234916f395c5b148b5883247ea454c44123d5229e01b920a914718648f948a1888645ca44dc035233d225611e91ba823700ec08d4887806e46f2435c6bf0dd9217e124918685c7090c1714251847a0942219c41908650ace20f82b285170904145428d84820a32144c2410511216e113915c88bf110c22f44638886118a1abc41d06ad09be11f826e84d708fc135426d847e09b215ac41f05690ac620f82b0892711142494359883a0d621dbc41b076d095e11e825684a708f41294259847a0962175c24305d50ba612182e885cb090c172442f883210ba216c419085910ae20c842a902300dc2284507888e141a230c44308c1141622385048f5320443d4480f9022203a400c81110011fc640887f08fbb20443ee478d90221e320fbc86b03ed1e9643587a4907321ac41c480390d6216a3c5c86b0f151e76435879c801b200c00647bb90061eea3c2c8030f091df6401877c8fd3200c3f4476b90be1daa429c85f10a51e0e42f8782910b221c4424837910e20da3ecc8870fb11f4644387d09093226c42448919152229a42bc8a910ad1fe645487f88f9f22a43e7486f916a21ba3b7c8b50edd215645a8854908f22d44234833916a20ca3fbc8b50fed1fae45a87ea910322044484851910221423fac8810fe920f644a883c905f2254417484f9146213a41dc8a310751fce45187f28b8722842e1476191421d8241fc8a1107d1c9645c8724916722f43924873916e1c92438c8bb0e4921be45987248b8721bc2e147b190e6170a3d7c8710b8507de3d781f68f5b1eb40fb47a98f6207da3b7c7a903ed00363b7800c8ed71dac00647678ece00323b0c76100190ee620d83b88777106c1dd4491888a124224ac445092914262238508a4cf0924933525f8456497a920c2472481487e2d1921ea3cf181c8f3425b848a096a8fcc22923f147163ab91c4a433186490c51e588964792253c44b094d47be34891eea3a3112c8e851a5888246928d1c24b2345470e20d91c2a3ab112c8ea51b9888646e28c4c42323110b0e21382c284bb091412e44eb8b4a13aa14ac24905290a661248298852f092414b45778b4215da256c44b0959129622584a489cb169427244e38b4a138a274c5a509d10dc6212837086eb10941ba4377884a0dda1ecc42307b10f4e21183d287a3108c1e8427b848e09ea13bc24704ed09f6123827c8537092414d42fb84960bea17fc24b05fd145e226851684eb091c13a4479889211e22a4c5a30a91151e2d185468a8b168c2a2436f884a0dba1b9c42506e50c0e125830285fb092c17e430184960c0214ec249053911ee224847a88ef112423b4473889211ca23ac44908e912a622584a88957)) (q (ReplayFast.packedGroup 6 0x32fc01783411aa20cd469494551a5a0c1469a87e6a8af32445cc8b6f197e00bc19a8d2906823544a2a8d2d060a108469a87e7153934d65cc83411aa2179c69a4b6f992234c45b781ff040e32fc0f081c714852dbe151945296b32dbc1c08b58a8ab2e6419d833f066234c46a88d29197e49fc6488d35038e19d40938b99060a221c3c787df05d20ed4a29cd2524cb108c21393288fcf19d4093926505ce1f9c3ef8795111a053c1c6869ea4cb0e0c1c0814f24ca1a7aa28c68705f9513e1f08baaa89b025c064544b94d629a41f18a6ca893108c210840ea88f029414a5445829e465c44a54438bee012c2315441806a50fe0a7919704ad50e62fb922ca86f00e49f6542b8cfe04bc2835425830e053aa10d42504ad2e9e440869e97332e9c69494211731509634f88810f6d2e9e5d38cef28562e662128427284a2e642118ba5168a0a049948d24974f4d8ca1e8d291a6a509ca1284250842354465f9437006e50e45d3867505ce1f9c3ef8795111a053c34f8175071a0e9c696543d8846109417e82fb0b9250ee009916aa873508418c8d28a86b50b41d454279a9a178c69a5425a84a33bca1394318bca3532a13c425084250d41d38cbf286e5094677803502ea509c0a787930f6e0964a18942519de108c2138421059a047464882a5081e34c2a1bc423084a049409382fb1a5150c66308d4d284a33bc0158425084250d41d3817528621b44a1384270bca22543dc87b50ef61d9403b861505ab040c32d82d4a4e749cc29c5435a84e10846969433041a07fc0cd543393ae0e045635425a84e08340ff94350be232fc8b5803d18c25094a198d2ca84b08340ff842508425092a1ad42d286150ce0cb818313ad50c6a13842508422b541d48d2d285f0e0c563542d8e5e1cf43765427a84234a4a138cef28570c5465f5427a84234a439784250e7a1084a138d51061a34b4a14c6ed0751509ea108d29041a07fc21284210be232fc8b5830b007a34b4a12c199074d508e01e881ea843108c21282fd05f617243438013197e45ac6a8832d19dd507e1d1819aa83b1094213941b80b209d29f9c54f27e550661fa88b4a82f106c37e886ea5f3089c97c49a7a82e13f427889a6a82f26b42798c12a82b00e4227931b04a9504e28a85488d171a3c34554119ede43741968fe8a81f00d4128534581da4d12a06c16703314e662c286fb0e92087c99884012731502e06a822f03cd5026039877704ad460e10a81332305501e0df870b0af54e6e3a4939aa80b03bc0788022a80706c40d7940180fe01e401153ffa59610ca9fec1a50dfa0ee29fdc6cb06ed4fe63a485850b61478e11484f323c50d5e35d815f06ad4fde201828126594fd62c981d0a7e7057435b85368ff71fb43fd45958b2a4bda9f8c2d927df1a4c1a553ed8bd6115297bc3ef25ed1fc63f8886c988b15442a68c44a7d7458401182ef06e54fa62a8854b0a82287a9f3c21f034e161c961d2c30b5d4f9610f859325614f8e1c2815b0d720d5a4e8c58513a14f8637d92b0a7bf08940c853dda7b630742a88a1ea7b7152c2a68a24a5d7089497553d98d6e1b929ebc1af03c104de2a88c34826704dc0998214948329042a58a3aa7ab06cc20481e0a7a7088c1fa874b070e10ba9e8c74b0df6162499253cf884606cc10a535f81fa192c9af53cd83660f5a24ec1b5093a15f29e5c22d244a06629b9c59d250a4e840114c3f862a3d324e1c2990c9e4dca4dcc9b9138613cc61f49b989fa13c44dc53c98cae03fc27453c783624b6607c92d8a71b057c9c653c587be0a0497a53c387764efc8aa53c184564b2614083df0e0206b496483bb277f1fe440353bd814a4eea9bed37d08ad4eee3108298a77308ac96453b789da13e44d347738b2a1d1c10f84f726621dcc958534d90de4d329dac0bd043613e49ad53b381ce086c279935aa7631d4c11487668f5b1eb408853af807603629d6c50b0a894eae024826ea753144c28e53a784160dda9d2c62705354e8e0a28219039d20de41b8866a74306bc0f151c385b6470a9cfc1710a8d4e760b38546a73716bc9ccd2950e294e5e28b8522a72b08843b341f5850207d2958c74925614e4e226844b0af14e46343920ca71f06cc0f252258b3a080c0b1816125b64a14912538d8d760d529c5c1b904294e263d381d0a70f165c96952f7834a1bf497b81d0a59b13f4966477390ce1c843b952df8df6474c96f8716a70b0eec2b088030ffd4e0e285919ca703031c9bfc78510394df6308937b8eca20529a1c42326854de602b8086a6ef4a542d753758a0214729b9c6290f854dc63018478a6df200c0d386fb03ee14ac2af536d88d213929b5c8850cc14da63d081d0890b456c242536781aa18d29b2c16503354d8e2f8825ca35345c412e8011235114d62a6815d0b6614d49b0c84910c94a9632080e7254a13629afc46909d14d767939103054a40729adc1110f12219c99852c588064b129acc85710c54d5e4018560a6ab45540e887a51019478e07381108fcb4c6c22a47678c82039c3c6415981a2478a0abc15902ae0b9c3f28766a65706949955353835e06c4011532b87de4caa9a8c1b503cd4d3e10a836705851eb63c487ac906b215c41a534d910619929a5c74b07c64be29a4c6c50e854d1e24593458c8a13629a1c70507aa1a2e3458742a683191415952338462) (q (ReplayFast.packedGroup 6 0x132465f42d585aa225401a8cd285ab327c16a8c71084e10845ce4ba18cb6109c210811d05a50b563da87650f721dec08285f9084e1084024802b05a91f9e2ab8494820b51bc3f38c57020a51bc5d085e5049a520c25787e71aaa22543d987b90f6a1d8c3bd881b0eca3194a378ba10bca1f9c6a08bdb28fa3722082c7e7020a51bc5d085e5290612bc6be946b060a22543dc8cef1ba1319622b946497b717dc025860f00e213d4230484d80e248dc30741058fce3734082884d17b61f9c696946f05423192426d46f1b9a04143f38d2d02562e842f28df128f904ae64f82a11ab904166e68c8128de2e842f2823d0fce350420b8e0100d209543d987b90f6a1d8c3bd881b0eca51f46e48c9f293e110c2fb947728ba118c0388611044205743b08105025604bc3d4884d27e538066408e01190251bc5d085e5290612bc3dc881b08ae51943f34e0d8dc61842700d46f1742179412687e71aaa09626e6cc811b9a51bc5d085e5290612bc22b8df1903a1eec3f38c8128de2e842f2824d1aaa22526e6c7e71a5a51bc5d085e5049a520c2578d411b9235742648d551b9a374444a809f0c321344a5087b2990351bc3f38c57807200aca324bdba83a315a5d0c7e7283a1f9c6a08df128de0934a41873708461d041088207084e1084640802b293a529426584c91aaa37842be84eb1c023834240947d09a22e846088be717b6207411587bb25920962a4ed4a519665274a3787e7054234b46b554a5a8de0934a44549da8de320401582550f72206ca3e8de0a92f134404c8492a8fb51bc0159483095e115aa37d49d28fa51bca4b8d0290f320bc43c54a38bee183aa50d17d0925527e638804b1b9151bea378d03293b49643f3546f8fce51bc92c8d1ca8df1f9c92c84270fce109413b82750be6010c2f19483095e507422b88150eca108462e949d19f2527c32d860b0da20ea4182946ea93f109c21082cea93b20543b2881d0efa1094210949100e648b41c68adaa9371b441d754999a4a095aa4bc039005a317270cc12908461094a2b83030d0e3862a4ac127025233d4a2b8d10a8bb025c04c8d5d28ba3732a49c02d08aa47b403847b18c321ec490c5491805a207440a877d0eca01cc1c2922ca91f1df4039548d870a0e345ab5259884a109c13a800f084a109c92c8276a917003c8b64d2d8846109421382971a5a0a52a44d4890bca178c68154899bc217ac68e5487884e108416654858b8a173431954838fce1094213827729031714a3fc5cd0c6d51f6a0e87e6a8f705749ec9191a322063aa3cc65b0c1d475630f91d4a8df51bca3d8cf502ea51e2a3dc425084222dc1d78cf8a86750cc5615479a4d232eaa3bc04b00e5517e36e8ad49b8300d40c194089aab108c210830528d635546818d77061e103c6d74d559aaa0c14a358cf519760c44a248cfe9b670c142118421060e103c67f4d55860a35541879449007235046e08db308aa517ca0e8c6c9aab51ac6aa9461807251826aac423084249946aa829f081e35caa3ad33d0c1951ce01c9470a8df108c212842728de09d2a38c7e504ad51be00c83030b9e09daa36c04b030601caa35c423084a109c17e82fb0b9e006413e5469884610946f294511aed0a76052829ca8cf025c0635465a83a31c2a31c3b516bd3196a0e8c64a8c31f9412a545f805617dc02584270842207440a877d0eca0b5603882d50c1d5176211842728b718a4058829c94574cf43074137986a04dc51554538c32124aa23ca2f1a9335245e74c358a4e152c61a4d4987020e145f948438bc20c646a4482590862092a22c5e5267e22524dfc9bf0a9a2572a18c77704a9484639784250e7a1084908542781da07da4a7c94f07062542908c3af1c430e9c35786ec9aa3049c18a94449a9319d469a4d458ed61ee26a0c425084e181c032827c9a7b34f46a08e250dba38826a0c6e30dbe38b269ecda11b4e1b6c6d54d31806a0c840c194449a5b173400b827c997f187c8e847e78fce32fa694c5eb00720964692c7b919df206c22b4c918fca09625cdc05b08f12e6604f861909291f9ea2d8d3d1a9232443d987df0f6e22045cc83050fce33bc01a87b90f2a05440a79427173634946a84b9b973608745cc830528a61a8434f83fb0e960e34698842f1a5a202419787ed1a524f8c1734d258fce33bc01a945b17320c1469e8d4919221ee43ca814f02a21ecc3ef8b9b1a8a061c696833d066634c469483e105d219fc28c8d40992332443f38cef006a2e64182943104b132463f38cef08461084a2392651a6234941508c9103be104269ecd3d1a89353690882589a7b169c69e4d358db61a7a630c1c308212e6e63084211539280e212842708422e6c1c28a0298c332fc3f38cef24ca34941508c91084e10845ce945b0fce33bc01a92651a4a511c6988d4d0bca2e6418284270842095c3d987df18c20cf41978d511a52514c174828115693186630820d03fe108469681971a69514e33a94531a51516e09481271a8234a4a2bc423084a515609c86910605514e21184250cda19cc18181391a81511e3f38cef053e514a5eac7dd11651f9e93f87e6973b04741664b6f8846109ca2347e7a8aa34b45cc84230e5e1cf4213842116de0d046a894570fce353437786dd17aa2e741408d25052e0a542e39459802245b269ac18313b91f9e6488b9916de) (ReplayFast.packedGroup 6 0x103a690c329054a096268cc6210c6d344615b93ba9a130c9c0e3919904b112a630f84a899eb1b6c305412d853217348eb4095888e04b404a876099e70ef41804cef8bee012c2304ccf86b609ea664c5f9275533162fb861099770d6c17f4cb78f2e053a659c47308f6016c2434ca9807209623dfc12f061e0ba43df8258992f0c14a24429d8ce201b414e8c97195232241878315199d32a62f58039198a35cc1939470992f0a74338842308423224182840e99131f945b7c5eb14e700e412b47e58bd600e43f2429d8ce201b40828d77193e334c14e83511b222dbc093831518ae29cc6f24c578846108419e840e96df35dc0828cd3053a0d446c883151b5e315c5b78d5d053e503a62bcd7719a6049c18a80350f721e540a78175084a10841d383af0d5e0d2a14ec127062a00d46448de51bb20a746d78c9718ae094264bc1270f661ee43ef879505ce054433f81cb1baa14646ee429d806a0c540938c891bca041414e842516de3574a4482570f661ee43ef879505c6053c1408187168a0cf46c84c898bd219d412b82e70f7f1f7c3d9429d853a1ecc12b85b90b6a0b9c3df826a853b1f8c3ef829c94e700d42f48a7304ad318610e935494e7108c2108a730f713176097867f0a11315e14f8b6f1ab92f8e0c280728017002c1744bc78bda13245abc61f0c6d280e1f18b48913f203c44f467180da33d46818c8d0ce2280c65d8cff0622108c5ab4bc597c6161c53a4ba5884a10841d34b5796de33cc1da8ac4940732ec1828cff19ea280c0e18037024e05443c787930fbe20645b78cf3076a0ba42dc8454940733fc5b78cf3076a280c211842116ae29d41fc8a6e96af108c21083f708062f5a501c423084229745ae83fb16c919c60368cf51a0619c467c9449191a0c1419e8cbb1a42049c5014a738f2a31840a84a038bce00dc21184210822070c0ef81511a321e4c40c8457097a343204dc23f0136013400647e18fbe0b9a338ccf5020a0d4464686710b72179c6908db30fc2280c65d8127006e053c8fb82e694072dbc679810506a2108c212842102ea0e345018bc505022d5a3f0cb6f19e6108c21087e1076a33fc20881c31976049c01b927c8fc3108c2128ba50d5e2f1a338c67119751dc6113934a8ce333d4093830b18ae399a206c77110390a7613585bd05cd01b6211842500da19c45398d03191a1034182829d1a421a1c19b8cbb06062274009801d0fc203640828103023a332462e47e18bda32ec01b81ff040e070c0f2815109961e4c40c84570c6e343430f84b11a110a760368a73191a0a745b78cf2853b01b45398c8d053a108c2128303024a515c68886730fc201b4a2b8a731a2219cc646840d060a340c14e8cbb084610941818013024a007401b8c97173a155428488450f2e322264bcd09192e20648d284b11a19325e01b8793191305440e180de853b3224a2b8d110ce6175414e8cf318ca1f8625784cb09923464684809f0c32155c28487e109293226a4a8cba881b515c211842505fa1a1c6448423084210340ef85229913348465d81ff040e33fc1958c65099634640f2870f039629b2642c1831ccd29ce63b8a7324fe32da63bc423084a1a1c19c82fc94e749fc5398c9718b30cc4a1e4a73884610845398335081d29ce0ff8207193607841bc869308461cbc39e842119661bbc36e8a728ce319c42f085e71bc119c603686710bc638b42f18423084a1a1c17e83391a39315e0c38d148ce30b64681946906723792036c2d900da17ac2f48c9f28d237941828333066e2dbc6c88daf19a6357401a889d053e503c3dc8795029e061c6ec406d80da521a20bc013003a036a16ac01701b505fe2bf859e813b4a84283406d882e01b462c8c8880db041404e8103082e00e419082570f721edc3ca877b110201b416a817f020a00e4081832104ae1ee43bd806d10361e543388456913b049470c4671895e0c8401c811d28ae108c2128c77190a04a434381510606070c009801d01bd05fea2b8423084a108408e8c77025219cc8d0814f0d3e1a840bf8385071a19c41f78bc48ce31a4ca2b82d9084610942108385071a2f140d285230b0207443cf87f707724ff433886a085ab00e419082570f721e54a2b8ca90252053c0c38cac813b105c01c82d528ae315c6548c89192e027444e8cb698af316401c9457084610946778d9d013a36ac3438c5705f933bea2b889d0a410276196809c98b3040c082811d18b233260249492913b108c212868706660bf220bc2d528ae0b6464f8dd519a600d466494871a5a33bc04ec2570ce604a42238105047e105c3d987b90f6e20fc3ca88810a0e14248d0814f0d3e1a842a786b702ba1bec2c681a704321d143739173113a012440181f70ec202742b04cef820600d464f8cef020934b608182d9199200d408294691bca0ccc6c88cef84ae1ee43bd806d023a31c2036c049030601b2664c305197f0cb4a344c818f76095a632c5c90baa18da14ec423084e0a7262bc30528e12e8636e869e85ab0b5462b8c890072110408285f9084a10845d08c59009222f4409881d102a1f8c3be87bb0eca09bc0398895245a0dfc0ba83050da20eac6644ba1807204142fc8455102a1d945d0860e98af0b5462b80390fca225262bc423084a1084182832d064e0bf4343840f1b890b5616c82d5060a51a41968cd2973b)))) (q (q (ReplayFast.packedGroup 6 0x1344008ce9030a320c28c8df2988750f471485a10996167a61ec315103e347a408cde3102233a260fcde3095e12dc60f4c3b80a617f423044d38cfe141a0bcc6fb0e921534112883f088e04a40bc850701d219dc3d4886d1166134c9fc48019bc62004257927d1866380a400c8011bc521662a88c3c9003200401b8ce8900338bc2f3845710322204400867319d22164a37869e90b338bc400885919d128f6112874f0b5e3a54373485d898a49f242cc04d0ce6179c22b8813107e04a451e8506900330ec71785e708ae206444088130fbe20740268c550b46168470b844d23de362467486750f2e179c2208319110e049c350869f0432069c6ee82e905ce16342af83ef02b6216442e87ed10021ea49f1809b265930ee026872d0b461cec2d08e230dda15442a68c42947b153c711471d8a9a388a229c05b23e901366f18e231c1e28f465a871d1c060134229820f0b4608042d08ce9033200dc6f9844d23de14646c48e29024e12dc408881d0f2e053c1828315187537ce2f68e170a3a14a42658df300b651fc8fa53758ed22062707ce2f1bc6179c51e8cb50b4616846748e0f0a4211348f792691b11383e182832d187530d69a0851a947b30d46f180330e3a380c7078e290976168c2d093751c2e11348f78d8919d2049c0e48a3ca6eb4dd4707cde3292a0c14674802f1c1e17b40268453041e080428c8e171c46066c0cc81290a5237cc02d845123ea20742e787970d66052c1d281c3038e10546e1549599d200bc70785191c2e04a4a49c14f29071e4c40c8450a8fb12e422b54718a962b5261ace2f0b461684674802f1c1e51c422691ef186a36246f18127196e4692a38ce2f19d2383c0178e170252378c8d2881d0f2e053ca37c305065a4a3c68f4e0f8e3a380c25a8e0ea8d710d420854658baa145a65bccb7103928e62d085a5016218a425648e58d0e0c0238ed27d098a28e2026c04d1c4514ae00b80d8809b1c7425784530e5a1cec6f1804d1c5e519437685e70a9623942278819110214ac34f8521186b168c2d091ef1b120c64674452b8b46168428186751c2e47bc6c4404d9bc61c7451c84af13da114c349851919d2385c01b81290a5214ac6f98c351022204c40e8797029e100402653fd86fe09aa026c71d147201342628e02809b087c4f687490b4a168c9318d4f047e04a46f18037088228e42c08c5527fa32d404c81c50ec201343b788a50e314ff69fe871c986b00dc51ec14b0f262064408471d9472114c2d0859f03861c7461a85191bc633a470b8037102204a44db471d9c46168451c859f0386114c93e8e030e3a14646f18ce91c2e12e401b8129196a052c3c98819147a1abc12d93ed1a3d28f62d0946b091628f2a35c5a528d51c76229872d0e761694a3740eb89b61c742d840e981d203ac3b0546f8dda5194245946b8a9628d2a32c5a108a61cb439d8e230dda28f261ac72d0e76388c3768c34a87b169c7074a399472383aa07c74b085a4c8438953f38be2483a9a0c5a30b424d2a6f0c377075528fe2618456947b152c51e49cd939a161c2c98a3e93f727ec2c28a009877096c68f4c1fa4fa380a5c4c0ed26812a369a58522947700f413149b7a412052a229c9b71c1e4fcc2294a39947638a2427c84f1029114e65a84531c1e26dc2d18e230b4e38a42ce897b137b168c2d284f3171202ec5464453936e26f451c82130b4608042d08e0f0596114c65a812300fe021471192391a3e30645bb8be9183e169c2d485ab054a3782229c103095e168c2d2811d24fe320c6f18d1f0bd6114c024804b1a9e498c6f949b79472168c4db8b1d041e168c10085a5281e303c0428198986712c470749b79c1e26ce2d185a5186626cc27689b69867168c2d284f309f230b24dec9bd1866168c2d28e0f09e213dc6164c338b46169461d8c33281f13b470749bd9472084c2d182010b4a383c9fe943d187613cc60d940f137950f610985a30402169427884fd181e26dca07c08502454ff670793f39476132c7144a3b8b4e388a51cc5a30b4a28c44fc8a3b147213c47074a3b8b46169451885a1146e383c279895914760b2c2c28a1504560fe46f8539584561d5c37d858507ea50649908714a54320743be92a128ed45a623e808c90f7220443d4cab995e32d42f18c8b006e115440a8765195632e436d91689957322c65a8cab0da200dc2f18455102a1d948b453558c16196c3184cab991600dc2f18455102a1d948b48c8b006e178c6578455103a1e5c6559355060a4e529aaccaf191632ac9ca920d0d0e325418a9354a72b15440a752138d0e484a655c5a30b4204940948127195632543488516a6ab4a3c647534b889a47ba992c34f05cd4b962f792e186760972964c03d24714a8640a8765103a1df440987630bee2f6c677804b0c1e4e540384ca39946498c649527d8b4216948d0c61f094945ce02d8474a2d3178c2d185a52872328c9319169192538b63a487189c33021416b4e018e1606fc1eb4df18e96378637d93249bbb19f437e82e89bb315442c786e51d2a16ba6e8c06525c9274674a86e4939b27444e64dcd8eb21bd26e4c1270cea0c640a791f705d137162278db3a6f6183a6d5c5e31c1936760fc92e0937f15444df4d7d87660a6a6b9c05304d91f9e04c84bb0fcd355633d867f077134261528d089a83175414d4d2d886a) (q (ReplayFast.packedGroup 6 0x115440e87bb1c062f0412b4e23823a3772701c04d192237b465e85e519aa00e466dc455102a1d94368861097830c142d08b9d19b633542f2803908aa204c41f8e030996339c90686850d0e2f02701c5e519aa00e422a88150eca20743dd85ed1922380c336922d04ae383e36883052419380e2d08b9d19b611142f2823d1922204c40a85c30eca18647078cc299bf33b41758c8b009a37b465e8cdf1c063352707c5e519221884a3c86329c07380c2d08b9d19b611142f2823d192200e42588457102620742e187bb0c2e186466180a50536095c18b83291c1e331a70bc5a10b4a029c2564e0f877a3342701c5a30b4219cc33a8ce12696331a6fac387031e4acc2174ded85d649fc64542eb8b421694175806b0c3e12b40088dec9be70a8c0e680c89bdb48e465e4de3a6f648b2035c2eb147201ac1508cc29b531bd4906406b85d649f42578031009a1794035881d08ae36a46e9406b806201342f2806a9bbb11f40454da98b420bac2d2861f095a024c93e8031009a17946d48dc38f061ee412a4da998aa12bc01885e5018e13f451582549b1304bc1744d6d89a230ea68fc45719d34dfc0644a9395262052672c5f9009209b266bc5e504a933062f18456996b188414d49bd8bf217dc3f3ccf124c6341a248c22b0eae10cc8e4925e85d701342d28cdb192202642488cd50bc600cc25c845710261d8c3ef917d19be13442308c3b0926001c0218cc10b82185c30c8cc3056e22ec9dd8275076600441a7923905d632f466383bd19a20a945514509886a0b5a248ccd519b612e4019804d0bc6115c409917d0fce02642488493102a1d942f18c9119be13c43074491897200cc02685e308ae124466b86170c3212346618cb519be205441d8765009a168c2d289bd09fe196c2848630937b32444de84fd0c16152c6724cb58b4616942ce8d190a131714659449199aa013467285a50b46335c04c8c910bc600cc25c8457102620548be883f0eca12546d585c10c2e332c2488ced0bda14646708509025e32cc66385cf06661acc654c6d126a9124604c84b9006601342f18ce508ae204c8be8491102a1d9464886db0c1613c466f47e78fce1492648c5a30b4a17e42fb8cc124c6335a641cc830dba1b6c6d14c839c4e1b8c6d64c5d89e6039c1149319022531562d185a50bf217dc621cd3724c6372a61ec10b1c1130ce2d185a51a8e498c6f64c3180b20232616c5a30b4a354c9318df494cb352c9318dee947f188431847e7816a0134100820919ce336c0f184bb01321f9c5328cd50bc600cc51f8813103a1e1406481cd185a3342532c4bb060a299465e85e5006221043dc881b08ae33525e0cce11862331a532c6af06820cfc6688ccb039a33943718a649083179401882588fcf336c0268c330f66204c61e87e7060a0d0465e803111291f9e67380b5040208240f1804d187a17b425d8413082a0ecc5e08ce10fce331c1de8cc30542097465e47e78aae04bc33f8c5d108a21043f4882f05d21f9c2db8c43197a0c2421a8cca988745ac0128a3f19a930f62f68c3c986717b46198c3d99a20a8c1528cc3197a097431085ed0e6a082419c83d528b20a6a619c5ed016a080410481e319b6339c6168341197a0a8466184cd1a3130c62ab8c5c985b20fc8be84bb08262f0467085570fce317430c8cc7077a330a5e0c5ed0e6a168c10485a1089a47bc34283d919aa483412486210bc600cc22b86d10bba18c440a85f30cb62a4e3b2860a900317c438ec34122d505e66fe85a71bf102e61da921880d71eec12a404d99d202e40358179009a168c10082090b4220040f1871d152520066f18801009a30b471185df0bd6061c0c28c331a3d02e6618806b1bc605e465a8033100201340618bc10172347c2f582a108ae35b44098a390c4217b48be883f1c0618dc24a85c1099a14646748e17027a1422618cce91862378c61e8d1f0bd605e465a8033009a05146484c319bc630f468f85eb19d230c4616c06b1bc605e465a80331002013428c8e171c4604a422a8813107e30b261ec801009a17c46748e23030e0614619cda919060cfc9634c3180d6168c2d08179040208240f18a930e3a0132616c54d0a092f06674806b02f232d4400804d0b4616840a281c71b860d04711854d1781307e2f58ca880d72004711804d19d2061c6d48179196a01ac0e38dc3067a20460e1929280d720044088e291c46013467481851906146470b81291bc605e465a803300d612e4228881d0f0a1e5c04c8151019203141828103183e30b4a118d1e985b0c1440085191c2e33a40948de302f232d401985eb1a120c541508dc31b1235b43438cf2983f388c0268ce9030a320c0ba894380264912408cde302f232d4019806b0972114440e87971002168c2d085571c2e11348f786851b1233a428b81270392004c0a88305187901ae40085a30b421694701806b1c2e1a1428b801d0ab7187c256406b9c0601ac42e8e2880d705e465a8a391ada378c0198c1f08a2204c40e87970f0a33a460f8179196a025c1208de300661104400804d039204a40a8944d018a1d8418282a100d6347ca118c8282f3388c6f185a10b4a50f47148c430b3a129c7018c33287a38a4621859d1bba16942d084a71c06378c4008ce9006e146470b804d18aa168c4088c31186e250c61688130ab605e26eed43d1c52) (ReplayFast.packedGroup 6 0x4d5445e88191102217c6168c430a41170622088bd102620fc3ef8319190a399c0bb85c09887140c3f38ded0b46168422691ef264a210c61948bb8b56399c0a583050392483c651485f8d261744220806b26aa22f440a8765103a1e5c28187e71bda16ac01485bf041e168c10085a10b4a30cc0cc8483030a287c50e8a211cce052c2a5860b144e13c49cc47e78b4616943f345038a062f022e8c5a30b4a310a281c5031865170633f82e70a0e0d5c35d92728b5704a409385ab1bd61a44992450380d64d5401585e50b4616940c28d51264a4d046f585c1025234bc281943f064e51ba2e0c5e5064234c40038dc08a0701ac9aa81850402083c0cc8379086a1cb42d1873b0b42279c4f289dd0a9627ac37686af0d26275c9ca89ec80d701ac651803b0a0634e402c8e2280d7349c17580b50a06315469c806b1b6a217c6838c9100b217042e985d10b9e17342e2820f0402082439d920d0c6e1b4469d8d330542358415b88bb04ea0ef41b9839b082a35362ce81e29a770804104831506424c94697835b086a0bfc20a801d26e534ce2f285bf28ea2102693c2eb005e140c62a806b1b6a217c68385e5192216fc1828a2b04ad217e1a0942280d7140c2e085c510be328c0358a251a0d01ae2e085cf0bca01aa42fc5031a7201642e085cf0b9a171401d91c7023a341c04385e502ea34e45e0885f006a16ac1938d61053e3532648c5c10cb628da035c06b0b5626ca51bc5c50b9a18c24d9c0351a1116ae2d185a1024a04a428b8dea8a07168c2d292630a064b2467845038b4a168c9318d371782178c01b8455103a1e5c02d8c550b8217442e785a10a0647bc28c8517264a352c0098125062a053c0a88175039251e2281c5a50b46498c69b8c33178238a42f1803708aa20543b28d3f0b8217342e28deb0252140c042811d194634242df85a30b4218c432d82cb0c161b442d5854b0aa2169c5208a371be22852281cbc11bd604a42d285a324c616fc69b8c330bc600dc22a88150eca34fc40e87971026016c62a85c10ba617442e785cd0b8a140c6518d091a6618c432d860b0da21b8c359833d1a5d140e5e08129047a45f401b85e3088216fc70b8d3b096232446938619013e170c24a85030aae26cc2658d4a992300ec1078209014a008c14d93af0276070c1de8151064e34ca62ac5c10ba2168c2d28c2d0bc2324462a9263186634dc36d8c2d1922168c2d08bc10a4200dc8f7926d06324c92648c5a30b4219cc33a8deb23de4c9262acbc118aa341c61685e1006a0cb46488d2f0dba5082648cd3900b230b462a8d0722da1f7c1968c9104ea17842e085cd0b7e0adc6b08dcb006a08f42d085a50882170c30c8de91c2e129465184af0542115c98d889aa2db21d42f085bf18661b6c3084c558b821714512c03d22d9170622985c1264a4d045128deb1a5e31546838ded147630b419286dd1b9619cc2f1926e98ab17049928a251a5e47d4182832318a947d65e085c1264a4d046f58a251a5e00d42f282570f721e546198d7d825250922e0c4531a720164107873b05b217041b9827a9a6b1f7c12185c305d2185c6be45c188a634e492092ef178217046838d7b185a0c646bd8c2d0bc234d26bdc33f284534d669c867519221f7c4468d35186517065e085e5062a11f41578d3900b20adc6b085c1194631d601d89bd823a022a2e0c0350542025c12c87b30f8a1f7c14485c1192116fe2f985f90bee16fc9aa8453137a2f0262acda9185928962299472937b17e42fb85bf26aa31d418285f31a7228944de92c7284617246168325063234bc62a9324944b0c54190932528b234ba40fc5170a4116fe63a83050bee17e42f985bf264a289469c91f5001e2f0418c8315185a207c4de4a258bf217dc2df9325287a31d451289bd062a2f02512c5a50b46498c034820f040237b40c281990906277a2dfd43d00d231d418285f70bf217cc107872d0b46080439d85a50b7e34bc0cf86f5031635ec3718a25185a1a1ca04926309055026107873b1a720dd48fa801905fd16fea1e80690bee17e4107872d04021cec5e08185033216fc61686ed0db627aa2dfc6870bf217dc5e08c75060a17cc2df8c559a720d6c17f8019199d16fea1e8185005216fc2f994090efa207445e8c54a87b17dc2fc8c32a64b168c2d2943c9af731d41918325292931d62fb85f918ea30ca648c34f06b635ec09382e698eb17dc2fc8c75185a31546489325292b37b44de54739a72516602c8ccea64b1b6c2da85bd28b1324636d85b50b7a49ba63ac5f70bf216d42de85f30b461684a398deb089a47bc3428c9118aa145c01b81250032115473391f51026061469c8c751af61f7c99247918386105237bc6f70f2151fe01a814ea64b4c949205479810e047465154738b6a16f462a8c91025200dc7338455102620fc2a68506a8df36d49318d32a8b300e4936543d9af6498c6954deb8b4616946a192631bd550a619c92c6a81347d40218072a6ab168c2d28c7524c6318a996c35b086a50a2697c5a30b4a365c9318d2e9947168c2d28ca2a6331f8c3ba49bd8b4616944de5245814a0a626d4c6871b5138be310885e9b531cb439d8da89c53168c2d291729c4f04740434e0380560124a044cdf8b46281e2a58551140d32ae2f29472991732ac6504bc19bda0bac0268c8b197a179466f8cd50072))) (q (ReplayFast.packedGroup 6 0x174423e800900de140c2f1803708aa2064428881d0f2e204c0748e67060a0144a1184d280a303a4282805900d608f418a80511afd03a6092845d0a610146626883f0ec6110c2df85a30b42052c33b8d810a5248a422f84631832141c36a80e900a2169c37f86e08cef146422e8d8700260724045811d1929134e03585d10a06178c01b8455102620fc6878cf7024e134c28c85a71a351746004806f0a06178c2e88d85024e399c18283152846345a2e8c0090a0a01bc281806b0bc600dc22a88150eca4d0451d8e131a2e04a473383050642368c3c886d128711576368879103364fa2269c3151a2614a426945318252049c6c044d9824e0c54733448f82a6052c1828125024e508c22e8d811a261a1c17f832106b6367a246c399033511762d185a103031a1428b40098a0a01bc03584590b4616840ba80090d0a145c009805922d1002628185e3006e115440a8765001216fc3074009801205d428e806f0a06178c01b8455102645f432d850500d6214c6578e09097e17b442e86311bfa185ca4b40098a9a02dc282806f00b2140c03585e3006e115440a87650302204c3b185bf08be118c027851d001205d422185a30b421544305864109e21d4c2d8886110c620cc44884d91176023460c8c1d00761abc22e8bb50b3a0514541445d8d26168c10082090b42123424585c30dfe30dc2cf922107b6078205bc5810a3901be281806b0bc600dc22a881d0f761e5c22c848300de02dc2c0851d0b46168422691ef0d0a145c009845d18fa36140c18da31896345c18a825688bb168434285a30a2e0494009844d23de061c0c28c6918ce312c62f831502a2072c2a68c6f067a2ed205bc06f016e146470f818518fd02de0378201041e066403584590906140c2f1803708aa20543b2881d0efa204c41f876308ba061463c8129016d11763b180370bc601ac63e8bdb1c1102de11284590b7e1cec9f481850a9a182c63c8c4908be141c32084f10ea619dc33d886f24f501be100820f033201ac22c84830a06178c01b8455103a1df43cb88130a0a1cb42d1873b0b42169450f8a21143a237422e85d10f9201bc0928129024e384c6c093db0d0e1bd43578cba80df1174221814b01d21d8410f81a7091e15746298c7d1c2601bc29884f3016e1eb22aec52f0a5231448ca855c8f93080410781990b4a28742d08a210b4600dc22a881d0efa1e5c34985190d0a145c63f812500de399c0a584f32732289a2e8c5a30b4216042c3851d02961a1409285168a0701ac22c820f0b4608042d08ddb1782140c63984830332061450f8a210a52375c28c8a270b0a377a281cbc11bb6083c2d182010b421f246eb85190d0a145c6ef85d11a0a35eca11819b1b26061c28145d1824a004c282805900d611642f280350ba226f40a787930f6e09646168e23194130b600e82a11a22357a4dec50500b201ac22c817522d11f265e08ddb00d611642d185290252170468285e5006a17443e48d091b6226f40c38d93067a11f45da49bd8bca04a4a2047c98a0a016465087c9185a26f2693c6870d6533c601a919904ad333e9048150994717c41a0825c992717b451f4c918be20cfc12e4c858642095a631c5ed241a31562ea863090a700ec4294c4b8be20cfc8b54c438e9e4f9a607c33d22ed24fe68d81cb1a01217e42f8cf7064e35d242fc31506223402429c0591c4d14166a38d371782217c2f18c2d00d6312c22185bf0b46169422a8813103a206440a8763107e1e5c44088510eca310c6a58c6310a6350c29485070a0a24fc60784630cee1bfc074805118aa1b860a592290dc2069c10f81f70ede21c443084d50b61214e2d185a1089a47bc28c885298c7168c2d08129024e350c9a58d2a98ab30b42df85a30b4a1544305854d181e13c469f4c4390be01ac2f18455103a1e5c4098763185a16fc2d18201041216842c08c431832118c2c18587000e010c0258c051506052c63181e301ae03540ba80889887160442f806b0bc6115440e87970b4616842948d43089a47bc6958525024e310c2a68e67060a0c549f98cf09887324c0e4854d029530b603588bb88b211f242fc037007237b467848539a56210c6a947c9807632823c8c735041201641ad8ccf075209d42e782fd086a217a2e8c72d0e760c14196832706420c542e88d531b8e36b49968d8c8ba30c541908327060a01ac2d085a50ba234dc6d88d931af201641ad8ccf26821a1c17f82fd04ea17346eb8013003a0ecc1de82af095a1e446af8dcf02ea027c30c8435051a0ea43e486d110a648a242fc2b707ad1e4602c835b010e09d416283a68ba30c541908327060a00d42d085a51b46351c6de8d8500b24d04343835b199e09d470982ff05fa17341578129003a0ecc1de84ad1ace37f421a8619013e0e9c14681750f921e543c8814a8b8317c451245ab805251b2035c06b0bc61742281c201041216841a081e5139901ae03593550a061f9c6f680290b4616942e88441117a20743cb885f24c616ac6f585c10be214646198d4b030a22ea2e0c5ab1bd61744220806b26aa22f440c8881188630b22d5c5d1088201ac9aa88bd1032220428187e71bda16ac62a9325190a30b442185c0990b174403593550a061f9c6f685ab1866061473383051909315628187e718aa0ce4642c50326c61f9a62ac5010a41217e2e8844100d6) (q (ReplayFast.packedGroup 6 0x543e659847caa1b08a427985b2a323056c35c9190aa170e1c56a550986e60dc40b691d6a41f0f4c90783d4a93b1d240a285932939541ea838376a9fb1d1410f94fcaa0f080c1ec45118a22125c2bb5505834e1e9c94855038c3618c2a80c59d03d153fe123824b06e153f620094fca93b08642d7886510c61e6c3d0949d031d53f62c986990e3f1c7c2d7485790ae21caa7dc02b236a335a46ec65311b953e6a4685dc8af714442bd522586764892a46c44d089215025acd48d16b11a46125844d0d221772a7bc1d501bd53d61788372a9e71a4429054f18c72151a286c50d243d53be286919ca9db06d40f1522f82020852709c16727591c7e432886311322244372871f245d38160548298906b381441a8e12a3771bec0d387150f4f1e9c0e748b58e8a0fe411191bb11694c460ae9310a9d74fdc0d287f90f5553a637e83b6916b0fe41c688b4a6ef4ddc95554e781aa29329abc38d26ad4f4e3a293d307ea1a648dd4dd98e8a163c2a8822527361c7c6ec54e58e561ce4a545191a3221b92a71c3bd052d53863a785b2a9bf02f453054dd85da469aa6dc17106ed34ae27c8d2aa9b308643a285930aa2535e9bb8e2ca9ab1cac39c86eca99f13f4a6754d382b6057457154d187361bbaa67c4f1131953362658634947728ec8108f3b06323f5aa65c54d165d532620283030691531e4488e2ca98b016c27247998f320642a61c59307f6497a95cc15b18a1472e10f83eb2571353e3ab91cb1a9d530635b8538a64322d49909290a97f17dca225237809648dca5154bd86920bcc20854bb8aa22fb2a5cc7c5051952de2328658a96b04d410a51bba376201aa59c02b19ae012c8da54b182e20dd26b9c5fd1ae552be2a88b8ea1573e9418a90aaa84b04d4a1254ad843a52ae1fd88b4a9531aac37654a790ae201aa52c59d25b5370e0188dc328cd52860d393892521527e1de8348a93b07c40e75497a45a2efe9bd844e932b2efc2798994a92b0ef4208547b8ea24c42a3cc97f09e225e2a3ac06104f533ce19b8cf2a8e70e94047531184464c429edc0a327b551be3d68407012151b68de8376a8b3277c0a28a4ca87f06fc1ec543d80ca475a8f6d1ed00ed4ec603093b0a873012498954278bf233943de860e93a31a644e885b2a84b0efc18054238b2e142c28d54218f361fb444c8c51031e0c6437254138e8a1a64372540985324fd6008801701194fa63a782250aa216ca295c00f0a554f9e810830d1fad27e62a589f8a7c30e2c54b4b8f93fe15345c753db83a603629d8c36104f54e7e0c98546a66308ac99853998146074c06f538b96fa0e345b349f1870627c29bec3c305354d5e111855126614d5654c8aab070a274a9a3c1df01b9497e92f91c91a9d4cc63ab933b1a9d48de91b8070a65b1c0494653258266145a98dc9d30a9a2a92989c02d26251f2e3e591a4a63313cc5c5531380e24bfe8f688a89d2b3a542d94b65903634ba5aecb5d07ea0f745b24b5d96ba0fa45b852fb814a036a5b4cb8716c20f8c5b448978fd6225a974c13105fd4b76016804919ca4c6403852d58076036a963c22f03c14a1601b927b8cea490a939c05b08ed49be59d83f9160d49b633a812705d149466d98456a4532c2c2018a4aa44b0cc41ea40e9824e03a244bc8970dc9488600b8298a41f02b414c46e18e961b828fac5e326f91efe33f87be8f6311143d851ef8a9e51ea2ecc6c50bb12e862f08ba09be7025c6f95199806e51f28cac58527c1354601a8d509b830c846e051938e8e1c628bbc4f5276145b610f93f4a2d707ec912516987da4b528a8c22725f5413ea0e9192943f04d450f48e1843e2382283c5870a0d3d8e08e93ae990b00d46424f3d8bda18c2713c03328f9388e2f192789b5717e46d54e1f883e509a709c0ed268d38160d693129bd716749424de984524bfa130c24504c136d62f58d3e99af00ac66b4d7f8d8a504a24ec59b0939359e10e92e89ac3087c9984d538b364b7245ec4411179228e12088a2913708f444d4d4f8eae10b26a3c0f524a1350e2828d4e9a7f00e422b4d3b8bee17e48274d398496092469bc40f1a671054698c1b307b134be2f188a89a5713cc58d4d098bce115265dc565095517662ed85d90c72008c236854694e7178c5394c538d9a4e7a626c5991899314635c8354989b142c2bdc1b50af5312e03184749893080c0fd81e2986f17fc23b4c2d80be085260ccc191ec60c3c79e4c19864e0c447ed40f1845e03c410a4a838bf209b251dca3b062a0cb48544a3b9f460c5c7b04a1f8412081c4dec68b060123862c385ae91bf237c47085dc8a07152c28149478a9a251a46ec64f0bb921763ab91508f931d1c33244db81ce13d432084da8f5b029414d479184662d8ca0086ff8b424e2a370c5890df64a449e888af03da4d5a36ac22f01aa068233dc231087d19de35786f28a0f069c28345d1843e073a2aec22909e64fe2283c21f03a1140e3a793d8891f21b440791c48283381451c8d6e81d319d4173409d865a0c6467b400980122f02037c4a71bf9014633f812f0139002628185e300d6141422c803708aa20743cb87bb00de00242e8847d00a24d0451d80e90252123c68981411129134e19982fe81d3178c01b8455102a1d94282806b08b2399c18280e92871117e2788b7481d34d0410782010e761572028c06b08b2) (ReplayFast.packedGroup 6 0x353a4ccc999276e13cc601545baa22516c3e155f1884a1b0c3a155ed80ca57b2af7c6c10ddd537e05f94deabdb181c23b55eb8d92151a226c44d0a1e49829d2c3c5274957a634582fcabcf1a343448742a2af455c1dd55e5a2ae1c5240bc83d102d578e34186810e85578610d840301760742288c7030a21577e11392a387f245526d1c0ed254536866d18da104295776404880d109221a4a60950d294645ec45055db8d7e1af42ee47ad8c421eb2aecc75b0742574aaebc64109ea1992089c22702251b9e35b854f0dcd575636086ec82274ffc08954c182ba153ca6055d3881619ea8e2c753045213f42d94077871a471203ac6c10a8d000603b800100e94fce1a093f2aba310249e655cf81ae07a2ae6c47329e2572e3018742ab93091c16141818a4a060428e405f80be11d2ae3c22722a92f5620f864517aa0ad25dcd5c7175a0fe45dc55c787e20ffc5f755c58c82556aae1c29b0585280e5a38a0316a9570602d808aab7f086c20180bb294156f630e8630a8db05c4629919d272651b29e1c16507614b3e1ef82810eaa190c96782b303de07cc9e152cf8fae477c3fc8805077607b4967415397124d1441c87da829b0024026400382a6000c0a64d459a8a0942addc3e3149156e65258b0b07de2bb2a7ac23328060782909c339242552c636394f4a5730e1495c530d8c8a4c32a57c02b112915ee381857a8a1b1b14286543d8d9a52c29c9c607287935fe0b58d7e893b1c1c24e51838892460a9a7c427269d055e0ad8156a63b4e4c98e4b8f8cae192c16749f9971e52bc4fc55b78e9e16baadac53d0a3556ce77b906305423fa24a3c4c3097a3bda471c0130032023246fc8df128e238a46fc5510a96237a5c1cb8109e22e0aad8cb1509ee2c32a8dd51b233956be00a801b011956b687894991ffd30de02d8c36ab57064c10a55a99e4a44c425c911cab4f400c78682a120ed569691884cca5670644959842aab470164ab94f1d896e3c72ad0c571038156361509070a93317ac7e0c03929313ebeac68aa89d8b3b1c2588ec49d773aec1518fae9dbf3f0414f82a51dbd567e01b80391e75567611981989117087444546018c0209daacdc75325534aa4332559995fa2c5c1c18adcab2f2bf458b838d13bd532ea6589eb0a962792a65c5512995222e445843296f7565422fc45f16f5565642e8b66ab27217457e55918bca012c8da4aff96462bfc1c18adeab1f2a744e9838d155556362788aa2ab172c3c2788b14ab132bf454f958787ee2932aadc88b259d555e115821f14953026aad8c089117222caab5453813e514a7e0cfc105463b0aac2c2a5053e3b42839cf091ffe0a848395583853e38daac0c4c31a5139761518e5c8fcb1f9460f557f8bce40c2abecb1d0a9a2782abdc8d70a9a243aabcc9e116460e3457f5577805a49eaabac34d06b60d2aab9c60123ad55c630082bf23ad55be2fc9444aadb00b49214e7d8ce619d473e482b9056124aab5c4ed161d55a658b854b1621559e91d8a9caacb0ebc19794da982713b46095563962e15444ef5561809246d601591b504ad47b6454802d23d91cfe125873e93ff27fc53b8b6707d62f425accb5913e920de41b934493ff27fc1fb83e116bd27fe53083df14e127c65ac89f113fd46461c29190a54f1d4c953555f8ffa1f645c452a789ee4a9a9c5d38b13ed5556aaa8beaaabb17946e144338eaa10caa0ac5eb2829556e2788c02aab3151c9ee4a0987060e3450455578eaa199299dd33b238955562788be6aaa71d4c953555184561d5c2d991c92771553e3aa86612a9b222c967554b819a034c8b04dc38542370aaa4c1fb0416048a299c6b70a65551e2a889f6a1db551c25e84b321d9551e87f84b121e5551609c8520aa871bf40d287a78f4e1c5a4e7c223043a273a995cd61239a4caaaa0d3ad0b3d54c60dc9530a19f12e486754b78bfe52daa7cc50d29f127463a789d0aa7f163c2d84e958e9e152c74a8502aa7b080c10580b322bd314662881f1077154ee0da92daa56f08a405e8591256d227e44f9412aa73014c13751eb8e8a15448f5553787161544a4e5517aa2e4caaa9ac3e707d229faa95c79710fd547e1938fa2a10b436c36d90dc934b435c89e86dd2275268e7b49085062a3f8a4c8c22b0b651c4644887108e7f1cfc011494d929a26444d1838b12a126461c3838912b9253656a8991071a25324ccd3b71349265e176951f07a9022601d8088929f26644a7838d070a265a4ccc9a312ba0e044cc5431a86201ca9bbc597103d26fe0ba89bea15f3a74a9590d69b1319d46c4502d8b264dda39fc7410e7e04c4a5a4fa99f5240b418a90aea65b106c99655338bfe11eaa98c5130afd54be34382feaa5b03d427249c98456087c11289c8a15742ac814552b83063e72a94cc5327b953c62ff8472979b05740ad8bcca91b5234a7843dd87ba0fcc1fa8a748d231a1c3484be98a962fa2695c0a3014208524bccd2b12f213b44bb552780be11daa92c6230531548e56684ed15954e7e939939eaa4302b410a55138a96057ca89551f84060dcaa8ec51d0a4a1a1435940df801e005c06f46918d221482a8dc1710d220dda8a3c6dd228d16262c49290aa334fdca8bd157255554560aa8376a65b4cb4470471f8d321d3c38f55138b0e069c8cd55118c460a5a2bdc5990af550860ad86b92841))))) (q (q (q (ReplayFast.packedGroup 6 0x9dc13a85cd244135a61ff92cc8fd70fa43f54d5d852a02a4a904d4b872650f26a2c39b1a6b1b0c37a4d1b8ea6471427e91529a07086c98b4ce78b9a1754180950899a72b2c1c58b22945f334ca858a2e99a70e241c68a04998304bcafc42538bca094a65fccbf253a405265fc4b5097e401a64fc7392b460dd2638c4bf097237da62cc5d72c4d2f865f08ef31dee12c477a4be197c2430c25a90c097c312fc8674b87897e00cc22b8b61a6fe03125acc55b09992d165a28b8707c62d825a2c3f907be2f824f8c9f116b12d0e2f585e5218d2d062f1957e8917122c3704ab5a1f2440426890fc923b0924ae44919a33a456a47dcc53272650f244dc42502d252d4177c6c306e50b86177836e84a34d4c0f0412b956a340c212891d0256226c47d945d0062334c1708d7728d20cb41288b4485c30414212831516822d1411f82e105b6099c48c8d44968310942138b3f05b62d0247dcab5053904ae55a812b0539226e2128a9918b235dc48e8ab51a06041417083511b2231c46d7833d19a60a746f2803528ba226c3d988fb020a08fc2138b4298e3346c48e4c5999a610941828a9904a3109421194551baa111c55a8d03020a01b4018945d025208fc21382510f662d0e3b082671529247655a8d03020a08fc2118425084e3164669829d006a51740958b43123a099c638830504a21ecc3b08127025235dca2a8dd498e32ad414e812b19a6340c2118b47062a32fa095cab51a0602d4932812a98b310942118ad8956b31646bb810518e236441a88ab50846109456c8a990502339a638d27f18b235dc6698c71067636bc0ff8207193e07840e38cc11a370ed4673d2651ab933062118a4894d30c440e38a6898e3109c21082cd23f6096c8ee4c5998e231646c84ab599822ad462c8d76956b108c2138ab319ce3304213842105b62ad45578a9506760f7c6d74ce7884a109c5584cc1820a10942138d9118e235dc1a88ab098e30414211842528aa01b463b8dd528ba37946698447025200bc1928cb1259231c2658c23f0092060c9604c7f8bf2183a4f8c42913e110ce2a88809113221243cd838d045610cc3a794c102ba1b9c28193df0bc2012caee476982ca1094366943d0e860ddc1ca83cd143d04fe2fc83510c2221d43f187df04de001c173405380a6346c09f92c918fd04fe0298d1b1bda00a43b48e15009a382c6ef8441027e178c6978813103a20543b1877d0eca2f6c658806b012608fc3b04cb1809a377c09f8d2f102a1d9440e877d10261f8c3b185e300a6346c658803f1bda00a43b485bf1c160804104931317b601cc307810300d657ec32d80d91b4a14240f24cb19c1632c40858769009a377c09f85e3262504fe70584bf027e32c2532c241012e1d8237bc6f700e5129e2688b0e80a7014c6ef413f8b42169425784b1094e37fa029c5eb007204fc02985a10b4a09543dc881b08ae12bc2538e0b096237fa09fcddf196200c402985eb04aa1ee440d8e271bfe04fc22b48a1a70222a23b4c5a30b4a01240258a64827f12bc93e4053847a1da46ef8441007217ac0298c7f114237fc09f8cb105d6026425c8e1511524ad4024814c827f04fc9de82af114237fc0298c7f1bbe17ac15b8d4b1c1612c445488130fc63394026413f914237fc0298c7f1bbe17ac01c8441047a168c2d28d69013e186470584b1105622a42688813103a37bc3be92631a96012464080730ec204fc67348a18ed228e46b482a1178e32c2029c0531bde114c2e688a11bfe385c51c8cb1054235a2450c76900a637bc0268e0b08a617cc2e78ddf007212c46408e0f23e9014e6ef80390ed201340a68053198235a41508cb1178e2282660c769029a014c0268ddf007228e4450cdff1c1612c42688cc1236622823b4ce2b0ed235a41508cb11a6a0cb45e0482b896220ac6da4d358b422e746ff8e0b1bbe320625894988ed338ac2f48a391bfe339c01a832d0ed232c46ef8e27190220723b4ce2b19ce0cb470a8769147237fc22296310bd20294b1a8d872c6636fc69a5633865a00d42f49632ac6b02941968035147237fc22296310bd208f41de829b0c2e36fc2e196338f66095a6dfc5bf00991da67158dbf17820ca4b1885e91c2a00d412b8cf10f6e100c3b44e158252049c70a56318cea19cc70acd8726823852a6bc74929ad58be2f28cd7267a3312628c4351f9d1fae1bf82db0dfa1d1434c87eb114a1c4a3f5c7eb0fee31429cdc593043e4e6a219d1c5239210cab16c6ab0d4a1772b15c33d03354b0e10f92c2ac530cdc8d35619837a58629c4c167246922c645887128e2b4e2438a56278b9618dab12c5ed0c5d588e2f68636ac4306fc38583d4ac3f0e9411a843e916322c44079154ac3b13145ab560d8ca611bc274444b889617b4b06561babc61a14340820d0a8958660dc8022ac2f08bc0d0442fa64610ba984c61f09551c1e0df93088e071c0c38385dcac2b192c3e1561381ea13a22a4c73909ba1522b08c05b2bfd583e15b9392ac1b187c2ee483d907a208ab05c6690e8558261928ba0907720ec41656078eb25752b02c4c92c07029c06d5601855e0b42affc03d0119028605080a70f8557f63b19442abf717e466483850c2157e633f82e6abef1b8c30a55f580f245faaf9c02700e152462fc8049102652443f193aaa76f1d4c2d8528b8c964a2c9dd4d4f8456) (ReplayFast.packedGroup 6 0x59d635f8608ace700dc09489b7936e11525d6c85d17593a8e2cf81809cfb39f4740867f1d4559c6783910303923dfab37c24b04921c2c1ec566d8b261c5ab35c0ff074a03d4166566985960eba99ac22909fa4cd2ac2c7590dd945ee405842a891f1d5c24747f38fe61ed28abc6c306e931863a485ae8f97101c33d46958d2e1a543e5458b834e162c1fb8c609d7707b48ab4cc5ab0a3aea41ac4ed106926468bd8cc48ccb13f4332448f891e2642b33c4f12c7d23863a788e0accb101ca275663886a3e22621c0bb188547263a495df23925432b30c2812655597e3ae95d2a71f10249c751bb8b5e1c4638888629217161c10f91ba889311244854dbf87f636fa097c67f025d597611681e12cb7080c0cd484f909e1142b2cc39f0685595e1159326a6df10649b7880d1acd59567f9906905423bfab29c74b0859073e10e81a7039d0a2e04c82a10c320a2a8ddc7492375594610487428f8f1b0c1b8412f825e0ed417487c72431593e9ba844ea89f06cc1e84e279c4e56a488a84b51e290f76a2783dc9bab0bb41b8836f0e623752b26c10b1d69592e2f58254a5ff4bfc03955398e621c9c37845fd8bfa54e2b24c643254d20d62c18834822308a4088564787da07d2a9bc22909fa566a224c44908f932c62019536995b32c4656564586c609eab21c6410452566a3d1c7a30a0d4aa63a984f12551560e0fc843ea6070fbc9814e339c7a560c7195641a05e3f741868feeac7f1904aa9563d90ce1e248f1563b82ce150ab1cc20303f607928c2c28123094c5632584e2a30b478c98a8b889f0b03fc8c24f819efa3e142ab8f80ac6f0e6c361842506e60dc4107816d2ae21d0ab1ac1af03c958ce118840b03c958c627b959a8fe308948f587f12571589e4b68a9d14862ab411394aaa93f527c1a6561f845a4f3aa27c3fb11390f7644e83dd289d587686e90210636441aafdd5fb065232b2afdd5fb1e820c4c79855fb86220cac7f055f9898a1f0aaeec3ef2a2d205e40b84feab9305941cc953506e95606a618a4caaff0bb41d855358c061b345cd55318732494a961c1a50b220fac06192c2aa4313c4587551b87c64aaaa89c6030d822e6aa70c5670e19531e3258c3695b70e1c1be8adaa957164ca5583fb298e201aa6fc61b0c3a1d0a917cd2b245d536e42494c0a96b0e2c56354a1880254daa30c5eb28c151a6235945d8d9a546a3dfc61f27be17b434287bf0a39516e876944ba20643bc2618f06a7bf32ec98cc4c50a494c0e3a485932a2d24662738918931f4c644c7479989e62c9a35dc6bb02ba1e6498153819b064dfe09c919ca6b30c8464453498e721cac37a44a381f2128a815d0290dba40aa6a2c75b1a894c5e59c838b15a527f62a889fca5a3109c07b80af04294b062878520a56f27842a88b22a53b0a6414a862707a949f63b28c7ea4ef113c2fc8db2a443180c360847aa42f12fc0198456a3ab00cc9c051cf88f6173425651c38b3e15942905153aa62167a898c4c923a943f6224846b29de1772867c44908d614342ee4515889211ac0b585450a2a1772860d0db097e3bf2803cebf097e3fa278fc5e30bf2494277acff10db63fca715d101096243f2713ce2b1c4d1a16342844a9c5712c425c8f249c4f44c425f8f1e80170ed4005828a8947128c3e1477f898a473a063c033012e031c3bf87850f8a207414485b708ad333e0938cce9c4b3c54a4c8eca946713cc5194e1d8c9654ca70bc6c10de9385607a96149c233c1cac68ffa9c1f13dc2c8959a81d713cc07380ea9c0f58b4aea4dfb845253826f1c16528e904fe33a830d027d36ee93b80029b071b34a6d47fb9bc634ba384c70907b10fa61f482db23861fec9c64d658bf2383248cc91924c53456a6f898899c733bc4138ce48c5302c4314829899630c5c194832d1eb932b66568315064e4262656cf89061e3d9a64bc20b03fa020c0cc471988021a6438c4c7b87c24b420e8c1a507de074263bc58d294129a63ad961e94bb0a5407c945a9367485c359489da8960f74a9a8a6e80db04ac082820d042207fc103844100da49946b2889d0066025c6718a69060a31dc6c1812714ba0cec6d08cb11365297663b8d8319c6227405a92651aca108c0ff82071b76078415181c7076a297263bcc7700d929a60368a691b0631de63b94570a4129a6a248dbb24ca35941da8ce3113a02d421181ff040e36ec0f08a6893674b2463d489d80da49fc656406d853a01b464b92651aca3454150889d2b02387244ecd1524ca359415085eb007209643dc881b113a389c2f6961d1bf51efe262863680db227468a806d1b0600e42f58dbb053a381c4d982a5076a1efc28c8e109c0f387468a806d1b060c3c1529580913b345444e829c936749946b2489d9c4a01b46c1831724ca35941508d29097e381a036d4570a4201b42f58423084a1a4c3438ce305fa227419b89b31b75382e0a695e29bff168c9a44df78d160c0a630c0c318c132ee2928cbb0a4106e60dc85130af137be15e91d69bcb14fc23d4d21877e0c0a0f7c5e91a410456232847e821f043c0f781149bbf07fc10681989bab080c1ea4dbf8e96069c2c68c609b5f1b1c1ba837705e20ec26d2c5b126b215826c8c74f2a25361e27c92b699cf1d1c95547cd852a0a5c00e8ce6854f02d412d80cf054e0a543e68fbd1e5e1fdc18583b69aef)) (q (ReplayFast.packedGroup 6 0x19a43359079840e5942477c24b048e0ea44778d38925f087c49746918b921a42673c3ed19cd10a61fc965287bb10a41ee507781ea57e2816c3db2bf53aee3ad96369c1704147054de58b46586a69ccd390035359e0db96809a4300e4b254cb18c063792621c1351a4107be01881ee968317ac5a0493b8bca32120b1c1632be90b860b482e09273132c9a345118b2e1442251c64f094524de22482af11fa4982499d3770a4924c61f79542925f1d2481646918b9e1a42121c37f2841055e12181569253165c98e491f8802527247ac38d28f51ec612087b091e308648f548ef8e620dda45cc0f50f851ff6125824702b605744808d83121d15863a99334868b15449f4838527e2219215ad3b923c20ad216ec8fd083e092c12387572772203440281f7196221ba142d60111f90a0e15782d2803723f4157801b059a0a14141891f122e23e400d88fd068a158414082dd2d2d15862c988ec868b164c47742dd922e0a14141951518b2247c45c88f911fa4ee440291df0fee2e2495d893127ee23c2142c2830b0222e448b88f9003623f414282810dfa316416e940b03460eec3fb8905100a10c216ec8fd003641e2142cc5911fa006c48f82830b020abc62181b528160b32141cc5911fa23e43fe8283050a006c48f82dd125e0d1445c8917048a158480082a11e16132406a910321e643fc46584f310551ff600d891f05ba24bc1a288b9122e092483a8c590ac3166c499822b1be10b7645c891711f223f412285cb0bae092414082dd1f7e18c462c865b095e41ac2f590770bf236cc6da4345923e22e448b88f9003623f41a288ef11da0a0437e874b2a363aec9934345868a247c45c891711f2006c47e88f5125e0a040d293f70ffe1ff43fb87a50fb22294af08ce7119a24ec2b0893691eb23e447e89171ace201440387f727ee224447a88b9122e38b4349891f221e4d4449448f5868a165c62c456181ea4a0462c4345803623e448b88b9123e0d1447e88ef11e623b437d8281278a06b496787ff0ffa1fdc47a88030fb220142b08b8927de122470a88f0868b247c45c891711f2006c47e8345127224cc3a59518868b247c45c891711f2006c47e86fb034e0d14497828127ee1ffc3fe87f70f4a200c3ec88a52bc2158467388cd091224ec70a8937971224da1a2c8b9068a245aa8ac5932a29247e48f8917049609241e883d30df206ccb3788b92a624c9c10e88e8aa631d2c9dc8807112259b4a8ac58511e5247e00d89049173245c47c801b049609241fc8403123e513c4774353900a477c406841f01ca089c45c835303ed4fbe3a595c71ace23029a8c24b048a4fbc71648db8456089446d528391fa41e615782cca0b306d42cc92daa097584c5ac4cb18d6a5452621c9350b0a24ca45fc22d03c91ef610e9326868b08746f8401b8b96175cb46801a85bb23f4123824905020fb481a426783f610fa127c23126a1006e47e82af05a223e412782670496006c12380151186245c1148749068a240cb4e82dd010e54c448043459186092c124966f2cca244447480bb18ed0b7647e824b0036092400a82812d3a416404382db2d2623fa133d69b122d093e461875d0496092447c89172d36099c46b824f060a0d1448a855105ba240cb3796651222310c47442dd91fa091412482811f7e3224835424f8eba23e448b969b04ce235c3a482290cb623f41258245048e092447f82dd0da222fc4818281206a41647df907705b6093c66487bd0c2922feb4d824b049259bcb3283d307a2244447486f9034616340a287a685bb23fc48b88fd0bb6092c2e58249122a1acc658869911d241e4b3282698502240a133c917117e23f42ed824b048a172c11d8247049208d45349693087e245447f86b307321a6448090052132412c83c826704d200ac12782dd05be0a141419282ad3b23f412483ed050239b2b4dc24b049223e420183ed12065994474569591ae494c480569384960914b2c4345849609141d083449a631abcb0348df8bb6092c2e585d7048e174c6c18d31072a0e5c46f4d318496091c6c185db0b96175c2e992530f8e237a48ec52d11a123f647e891d1a625a6c27988c29a635a4c164890d09e2244a48ec8fd2d3a5a7c46182c901e6247447c8905122618ec399822b1a62240c1ef955a9a6359bcb4a8d3112220f6c4748587257d5a7e16288c2ad3b5a7447e8905058e5a5ab4ed69d11fa5a6c07396970eae091c124864d058623e410281fd07be4afc97c8581016a02ec0f188e8ad3b23f4b4e83db2d2a240ab4ec8fd2d364ee44068869120659bc488855d122d5a6eb49890cabbf1d2caef43458d5e0d12089c0e702255a667eb8fe906163ceab4bc5cb0bae18c2698c24b049234c2954c22b2551247e48f893d07da24ba32ec65d11655a56125824907a20f4c102873312395a4e07f865712395a462ce8524ad1f1614993558dab1a3c1a887c24b048a42568879001062e4252b46c2cb0c615a2e3a38712acdf06fcb3756898dfa4c9ab43c65105855a16ac286f30d860e9a38fc5510e3d4abe1408643255e1982ac1c7310e521014ac183d4ad07101c700568185ee0f62b3fc4491b3a03449a9567d88920474a7a53f18d721fb444c92b927e21b92b3dc2ab0fa21ff24bdc9810a9625ea922c3d507a2189c9225679856e0b3ab3bc5f90bca18424dbc037136d) (q (ReplayFast.packedGroup 6 0xec16a808a82f305e42d0885b964a161458f4859802e022a418ce1b065a344a417c09d19da32f418b8cc6813b02746c683151a45208e2ea85c90c6512960e58db882f3208c2d285a102f212946fc84bd1b9d20b6024804b00d520a60938d7882f305e4411c4b3096e374a0bcc61f02f1208600782d48fbb17842f28d228fb319cc33a87d79bae1e8e9a08d788f13331481a8ed505423ed23b7c33d2c51099e1c99583132e0dcc39382668e4b19acb05471b8c5618b42ee47078022005c0568087032a56aa356c03b26f11a9e35686a70bb917ee16588b68aef4e4c629455d8ab228d42a58a308ab3153442c45439322510a231c30305fe0cdc700441f86060bfc1978e0085bb06fc3858e0107aa18a40f5870685670acc390931e802b02ec9ad400d922e107c00688ff11fa0abc00d8463001a23fc98e8901122e23e4461801b11fa092c00f8247049200540e180bb01b20b74202839f12060a0476d8ed106a23b7220fc8d711fa003447f801b055e107c231c8e908160b3220fc8c304421ff447c88fd01ca003447f841f003602ec16e840529d6240a16ec1c3003624142088dbf2cde2442134d3c306ed003613483790496091c006838b06fa24543e38900801b09a41bc800d08c60dfc3798914850b13e42c792be84d3150c142800d060a006c47e82690eba1562134d283086a1f2c47c826905b915663938d388a87007c00a80d9001a23f4157801b0496091446188f911d20b3405d84351d7e3bfc18b8ee88a5f0cb47ad44638496091cb4a435382ba37d216ec24b048a092482b8fbd062e41a216dc54f26210a0e116965b25b508ee2c6929e801b0a1411d83051186003462c82830e621b0447c89170e920b6c2ce859711d256fc48842db922e23e400d802105b623a420995bf25a6244216dcd5303010a0e00d9283086a373211dc3050bb64832006c90d118613cc00641ab9b0611ea0bdc50b0a85054e32d828281931e84af0400d8192054c006801b07b608a40bd88ed2cde23cc8ca88f682f708a447e817b035602ec999878910ce358449a966f129106ae48d966f124905ee114801b07b605ec8ca892682f708a400d83db11fa02ec3d1933282a70034064801b07b62304465821f2cde234c8ca88d4801b03240a9817b001a24320d4c2812abe4fda006c8fd001a0a0498088ea801b23f49958b89001a1f6a0a9c0c900360f6c47e88c1119e231410f81a50502054c5c484890fb61f5c43488391c3e1fe4986931f0e361be438085b10b66234c2c0852f0aee142c468417b819223f448688f7230a249a064c01b11fa092c122824902f6101c20580c9124e24d40d4892c8193006c0bd840b080e06ac00d840b080e070c48188fd0036092c12282490192248c49581a98502416a064c8fd001a1f6c5c4828111f1003647e86450dfa1d2411480e5083e21a43c588390aba54342d891e324164d14986858f004e012c00680c90a5a22cc3ee8820819346e423185fb17a90036222809900360f6c47e823b1052208c3c2800d105e03240d48b992abe4c7a0d5c01b07b623f420f824b048e233c46288cb118e19143a486fd05022e243ed87d70fb221a441c87f90e4a4c34a74931f05b607b446485b31b0624720bdc01b07b623f40bd88cf119a19143ab955127724afc40688050b0220e49a2930d091223542c288d3036a59bc2bc88cb0a162474a0b417b905a24f44a288fd00360f6c3ab9151277220343c5885b004e20148ef8839257e55443229345261a2e246d184bb013205ec2ac882082f7012c222806900360f6c9dc880f100a1d5c11488fd01ca107c11d88b30a5a46e44148823001a20bc5cc81ab0ede0b741a9815502f648d446c482d91fa006c1ed8749120a55449dc92bf22a22034402858f0b0a1e2c41c91df10b6009c4868821a68a4c345c48da3173220c4416877d104251dc2a691b8a30b02ec8c255cb88f611f2ae3cd0b0331166e2cd9289836a4a22616c063185956fe2c695bea0b7416c831cfc3061210d4831554ba6a6078a944c22f2511550e436880f00ed54f680283191f9d54c607e8022aa370e549b2551987ee4afaa8ac0d1258d5426116820303c252b606580d11a1522fe2cc81b5117d4c863a583f92641529e06a92c6a53f069c94f94a7295953d69c984e72bd91da610487689c1f087c70754198e721cac3774615819a048a309c58f2c6116d630a85b50c252f8e0148be29ae717fcae54827904e35ca703c59d036a24a424b80d70999227e1c4889f283111262248e06a93b1124b16470388921c0aa3dc4492c310946224825082b311240ac535388924d4aa10c4492bb54c3e224930ea80b1124a7a473f88921cfaa01c4492a955006224953c91bb112446e479188921e429f7c44928014fae2249402a7971124a02537388924faa92ac449279548ae2249372a36f1124915516b889245aa8b0c44924a9457e22491b69a1f11248b04d0b8892457a31cc4490c71008e22480228bbb11242ee4c39940e2b523f3c5a10fce345c6858d0f1a26134461c53c5898a46829bbc68d0ace145a5b0c03308aa130c5b053518a9e4aca99ac49711714a3635b928d11e14c761258247072a494a95dc8fd055e092c12385d304924aea959c22325654b3e21a83a6a5770dbca8482030e620f62930c03308a147ae0828d430429443e3608dcca1ff) (ReplayFast.packedGroup 6 0x47ec1bc893500d6321a0a5c0b71bda0c940268305029e379c8fd814b190d053e1bc873b016e37b4185804d060a1cb437a91fb2426319c6bc814ba92222f205bc0b706422f0205bc3790e76083c68b820103361cb42d186f5299502762c08525013a01345e080b7030e05e425785810b4616840a58d171bb6060446388c9006e0494185881d0f2e05440e588011b79052e05b8bc1013a061c0268179095e17941908fc11bb502765e0804d013a05e425785810b4616846c985e30a3a14940c09341002604946b8814b11e633ea0a5c5f10e3a027439d820f029a09941ba8179095e01346c988c9103a1e5c01b8d8f039605441828311119e35c205bc09d029e052c0268bc11aa235c42d085a3269602da0a7cbc1013a1cec107814f029a09941ba804d02961794642832128821ee4092879508ba14c425286871255053e026814b0bca05e42578581029e2f041908d510a463f043d1414f809a052c2f2809d02f212bc6c98dad1a7e2064440814f1ae20c5c33a8c830d3d053e2c08c348297053c1758c730b5637b4175809d02f21604107873b0a0a0534132837510ae02d40e4802f02961e3c3f187b104c623642664263829a02746c9803d1b9617f41a882631af11ec6282814d013a0bac2d58ded10ae07246c9873b041e09941ba802f02961e3c3f18e291052372c3d88d7890af14142d585f105d6471c65045058b5637b4175804d013a1604107873b1b26148c6f39341064a0dcc6bc86752c1222343ef80e906a214122d5cd0505d716ac01b8ded009a178c0bc84af05d6113a414c09d0e76083c1ba8339119d1de617f801304c5052e0a58003024a049c094830508ba54bc6c045ab809a178c0bc84af08ae20543b285ab0ef2231441488571b56231e2c0851d2682361242bc5f1029e027463494291ae120a66f6804d0bc605e42578457103a1e5c04e81271cce052c18583110392363c9f98c988fcf0c6493447b186a217f23bcc581029a1492282d25b0a0916ae02685e302f212bc22b8779029a16ac4754779813a33ec02685e302f212bc22b88150eca1de2175c09d19f620543b2804d05d6323c2d587799b56345a2d5c09d19f62064440804d0b4616842d2814d1a461ec45d0891d19ee44c49a587e6829f2f0449e88292682013404e814f1b2635c42f18127136e399c0e481cb06320c5464c8d8f1b5a4fcc67d414f82f224f44149341005201a402684af00d61de43be8793103a231c093830b029d01ae01480730b5601aa414c09d02f212bc4148d9f10ae375a49ec501016d24d66d6893519d9230e8d288130fbe049c46149358306321a461c67501d2179c8d288c310320e145d3492d925a00dc0168c5a925b33540148c72925751fc0928531066e0bfa252d47f000604a4252480182f216042d085a527e62002493c187006e524a492c1871ccd248e2c084cc923b0c341848d22904b14a445088252855246e2f583091f8124364ef838715f923fe007827a91db172462a409d8b02027429248cd8b7e33d204ec09d04ca05322dbc5cd25dd02760268d43013a1b442db8bc102f212bcb3b887d103636d42df85810ac6147418a87a28b6f0274368804d0b7e05e446684af1a0a09662f19496813b2f044768259009a027446685ed121a246c2db934111fd243604e88cd11da09642f68581040208240f28bc1121a322448dcd2710bd24366d881cb064e291a481c58514a50966026809d119a0c141998bc104b223fe0bc84af0b02341467b893f0bc6113c01b8cce91ef00dc6dd48f3862a3f02476c09d067a16042f689b291b316042d185a10b4a121c0c0805b003a473a2dbc179095e160465e8d051a2624fc09480372906054212cc5a30b0216840c08019003a0494009851d2682027439a8209060a0cf41ea88d919aa36c46bc8035039605443c787930f8a1f7c3db88f304b216dc2dc800b11d923ce14f88ed996a357a46cc179095e36d401c8d29103a1e5c46c815119a20a7c65a8cc291b305e425785eb1a521604100820903ca23b46688e6702ea2362476c5a107d6100c5e248d999a223440e48087023a3272450c529237120c608588a08fbb16842d1882f269620c467047b18ce619d446c8d12813b23b45e08035009a233404e87dd0b7e05e42578581041e1cec264852326820ddc4178fc104ae379c6e78d790f6e1ec46a88675110236c40ba869f086a526a3d8c3db0e6a08246bc83d50cea1eb46af829f076a1ec2476c8cd009a2f046828d2302f212bc2c0852311924d04409881d19ee20bc3ef8797024e19d444382e9038624fc1d9946a9053160428f409d809a1f742c088eb013a379c65082eb03920cb42918cf1268220a204ec8eb009a1f740bc84af0b02168c2d08d3f103a1eec5b788ed19720bac546809c91db0cb41758c8a91d716046918d05191e0bac453852311b34d0467b48d5803a145a400cb5900222002469c9a71c11234663781851b79233e2f8868728760bfa466cc911189232e5268593163123262f1803708ad231e6338d2f1af123162c085249187469401b8cb6918306140c38c6890af01340a68665a92234ba070c64109e21d4c95e80e10cc9158e01a94448a5b179c9388d3e86a7088c1a942b58456152c35b889e81db03b432282b489ab14a4268852d09aa215c2b148b3945e2fcc508838b175d01ae024806a85ab)))) (q (q (ReplayFast.packedGroup 6 0x8040cd806f00521cb439d82090dda2b52104c06f0012148428087d719aa0de40a581750b4a168c8b98dcb1bce1f646278029013a083c10082090b42507c1cf8c15184630745f682130d3e1a742f4929f1a0a2a2419d927f03c1084e3ab81270052027444688930fbe1e541748003035a0f8438084d51a9d052e037872d0e761bb40378de70fb200a42d185a5009a178436d869f111e1d94466814b0426156451a421389e2374a0a5c06f1bce178436d87d900521a7c4478765119a196c00485a5010a26e46e9406f80de052c1078201033501be0a58175013a014c28c8dd7001200a46bd8d0519aa04a401a947f0f2601ba0a5c5a30012052c6ed8d7b1a0a02740298cd5006a14646eb8129005201342df85e50ac6095ca208a070f66153c199883f285635e20a5cddb0b46532c35780290e5a1cec66f86f515a901be3db8895009900260a582131bb6382463e80091a2e00a42f5847f08b230ccab09499021601bc65742618f6a1d94a5142138012345c63e8213009901be2d085a5095e12c40374213805216942df882d295e17948da87b502061d94307865b11a5052e0a5821284831bb49ee421398e6002462f81c9805232220cfc6db0099052e0a585a3041e08040cc94ca82f3167431a414b80121cb439d86ed178206140a5414d805651120a5c09d00a614640268029029634146898bc10bc649d20a5c029009a05340a0c1c9295d01ae2f387e6801301ac0a581410012084c107872d0b460804104873b0de2053ea658da08297052c0a0800900d61cec39686f1009a37b4641818313d5052e0a0800900d61cb42d1873b0dde532c63e414180d6083c100819e8013013404e80530a3201ac0148ded0012376c6c9892d18e6375c0c38d7d105a1bda004c009013a014c28c8213041e08041048141105a22f440e94910efa2f8c6d04141806e00a46348c7918fa36aca958d7c80d737b4107820104120664972927f191607840358db11bb631cc0e38185090e272a035c141041e08040cc872d0e7601ac2d1848727b9050602685e324fe4b9464585a50b42027402993c5125a37b46de8c7d1bfa071c25c809908ae20743c28c3d018901ae64886ec805300a4182928e805305042908305013a014c28c8bc102f2053c026814d0b7e00a46898d171a0a00dc2f184551026207440a87630efa1d944508d070482317c4168be2805301ac0a58028829f053c014817900d6052c67b41c98eee01ca0bcc5ed0392053c6bc8179194200a4035809d00a601342f285bf178200d41828d270da2184443f87bb04aa0a846af8d19086a167420a41c9829a01342f285bf178200d4182845528c220543b296770c1e1b4432d939102f2053c64a82a11926355a0bcc029013a014c0ef806b060a4a4a014c02917820c9c6d88029007205e42f6804d0bca16fc0a783051aea336c693402982f2072402685bf029a00a40a0814f060a33dc6898bc11a2e341401b85e308aa204c40a87630eca2284683824188a617142e68ca91a4d072601481c918de317c1938c5a839300a41208dbd0392345a120c04d105a00a45e08be30efa207445e8d05064e36c20bcc1790052348c6e381c9864e2f020bcc179039101ce015804900e507260148d01065a33420bcc32b1781050604e80530a0214643ee4029829e027402981c9005214649a08d8c80530724035814f028236346bd8c67009a05346bc873b041e09941bb882d0b7e01ac0a78cc700520c142f188bd103a20543be876500e618440ba86d10759050639a820902820f5c0e482611bda00bc131804d02f2386c6b78c871bce111c0948241012e20b495a88bc84c70c148fd42618e6a08240a083d703920c140bc825b197105e618285f102f1050613181c9060a0804104826103c201346f6936304c209fc182814119720bac8fd8c8685d7071c416802f0132386c09484471bce22f440988e70ec1098e6dc8cd1088e04a41318261193a28e46db809900d633440e48dc71af631bc0148687060a01340a685bf105a08fc3b587c127560d3c3bc42638392371c2f883050e6a08241eb8178839337b419581c9193a0986182825a839316842d181c9269637b41958db9025219cc223804d0bc216fc182802f04c2356c120809705d61ebc3b5882d04c50bae04e80530b42169430c93c51b6d09866f6832b1b6237b41958a391b6e0264017804d0bc20c148cc826104c747ec6374261809a20b440985a10b4601ac0e4934b1bda0cac6dc8129088e0c143b0823f1a860d6c15b82608393053c6ba832b198d01ae035830505d6072412e8cfa839301ac0e482631b590d4600e829a85d717bc03581c91b5a33ec131c32d19950726035814f1ae20c146d44179a87623920a7c14f06222f020a7c2d900d62f0418c814f1b1e217c6e38d7b18de00a4026814d00922344039877d103a22f46d8414f9782053c026806b013a014c18c8dad0a32367c18a8cfb0426083c1008209001205e46cb88251b4105e603593f3193200bc2f8806b060a084c107872d0b460804104873b0b4a368437a86b30b9e364c229847b0bc6115463488c10086523c40e414f97820c5416c8305041e1cec02692e5105e05341328377013a014c28c8d131a0a178c9678175102259ca0a5c5f125c102de4ac854b12b901ae05b8305009a37b4192814b029a379c711881d0efa) (q (ReplayFast.packedGroup 6 0x35ce1b2820e9ae3002423d4d6f878a0a5a6afc49b0f851c7e112871e8a7f14fc26f82089abb166c38647438eb61d0a6adc00908f1355e22182749aab08bc0f14d438e620f041bb4d3f937e083a699c73107820dca695c3970d4e1bba691cff31f9a0c647994d1786ea0ddc19783b09a2755a457e95811631341e9988afc98df0abc47e81d301a231ba682d4d526921a9c1d34d018d4e1bb25f1d17104ba003c5f14cfb8c9a0abc47e84270eb250841074cf7949e4cac5784cf5872a4bf2679c38115d533c6120827a99db083c12089bf04f508e611c83af06c20822542cff11fca2a14799476fa2b61dbc9314ce18276008a66fc7312952336e30e8cd58e0a1772668cdff0d9217724e8c6b906fe274209fd12b218a4274894813f2099333e50c854d17f9332e2ce8410998f11ac3044bf189e62fc2662c03f25f5330e29e8208998308944a84cbd884e1bdc8f44cb99d6a38c40c38e4297973ad471d4825904a0e145e54cb78dee11da4dfc6cb0d8e177205bc9bf016d32be381947b0af9194615788fd0caa1944654d49d29a932861048dff02e5327637486eb041d3266367820e992b18842ee4c8f803a05ca645cecb030e3a9a643ce0b2419321610783d908ba1b3a641c3c3015a32d263ec3c3041131e6347870c98e723641044c6f884e342c1dd4bc583162f1229fc0630a7d31a62df8630986b30d463491110dbe4422634c6dd0dc6442a633c22d03c1317e019899698b718e46254c558a1e04ea4b2c0c3017e2592627c0bb14ed30f685a90b7096242e261ad0bf217a1b6c85d413f8dba178409f4c338b7e18da616c0a301b1308e36785be983b08140fe81e097e717bc51f4be38b8a09ea5eac6052c892f3e83884b520dd2f160c18f8297870994082845d06d22f062df85dc977b028ca7b44b7a1da12dc8774bb784f64d4c6878208902f205c4544baf840a07f40f249b7ab0e26dc53b4ba79612152c5814ba183b607541044b6fab6e3002546c8d11e752a1601b899694cb48a41fb83f914b1294e32d94a2907b20f427f4a398642510251ac173041128c61169174945f42fc1968f68896f43b425b4a078bee265a416c82d102923264649106896f440c25b90fa811300ec04493af137b342c2d549b788062fba4cbc5e324a126460ca81930a6125760ca8193041125662f18db3242d2526a4091d6909b01242fc884c928b3c1478184d11e0d24fe1929004927b14c406d49359b9a1bcc2f69420925b4d4c104492b823e045c1044715834e1bec38a405580aa531248ec0d511d523ce7b885a71ee523ae357841491cf342c8d748cf919e2622472c415292a0d22447c88f28a91fa63f48a4691b304c40b948d3a8aa0d22468c321064a4082467c4f316e9233631094e291930cb47bf48c788ba0bfa462c1e3082123065e184f11779189631284ac9143521c249489b8aea12b2449c97509e62c3a447c66726952236a3d849f01651bc63ad86f090f720c4104485f8232082242bc85706420c247b048579ede0c5484447e9955e2b343f48ad690ab0c54190908a908b2edc2788bb2906f2df42a58b76906b164c2c28a84906306ec417c1b7004520b63b285b48a7f14fc9b84829815e12aa412c381071a2f3a408d0c3030e3e32400c0f101bd1fa641b8d608fcf10940b282088fbb34cc1e947a1aa864fa22e8c22f088d111674b810b220d0eee11980f30411099e656953d1e69055e58a89752c2654820a1c395247904f6176840504cd026e380821f0aa256dc430885523a611140d3855f10c61e843fb88650fda106c3a785070ba20eec1dc8d55274602640a1813d02ae50ac8cd884501361fa49f18cc08fb311ac23e47d78a16165ca0347b182ce066a3d5c93705851c5e15b86288887018402e8208838b08148f2914d0c9e13a2074c4bf009f179c01986750886049c8d2806b06321ddc40988190432490c0e287df110203a417486a102b61bf43a287172a2e2244532804f0f551ebe01684bf10611e8e1e482088f274fec0b4851689b317ac26c478f8bce49e23bcc31901d11dde44392091a111dae32587c309ce38123b0c0ad04111d0e36194d08e771bf41f7939a8e6b08c40d9840703c11cb6366817128da4e0401193cb03760822392c7390c0622e423b471da29e2b0ca178ad480130024616470780124de2356c0090d591bde0048d728d3f0024383468b80121c92308c0092bd117f600492d08be3002491745bf8012537a2d5c0092c3d16960048d5c8b4700246fb45a18012226a2acc009137914c60048d2a8a0b0024af344d58012578a252c0092b99124e00492ac88ff0024af840f1801203c222ec0090d15114e0049182888f00249e74133801204ca175c009269d098e004934280af002402b4241801248fa10ac009209d084e00491c0841f00243a1420980120852100c0092bce4c920cfd4210de1052e5878b0d156e2bbc41a8b12813b139c4e1406f801230b423b40538bc21a7c43d8610809b16ec2494009978201bc01b8009009a00a62f18454801308043688009033e01bc014809d00a6168c02685e30296348c28c8d1324ea05d4a658d16840320543b2806f009a16fc9164009833e20543b2806f009a16fc91686db00124b2468b41c98d0e33ca0cfc1c900df01bc6ed414ba5920022037c06f0e5a168c39d814b048201bc6f3819f041e) (ReplayFast.packedGroup 6 0x19ac090811919423854316862b02d626fc68b816d1a1e05c404084750c123354665416b8596458c03d808106d60b24334866b0242047408c8ca1004636542fd83af099a4eec70a862d0c56196c23e816b08f617cc61884af0b3a10541829499150905ae0b585150e7a08228b1c11d05960ebc16486690cd6048408c836b19424eec2fd8c31099a0b2c1b584af0b3a1054182956329323fb2469c62d1b361c6c3628cd50a823794469840e9b371b243044ca18c5a18ac0088017003a007c6c092651bf235bc6dc820f137e328464786c90e3520b63648cc686d70dac040807b02320484165806907b620b421290ed21b2366c057820902e2187c31b85ed0b920074a40807b08fa11ec40fc4a1103d43b612589051b42360c46b87fd122a4d4448750d9884a008c6878efb9b2a08226d0c90511ae0e3448a4d9b9c2a20b41b5808100f6046408e81210cd619a416582c9003e52046c09329206a572a6ccccbf1d8920b608e812106d601ec29f85fb05960ebc6cc861f0c6e17b4b2a8c310cb61db495b90c1200e1b6c01c882d27d9251e4a390d9097e3bea6ccc12106d601ec29f948118b217ec16583af0102046408e8e1517c236040118d9508fa11ec0b592b71b4136569a981b70821360605993530376104229fc2c91ade14fa41ec20923d636546cd883d1b3130c68308ef305423f9250dcb412c9d14fe335866905924a2c9328db91b02083a1b5d3f5023a0b2c03483db0a7e52041b583b1065e360c5cd8d470952286a1b5cc310a7e1094471811902420b2c876836b0d16345c54683c104061044902859922c50dae212836b253e0822876d3f50a7e5204a1e8b9b1a8e12a408e82cb00d20f6c50d453f85924fd49dd88e3024219ac33482cb075e14fc6a384a9252914fea4092731c2a187c25586370b9217b487683031886108c29f91bea1db0d246c9840e98634fd4ad788e3023a0484165806907b6023402d8d4709524a542128c3100ae1b3494f8a1a97cb277c876815d1621286e7ad8a1b2ad656a250dcc051816286c5f2815d11e94a7e36683bf0822075c0da8180a52b047416583af0bf64a4e5f08b0ca50b1934ad15283a3361f9a93ccdb122fd49d62118208a4e33a5c7448e51250a39da92dc06302ce11ea8e9d03b23a642d22e5c6490c8e1d6416493930596048402d94c72a66020470b960724b6172c00d945d24d30cf4967525b8e821a9c3968d04a4a304cc290523f86ea55fc1bb522f853202b48ba93f48f0300e44cb460b8bca00c43058781018935ce6b983b0a3cb17e48f2522980723c7a8f2c60b26f6485a076c431161e2adc57e829f01d947862f291c0a3a700b442651cf936e06cc5e851c1805648da8dccd0f1a160eba218cb0f156e2bf42188b18a36b0cdc69351a5896a13fa6b9c24900f2064c10485a5015a20ba618cc311ae5466e03c93eb233320c420848a794de2f4403d825081d3229c0745185881e10541d881930b552efe5df860a88632e248f08430a307566404288b6a2a355941d8514f8bd650e241dc28115e113fe26884ff1076514a895c4530a3928f62a88a3c907b35b4268883ca2231054208832f1b2535ce9fa8d0f1a2d301e1c0890094ff342c0cd4a758c4e0a5a537cc0714ea29bc1f68a7e809f229c0274293849235d41d88d7305da335439889bf07aa0a4c4174a0595aa1544502510baaa22bf287dc48f15f943b657e92b313bd413e3ac86ed0e7a413a6cbc4230792365a85fc0ad004542de14a8c8f0b4935ae4ef854d1621347668e82a11ad541beaa88b0aa09f1d643769607209d41a6239847520b71714a45504f8e6212926bacd73084a35bc1e18d74a06b10940b886cd04120f3c1074f739b0657b46294f5ba7ba54a4af68d829ae7109414b85a50c4e35ca790c9d713ba0e244f54f0595ae27b41c58b3c829706d40a54edd82c23b6e2d183489dab2bf45868a4d0b222172768cd6f041e373e6e782970b4a17540b386ce9d6b0cd419d8372913b301c44e4e3b879e41e26a4c1710d9a0bb41bb4bf5a6ee148253ac3df07f229d25e9cb4517a60fb45fa42f397a20bcc1ea4c0787ee100c1f58bd697a3301c5f783ed17a1301e1fc83df17bd0bce5dc89b705e608bc06893cb088d2f6626a845d06952e7e1f883fd07fe29fa546c61d0c6d28466038b9f17ca4f045ec41df83be36c24e6c9c9139a283c6f88a26941315449594825a88e20945048a10904b20946a448d1951a23441918fa29c53187c3e14e238a76147270dc9bf06e5382e4df92fc9c130e542074cb9841607f40cd4bcb99722f2a6fec61d0e1937e6056937c9b6310546d884109bef02b414d4df593be293458b8b191bdb23c43a792952cd935fe48a88e9122e24443a7821f18ed17662ec85151afd379e4ee854d1605376e66d83d89baf13546e9c5050a41373e1e191750d9d372e077922a9b8f0cbc09d4dbda6fe469a66ac423041e084e1098cd498fb31f42d24db9a776320c93280ef041136de86186dd224536cea1086ec9b630cbc1ec4dad89623c826d4c5ed18d1056606581589adf189c6b74d9fa8aa148a6cbc2090262231a6c9c70b287d363e2df870c812302440528407052936369dd86211c0a1a7a6c2c03b27b61ab26c0ccb108f935ee0db820902620f626bcc4d5241932a63238ca892e325c41be894a991f005c6474d758412))) (q (ReplayFast.packedGroup 6 0xa847944431966215344f640c580421b4432d80c5020a49940959489053a34748f28430818b14fc3348021018a13062f68a8d19390316010968500421d6406287310dd912ce26084b3097a3c42062c0c500f6048429f8021072e581c62c811901021a2c23e92211c2a176c05787979b2a008a2edc61f0412323c9ef453f818a01ec08c812118ca520462c8021221e14fc22585759c2a572a29fc021221e31943ac86ef2a721cf4361853f0aea0d2469b4575988631ca062c0210eb2031439894a91519129678982a120f5031616493f527760314345812b053a10c425f8b0c8863358c1508d0c878f04ac6a384a918e22c32062c0210eb219a423f88e30232048439e86c100ce031464e81438a4a14840eb85690b3d0316010875905924fd49dd8c650cd211fc090811911c61cf43608067188634dc35786f30041019e02b8a3480430b2c062862d0c560084033879701aa1054036931d137d01b620a841105da33d2033c06d090e0314316862b004201b41ed8797016a132406a80cd01a6132c70a84110846199c0a18431040a0f1c87f81b7059219a43358d7f19a2008c25280670c0a09da218c0d50822108c49541439afe342a062c2cb004201b4218814302ca1094a4082330e620b240628d431c124bc20a1c021086208cc03681430aea074c2ed457580da0084218814302ca1094495414382ca10941198d9d05921a2c6dc9279247a050c1af8d36886301b42438c6529020084119806d0f2e02d421880f51c2a351c5ce829d11be15d48ba8d5a91bf08cc46f819888631e5c510873716c2074c2184b61822e5204010823300de45d41ed816a94433194a408021046601b451090ff281a1b3a510c797016a0a743cb8c652902008449588df82ce1b3c345479780da5524036959d0041176e8c0841485f308ccaa4819882d755a40a7cd47161a55ac8854021859601b43cb814f05f20de43158425076200842e785d30d96282468b8607090254a434583db0df2176c204870b139205ac46f8bed17de37b453b48df8856203443488df106a4c9a46fcc2b184a238454545db9aba1042010c06d0f2e053c17c83b1067a0cbc5108249048e00842ed88df1b062d8406a84cb22224e5a5b0c24704920f6caa48d9d120a345c48b8731247616146d8859b122128860368797029e18b43158425137e28242ee8d171442035420887050d1528863348d9d059219ac8eb8cd501e2104217cc62d0c5610941658a21137e282417c8e1b0d160f049038aff8b361042510c24704964aec1b7841101aa552217cc5dd14120be470d4a09a806552217cd4b105f2103a062d1d7001e031422148efa5164eec41ec01708f51e5e0368487059617ec0a783db0a2b558c57e8b19298648ec2c28a4d0b024a24589414f859601b4243814e88630f1c208414f87b6558c5868afd1632163c91d40c5a7323672036c2cb024204640a7807f00da05943f3919b048e092c98e88ef24a501b60a78085120e01b4165814f00fe466c08e80c50846529420840c5818a01b4165814f00fe466c16480850232047409082091a160524acc84311aaa344a218c209098a50041b5c27f0861052624d8e14818b01b4165814f00fe466c257807902ea046408e81210592040c0b391751b72108ca2494890256104418281c32a960a7426280331b02008c0928457103a1e5c3c28149018a026466c406d98b2053c042807f00f20474090866b0cd20b2c036861f290218dc2e4836b17361b3c6a391a1237e10442cc954a86d7053c042806d0c3e18dc2ef82cb00fe466c0ba8119024245d421194490256104418281c3053a00cc58684bf1b763372036ce150592053c03c8275010a01fc08c811d024219ac33482cb0cb6040c1b594012902466c93982090e7a04ac14e8c7115fe20f49cf806d180a152c605436ba4ca18846b7820f290218dc2e48dce829f19ac33482cb0592053ca0e939325de351c2e2860504822a341b5847d0a2927364cb8c5f00723afa469d0671dfa0a847f847fd8bc62efa34bc0371d4d14569fa86250b3646fc208436b85920b2c0a7941d0242046433592ef0482016413a82470cd204742e28a8d1942436426680810df20f6c2ce8df482d72734510414f82320474090866b0cd20b2c03483db06d618ac316816b098a053c21290ed137e345c345820302da05a40b885150b9e182434b808121b2127c90383c106e2303c49946979a2e05c40b48c4b250206022ecd0831e5a0a848144515937e33546aa8410829f0b2c03483db0bf6053c48288d70ffa282448a414f823a0dac0b582cb075e0b2431485fb1862131408c81210cd619a4081851500b6234c04085d9029e008c6ca88c5084644aa0a7c0af191e053a2ecc62d0c5612bc235871b0d8a37942ec8cd51682024c208840f03860c1434b48d38a2a016c08e836b02d60b2c1d782c90c5217ec61884af0cb6234c23c93dd0be63fb43c090e291a714549fa836b02d604744694a858c5a1c6c66a86a9081d234e26287bf0a3a11bc45ac50b16b11456165836b0bf611f428a4697a9323afc5b08fee8a2b0ebc335866900d20f6c46993dd17c905ae16482cb0cd219ac090811d02320dac65093bb095e01a41ed84cd0b0205ac4828da121da235c3fe8917122a0ebc95988b50d2e4f4c36d8c311f823fc20b5c36b023a133416482cb0cd2) (q (ReplayFast.packedGroup 6 0x146a488c2cb0a4619ac21286c30b7e071431b85ed2d0906f60de81bb0e191fa62128d0f0046082409a83768527319424484a90526007453783010fd23fd479a8fcf19fa40147fb8ec101d23fea3f4ccad2a461fa2291c2c9177e4fd49dd8021059607141d3812b023a19ac48893f527761bd4360852291a71e244698c310bf21e0475f8fbd05463f8a5dfc021059607141d38119023a0484335866905922efc2fd8bc70c4218a49dd9329015a365c131920d0c6e452c3b68bcf97c228125e3c1c50256008408e8bbf0bf60b2c1d38b6111a6319490696550db62b545cf8f69065a3f8a5dfc07b00420b2c0e283a70036373437986bd0d7e112c70a922108f92d868398b611dc60a7c7654b6185460a947e3491d85422f3a488c5fb00420b2c1d79563121f42ec77c82a320c915ce64782088a3711f465984a10402167c28d4523936e35ac83942938c5238048d041c580420b2c08e812b146a0b24a4092ef0cd6006c0e293f527760a4c0a785231baa50f45cd89108a47008400d866b29020b2c08e812b146a0a4c0a782c9038a4fd49dd8c650a4617b422583330c6e38548c4891c8a470084165811d025628d414981c511c64fd408c812106960d741af82ed04121a2c0e085730ada148a149c2c9038a4fd49dd88e318ca52040108293252a52040e2802118ca4fd447182c927760a4c08e82cb0256006c487834d06861a9c18184630c3a167c1e383d6921f0084165811d025628d4a4086690036243c353861d1939243ea4081c5004231949fa88e305924eec149811d059604ac51a811902420d2c20f859f11c6581c1e380668527006c2259309069a107c1a541c580420b2c08e812b146a0b24a4092ef02320484335801b00f602040e2814f05263754a1e932916c10a4ea408c65146a006c335814f25de19a4487834b1b0617b4149863723122d8653794cb20e5243e335835d06be0bb410485bf0d1651ec38641c580420b2c08e812b146a3194a40866b003607141d7834d068617b422586370c4218742df86cf121e388c23e490f8b3e454c23141c5810201ec01082cb023a04ac51a948102320484335801b038a243c70a891e946b108c9328a6f144333fc64d82a11ab1247e23e92210b7e3402487cc652902006c46dc44b0a4920a6a3d8828838b006c2cf86770d5e4844a3d960718e60d2a095c11d0242008400d81c511b6243c095811d024200840f093f505960ec4164948125de19ac33482030366287c0da836f26120b2c1d78900921f0b24010801b023a501446d93f52776238c63294810256048416592c727aa06d448793091c2a2476939891180420b2ca948bd120e5243e1d78303068523ae65f8d991d8513062588f228257047409080210256006c0e2c07900fe0942095c66b0256109436185bf295218da095c12b00420b24a4088db27ea4eec4718c650232048433582cb00360e9c17f81c50bda112c31b91891201071647186ef2a7257bc39e951307a6019c0e289008257520433580210036130418280210592520408e88db27ea4eec63286690596006c475844b0d4e385430e92732ba204ac64e890197a22c3492e8c3c91d7008408e88db11c6319409088de878f473ca2d8b0c8257351c254812b078e32946538c811919237e1a593d50605236e08e81210042176600d807b01020942260c425029f1b0c2df8d2a80430b2c01040c5949a277c58c891f1591008601083db018a053c26085d90746236c48b89050456237c20888e92cde164c6f8891091bf0354aa4923c91b7021448345d987b6103c69c966f0df2245c482891104565a3a260c14f018a18ac01089350746105420780d5036652920a7c5d9120e13040a780c50c5a18ac0108759033e182c47546bb88ce351a260c14f004203142ec84c08c17035411791dd2a92367409180f11b9513063ac866906f218b4315860b0dd2315c64e833d082a103c1d3891d045e1b540d9859d237e0f040918f731bd64e8426093ca8c171d644838db28bb3053c24341df80ae48aa0a7c021018a053c3158935244619dc69c414f823a053a0b6c15b2565053e062862d0c5600843ac81210232053cad793f51b660cf420a840f259e06cc223816d2455053e08c81210cd20de403480210eb20314164862d0c5612bc368810300f6020423e84592726053c34986e9067a103c96791bf28d2130462b8c9d09aa0f1437c81de8983241448b957b1222161424841dfa59e10540e1865b0bba43642f9809303be17643fe8f150c16402a0efc37907b6379ca078430829f0de43ac96072d0a36cc1cb88db1202243c46b957b0d7503160a780c5023a077c0ce414f80421d6446f80c529020f6c24381df0de61bd45e386c11c2a11cc6b5814e83bf008433480c5016a0a742608021018a1d6416486ed0e62050c9de81df0a49237e08e80c5818a0be401080c518ca520462c807f233601fc11987590232237c37989350dea112c310873d2802082246fc3a30326512410445db8b7e1a9a062c0c5045e07e42ed8a2111be351c010875905921044a408c5906d6337c6d84a2191be0084062822f29020b240fc85db18b2105419e84110eb2337c827928b1b61237e2ed948118b200843ac89350dea187c3608e1508e6237a062c5db018a5204010954902460684a93807511bf35ac1ed814e8bb70314243453fa102) (ReplayFast.packedGroup 6 0x569c93985f3003608240598c5b0ae700944cb40df81be0474243456da09243cc800914f1d2512de78182a120d9122e71e82f3854239b2158cfbf1d823fec7fb91a51ff10a4e76682a31f910806152829f1dc9037e06f848683ab3c047fa82a120d5037e16480df272611f20dec5cf003618a40ea81bd093e0824903836707a10756687889b041105262e781bd0ada008c0db920681e3080c0598d0e81bf018416482cb01be03c431484cd0b3a29920a0c3f70806333a095cb9f14d60fe453640f181e2109408c812100c218ac3168021003626fc345807b01021fa40ea80df059602cc26281e914c903c606f808102420084165801b01e2108c45340f181be021408c812100c218b431584af0cd619a416480210596006c32d81410d1603c409580850c5a18ac165801b099a07a453787051c02335435d8cc70c4a00740de806682830464090801b0e623344a109183075e234c9dd80ad0ae5037e040807b010a046409080610c5a18ac257866b0cd20b2401082cb0036196c06f81c50d16050437c87e903aa08240b881490c524ca426683cb19aa0dc42f982011ae6532c18295ac84031604257865b0da216744e4820121e21ff488442019bce4c9c2184149804207140a0811902420184315865b059612bc316808501be1a2c00d807b01021fa40ea8209029219ac059849f08fa05c423d8b61240e532c1e8835d0de9075610181bd0d1e0dda0e2d2651441050601082cb010a006c16486690cd6018431681210232196c257862b01be03c40a09183075e146a095c4c502560506010801b0cd60184042862b0596388449a412b875e0712078d3bb265200740dd8cd5198e019a06fc01b284226fc8c183af207642f485a85f9139901be00d967f03c9018603784250592008416594810526050407893bd023e0ac4030943d16322bf455b8b0d0e96037c6a39131161e12dc322848b0b022c4c0fa8e0115dd037e6ad847908e6037c70a81b51739018616482cb2726475c6a380611002037c89881d5036a06cc25b8a1081e30a4c165841f025655246ce8141052652040378425059200841658b1915fa2c34100939323ae351c00b80f1161e12a452680c31289080658695491b3a1094a1e915706ea2c4458b86b505e6277c11987e723e2356c07793bb09520802179c223071a153c85a8fe3113e32220a0c29300de0b2401082cb06f2050405a93bd05622c6457e8ab7161a1d2c21688070f9e2244155828115de38042c48b128563473c5dc8bd105da49120a0c293290201bc09582c900420b2c6ce814104661f9c1ca91f101de549c9dd84a917722c34100c2f311d505060958d9d052601bc164802105960504532822f024603bc9dd8bd1177205ae17683d0828304acaa4829300de1094335866905920b2c4ef8b1915fa2adc58682230e9645549e888051626477c3fb816b0d1646fc0a086f915de0994140931f03e60ac20b5c29300de0b2c36186cd02d601bc36686c300420a4ca4082c911de55a45b0414186ee46fc16c8aef050253a208bc38d07f227b2037c117025601bc0ce411782560b24a40827700de0a4c01082cb0cb6040c58c8afd24ba0fe485a8e831fc642f42f591d280df08040ba83790592520413b829302560084165801b00de02d408b857507520c142ed8b1716322bf43a2842d100e1f3c1568c8921ea3a240a090468bb708cc4db8bd1295a111a2bac20106f20b24149802105960e8c5dc8b1915fa2c342c7822b264e4c8437e8b1305ba2bba037c20104660b24a4082930256008416591dd1b3a47c4091806f01de4eec2548b0d11d60bcc0f089b685e724744a28b0e84030a4c09580210596006c08183a7060a08041038737041a04148ee80b50ce25224179956118d9107e58c83f915f908062ed8117023e0b249de8021003619aca4082cb075e0e9c2ba8c650cd2581c1a585210272107c10045db8042006c335948105960ebc1d385750cd6008416583af0dda1cc4095829305920e9c6ce8c650a4a4b1c1a5859f2386454c70a836b083d15d637485da8a47377c908451b9de23f8c150905e878f41d478582a120010a4e0958486838b460c5f088d282570f1c0e2812b02320474090866b0cd20b2401082cb003652046328a3525de0a4c3f387690a36494c09a93ef0376546c50f451b823219a4090866b0042006c0b2879104020e549068520852707140428293059604741e3851b161a460c5f0451b838a02141498021059604740958a350232048400d852285270b24a408021059604740958a3518ca0714042807f00f20464090801b0c3e20a4225820922ea064c5cd834d1a8e0a4a1e3c1c5010a01fc03c812b0232047409080210596006ca408c65146a146c2ba891128020f1c3c8859e9223188449a43c7803650041e382088aeb52040e280850042006c090811900f201fc63282cb023a04ac51a851b0a47064c10487910b3e0f1a28dc61f1052112c10481930de507160e28021059624441d882c90a364fd49dd812b0a46047432d948125de50f45cd8d4709522efa28dc523038a0b2c48883b105925204977943d00f6146c2ba4bbf94ca0ec45df957911d6247475793591e012efe4698c31217212fc778451b8a46008400d808102320484212861f00f620a41048d0f05920714165891107625204977943d18ca4834095866b0cd2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2a842fd82ef02aa056c8ab8a9885df2a5c1c38223085620243cd88f905de063c0a2860b14850d4e01082c90bb62a520a3c751070e088c2158809113221241a993d929821b9c16d81470d3648da2bbc5fb00420b2c2bb42ef952e0e1c0348121023205b49598a9902aa10941778c9f04121174a1245fb80423734360931a85630464119802111f20b2c15845db84ca4e4c6d18d4715451626552943d153114563f380af27dd098e0108263153d0ac603f928284c7121c13184250a2a008447c82cb00d2048408c808500f602042b9820902aa05c41588a9d155623d44e94577aace163c5564573a6a6466227fc5f91455098e28a80df0042098c27f856d890e2a7a27fc4ff0cd215b227fc2c92836046409084af004223e4165865b0aee01fc8cd8573106e566427f4573a2ea059cb1585728aef0b24a0d80210cb617ec27f8575aa8e2df22b6c2c9283600841658085230615b227fc76d144a13fa2b6c4af11f2196c335862b0c5a4b2427f89f90fb217743628a850ae65a4420887051bfd13fe8719041218a48a47f642638cd2145406f8263090e067427f426384c60cdc08c811d0242145401088f905963194a4085ed0896346470a856d252a01fca00962a8adb11f403d80811966360401186391b2a3152131c2c90232048428a80df004223e4165866b18ca520496485730ada104413184ff00fe466c768917506920f0464244ff85960084ab184fe84c70b2c20881190242008447c847d010a01ec040918304c608248bc8cd5237e1db42cf95b513f115ce69e8aaa8adb4b2433581190242008447c856d0bf615d423e807b01024d4c1048573041e2a343b689f90a7a14822b9c5730d9d15d620488e31db515ce23e807b01021194658892c8adb102476e819a8a2b037c33b44ff953a2ab44e98aa11532163c1c0925e8483191c32486a7283104160828240896f1bb4315862d2841122e19e852481bf037c0108a9e86d715dc6c142b1804227e2131c1bb0f2d07d60578022829f192465440df890e0b2c06f840f082a08bc972866b0cd20de401088f90592196c034811d0232021403d8081230a111c967815502e20d841ae90d91aea11fc6c98d81029e12bc262931b033e27ec9598b710b0a2db20cfd053228a409c9149126829f19ac01088f92902337a06fc48701be18b4315808100f6021408c811d02420cf43358669004223e416582c91b660ebc86c8d752632360206fc2c929024bbc6328c59065e0cf43358669010201ec0428119023a0484165847d01be0ebc86c8d751b0600746c0881f1965037ea408c59067a020403d808502320484ac29607072e1cf49108e150c3e20a4033801d0f7d008606f8021259249fc6ce82cb029e0f6c0fa414f81be008493f92c92a9219ac16485ef04ba48e4007824504c6053c8eb82750b9a0ac470d8339033e30d458b42b18592008491c800f029e17bc12e833f24fe4b248eb94810b9e4e4caa480132bd624ca0a7c2b100424b2493f9549091645fc0a7826301be0b2c58b8c3524260dbc1b542b1804248e400792c924fe5524245917f029e098c06f91dd0cd60b2c2f7825d0c6e0ac430f85bf06de1c9419c8e15186a54a455a8c14891700842f78245091618ac25b85dd00424b2493f91dd0cd619a46eb44b7804217bc12e8331029e4b2493f954927f65674b34448b829e037c0109239001e17bc31b861f0cd649fc96491dd0b7e1c9470a861d18ca520412e833f0662098c6ce92c70cb6040c292859f260e1b3c1ca8f5b21e244248808e91156a178c7158816829f0084964826301be49fcaa482cb2472009432d8103029e45fc8ab925d207642f474190b50bc621320a7c14f0c56008433585ef04ba091419f8db2829f0084964826301be49fc8ee95491b3a48e400882c9277619ac16585ef04ba0914a408637029e187430f83d71c2a122c8bf890089170084964927f1b3a4b1c06f82cb06f22c34ab58ed484c70084964927f2a920b242f7825d2472003c13191d704ea181475a4263804249fc2f782cb01be097419d92c92a9245fc131833506de0ac41b5c8b70a290ac645b86370c3e4a4a131c0210bde097419d8ca30de506f62f0884c81db447c88b8f1681bf0084030d2c9090d008601082cb0cb6040c1648061095e037c0de84c901aa132c9de811d1c2a26dc1318265272603b47df8ffb1fee13fc7fc4263919615b20fad2c7136d06f60de80df0596107a0e2c8351516161c61241bd80420b2403080df037a36740e284cd0c52502c2c441c5804206f46ce81c501be0184335866905920b2c32d81030b02131483b81f506d60754ad382b10bc6122c8e084b683eb006c57e8ab7161e2c643a5864503ea2bbc131871b0dee1be4b2b41bd80420714030862b095e19ac164865b024204642ba8d470bb6133431481d52b4e1894977941b0be609042b981bc8c4b0754ad387890bf21e0462f8ec08bb7046409080df0592176ca0d8625277602b43f393f48c4b176c164826500c2131401085751a8e037c165865b020603b415845db80c2131401085751a8e037c25782c90596196c081836b03aa569c3c49229056115d601080df00c218ac33586690592196c2ba84cd03d218a42c4c8cb078d15d602d81190242071425784c520ee45cc65b922f03aa49cc2f9805b0232048400d8575029200944cb95a68aeb) (ReplayFast.packedGroup 6 0x4d4098927505f915a62b48516987b2b3c2a689d695d30df45744c3195564f844e94b49969236d2617c597275130968ce93ad181714645ac4c05ab46584a5facad70ba2291a25dcf130976444a5f8c4f909ee25fa4cac99509fa13c44c94be59e3612e48974b8da2422e3489a4bd1a3aa485a5e3cf21178e0e34a854bc7a96a2c224adc47f19e10fde20183f7176116262c4824b1b05255e4ad84f112ad188e313862319392efe21286c30b7d287e3758a1e96db00e45b64bb98b222a2a5cfc4251a7d2e568818f27038e3e7a5c6c4b91e511b9e3738b0a96e31b2c9774a6b93d229ac583473b96322bbc39d8a4c8d0353cc499429b8c4e4e94340829a8d2f00cc34b4b6d806200d47584b4f8e621c9c3764b49a36630ea5a2c431085e379a55ad0f11a523ffa0ffc1ff03c12a9e5218aad0ba22a6a547c44b099925a654784f312d11e66a3c879909fa51e2549c8dd09d12a1659084fd12ed29b62b78567099929ae1c68b3894cf0bb41ea8731247d28d6903810493fb27f45ca4a2994520c9c1878f649453425c18a8f8694431d2c08944558bc62a4c22a4a1f8dd216fca4e4a11969e15344f741f18eb210946a281f0941f296c5aa83ef168d280e0fd81e091870c6446144ef89de5712500c01b04a124a64da892884832e7c12042158e5208524fdc0cb18dd27d601095028eef00dc3bb44638d0e118a30ac01b2a1103be07786148d23175434842f58e0a0bd2165c68f059527ce10f91f289a71a1c26943bb884e0eea38dc9b50e3527360318cb0936b0084006410584ca0412153c3b3054d267601082cc92ab16349b749458c3e4f7a497c641255124763a4966c9223087ca5540eb845203aa486c41d1b211c663a2871892031b34a3648f9a9fe4dca47ac4e7272523be47784f3185e154451448ef92aa15444da48e197e226722b1c5f90ac5234e86291ab21a1234686090c691630c9c1948f76914f0044923406d9bc646bc036469f81521a7a44fc39525e1226e29085250b32145a42cc8d128212136a4c911c906b004442c482993c20df456f431386520c4c7ee481f8e9e1d2460048179c36091c1b744b381da44cc79384b9223d03b625980ec9003173400b91d68f2f401c7f24781921a2b223b4c59f0ad214823a8d4ff261d1cb609a82088e23232c6a78afc85eb0bd41e946ef99ee2c92362c7590ddd1aee36286ba8dcf33cc4f646c5ab720fec1f08afa8d772964add8a4a8d4f0874217c74b085d1a6e8848fff1d22564487c468187960d2a338d4bb141d192628e81330301191e5fa85248c8b1d2438885b081db03b488b8dac87eb0fd4556409b8b0e026a312ccd1041d15de5aa8577169117ee5ae8a02885b10b44fa4241848217ea2e8c3ef125d172e7eb9019202a3f0c0978ffa870309dc82d827485b7123c5b34215848e1cc44df821485970f0417e42c98886475a0cbd1c30a4905b61e0832f0ab1037e0da82da80df10542e8840e80430084556806f00420b2c54e82c901be0f6c1fa83fb07c62a5c5218a9b045e06cc176924503c101be01080df05962a740378aad04660f6c47c83f507f60f8c54b8a431536108c0d995090b9501be0108a9913a60b2c54e838101be2ab41fa83fb152e290c54f806f0aa22aac3ac802105962a7406f8aad07c62a6c21183fb14860fd454b8a9913a60e0447c806f263605b436096070c16065a2fdca5f08022dc22e5c92b27a915de1fd8a5a87070e8c33b406f892201bc24743538d820ac2037c0df07b6008447c858103d20474037838326be0d4a216ca0107c627ca1f9c22f023201ec040892c870708bc305938f16890d4e276858f171901be117806e85b7081c83c81b31b1d090e11780d5024509061fa83f314cd07c61cb86c3032e5a120b6d6070d821d6401088f90fb211f423285cb0bda37945e040df80422a7c243802102da07c408c82cb153a037c47c8241155615dc3a890bb07062a64b3e842502ca290c3c8821d154e4554406886911c109060f880210596090c54e416d8042274c0b68241155505b60f8806900420b2c54e838d0aa21d4421682db02da20145528a9923be0d4ca1e424180420b2c54e89d3044607c447c87590bf618941c38381152e2a6412086c308fe2ab437786f90e961a4c458462580d205b469a8a9883e300840f88085153d07c6034862500420b2c54e837913a6088c215880523be0d4c3fb8aab075e15443a888f5084a0b6c0aa81f1154a1b346c1923f05b22a6c1dc86f90d1518960108a9f00420b2c54e837913a6088c215880523be0d4c404879b024201a447c82c900f602043228625072e1622322c9d3154a4c6c975462593a60de454e83a7153205b4698931a8bb71afc37a442d8ea210b22c4c4250e590bbe0db93ee856327dc2a68b7684c72d245aa94c314b5065e2df9622828f18b431586af1b65037e06f814700420bbc555857704c62a5c11985891532059415881968b1300841658a9d07121d44216880911321ae4a098aac8aef08cc010854b154a2a7c04291d885df00841658a9d01be090e9dc8807112223e43798dcd0d261a0435f871b155a2a842c78e2c828f00841318a9705962a7406f865b0206274c11183870856202440291df06a60bbc55587510aa2090c0a3858885df00841658a9d04c62a5c4e98387044610ac40291df06a6037c16487590aee)) (q (ReplayFast.packedGroup 6 0x1abc4db806f27ea28a436085250b021504280850b011e008416793c907b604741bc8635142a272411d8a652b3621743208be694cb08ecaaa84f1182e37c46084a2980de023c01089b70242046447195af00ce26ee1678a37190628a24dbc3a70d5e01bc0478021059e048408c88e3136e456c4dd82c306961484a2a83c91407330c03349b780de0de40478021059e4f2408c811d02064fd4ad78a370c6a54045148cb50576280c3eb81c516f626dc0ab8710940735ac5014a29a48206ac68282c29407023c01082cf2792280a50acc6d0b3a2d62501c08f004228ca4e2c9bb2a6a023c01082cf02324fd493995ed0b9a48fcae149bb971e30da4cfc1b3196924be1f18aee84772fac6148a870476308248fc64d00420034315871b137e09cc30448c9a1260c547bf48c187da4a1a401c3292a3d1f764648ffa8abf00ec42987aa897713e4276899e89671f7c3bc40ed81da12cc50184ba87e7271427884fd137507d61ec8d6703e90f76928893283571734920968683230f14207406f80de11f20a1c70d1939050601082ce80df050c0a08021123e0e9c361806f0dd636a2037c143123e0e9c0a080810242046408e802100de006c02d837929aa2d3c1678635146e06441b0835b2cf20fcc10487dd04ce27240d1947b158e0f74215880d10060f7401085210a4a14042c09077035629bc4608df10abe1c045d541ab96a624bc5a64191990a0b0c058819109ce06aa48fc1430d5e050c1cb8141010201bca6a915b0232008416782c3147e016c08c812100420b3c5a785c9069621ae396915e84cf40b413344c1897e13020b6d09d224a4454097907c8283016c043803b004a250c453806f02860b5c16687590cd205040b683a683e3037c0f0416d8d5e2514aea886b09ce11ea0a0c7590cb6006c36883790d860e5c0f8847f177e5614257862d0df21a0c2ee90fd0be6050465a91bf079606042c0859d139205b4120826308aa2d1487842639452400a0b6c9c902da2994131416d968a56b20a0c6070be60e5c34984af0da20de4161820503fa07840a0824102da589a0a0c91f0282098e508826282832d840a0812a923f56b4508816dab4e11540ea406f8286016c0b680210232048404082cf00de4b3c8ad833d29aa0b0c641820924a21484640806680df008416782af11fa0e5c3f48c8500420b3c207806f051e05c43ec82c28fd30d84037416d8286003445382d712860b343ac86690fd218b43158db319f60cf49d2816d074e480c50f47e980b60b5c0a18759001a0b34453948103e24b3c48f87bf09cd0a6e7ef942b2049050e0a1805b05ae047408c812101020a6c50a83b1075e2dac50089c9095e0b3c15788fd07620ebc1a78c0f05861ce431d8b8f2a061f643f485df02e248fc2fe84cd0b02317c6128a6f2b3627f2537ca6f1c21317e5b08aa6984b3ebc3c48a6f2b4e07542fc844f10261f8c1354c0f947e06445b7c5ed06952dae16782af11fa0b5c639832f1b061f6416180b1146e22e4a874a1582860b3c16b8081024204641d883af00b62f541b08209142a55d42f68a178ebe31a250ac2af11fa15ca3eccb8f2a650a6e0a1863483230d7439690bf0411050e14d814300420b3432684af0322016c043803b0cb60ec43358bd90e3617cc3ec94cb1e4a447462f913a9427250c323429b8286008445383b1075e303c197829b181e5a42501c4c31e390a6e01082cd053610424e0ce571381254650a854b142d06460a183b1075e0de44a88333067a0084453805b010e00ec50186b10d5254040c8423988ce12642ee419193920084166864d00b6021c01d88a7001a01a4335862b0e362e7c303846724064fec65a81552c422d642c08a13092208e40c8879b10ca31845b74a13816e1576279855c940711940b886cd18490a6e3268021001a19ac316862b137e2e7c66a829b240525460a180210a42250c4a889330c8e1a243454951875e1f64a77871a86cb13cc5b5423992a213cc50941dd8406280a0a1c0211286229c1d883af059a050c199833d06ca07746c186b11d465884a408637196a47a4b4341dd86ca050c01082cd057a08e430382cd056e0ec419e83331286229c00683af0d621aa40ee85dd0a3a46240e095a12706326e273926286cb0ec40a1833d06660084166805b010e00ec45383af03d20d946c185992612520462ac4e72a1d0d9602d8021010e00ec1d88143067a07a40eec607114e003428c87bf1231075e0ee81d70411050e01082cd0c9a016c043803b1286229c1d7814318aa0d940b886470d15315601085210a4a0b3402d8943114e323462a84e7290211ea646c53b2a81050e16683b1075e050c0fd820b06c205c49ea82c31a82226a0a1c521059a0ec41d78143191a36bc44d4c8d875e14ec8a8923f193607840fe8c8c99370814646ccb50585050e29282bd2aea050c0ee820894672c5458784f121f515a629285690a41255e4ab84fd1465321636187e8983f0c9c60f4c4183b2074c104491992324e4a561cad515860e144eb49c5938a13cc6204b8b89da2e2a396c1310e59320629e847c98e710948dc8efb004531c601086348e5f1cf439786f48ddb1b0c3764c6f99a627821bdc9d906f62772636c1b518d92fd65fa8ac498db16646aa4c5b95920e2c4ef4c5984e659d262bc5e5267e095262ac5210a4a32ec2b294649897) (q (ReplayFast.packedGroup 6 0xa4614882c2818b15b45bd80c482df26fc1ba40c5818a2f340b78bcb10020a5448784870966565c0628bcd02de20045e58295121e102c65284b38c6a12bc1828e8721c643146398d2f06820cd447f881321ca3dc4845834f0965243e487848713bd243e4878bc51451317e9dd8b6097972f340b7880118be329c5e580c5179a05bc4008cb118bd2f2e5e580c5179a05bc4008c5f19462d8491c85ef13ea309411b843f090e1ca45138c8d06ea080ca8a4ca3994e18841628297090e04f45134bcb818a2f340b7880118be0b5c658816f05a20abc0628bcd1002317c1828ca90bde05bc1688bcd100228fc3188a292d0e03fc60e879919462f165e58bc503060a8c7aa4ca9995a32a265dc0c3017e257a654d5ad195238941528e6520162d947dc4ca9a0520a947964c5f9d0e438c77c9041218a01242f18b65055e0b440818cad26252d9667292dd0f8202fc5b24801818a32a414a8bcd24fe05bc65d8c5f1002121c4ba8b1509fa406c880829f20fd32ee93f83051fda4314a4c8cad895e18d2654c0c5060a2f340b7927f1952317c6564cb188163292656c0c5060a2f340b7927f19520b44157848724fe02d465689df12ea2c5c5138b1509fa4714a1e917720a23a744328b1119c6536a656d0291d4a415489480490bd637047d24ca99d0e3fb4871904100921794a5787b30fc62a0c15782d102065582653c4872b2d32962438c8c994727ac4a589c713c637ec05d963c991b2c544ef8b17163220cc5264c5f890e2c544ef9597162e08941628ab71632592441994e71619200616b840b07b6121c58a897511964b3458c43398cae32320cfcb0d09f225d20b7cb7b00422f34062819f1002317c33585ef2472121c00780131946565c163816f23ae09d42e681050672205c0fd843f0682191a19cc3390c8d328e2438ca298bf20040cf8bcd2472009401084870cb6317c7528e9d1d36390c73485f9097e265a62fc9df12ea59348574a27944e277a400d27f033f00845e68801090e328cacb8bcd018a067c14a88010cd6121c5b080212ba6101462f4ca39d0e435c77c8ca1821625d262fc9df12ea232c58b8a4d044a2c64577874f01764bda400c0c5179a0c1424388012b2e3fb464490c49003121c05a80c5033e00843ae82c72ba6317c09e93930a560374ab984c909c620046508aef1632232c52682250e9e4bda650cc15185626bc9d98a8898e73fb4a4c90c489ff2adc5778b192cc229320cfc65b179a0314243819f09fe05041578c7289ff0c143ae95d30042196c4ba8a4d01763cb47658ed909fe390a646c0ff0585067e0cf8141055e121c5e6865b18e7565c7438fed2082438c5a19426833f03145e6848700421d74ae9819f01b9289e56e8385162d067e257865b0996232c0cf44ff8bca13fca5749cb8a423234292480192a6272c50e93b3144d0a5615b8c53028204f414b88010529317e01095d3058e14ac13a4a0d87f20f7c5064c5b890e53d2629c2b71aed313610786f70d9d23fe51b88ff2471213e4278552986f0ae41044c2582820b5c07982c29843081416146a38e5a0c0a34ec6a30b721a72608c8f524c52f365bd84872ac52dee33b80c495d30b1c9c94adb98821052519c329217120ce112874f0b2623c420194d9250e219c36e872126d5136e26d88331106575a4ecca3313d60dfc4ec4a3387162ba2488cad50aa2275a484c5b5267a52ba42ac5f90b850dee56d837a8fdf0aeca92479da1ba0c5c7f4472f84861052308c8dd1171031624380c486af456ca3a807485bf35145b5418f96f62b22062c0c517d630449b180c52ac61a4c7f6876d162e2b244ef874f044a063c5888d27234e21548c88adc831f277c1128b170e9e2b243b6869323de349c42a40c598421b4460893632692488c39780c50cb600843ac8dcd001a11fc1ab876d1d0e3fb48719421047a2b2448489df15ba17942da8617044a21d40c794270bf20abc2e1814105be422c3088f710f9651621abcdcd0d8235aa062cc210da230449b189111d0e3fb487189df162a0894612818f0eb643ec51982d7018a1b54ad8418fa0822b24397922326921bd423f86c115ba2c445e6835712b61fbc00c879d2a5e21540c74c25805659dc02485f910ea21f43f1877b04da346c0384911a446308460886931ad62b2436086f50eb62c6457e939512222c4c6268a4c859b10841664c218f022b244ef837d1a8a2b72608c6f3182230820b7c8fb04ea4e4c13b816f2bd53086ab1876d04ba3fb487291ad159130463798bea981f190caa94beb98b62c5a5bdc9df06fa2b72571c37d15c52dae4e9837d15312d160798e04826b04d41eb4a2f945e3f8a33dc75d0cf52a1e396830094df299406e875b0cf5299611b875b087d28a67218e91054639ca50ac8dd09c5280e27e8980905f20bc1e949c58b3e1492417c3d5051e20ba4ddd2c900df01bc166c4270283050416642cf9f1e402c18a909c82871bac26a814284771e2c905406f80de023cad793f500420464167823b075e26ec0b88c53138a139cb0687be937701bc0478021059e28dc5cd93c904760de49ee8a328a8348c4273423b847601bc0478021059e023c01093f52b5e28dc50f854124e626de4a284e68a83023c01088ed0c6a238c629893284770e9c357806f011e0084090811911c656bc4db823b0a4226ec501423b874e) (ReplayFast.packedGroup 6 0x32663a592a2852303dc1484c95849232524a0c00d00422502489c00d0042244a153c3db054d286e3498a1a976f091c5db4bc3870a4fc2044c00d01111a562208694829317340a4451584661452517d2651b191c562c68714931f092c5e1476789ea1d9a4aac21d12a91fbe47695bd0ebe326231ec63d0c7e170a0f3d23303ce06c465a43f18a4a18d416b8421099613142ce82d1146e139c243847d2a1e4b2445385210a76341421e843b0b7e0fc467b8d4b0696263c6af87ef145d263e4c78ce287e30eb46a183f11abf1e6449f43f1931e1f741f84d43a4ce1fbc81a8cb49a0b0d3419589951a8533d6151944c892b026424a49fd99ea17724c2c65708d311a44be48b1a0d60a8478043f1930a22c44fe83f12c862d32097cb61025d11a62348d04931f533c4c74ce395322aac4e983c78e9e0d12149d11f29324072100c20105260f1a4b4c2030416338a4b3c96909fa259c4b44d5d9cba39825ebd0ef29323fea5cad35303cd2d967858e9321e641245b2910c87e32d542c98a5a87cb1fbc10742fd87e20f941ff8bd6826b0bfc09a82fc839b07345ca4d5b83ca06bc0da85169ab318849334d3f9fd234a486144839bbe120a663cbcb06e502f605e8aa0945f0d441074483a43a120ca068d70927f24fc517958c96a7064c041893c840308041e34a2f854a0a7c770493f9d8e3f0c1518ffa916327bc5a98cc716990cae195831f9a7e0c7c49f8f34863f0c7c18e8f40865728bc4588ff306563cca6aac0831a8f01f4011473d8e521cf24a6c94d09f222ca674c03319d128ce519961d063e0c8c7fd4d43934a2b524e2ce01138926964d28d43210928ceb0e8a331fd1350e36f86e322851f967f187e52169336e66d83d69a7f0c8418d83231f1134f66db91208fe71fcc8684d39a1d2438436d90e69a6b3c2c0858e929a633d2479d8fa12ade3e747d186db1f4134ae10887410f85349e233865309c534760d880b2888b11147874d1ba202441436d91069a2f450436d913e9a2b295c2a58a50881b139c9c9840c9a1b23743e14b41a84a078a58ecb1d005e00d47634b1d9e7600c475941cd839a59c2340d5450d0109a613483a895bf1094a1a45e98bd22d0480885e1201d0fa65928b1f163a2b7c57883e91595341655a84e88847108c17d4d01a8f615fa426c84d203525f60118ab51abd17fe2ff8b9a92bf042c6e1494b9296260c4b7895f12fa08940a289030e921004a8247d5a3fa1f548ff4cff884a11749d387c2839b072c0e68eb291932324193830f1ec133f659e859314ad326e13883a89827326c24047938b9e4d2c3c94c09981213dc6094269937e09a2206c4e509c603f4ab943bf881a33221bbc203077e0dda055c0ab09510f361ae835f079a41e41044cf7aaea456a67ac82d0a2d0c461888f3a99e707ac28e4ca592ea13f458a4bf18036125c5498ca5240d2a165f88a8499e348044f64c478e9e1d243a98c46956b03e4a98416d89d203e4984412f956a04bc694816c92cf13c44b3426984d20ea2668c73d0a89302e34694e08b9733442e594611815338e059863899bf1b6cab74279a2b609e45cf44b5a23212d478c4cdd8d1e4f321e6c209079a2a1a66ccd0f06ed17a65a085e90bca44b2668cffb0fca43ba51aca3523ad333e760810b1ff5332e8008d2921e5331e112963e8af306d42bc4c2180360bd41e891b718410c4e1899094998b50ac7fe412fa0463f1c80b812f1fb5302e83d909b198a444a09dc083004630bc605813a998b04bc88d4cc3899a14742b7818080df0e841d1806e997f006c1e983d10292336a65dc52103d6099a189c313205e0c3c858473d8e621ce439e86249897312c17f4cb1a792456c19c4ca9872a0e4c4dd48038672456c7c247dd90061f72653d4d5118e099a60ccc1921e250547ff4803900640841958f3a97bf456c23e4703860a526479f462787d6100c5ef43518c4e0f2c1a885a28aff1c0c2bf4711ab121c42652c20507a10056114801499474afc6274a2994522a7a55ccafd163225d454f91c9161d2a7601b802d1ca12a0615194668ec326fc97840a981521d824c5c0d7019e342a48dc91b1501259686e8eff097e432220fc41f153d20f6251883c9237259468a483b9ece246c7ca43f593162a5c1fa8a9c8ddf2ae441d86ee989f313c4cd4c8d8f86285407e847894c71d248dd490f8796243a4b0c96109e6298a639ccbb149e02ec4bb4c3b94c20fbc5af48c3918639ea5e9c22918c125ce4af89830ba225ca413c827187503c61b8836f137e082c30f80f0979b2c9452785d115e12f2e10580f0954713cc5514b81850217445604a19952e286456b45058a0a1c6a4c5cbcb16160fc456b46098c12335246ccb8109e6262a3d1c8d90f452da65e98b6897970ffc1fc8ac6807f331401f87aa958700840068cd50e624f3255dc43f028128662018a46941b430ca4c8fe89207164c4814a0b941a28641f68a0a8b5b148429e89ca822316b48b2811123c6039455d49d98f8e0dea470c9d9158512ee25d88e0978b2bf45648389162d0dee1bd943296f742d4a0a8fe28fe7434c36d90d487230c04133425787221fcc12b47db8fb62e22514c97501762932487c6270e190b2608282c891ff1cb417f479d8f3a4222062c19d0189200611a875d087d15b621c8d6f041d12ce58b8add06fe2b221bad471159d)))) (q (q (ReplayFast.packedGroup 6 0x12aa097c3f9085d036621188c6816f04bc16b80b701b211f4243812f13760e748ad8083032606540ba92c900de016c03486e90dd61b441bc800d0cb6053c16681410d16287c2df8b970be6119ca408023095e30bc0a181b70412499c0bf84150596167409d81cf059e07542d38f911f5240346a8909e83ab426c80491211aa23e320e7c2591f5242ac2d3901f214e13647d0413b959a2b5c4b78ac7027628820bfc4af0d260f44679859d09960fd4b1395a70ffa075209dc17f12dd04be05b80d9090e4b24037847d00b61ba437585ed0da20034210839b074a287c63488a71286021c2f986f708d6119ca4082c72776134c21a8025007604ec25785970b3a131428c812f0862252c98d893f02fe0ffc13191f503a905fe2798acc81b302dc0bf848708fa020c03e8193073a2f7ca168b4f074a0e8c00685250a4207ac16b81410eb2581c06c8cbd105e075c20a417f82fe2e9494780b7090e229c4a189bb08fa2d3ca6a8945086a0e6c3ad805b197614841078dd72baa488428b889b09ce0b7461e8bf482ff02dc1d081499376121a060c4f3165502de06084870b8217b405b8a3718c6540c51f833d1952490416682d705a210ec1cf83390586081435687990539030624380b70292020c03e819501824a3c0068a370c6a23b423e817f0e661d0430d81cf296e119416b82c1057610d41cc886b22ea099c4179353185a2b544ca8d1b127e283a0e7c74108fa543c27083dc82ff121c05b814908fa28dc041807d032a003416682d705a20e648ad8b9700464b0423e91e924a105264dd843507e1030605b80c1073e0b5a060c0b70a120fc205bc66901820b343358d7901820cf4166866b09aa121c654817f0e3611f402d915b08d6119c37b80b70a3204ec1cf8195010605046ad8b97275e29b45ac413b9286021c01d8cc2816f19ac06082cd09aa05fc38d847d0dee119c23584871952456c02d84af067a0ccc19f800d0a3a131426580b7073e064c0418141172e052409d40b79376229c16393bb025e27e405b855d127d05fe2438ca9018219ac16685ed067a0ccc19f84d5001a520431b8c9508962e4430e85bf08fa119429d851d039e05fc1d741cf860a0e7c45391b112f224fc2e540eb859a189206cc05b1c3a0b340a0835f197a0b0a060c00d090e03640f889bb032a064c03e80830ae60b343358669028237741048937057a0dac315862d0a0a32f4060840f07520bdc13440c19376020c03e8ddd032a00342b98193059a08240a080ff196624dc09282b901c6116415e80f7055e4b240ba83db00d20de4654832f1b8e030449c852481830c1437c84af0bd229b45ac855b240e1604b4883b306ca159c06081cf051a03ac7c7944120150a3622788f710261f14644828c81d703ac214874b2645073e54884f312d503ae53e854b14f503062f4821f16b603ac06081cf174d03062f494411fa23b0c80880c11b9103ae10f8e6701d6073e353842b101a1e943c581cf138103ae10f85a901d62ff42a58c0081d724743d388af034e21a441c89a101d62fda146cf2f1d4e3ce404b86190519159e2f48b1d1a62399c252c4a520110d961b289611a9e297a1b2c5d30d4e261c1b293e486d707c40a0848713760654006808301b201f42b98193059a082415e89371bba52048f49381075211346e3435f8d3e32d20f8c43501b3121c00688df059a11f402d81f1076206540c9808301b2121c46f81f10762020c0c9814108fa19a433582cd001a0d7c315862d0a0a1a041d88193032a09a460885fd12890d7e1d8819500b628040c981410752520429289cb0ed247a43f341f1890e11f402d82cd001a10ec0f8803b010e064c06c41f1890e0b1c517843b08fa016c334866b059a237c0f88083073228041af862b0c5a0dac463872d08ba007438d846702010dae006836a8a0b18b4315924d0a0a33421b5c5251bae14848678cbf181631321afcc650acd07c624382c7145e10ec334866b059a237c9648943075a0dac1af868b03e2468c4fe41f198ca0c040f889c486d7099c1b58c3916c22a5a06ccb53099614c4011963501b1237e2438ca917be4b24006834b11be0ebc03e8083059a19a40a08b972a8a008a5cbc01d0d3e1eaa46fc48725920d2c65484210eba0e7c4538943087619a416393bb0b46117423e8e0100b6021c01d88df0ace27f6315862d13f92d1e5aa8a5b0ba22d1a5c8cbd90d9e2f025c6c4210726308a5add25f1616120c525490d9dbe3fd2460c6fd1181174e5cb8b91172624345ad448388064a1a14ec93f19c505fe006851902fe01f4041829d0ba505fe241921d045a05fa14ec195016a0a745a9412f96c2306409745678b5a14942b38520896b12d45c64ce999d21d826b3c97b12e525a603e95c680eb25a403a4d638d86331a6afc6e323e9174e680859f03ba174c670d35319c116462c7859114b1352e9588d4f1615043611393ff021928ce4d28a3315a9159e2cf85671899264e276899299d3263c70544c1a42e12fc67444b5898212d2515d4210de927f6006848708fa14846eb8943272627f24afcf871e6a3d3c7288eaf0bca257a44ac8950bca28aa2e9cc1d1a3905262e981488ecf1d1c3b3471f87161c7a62cc73d29f12d7601086328cab195462c49b5936a381a17ec2fd16b9350e07e936c9a0b033c9e34cf7880e48ca605c61d1815) (q (ReplayFast.packedGroup 6 0x8bc2ec41ff840e07fa3f7c0210b551e9e3d3841706011e9e5a081e88f230a7c54f47699a4e1c6a3a5c43b0411070620281c08e830a8483347259dea1b8c36f9030853b08140d9829c8e0b04ac61a43cd879a312a377c021016d17062e080c488671a4c3794077886601da375c46508f91aa624b84cc8d4f01a4062469f8c3e589234bc5a718bd1a4603c80210b5e27b21a2c021188e01e47d783448d1353fc1b886870bb910962108425116d0f969d283e48ca310d44dd464993b22f1a323cc932d0e3cf2313d43d0605189676f88b08c4700cc68f461596da1a5a2d7c225031a1e6c43285af18c21d4c59d45fd8cce104a2f4d6631eed043e8b2810e8b57023c062442b80620952213c02b28610f3e4d780bb15110f2670287c286330c649364259856e0a548d44173803617bc310928f067e2fcc0b987591b6505ce947927f2472004465a8bf30c420b1c93382b702e607742d581b314ce0eba0b9c6210bde18dc91c8011196a2fcc15b9267058e19ac93f92c9251e0cfc1988013004202dc326962104fe0de4126801b0bd21cc437c8705079e1824ac481c502e60f2415482590fa227248bd8670879356245308b7f0d4e2d9a12cc1c5084e0abc5b282a9098a1f4c3e884e712661e943c5880b22ea085c2158c4f04b105ce964927f084e0abc1268173038a2d9415484c50792139c10b89c922ea41a22f4c01b244a2e7c90e83ae8ba7004c00c808a8b970e7c047454788de151a20ec41d08322f222dbc46f18b116a629085a506ca083a2d2c525181614821b1c36304ed15de2c693268acf277c58b83c715b90bce7198d5d054a0bca1cac2bb07290d1654c8aab068a274a2aec22514c512ae2f484ab0aba52647da80491cc11576255931329323982255c4ab1fe9150605289c28a2b345c89c451381aa0ff2282ca37147e050a255d0472ac23a221fec22f1b3a07820b9c1730a2629821fac3f529324134ab08e9a87eb402c7dc94391cc90f263e987d110d2202c21595b717d905ce92f8b6680c7018c0b943bb83ba16940ee844680ff360c0b8807f04110e5622e890f041d0e0e1ea8731169e37821b2c53b0c061a2436742f9993605020b0c16103350bd61b78b7125f90a766fb82c285071bdc23c40ab81562f82120c541196108cea64834c841b091c03280228287006c66d40cd89e22b82042c93f039a1f7452d407f815a0f246a08a8680f3033408e8021010a0a0c066819300fe01e40428233023a04641668a010412113c0a193ea819b021417c923509560672042c085023a03320f5d18905e904ae120812a826707ac56440cd846606640428133003631c406680d31a1507ae54f83fd149904ce042811d026603120edc09f0c3252e2099c4350265058e10f8c0e826700840428415067a53342924085826608cc3d8813304664d941b2807f24720214099816303b6006c119802103d629a421f8a7f0e5618d4476801d12fa08341a1834d0d62066c1818a3f0c62080c99c420d98c614120f5c36500fe48e40ed8133046600840f58383069a066c106829c83d70d9403f80850266076c11980212472066c10181610776148432381eb07aa1bcc1ca43bb803617b463186a5146e28fc2259400825704ac2bb43958e3a2b244d1889d153d0bde17b862715160fb4538429d8bda0a7217bcc3b16fd0b7642b969883b70d9403f82f700420b741ca820b02c2059c31a8a3711da5a5c4998d0b1926076a1cac4210466217a16ec36505ee04cc119802102320b343f391750412058420a86770ebe18d447682dd12650d9609980c4865f1bbc5504311864a517a17bc133040608cc0cd4143855e23f2099c2f9026601fc91c41338286008409983a5073e318a0a1c2f902660e7c042839902860bbe65d8ac8857324fc5a54143886a04ce1b282f9032604cc1ca8143072a0e74146c02118c5050e212801b010a1484197831106bd04ce166814305f20d9415c801b00420e8c3af86b10d520be40428193023205043c891b7026614642cf828d053904ce0c981190f2208cc10480210a3a192409982f68573006c03f819304660d2c29086912a8a0c0c1fa945727960ae48ba4143859a0bbc17c83650752006c0c982330232050410487910ca20ae40a1862303550bbe17c83650752006c0c98adf29aa14841778233004204641dd925104120bde8cf82f727dd0d9617c807f00f2064c010969706c9144e2c38b788a1f3744161833929e114262f39374850705e41414507a4a616dc40b45058656211451944e18dc6451a26cc2cd0411134e21a82af028112ae30a89fb089f10d40a04429859a310217ac2f50bb9108e09180f302810fde5c184f7171504d647f8e0502690fd6a2b8310877701fc03c823302320504099820927de145c05685cf04f61eaa1b5c57304110d962b983bb02810d7e1338ac8865f021403f82330a1e4f2c9f791750a2a06ec8de890109ce3dca188c24b05de4d2a17bc0ad18490bbe119851316c64fba16ecda9146e1b3a167c8c91fae0c447fd42b983760bba14ed503146e1fba146d21f2c763344364927300b61264392414f8456053a134c7490b65098e273814084b309642838a7923c6258a12cc9a123c62fda088c229022107c60198e3083b7112c05941d581ba076c49e41cf8bc6113a095c3f7025505fe2c18b92829f08a4660413b91aa) (ReplayFast.packedGroup 6 0x14dc5848b0b160a0bac5254537871a273c59e8b350aee295a20cc9dd13da279c4e3858d0f790bae3a6858d25bd045e03c81f5116e2f1c040837905c201ec6d080230832045c59e82eb15f1106620c814085d701e44f58b0904460de445b943d004229ac3a38bc7060a1bf41f1915510122014403884911225a2c1bd80532a9e18ec3208c2505d62ca2029c74700a618fc2fa941686f72cbc03c89eb02ba19cc33794cb0a6d045e040837900f207d445b8bc705c201ec6d08023022e2c2c1bc8079116e50f458186b7178e008453581412b1e0dec20c8aed07da07b220cc493051e0bb439c87332a0d0dee010863b0c82309458082eb816222e20f6c6fd0e9a505c44188a50cc21b743894117804201e40fa8a6b0e9a02041bc88b7178e0b8403d8da1004650f420c838d13da279435b81412b1e045c0f68c25092602c44ed88b90dfa278c32084f1269907b620c87390c760dc416c82ed13b61bf4a0b8873100a1fe464c81ed077107d603c870f02820b341bc8121023201ec04081f505d60aec33b86f30d4a0dec3248c8509262a1a175c1f506f200849a48c2483eb01e41bc869d004259e40a0837904e607d433b808100f21c3c090811906f20b3408e802111da2a1c6b1844b0de507d604080790e1e01ec090811906f21684011814104e60084b3c811d2ae206ec17580b303ea376c3559538852317748db82908e1f0de4123824b11ae24143e38c068d3b19dc1bd436ba83a091c08e81210232008479e8a370c3e49049778bcb058a0daa33eca3725dd19e6010896f017e2a5a32fcc8f01510d8e3988729020a0d8a32ec80105a115ae37e87490b0a579497a4507a4464d244ad416d82da4682241c5930905134e4d7854b13510c9e193910089270074008828f0f550b8e198835b17c50a261858127124d076e387869c830b32a492041538bda56f4a818c9d18c5053617382e30b7a19e433e841b034a183c3d4865f0cb9000e7b388391fc242a48598003207217e40ed8e810092134c2f28dc1212205341338435030a01cc3ba877d0fc621fc67281530c1d06160ed82891d01053602485e51b8217e4a578e03029a1ecc3da81850fc61d949d5860f25721ae432f889683b720e47f081db007242820edc5071dde00ec41c8fe1215242cc26985e50926581485290a1096234940ed4507a16642a4249909110723f8400190390bca428490b88150eca359485644d3a142134c41c8fe1215242cc00190390bf2179408e8eef242e20543b28493245a217c84844d390723f847b380350206000c81c90b30bf21794740804900e255846e0877504ce42443f184d304d90f0e25f810b229d0a260c290ac83b720e47f0909112763d9a06dc04b2be5023602c8c74800742cc1e180c507863a0400182b720ba0af415788391fc2362c0468eef01b60a7c84c84350512428c30393b1188210548888411060a2e741d994af214a076c3d94289a15211649e49131214a13442408b0e81b7023441c8fe107863a0401585e500060adc82e82af19ae1ecc3dc87b50f8a1d8c3bd876511460a2485182612966036c6778bdb04424a92144c8391fc20f0c7408003056e41741578cd70f661f1445190a5153e023477786072762362c5ce84c9214202dc55090a9125612f42b590b0811b20e47f083c31d02179400182b720ba0abc04682a108561ecc3dc87b50f8a1e0c3b282890b76183c32d8840878720e47f0849321220f0c1908f668787124c41c8349212242b4379889a812b025444495d6812b212c0fb80950a6d09862f2826119ad036e2f2804b084d000e001824702820f0c74092ef283617142e683991c15000e463883907863a04a0d814100061d0c61880db21210f0e85988391fc24e4c851800319ae52cc3da81030a0d000e0a080031dde20e47f08d8b054a0a8438b909920ba0f0c1e2843708720b22463c8390696113c1a4489d804218c2283c7650a0d210641c8fe1006218d4257884128cd1c5e41c8fe105424ca482e4507a16620e47f085e52726428c52982d08007000c4298e81216620e47f0850704ce52bc3da87650f721dec3d98763005617948548bdb0e2d000e28390b3107205d403c8f6704ce22740e180031d02506c0a082d107322002001c8391fc2000ca57489d8a0e20e4133807921663f846c580dd095e227474094af0f72206c69790a0913b01e497793af2836181441792fc91371b8c56a4507889e141c0624717a726428a283d2ef10a6506c22785c502ca141a046c099012e1c5c852408b811601e404647178e2e4172435c939099631c242fc6e3215920e641c8857a5920312422c01102e520e641c90b29083042c8544839a51e0cec84c84931d0249fc77790a10bc648e4008817320ba0a8c04b87af215105ce0b993ba905f26444534493a592036e06d882f2165036e24988391082036c41a8175108a113c85489b7119d21167778fe11ece426413381c72142307c001d1970005036e41a8fe11b1600ec06d811b214212bc1338d28905f3f844208195032620e42498d8b105e3bbc08d90a104ce32aa417cd8b054a0a8484c905d105e113a420c8390926023a41cc493016d20be6418c36892701e485990a9259204743288fe11dde42642f282a504ce21043dc881b242e428208dc03b27b620d408d849290172c644978d0683e3115c45481f08bb3))) (q (ReplayFast.packedGroup 6 0x101caec811707b60b1408e86f30d263514636817106fa2b5c5628aaf02ba2b420b8caeb15b22ac4572815d850215aa0a2c117044a0de406680530eb6385c532807b00f20b140348171158210c452c8b310c864a9c0ae8b2502f21a440a2818d8cee2b5a0bcca59122e16042c38179166d05c602980cd0eb60de4532807b02e216042c789030b26293c47481798cee1bcc37a847d0bfa1aac3528239244105c608b8379019a014c3ad8e1714ca0f6c034802102f205c40c6854d1a8a2b8c567418d844a535c2d786930e86534a0bcc3790cee03320b8c22506f2061c21994d6822f0de4066805314ca0f6c040807b00f2047416284210242046401089d511ae27a44e98643022e275c0b88831080e27b44e385930ee6087cacd89e109e2278c0bc818d055209fc96c8023244635ea0c6c3230642242c9c389e682f3164c3e888ad0866464a0b8c053019a0de45328079058a27544e9811713b605c4209411780f2045c4f6417180f200844f4875313da026c2c78cf10b362782066c0cd00f2014c162812100f6020401089d513d627a44e989ed02f2045c470817102d2276a0b8c07913da27ac16289d513a6045c4eb869907b6235c2108121023201ec0408831080e08244e3817113ca087c2c9854b29ad05e603c802113d2275432189d311ae0de421f87270e5605a44ed883107ae09fc31488b913c62e2427891df11061f220b4c74d0c860fb437e81ec822f102c20289c7043a276a066c05300f602040108117070a15440c68179019a102c2028a4915ee2a6c4198afa819b0474162842106f2048408c8021003610fc393872b019a2bdc5598ad902d20894b248c0f15e213c40fa8af2819b006c0108831027a0f5c5588ae70c52089460788b9019905e602981170716063408e8021158a09440bc8cf684a3045c010931700f20e2c7828c310aa220cc523418d831a045c1c58079023a014c162812100f6020401083730dfa1d1412882eb18624c5c1bd8aae85d71d1437e8053058a00841758a55148629141bdc64303db4abc36b81ec85d7014c08e812100f60204175425187b65a6c1f6825114850dce03c8f0514b20bae2058a00831b045c2a8818d07d60fbc556418d8042045c1bc8053031a311c1c2811d058a1084090811900f60204175837311f60e1403c802126aa20cc573437391f62baa175c3b3070a0de4175891716762bac5568b31158205a496186b70c86008c592932d166e51ec446849f0b2e29d42be42eb88361bf41758aa9152a2a94321928c85d71bf40d28833157a23c48e6931e831b01e408b838b00424c5c618891110663c1208bc18d022e070c02982c500422ce455f8aab167a190c3a38cfd2c8d08761409302831b008459c811700f2014c2108121023201ec040821d15aa238448a8af9106208240aa81711e0a051410c807900d2532c0c6879b10ca27ca10ec1170432070c02982c508420de4090811900f6020448a8af9157e20c42028643087e33f4393872b1c1e566c1ea8b2309e21cb42348b2883eb29740fa4169803a0b840b486ff11f21ca451a41f5804625f424d8bcb193d045e08e8053058a045c0108b3915f22afc52b864319ee2cf411286130b3a2c8a08bc11d00a60b140108b39157e2aac52b8643167a1d1c04d858103d2102c11286130b0a334c2cd8b348137190cb23405380f2020403d8119024204740fa811705d636845e3802114d622dc212837900a6277404d89e50d9a469c0b888f905b208245b181a326a6279c4e3870107c231ec9df83b88137008403c81f514d6014c4f589dd010201ec08c8121023a045c1758da1116e109435b8141056e09ccac783df0136008c6878bb70dfe279c3808418813727741ef89eb0136271c68e848913da07b432089e3094234144f386e12af1026e00e89eb0e9a277410e8c7b100a026c4f184e7094226144f3858b2af1026e4ee83df13d61d3420d864109de21bcabc8701111a279a029c07903ea563c0fa805300f2020403d81190242047408b82eb1b42026c1ed83eb04a2292a04dc225022e01e4010967903ea29ac0298b090e9a020403d811902420474175841b1b4222dc04d81551a1e05c45e58b030d6e0dccabc888d09362c1458081ad0e02190492b88711096530426b934c86e707d40298b0900f222dc04d817116061adc08b80212cf23684040811d17961224687807b023204841758a6b06e62c142508b010c8207b4585437396121d340d6870109ee160c6d2409b80a601e40fa8da100f602040908119084a08249a98a4b28f62c14584811d022e0bac1b9852701350dce03c808100f6046409081f500a63684212820926a6292c584802114d6532c4198b0a80a701e4040807b0232048408e81f5022e0bac20d8da1004229ac45b8379071a1d5402981a3040651ec9a98b3514ae1c041f08c7b1012201442487f707720b648d38373165e1ad4365815d10de4bbc3208b2927921164a65853880a701e40fa808100f6045cac78121023200841c6811d05d659e459e802100f229ac3aa822307be4554403889110122124402838d116e048408c8425041205c41d98bc7060a047437e93272d1616041bd8053118a4b24ad342eb80f20bac57c8aed071a276a175c0791b422f1c0108a6b116e10941bc82ed106208241b696791b26331c1ec83d109121be41ed84090832) (q (ReplayFast.packedGroup 6 0x4bfc1828f770da205d41d585e9277a0a7c7ac4295809217e4038826d055e0f0c75c85e5097a3eac9de886b1eb23e2414f8d2129f61ed427d927c80e301242f2802b0f821f8c3bd881b10ea01c445484fb18fd0a3e1b083671eee0a36184800284a3163c5dc424b8bf222520dec10b0379087637d8585250d086610281fd03c508268d3898f287901368be876300961344026846080bf374419c805f0a1d081e931837083eb282c21641ed85ae050432682c2835b06b49c241a78b7a16e47064151824e072c01b81512412115a0b8c22d00f2003463393d71aaa487209ac2fd026a05c2051c22d00f200340f281e9243a028c0d7803b1a8d05c65d88b5507be2eaa09ac5fb07da0fe45d440f1801a2a142348798818f01e4006803b13164bea059c8d909f213b44c640818b06216a03dc203040e31f2033c4350189018e11b843e80a7121c028c0792592014c328801b137610f42108121023201ec040802111da28dc028806319520e840338b8d16de18c2031c05100f2014c4dd80210c6a23b421081210232054c1ee405180f2014c4dd82c5004228dc977842100a2054c07840518a4e02cc03c811d00a626ec0108635095e0b1451b92ef00c64b2421086510242046403d8081060a32a409a85ed0666146451f86310f12185c02894990c4901464868615018e114475e80511d91031e220823f24c2204c41f829b018e178c1518fc51f7619fc42a4135803614841a58c8110f65152063ccc518a102ce03c80530042047451b863511da194400d88db0999019e03c80210e5a019c41888ed0d45018e01088ed018e018c0108079023a014c4dd86510bb24b2400d843d058a1084090811900f6020451b863525de02cc09a826701e228445a3883107a104d600d872d06020264418932e81e3014c03c89bb087a0b14090807b010257542c483ac8167031c0318079023a014c4dd86512592006c2108121023201ec0408ca906961cb4351802310624c6405940c7804201e402989bb0ca24b2400d843d084217b40638ca9074227d45ec86310c3e18441a240c78042014c03c89bb0842054a031c021192601e409080531376108408e82c5277602a432885d91486046403d808101e20d74063806281e301e409089bb0842047416293bb0152055431093290c5209fc964865100420d2cb10920f04ce27bc59f863516a21ccc10c84cd20ee069c5a68e1f0fb5031e6408520813311741e64063803642dc32f88310f464a72029c171259204d4029811d0042018c77b90db21123fa4861803103da435c078821d21b9018e45d8079259204d4029811d024204640108103018e369c4688efd211e3fc486690c71b6a2d0c409881d21c61f7c3c2817920ce07d485e8c93190643ac1048675062e14b450d86d90c6a4c643f984cd013216045c395dd05d20b946c48125069e437c29e806283eb0a941878d2882f300c41509466818f05c4964813500a6047401080c71dd23afc77980391df2087477f80f102f25262078c5ed128e1dfc5f040c782e24b2409a8053023a008406384af0f2e12fc5f08031210e431430f9625043a2592063c1710bf24b2409a8053020607b47e68fe5088200cc2f184571fda204c40e88190f0a22041258fbd28ce0a8c7f181f500a604d49648fcd11763f9c67c8171047e031c08e811900f6020401085ed1e7a191c30b85cd0baa175c30f81410b8603c430884390cfe11ec6d48feb1c2e0d92125d2c90042324c7e681f59fe6210c79941ed82e217e409a80530042040c018955d03da421c82b908b23ea1b6c649800283db05c402981ed218a36d4a4c8815062e1d94b3b86d103ea43920f6c17100a600840f69061043a324c864421d862e337a0f6c1710bf2014c0f6949923ea0c543688f7703eb0c141464171a59204d40638053023a00840818ed320863ecc81f9037208240f40b884bf03da324c82241ed8cea0c5c36d852c82e33ecc81982a1012e410c2f28171097e40f20bcc3151d5905c65e88170826b0944964847d0496031c08e8121023201ec0408021059a1cb4011817903da20c4059862107960a3c0a0843f146e23b431a85050e5617b44be847b287a527c09a41ed84960464090872d023a008414a81ed058a23b431a821d03ea0c0a14ac621052e139c10e417984960464090872d00460474010829505be02a464988cd0de60b1427389cd0c6a2bfc0bc42df8232047412581210e5a008c14a8021016607b41628a3711da18d462181f5287a11ea14ac24b10620ef405942518c3e31c426280211e7a149210eca3711da189c23d41ed804230943ec943d0d4617244fa417982821d7c1ca4171a18e3f94aae9060825b12bc638411786562b52063d41d024201ec0108117018e59e415b8295025a02a4629843f25de0d9c1b687270b9a483c3e640c782e2045c029807b01020084090867d04e6047416282af259250741238119020618d425780c702f22e545db84c51a3905e609586bb106205aa063c51b1de2417c06390b4822f045c0b8c07b0042051651b827a822f008408b9679023a01ec090941d048e0464040836b0ae618d410493191795045e01082c50cf9033636187cd078a0ef475d405386f203340298079022e051433b82df152d045e08b80cd00a600841bc867715a635141be8ae682bb57645694145828a014c1bc80cd14ca) (ReplayFast.packedGroup 6 0xabc15b8a9f11962d9203fc62124ce499408f8e2f125601fc0db856885d71884028807905d30b14a0442df8f5a56920b1cb15156e058c52642d58f021c4214ac14104aa03d403c805127ea270c14a429b8d2e080204dc74701350a5612a829500f2014400d8021162a2adc3a9829b20ee1cac32786530bfe0b7c52682d50b2e2c4a16fc5810e6a2bbc04d8b1885ab277c11284491632558c37d84828537133410081e9092e071214ac25501ea014427284c5040207a4465428f840207a40e2426d9d9e3f2c15195a684c3186c32c42598e823fc20e0c40b0381095601080512b150666116954a83130b3493382b71a22314c0a080ad06c21d2a0a6c6ab0de5027e58988cb163237c457e4055807e194c3e1820b03fa138c23786071a4e066402a814d0da2027c1bc8d6b227641447ce901b21f6158c21a8f9d064e406a0bcc95309fa288a04fc6530f8607f401f820b0332138c2378d2702f2027c6b5913682f3194c3e184e31a4e11bc01f814d03fa082c0cc84cf031205e412a86d10be617342e286370c6212bc32d87fc84ab35ac88a41898b9a07f4933820b0332171431886d10be617342e2865b0c6e12bc3fe8d6b20f905e636885cd0b8a18dc31884af0cb6514c43c85b4813f194c271803f0f8607f4105819908de349c26785cd1ad640a49339083013e1864415912882e71d3c3ab8bec829b00fc32987c303fa082c0cc84e308de532c02a803f0ca61f0c0fe820b0332138c23784591172349c0a689df12ea2c4458b94c126c237ea0a6c45913be25d45888b17044a530427c8077108e2c3457e8861086a56dc02388ca80ab00fc062404d809a407c2f19008809b17942f59120807f194c3e1820b009a00fc3298d2711721f0cb35808e807f194c3e184e30c0e22e46938d2b09ce173c2e2803f00aa08142e9808f028210f421a85cb2b920bfc1e886b30b51015632987c3041601360fe88b91a4e066c04740478b3a2eba01fc6530b9a18a41e4402d80760474b024005809a001493f8eb8800b3eb402692c91cb63e8c085803f1f2a00b42f78d2f103a1e140028f77251e48e4970918d002205cc02a4005807e3e5402692c91cb634bc40a8765103a1df440987df0bc63e8c0858665262647b406d8f4b000a001c023804503123e5c12c87af170e456c9478f59069e0c14151814d052901565408f58807f01342f78f95007e12bc25c86330c3e3e6a026cf95007e3e8c026829b00a901367a080c51cb63e8c1bc8fad02f209b475c8e2f1eb209540818487007e013431a4255807e0de416b80b70f2217a20bcc5e504da00fc1808f9702f20a841528f590bd259e201fcfad04aa396c1308eb90cb649fc7a0802b04da17947178f5905aa00fc307887f0f76335ca57829f1f1212041828fad04aa396c93f8f4104da33ac30380652726456c6f782c7051e2b6a01fcfad04aa396c93f8f4104da19ac33480210be617dc7cb939322b600fc31684c9016e082460942d5a4fe3d047d18a9f1f2a0a7c7c4886b1f5612f44cb8b0d0bee1324a7a8f9684c33eb432d8fa304c23d2c2fc89591f29098612a8e5b1f46042c7d682611e82008432d8259194225b49478f591f2a120418282a30bc6485c4ac84bf2626456c7c488130b7a001c1a787e1231509867d682551cb6196c1368fa30216478417e8f9684ab09541308f9684d708b43d84255853609547ca865b25923d047d6922906063d2a12ac0211f2a09847cb82552b8109869648f411f2a3eb42f2865b05be528a12ac03b1d7212fc7d1403f8042196c12a8261268e3eac01f8fa3097a3e52130ce5b056e3d641268f89053e3eb41308f9722b655d454b826706b60caa01fc021082e193413582d5007e3d0216ac26b0042095472d826d1f5909ae15b8f5924fe3d041358f89053e2a82135d27f1e820af415b802101ba33ac6208fa312f232c414794991f29095614d82d482f3012c015842704aa461cb17826104421ecc3a691ef2bf902c60c5842680ab4b247a08fad0c6a12bc6da881d0f0a09ac0818079023a3ae40bc8f5900aa3e6c05886291a220b147a589bb05d509ae31a82e900aa09ac7cd42e9a5923d042578db5102645f43b1803b09923e6c17495c11f2d01367ca84c91f3612bc93f8f411b6a453c4098f4b1c5e53d47ac8f97013e0132181c06525920a6c0458f4100763ae4180cfa305fb3eb417e82a12c1e3d6217ec5e508561ee440d92171f290bae1328f7704da396c14d82eb05fa2dcc15082a51eb23e2491883bd10750bf625f8f9485d709b41358e5a80ab12241758f4b09123ae49648f4105362a7c1508f590c42499c17e808b00b601542538f9685fb4b247a08eb91f5a0a6c54f82a11eb21224257800f002202747ca8b0f2452134432d8a3708ee3e5a175cf9b05364b247a08059081a022ca7a801100763e5c6888eb909a23d641508b7484d74b247a08f95095e36d440a876510261f8ca4c9415060a4b247a08fad09923ae415082a51eb23e2405886292462344415783bd1e96000c2fc9677061209ac3688f770bd20d3c1d442e989a235b4a298f4b1eb220d4688429b9f2a4b247a0829b05bf21f440d943685373eb402880b71eee1bcc7d386e30b6a280c7d14295a3163e22137c03b2c0509b67a58fa31f2a00ac2fc85e5009201c41e1826f04da3ae41a782af052a5264a0a86650ff6))))) (q (q (q (ReplayFast.packedGroup 6 0x3a243bb8e76813f39ec74c8ea11d1e39c41da888723ee0c62030c33b0bde0184088927f24722d5c0078331015a513c0ff8c1d013e02dc31a86372c2a187430d868b17aa0b0c0f6843b02960782088d27f06765404030409fa4fe0184034833b07f9018603080b7013e31c2030c061067602b404f927f0bde002c198833f060a0914010837b12360bdc7808f0f1dd63c342f1806b0cea1ddcab6817d06da1d140f885951619027e04f8061067e19a433582cd1ba5027e0888061004202dc19d80ad06620cfc04f82f707a2081429284c52c29027e93f80610042044438d80b72472004c19d80ad06620cfc04f846f1265027e38d82450bde45840108069262a13a419384c5092e08441e9868b038a1afc364809f1acd04460ea80610e36008405b862b2472003c19d80ad00d217bc198833f03ee180c23a96070a4a148ca1185810d161c341e88c21243a28a44ba88932ac604420fbc1d500c21c6c12285ef22c248e4009833f1b3624ca0eac0610e3648e4009800f067e49645ea86070d1606f44ce82eb169e0ebc9ce8932837b0e4c1638380828b142468440618bde018419d927f015a48e40078069028905de30f8630828b0e544fa8c2517aa4774084c145072e285a030c24506620cec93f80ad0bde0eac005833f049a02dc54f80b703e2106c52683eb034a25d403480bb043611147808eeb055a3c1c03587d3021205dc0fb40278bc649da005c33b06620cfc182800500c20e841d189bb24fe02b40de8f871d6e3d9472c8f5703aa0a8c7cc86190016204c7c980270bce51f20dec06124fe0e841d189bb0da20cfc0028331060a06f47278e310cea394c0199242837b018493f833f000a0cc40de8eab0cea1b4400283052ada3ac20f8c0b715dd06f619f80050bc20cec03080ad24fe17bc1d083a313760e5c36881d5037a48e40078141055e200c0a280b705ae2a7c32d942705aa0b9425c929b03e10b962f985f704f611dc7a342d59ef20a8c7a84145804227d40a28c2483ab009c2f7806107420e5c368833f000a0cec1989239015a05040ea8cb100220c14254855b098a3804ae789ff1eba49ec7bc41d58c3e227405b41bd867e0cc403080050da20c147c595771ebd05ce5de892b03a90186030833b24fe4b240b983fd02e6070c19d92c924fe02b419f8005037a394472c8e311ca6395472685e1097e025c1518622837b0cec93f80ad066205cc0e181bd289e0df46508f611ea60a8ca3141bd9d5e3d3c7bc8f871efe025c2f1810b170d05ce198833b259217bc93f80ad067e0014122838302e60b941c981bd07560bdc16a43ab946e07aa0dec4af247200942f782450cb60b1c1c081bd1cb2392c78f8e52837b2a7c0de82f703d617cc1d58eb705463d5a1d5ca29132e3ac20deceaf1f0e3dfc0de8f4485cb562416aca291d5d05ce2578005060a01e416a8395075e27fc1a78f5d1ca23de47c386751a5e178c52681731392204c1b687df0b2624c4172438386f631c41c1439588760684091438392363abc1beceab1d520ed4577437ba90207aa005c7c50fbe19d4005436d8d4249ac45e426180a2022a02bc0572bfd06a61b08d5682c730741dd4123886a0b1411b8021020601fc0b18053146e09840d4836d06e6048c49f952702ad06a60108a3700a6058c03f843500360b14964928f066217bc1fe81eb03510dce0298a9e86db014c0b1807f086a4b2412a836b927e2a7a0d4cab703522a7a0b1cc7124fe058c01080532b15058e21a8421095e03540b1836b0fba28645eb436b8042054a0b1c0d5058a01e401083a100a6558c0b141a996322bbc58781a914990bf6a8882fc86a7457455b429586a615d2148c295127d02ce1fb8021016506b638081ac803f007c148407b840a01ea174c72705d10456028811486cf32442e0435d80ba37ba1a8c6c90a8d0d1603f92fa81df0144077407f804201fa193c5c517e10c3e1828ca686070d04381430191ba32320f3c23103cd09e63638cfe848f091c13c42fd884215b2175c62d123d0566117815885d31ccc1a842d5804201fc8c48630837306d42cc89411aa6125c4da8c290e661cdc2bc81b905d21d2499a85010a160b544d68c1b09d608a422c82eb045a14d451142eb928237ac22980cf1a990ba60da859904fa269c6a984970e6606e48ac82d583fa37ac55a427d8c16046412a91590e66354a0efc1f31b0d06de0548298817b31cc52180bd12d9047e9628a9e813f34d4881407f947e01fc03c809f0ca2188404f8df90c6a17bc03f805124ca324c03c824905d64fd408e812103be239204fc07f00a201e431082e900fe324c03c809f1376188403c80510bde1bcc5198255168a4fd44a2809c813f17bc03f8c9300f226ec1a6407f8c422d1431a84af1926040c03f8305013e28fc2f784870486047cac49679095502b64229238813f019c0a082b7147e01fc06292e50c6a18845a2806707b612bc64980790206177c2438243139202b40db9423013d06de03c8d6a815b0c141fa407f8c422d1431a807f00ce1cba03fc0ad058a01fc0628079074d02b63108b4500fe324c03c93bd05324ca400b801d015a23b451b82ff04fa047caa48383018901fe31a8c9300f21884476848724ce090c08f958900fe13140a084e72b160b5208fc2c5046e4ef4091407f85be188493382430492282403f84cd0c52) (ReplayFast.packedGroup 6 0x21944308ac911320b1455b864303c2101409e8add144e1fc435c809522dd078658c8aef0e761b4ca0b41d183a22bbc54f8b1900f2277c112956307da230410e858f1626166c58641d180f2277c112956302e62c5458c8c470366101c0e894a72b6107462d98867110a0b141a9417396322bf40b980792ac6565ca618a4d03a206cc247822f2b62124406a858103c5074657e822b1632241c577880b07c656c410e827d162505ce57e8b17162a2c644ba8ca526161e8452689df03a202d40b98aef07c637a42c085852a762c4a0b9cafd162e1e844ef822d02e6564c9ea8bc483a32bf4652815b15de05cc20f92be82e72c642c085850b1e2c4c58687d725a655a455c415b859a2c5c58a8b1902b629340b98afd07c64d5c4ef807912ea37a43b8910b0b0a038cab48b13036a28c20b9cb19162a05cc55b9169153d05ce58c86fd162a05cc586858f058a25d48fc83ed153d05ce162897504522c5458c8a9f07da1d9c8ca8b0f25ae2c4a0adc593043e35848ed81d082a72df45448bdd184e26bc6818ba28287564c58c858f1619046e398821281b730240108998812b0b64349804281270b34116892c81132164a2882dc810f0b3408d4073859a054a038c2391a1901261168a0080870d2c0058346800f010c0038e511ef2012401681e080933de40218eaf097e3dfa021c0071ca24b2479a80431d5e01247bc81eb00e25054a4c82a1012a0caa024c04900863abc0038e5125923cd47c3810300fe55747a740719ef2001c72892c91e6a010c75780311f0e196c7bf8959282a3c7c2fb82a11e8a3decb078f4e809301240218eaf2a0228a2024c0491ed2012e0f58b0c80933de40038e5125923cd40218eaf282a5264150831f1e9e1884b114043859a001c72892c91e6a3e1c01d802d1efe010c265817323620d14049804b00923da2025c2cd010d01267be8f4f0c32082c7bf80491ef23e0c01c882b1abe133c2f985f924b6214c7a240499efe3df47bd84e509a22c6a021c0071ca200b47be811d00763e1c9648f350bca3de401c845710261f8c8be804900863d3ca2984d12b823dea021c0071ca204747c387ad014a38bc9de8d591e8a0abc0448043150501267c380071ca24b2479a85e51ef200e422b88150eca20743dd881322fa1f8c016803b03d63da45398305063e0c242f68f5d0d0e012471793bd192a3d1415785f327fa59da024cf7d00363d3c5cc94530aaa3e0426891bd26963dec236846b1062050a003c069018a001c757927f1e6a3dfc7bc8f8700963d140388ce5055e4ef47a7806903d6012454f84b105023df45778e011739012e03480071d5e49fc7c38f790bc638bc35381eb01b62c3403984c9262653d40258f7a81b72a7c7a7927f1e6a3dfc25784b11efa187c8988b9d2c463804577828119122adc13391e72791001e0348f870036056c79a85ef1ef2178c7bf810b242e12fc409881d0fbe1df40be928f1ed20c14332931301b63d140038f7b22b6181c1a78c5b0c3e177433682f105ce3d720adcf870bca093405a80691ef23dfc08583c3097e4c4c7a2895f0096583c7bd409599263d3a039cf351ca201cc7a286651ed207ac02440739ca201cc757810b1efd01ce7288f351b6a20743dd94af020620543b2881322fa17ac54e8e2f1e9e02542da8997294617cc7bd806500e613247be9453099e121c23b4073859a38bc7a7830501ba105c0ad84cf28a63df430f8b9d00e61374700866b0ab2588c133415b80ca1b44182847724c602dc9c48f69071622cc33d8a2c812b3d3c081865b00e63df4a2984f51efd01ce182960509922e7400988230d3e38041c840499ca234bc40e87bb19ae2a7411e88150eca1df4409917d0fc6178c66680491e3e33246729677229e01cc3a686b902b60abc0728b0d012a136c0f88eaf09924ef47be94531e9d07c608582a10fa90256110874d10261d8ca218cef2542153c04a41eb80a602da0f0cf7d09623dfa03dc2cd056e35bc0a08437087201ec16441b7859a06da0eac31b060e0c7479841bd94aa02ec554417d80164a3a0a5c72520563fb20a2cdbd041904462f1921682134e4c60240e9801647ea056d3c90281027e78981c721dd021e8d8811d105d018601e805b2c22013e0288086804b0b5c03c89ba801701842f7800b06760cc419f923924fe4b24056800f021202dc012809f0222013c07482a31486513c151809716be0ed441c8e7f1cf2178426040e99c7e38e43bb8e48809f39bc73a87771cd50096122833f06620cec00585ef00c249fc96480ad2472003c08480b7004a0c14027839301d20b446588a9f028a269c7474145838e100c71f8e391c9219d40a240e9848a0cfc198833b001617bc030927f259202b491c800f004a042402780b7060a06f47238e35047e17e407481c71c7e38e471b8e49076a1e3c927831881d339140e18e971d123a3c71e8e77097e246c33a84c502f9013e0e180b7059a0c1416b81410cd603a4619814b095e07ac610860704e61074ac4804f1d2d03a60a082cd0e622f5419c8cb72b123a5c6358e891d1e38f473b80e91d15052e16b8e470cd639140e182cd0d1630cc60584af098a39f40a58e35047e17e44ff817d9d2e3a2473692711d1a051430c8694829753d417b8e9718d6013e7448e3d1cee013c7454109859a00844fa8395184a2f5408441119d2e)) (q (ReplayFast.packedGroup 6 0x29fa01cd0c504de1a9c74392c91fda36d440e878510261f1404b82b705a20abc0e3807b20ca00e41508287289a34a41d983e703860c1420990ba838f025c15b90d70eda0b443cc8a3f0671025e3538e870eda105c3b686a71d0e025c77c803b0756196c862826f21c636d49148813208245f41fe81c708fa181c931928517be19ac10441c78d4e023474340978cb6431413790e30bc6435c3538e870eda04444098a250cd219ac3e28fed2452410402c807b0676419415080971a520c140e382d5079242ea20bca251fd909be15b90d70d4e3a1c25788d3097e09bc77c42b7a1c6435c3538e870eda040c512811d1fda3be42f2807f20ca0a8404b90c5097e2f420e3d0d7218a0adc0e384c087fb434426784e728a64ef483242fb82ce4cda11cc11d047102b605680da8103020458f858f166d083617d8cdd05fd07460e883c104190266182809906550a36191828c87ef0cac1a6870515a90fd631a8a3711da2a3a1c8c82d0e7a33520bfc58f02fd0ade06283f51edd01ee03f8d1100f60adc1c888a687930a8404b8d290c460c1416681c3082610541d983c108720a1c15783c887eb0fdc7a68f6b25923ccc1fa941505420a7c7568f6910d623ca1fbcf6b25923ccc7b783f507ee3da4a0a82a51d5a38bc1fe8f4287ef01ec7a192c91e663dac7b783f51b6a20543b2949900723dd478f83f72ced0ff67ba8f331ede00e42fc83f5132e52648fa83f78cb63dc436883050db6318c00243f5896212fc7b6802d1d590dee118837a87df319490643eb80fe24fa1f2c60700ca0912159ca8d0439081e8d3847b0c06081a0d2c1a505020aca1f1c0c5126a020c2518a7e83f307e4b2d43e18e4e10e41ea43df846a059424643dd820a4ec21ecc0790fd20e9a087c10f1bf50f5e20481e887a70084006840f023634da1e6ca4316be4c045bf43cb97d22fea1e4c10523ad00661b4860504f6006410743c3804200348b043bd874e09cc61243bb92a215342a88bfa877309a413d4317a1d23fbc18b908c876b52f420a413b8c3e588c292861f2c46319423e83b50c3e166429091a108ca04ea1dac61f2c46470a141c8cf0042117a128c21f194654645f7899b1ac2005443181f326d104e60e282512b120084526859316fe26c45f78c0d01761d5c97c80e301ce4a0460b4037806e04e46e686c10d7a008400689350c56105c911861f01ba06a428b851c806f04e46e686c10042003449a862b061e187c06e88210c421afc9a485ed0eb221ac5378ac30d5e096c09a8037090e543c05091b0806f001c6e686c30d821afc35e92230eb21b44010800d0cb60c04141899921de022487b9105006e2ed45d9845b08a906a62cc92e682731d6418786e9042217b431b84cb004202dc00686a5027200eca39833f1376065404395c10a3a4ebca468d5a82730c3c3ac86e90422008400685ed0c6e132405b837902720e9492a814109ce0ee209cc30f0eb21ba410885ed00420034352916104fa1abc31b84cb099202dc1bc81a9076a05041d384e702720ee644987108273035c0678cd90a3a46f409c83cb0f550ed618786e9004200343ac82110bda18dc357825b05ce132c26480b7086a351467980551126084e1678ac883530084006830f0bda1d64352916105ce1abc37482110c6e132405b94f5081a0ee421d8d45058e06a41da8274835306a413482128773050432a83a6861f1d64010800d096e0c3a1dac0df0a550c3e5a786f3004202dc1bc8417104249fc3348759043a11fc35f86c108f20ed421a83a1061e2b221dac141279226640a140998132099a18ec5e303060c740e588f68757187cb0284c916b90e8e2f38d09248620542de887682b303d40ac9616872319740a043838106239a1c0c22f08450bc622382f086fb11e426f81f086f706cc20381e486db003c00b8968809308b403c923500fa020c18c804882e3319c0d8817086ab002423a421b84361c521a9c03b03390c56117805101aa108a166cd23059a001418a8002859b0c5c297403f807e2e6c98a4057859a015a0d4c2cd03510d2e166895c868b0b341ee433f859a20ba054c2cd01510cee166850686630b341f24163859a058a141c2cd050502661668098864f0b3485b430f859a0c3a18fc2cd17410c66166893c85d30b341744307859a3132178c2cd150d075e16681d682b30b340ac42eb859a36a2173c2cd143d0b961668bd885ab0b346bc42c9859a3612156c2cd196d09f61668c9c84d30b34221424d859a30ca122c2cd176d00261668008847f0b343834239859a1ab2110c2cd0ded0876166868a84270b342f84211859a16fa107c2cd0b450836166855883ff0b3429841f7859a13520f8c2cd22e90786166845c83a30b341074173857e568a0adc2cd19d9055602d8c74823f311c58c8b15162e05cc0e88975194a08a408f823102b62bbc20381e1276e21944338a9f0fda22143e48d692bae0d4c391872115922c3c322813d01fe1a4c36e8add088e05541aa82d90085078620385810b0a163c0f08b13161a1324333415b823e07444ba8229194a05cc58c8c4702b602d40f8826927f216c4ab18b130b0254ea0f8c6fd162e2c544318891153e0fb4673968b03c21a642058ac883c316042c2824f1625047e0e88975162a2c6408f8a4c83a305cc58b8b151632311c03c956313be074452689f32942) (q (ReplayFast.packedGroup 6 0x22dc176836e81df10540778410820f20d42e9803b275e22844cf87aa81df0f041a440e581b20da40e840c9861a0c947984005800a000c18582cc812f32c49e48603012d02de03c83ae81370084ad8409383ee112a039c07314ae2cf4555840301362c2408a809300422c8c142898081372aac0398cfd167a295c04d8b390042260405b80bb802a35840f980c910c502de59e807314ae026c59c802113022aac05d840319fa0b1c55f80e5016e2be48e581450f3d02de077809b16722cf40398a570042260455580bb27662ca4163928b01362ce459e807314ae00844c08aab0e92364c05b40ef81362ce459e807314ae00844c08aab01764ecc594875d09f22c8c58b864b0e92078438d95bf1a4e125c59a40b7ab7e2cd204dcb3d00e6295c55584030e9233f410f83950ee6280c2788b23046e2c5c59480ef058a014407a81a10a822afc05a80d3013631dc57c8b35266a125c6c98d430e7d024e0398cfd167a295c08383a3166901ce59e81a3167200844c080b709e62ca458b84f9164601cc584822b1556326440680930dd626d443494cb166a161463040b783462ce40108981016e01cc584822b15562cf464c83f9101a0a1495f878b1646161459a80c5136a04320d1c0730cb60b5c0398b09155601e41d58b3d07f24afcaa8858f2ac60c54591407380e618d40d180b70cf5068e0398b2307b6101c57c8b3d0dfa1d242c792ab115e21a4048898100f20eac4f5822501c5024611484f925d901ce55580730756260450184f316722ca405b875d0cf60b1c3e595d3167a0f6c55f8af914ba2b5437e82810b3a02443548b350b0a06b424484cc81230a0433d83db0eba574c16380b5054e0244b3d83b681230c2461f4073955606bc59c8021016e1d744c0867b058e1f2cae98229167a0f6c55f8af915aa0a0403980b501ae024412d93330f0e1fdc83194e880e706bc59c80b70cf60f6c3ae87cb15f208c41638abf0b3a00844c08229167a078c37e8aab034606d498f8b3500e61ffa0d7cb3d04620efc55f82c5130208a40d7824f294a2aac0d9823e849f08a45558915016a035c067898b0ece2ca407f89bd09b208fe57c81b507da465459a41af877e2afc1628981045208c448a823f016a035c067876716522c5c32b80ff08d24f2427381af07ca126426381e528de0ce211fc3bf157e0b144c08aab046208fc9668d6907da2b549ea8af8847f08c42c08585166a06d41278deb047d0efe555916922ba2be444481b3080e21a41df898100f2502c4f58581044a4eda1dfc6430ac254dc05a858119ed0eae0108b3909e213dc58b8b291646014436a410d80d2482c59440e38e9254fa05bc021016e2c5a049cb17122a45ac116859d24aa028c0cd8069010601f421a83790126066458480e3016a1d5c0864107804226046df83fb257e48ec2798107162e2ca44aa86eb165d0e8e0108981167a0fec95f923b09e62c5c594864b092e4a04271820508ca532c64b8928822b2ce459e8b0914ae0fec67e930b130201e491d92bf2ac6532c278811516510e56201821f0b26566c39093e4847f08fc03343538d861abc3624317929a00e2178c977164a020458f82290df61912042c1e90109048e0f481228523033c473428d851a1e72133c08f056e0502057cab5004602bc3e1420d80f200944dd41ddac2609520d2c6150349073627c8aca834b2db4761802f1e6d05168ef87f7034901ee03d8316815f02bc26c4123839a293a054d43d028a523204ec0d7008101ce43493f8804b009400591fb04b60e52012ca9f00f2009416281230c5203d42a0809d27ea0e52012c291004202a4039807900420092054c079052210d40ee88e3004202a456482f7041a099a148c1dd086a008456e829100f2277c21a802106f20bdc1d08b170d72232c08f8a3c854b4e4c30084e883bb10d403c839303ba0bdc01082918a2618d20eec39b0726048c162843503ba2b22136d5a704da0a7c1528ee683bb047407a823700420d4c631829104ce208c0ee82f086a701e417bcac902665164003415780f2197208cc52500360bdc1a984af099a187c2f692c902321d8456e815721723c1c88290ef17ae00cc69d837f23e9055e03c8ca5112620049e4899c82334b242f6861f095e006c04781030042046403f83a304aa055c9e4849715261ce43958653156e2c4c90d80630d122bbc57e925d27822dea1d1cf071ff64414aae907086a70d4c0478021161a56c4a25435380f2067ca258b0c85ef0e8c1a981e9033e0bda1a9c02100f20d4c08c869f09c90e8e1d581e907450eae2f693c902820eaca3985cb13650eae2f684cd0c3e22721d1c3a311260bda1d1c07906a7048c4dd42f7839a293208bc34d186a1bcc08b42bb8932285215bc01b05760adc17b8353002e239a17bc19d18ea0aeeb2e82b785760adc03c80c5106a28a49d78f08857708d453487b12ad10ade0ce8079100204cc11a82f703f2228401e834d0d621412150c7b1106d0a1e0c38a3884df0c8c36e94be84c31b741d1408b877e22f2027c04f0115016601e924900b20982014d37b0051071e0b292e88153023c012c00b00a20094162865127ea047408c812307d6270c14895b0812f084493380a9196a0aec71d84d880f70de4146964080731a9c74381c7012e0adc00682d700723be401d808d10a62f7c11a816503fe) (ReplayFast.packedGroup 6 0x149204ac66905a90206048839f010210d4048927f07321bbc1cf82ee812305f402040898c420b1c1cd8c53087610d43ac81b7052e0a641018c8f003a581ca9783d50e661aac1c882f680ef001c118800f080e01dc003800f01122a5c6a28b6b259e443c98d80388113001c00789130122101c947803700421bcc88789351a8a488c349862b0c3e06a40448095015e20a41f440af97c213e44b84095839a25ba044c021011256cc25282f113ae19e46448c8a8123003c1cd92ce80ef0b1c17e80cd0d820c9a007c00704620b1c01b8163000e19ec01b928f03d6001c0108a9f127e224c0cf81b90b3a0a3a003c0bb00e60a0c00785510a9627a459682350f6201dc05d8073001e15444f48b150a962cb40b382831676001c0e18749047225fc1148399073e2b9c56987eb08021a6457b8091166606f438a4091837e05ec38587d71c024c1c232918e80ef02ec039800f0a962cb42a889e90506001c0e18b3b0e9208e44bf83db01220e641cf8ae715a61fac34c8af7037a06bc10d80771641024614180bb00e6003c2a889e9046a152c3d88b2c80ef1f5c599400f9676001c2c980bb00e627cc4318891001e1c64569400f850608e44bf8b3b000e27cc2e88af7027a2b9c43287ed001e27a411a807706f21ec4596815f017601cc35b809105b20d642028849260a070c0de815727660abc4134091846a101421f83472cb20f843588a25242901de141800f13d208d459d800713e6219444c87ed017601cca7e8ad30ba20e7c57b87b1027a10145968ae70a0602549c6400f9676001c4f9886511320a0c05d80730e92528456985d115ee04f42028ae70d721fc41c280950dc9001e59d823912fe295455480e3000e2c1c93782851642167400789e900fa2c52007c007160e02ec0398b3b047225fc0ba8551071a01dc2488b2d0b0a2ccc9c18198800f038c52a80bb00e62cec3a4823912fe102c00789e90aa22c54003839300162b9c1e38bc3150a05344328b330b0a2f4a003c007001e27a405d828c801f001c52a823101c602ec039839f0f622cb42a58038800f038c52a840b017e08c405d8073047225fc1bc95d30e56001c4f487b1162a2cb42a5819d02c20a4403480f1021d001e11c80e314aa0de416895d30e561ca420580bf04622aa405d8073167625fc4898551070a2b9c09e800f15ee1bf41f680070122060c590810f0b3a1e64ae796352c7202ba05fcaa914aa08e44bf80b5017e540459040e3817601cc56980e302ba0e2c1bf89e907be2b9a0aecaa916762b4c1ff80bb00e61a6411c897f045205744f485510e3e37642c28b21162a2ccc0a689d11d2a2b9c9c18b2c829b08e40a6415d81c62aa459d8ad307fe295405d8073047225fc0ae8b330df60244590859d07be0dec57387eb15ed057605d807316762b4c34c8a55047225fc11481b50b320bec5968e95150a32940a6c1df0f31038e5548b3b15a60ffc05d80730d32295411c897f160e038c1c482b5050a27a49ca8b2d16422ccc2ce826881c702ec0398b07071a15440ba825a81772cec3a4823912fe08a4554814d16422a1403380bf01c602ec431886d14aa1f3c448880f02ba0aac94895df255609fc5998b072d062bda05dc593017505365548b3b047225fc1148913054e0534599858502ba37c48ca8b07194a1e643ad81eb0f9606841688bbf0481057659d83ff02ba49ba0a6c2a7093a18c458a81eb02990a9e5548b3b0e9208e44bf822914aa06f42c995bf27664bdc5998b27270e2bda146c0730aa200e2141c23905ad096e1d880388473014c58a400f801e005c138875082d7171c2ea861f142905960b2941a82571aec0b5812a83ff48ec9438bf92cce2ffa038c071152506be20081ae83cb13e44c9418dab6634fa076c79d051a4f9a002c0050599032625780dd01d9001600283230191020631a803707dd019e2c7812d130616442578581010215ec0da84f9031a58cc1188ad700ce416445f837b04b61e9c69682dc80cf04b42c08591095e02040c681b5046207fc11c823100ce07920ffc23129d906364c184f916164a6459d81ff054e063414189ed086215449c18073074e443a0c6c9ed031a10c42a8850b00e61abc28f42a793da2c2c1bc838d070e1b9c039835315ad06364f682a706f20e341c3818d00e50a9e4c1828384521d5c99d41ff917e0f6c8378269166241642a5803700e5077e96b84970a221da416841af8e92077c9da419980e615440534169866e367a063c13d02d22bba053c8b7075e00e2052c5cd1079028e89e901b0652440203ec079001a08b41418291033249fc03e8079001a08b414180a505220664051962b1316031c10593532c66546c0a081ab2c4501f60528079001a0a4411682830332029c685807d11cd029e116951b03fe06bc05381670692223c28f40a5845a546c2428079001a0a4411682830332571c052935325e658cc0f642918106121a141c079001a0db203ec08300fa08b403c800d0146066419e9691063109a60da82fa849f269403942458506565211fc757103d08de15e8269048907660ec8291028a0312112c6dd20410066394801882371c9c08d41898c42062210fc11d249506be08e833e80df002c03740cd873603320d6c6f31465068e2f18dc4815712bc055416582ca0bd20d0c14d1455051608e82c8822b0474043410d978e)))) (q (q (ReplayFast.packedGroup 6 0x1d6004800f06f201d4040956321f50206004814880eb01541c9800f067a00240be808080ab003c33480090cd605f40f580550762558c21a8ac905aa028a02ac037004a00240f5800f008219a4335817d001a015413e861d293a01d421a844f032249a420783c1240501d60f482f680ab1bb496783a7010a07a404440418cd2002432d800f06f202340f580410c5a050c1d0843501220bda020c00f004a00240f5808d0b0219ac32d800d06f2010402a862b2842087437c807507b610d40a78d4a80eb16041bc80752b2602461d0807680eb16041bc959307420bda02acc652902093431b86c10c3e0c042394041801e00240f5817d0082023401b81a50cd6196c03a824d0d821ba46b5913d20363e74196805480eb003c01280090b0219ac32d800d06f218aca1086092b262a7c16383a100ee13fa020c025001207ac047808d006e19ac0be800d031202443608041012a093426294f500e9025633586c10422009400685c508910246007818903d6023401b858102fa00941bc80950b8a17b41ae93b1012e09dc16380af0122565204bc37907360e5c1ad8a3b175902560f5800f0312023401b8581001219ac0be802506f2025410e824d0df2025c1cd839706b60504aca920307a624fa04bc58106f2025c2ce80af074210d43ee82b8812f1a4c934893f13ee2dfc158855c812b003c0c48025001200dc335817d06f21cc435f836307ba0d7416380bb015e02460eb893e811b07ac046800f0b0219ac0be8091012a0e4c16a87dd159102561bc959281230de421a9592811b003c004817d075e0eb421a808183d6159a02fc1eb2ac5015689d901b04964142004c1eb0cd600941bc80550102003c0578009032a025402f8081001206540468090812b00941bc80550102003c0578669028218b43158009032a017c0c28215057a173c06f809480bf02bc33481410c56041c14e94a480ab0204056800f83d60094449800f0136125c02f864b004a025c262862d0c56003433580990282015407f8db30d5e024c1d3960d04e61e4c28e40998136003c24d8a9f098a132402f817d086a0b1c945829a80ab19ac01284c5099200341bc814107620ebc02a833924620f5c6a48d12812f017c0048193004a174c41a809b001e131400687bf012e125c1a88180812f026c02f800f098a132404b8025001220d44a2833d2a020ccc28e80810c560034256850b2c4215c42b7917313fe026408c4097816e003c02f8009032606540128835010200341d487590f7e267404b8892816f017c004809b001e13143168ca9073a547202ad3c90c5a18ac3258b9f1ba209cc1b0871b0d1a3342007ca9f0196139c227805f0cd6098c04d862b0ed6103405b80090cd2196c257817d004a034402a8037034a0e843c482f304da003c4ba81331e3e22c46674055875a0b9402a40d184f2015602a871a8197009444940b780be0094047808104c6224a04ac34b0129017e06c802580be1604010807f00a6009406580b702fa0de431a907709960914ac5893e80bf014c01280791376032c010807f184a036c1d7814101a257b41ad80b702fa22e430f8f3d00bd0346010807f00a600940658c25028201e406d83af04e2035418280d1016e05f44dd810301a654a44ff869a81a70d6c00d807f004238041e881bb106218d4069904a81b7035418280d1004201fc02980250196309405b817d00f226ec081839722b628dc1ab95891ad61a6a06ac02100fe014c01280cb028202dc00d807907620ef4173852481a3014c012814101e601e44dd824318e1032e0298025028203cc03c89bb0042032c12186348197014c0128b8f0c760de4010800700a62bf4526958b111502de05b8053004a01fc01080db01c60354065822f01a2074ca428141046e3092071c0db10d6014c012848b0829036e029802500f226ec21181fd016e008403f8c2507b20cf411782172a9236741ed80db0b0218d46d890770e621be4af681ff169e556206dc053004a01e44dd842303fa02dc010807f184a122c1ec40b780a6009403c89bb00fe1ccc05b80db1b3a36c206dc053004a02dc03c89bb070102de010936700a61ce4012841101b6050415f8377016e53944fa40db80a60094399807f1b61017e9e4807f0672019415788fd00be05642738635095e4b5c2648d9d025607141008313199503660f58ca48137026c0cf40bf844e1d543c640bb852a0b6a004c0952902319403c80090102003497980bb01b65854225819681770de4057d58902725654128885d14ed02660c486690cd60504316862b02fa056c0828cfb1b620be4172871a812b0024040837900f2293457e8b19145236fc589871111264bcc94040098102002404a8098815b0de40a1409986f202b40a14095a43a01e4116800d25e645ac26c400982fa08b404080090c560504334809925e608b40f8809506a9026610281b1053a02741f24095ac2a136426284c91891002604081412902002492d9234801308b4273861f229a00241be40918b3a078c971950081030254040405d84ea01741524081873e02048b886ef086a1d7411a866901224bcc04c8ac881231bbc21a839f07320e9403c85d3012102063778435073e0e641d280130122020204ac3a5073e0252048c75d012202563ae8094812303a433480d906bd020604880810eba0e7c1d280950996) (q (ReplayFast.packedGroup 6 0x82c65c810d014e00c44fc814f025e0eea000c02108fa002402180c50c56003449a86690cd618b451280890e3620b411086f90c06119c1a183db000210148df83c5081205040f68493041632e47b18b59021a029c018814f0b0210bc1dd400188fa002402180c50c5619a4335871b04421c342cb82df0a3a29b401d8001185e1eaa000c0090c5a010c0628a25004211f4315800d126a19a4335805b01121c6c4168221003a0d0c38685970a3a29b401d81d9016a14041ed86930df2119c1828459095e00040398973154e213406087450e2622ac45688490fa214cc1558a5117022bd2000c0090086031423e805b0cd61c6c110862b0042003449a86690c5a2894044882d003a165c28e8a6d00760d0c0ec80b507b61a4c37c84670be601a4257865b1a2a01cc4bd800100362a8c06087450e2622bc3d2878b1cae07cc8b64001860a002464481a3060600041448ff0804704fc0399499029500760068349069a0f041078013003a008c4a14089801a00244df816f113e0dc4a1e81fb0416229c1768cb503da10fc8da8680808711f433586690c5618b4010800d00122ba43038065048e456c2ee835d0236263c10394b10d06585410181fb098a13240f18411008500be02981e4804f002449a400180023f7a001c8f509c50006000800300123f3479883490de60c42000c0911fae000475e84cb0111000679885ed004e05dc7eb802f0002397c7e8811110322144409917d00b6023401380091f9a3f546498fbb28a6133c51b847b0a4e3f6c37181870aa5000604680091f9a042c0c180010efa20746978fd0805f00bc0048fcd1fb6061c3718fd71fa602347e8884f0a52169c7ec85191fb902460138634811b32b4013cfd701123f4401380091f9a178c04684b1097e3f5475e861f23a215944358f311fb23f3c09481d5124a3f6a046c02700123f340078fdb0dc63f6c010800d00122c34039847d006e443c49a8aa12afa3af4052838318e502260448fdc804f009c75e8fd70cd619a40048fcd1fa2178c08888150eca196c2da860f0dba17cc00181f70e35009e00480c51fa212bc0e788150eca178c264862b0c5a0084006865b0346009ca5185f31f623f4c20692730012214c7058bde8113169c7ed4085a0ee49ca040c3cd131101be9ee8038808b0fe45dd4035aa9a198a018cc45148100b6004804a8057002403740238706008c53f84370769006e8908009218600d4039801b20f60024124802b224617b4025402b801210ca00dc00900561bcc00d90ef0012430c03a9009009a3e34018909b066e01141a7952f024a00b2022c0092186448403a90091f1a24ec3db87f5064200ac3688089071d00c67c681270012430c03a9009009a00b6143911c805701cc00490c3006a448200dc02b1e26006c00490c300ea402418d83db1a7a00b42578635061e0d3456a402d80ea402400490c30636448414f82530f6e220400d8d3d00563c4c891802d0996076c88f402d8c6a0c3c5c2402b805601d4804801b224607bc3dc87830f6645f4018829f0c6a2aa42578df328ce447c26291132a6e1904a29402b80ea402400d912303de1ed43b280090cb6448469e85b480370024861807520120c6c14f9121009a094c3d987b50f8a1d9400d8f130056489c2dd802d0cb6183401ac6e3223900b603a9009053e006c789802b0012430c18d912104a61ecc3e292270c2e0a2c8898b1d0f721e0c2f6862f0efe12bc6f9911e8057006c789807520120a7c00490c30636448412987b90f060ecc7c683db013e2c742f68a432cba020488e867b102207d200dc07520120a7c00490c3063602d400d807520123a6401580092186448412987b50eca1ee43bd87b3009a08f488e84870dc6062c0d395f7124202c400082570c7a011405f401b80ea402400490c30636448414f82530f6645f43e283db0036047401d802d222602e490c909b07663e340468035223e021425780cf173215542ab911b28aa4d2c36680a8810b17b41ed801b001218d4a4088210cf632bc0bf8b68806b00248619121006a0212046ca43252e072c88f40359f1a01d4804893b0f721e5419080351afa4472044c8112239021628c911a810328fc31a907b095e33d203ac00910ad01be379824e80cf14642a2405f869a0d24202945480ab1bcc4d280ed15a9012e3108935147d010601c86f111c1005e65c8c4a8023005c008804e804b430c8658fe9169240fa00cc58f22cd003e062800983d60104004802505ae10d40c4817d001e00641b580410012009416882bd09964a5ca4293b1063d00660208009004a0b5c21a817d001e00641c9835b04250066007800902fa01040c4802505ae10d454f804b009a0b4415f843b087a18d451b88ed095e09ec1dc852b01be0dec00c82cf17ae0154804901d1fae054479d4055853e322483d404b8082002401282d7086a06240be800f06d5010602080090c6901060f580410012001c012897505a24f24587864122ee0384a9b80b50912248a020c04103d62a7a020c1eb0012003c012817d05ae10d4168804109ce0ce426484c503ce232c9ae40418012001c22c802512ea2c3c3a984da80130154004806f0da20c14020817d0cb6003c02f804b00ce3a7c80e8909227d017e02a80090cd6009400681468013003c020807300ea14540338055060a00240be805f1099) (ReplayFast.packedGroup 6 0x31200ccb1d002a001498a864b02da002427480190bda009c0148599043100a6010813b123500660028015004200340b58636802b001423e8075002a00dc010800d001200ac2f6802d000a1b4488789350c56187c00c8b1d0036196c014901f202623ac5034029803614fc01485b480332c7400d8b7516e62ddc5f284b511d6116c62b4015800a11f458c8009001e00ac335866905aa00c403480150d26008401d800d001200644c4899b07f21e841159195257e55444a989ab0b0209a426940198e8a00fc3d0802f16ea287400c822d180645ac0cd402f805e3174089938b045a0a8201fcbe718ba152c1e5826b0ce100ee0109589027238b495f9557115e2f9c11d899a80630084163965f04ce101427f8080802b00845be8c15135e30ac073802f17da597c00a8a88805f089caef92cb2415008e011901e804f3bdc78d8f291d8e09bc795402384c2408200ed499203e52645039012800b009c002801d00420004334802f006200e40b89481001219ec011800d0cd64b2460e96150c3e024c49a834d065606b461c83168073028496a4031890e0072017c01d000252040048023005d009e011801d00020024a408027005f11ec02d80c4804f002406292c9003a000401180050042003400480270b8e17b449a802101ba0fdc1a68525238620040184027803a00043358005001218dc30f961503fa10fc1314023803a119400080050042008c8d0802702ce012406e859f019225e40914027803a000401180270b3e16b428e85ed0a760aca013c01d08ca00240008005004219ec01385ef0bda045c1a6832b035a02cc25d802f0089009e00280090cf6003c00e800118ca11b42358d190c6e0f0c027866b028200ec1048c1d0355008e00e846d08d600248878001000a00849c1850b018a319400680090a4214742f683ef0896166468c8a8d22a63404231803d0685007600280210012031496485ab02aa174c400965d003a443c1fb85ed0a1a48341a180232706118c70986031929008e0108005001203142d58801003a0554b2e910f25920fdc65c88350046173430f961524e5008e2f681670042003439e86370b6e019c5ac401d801200842d580c51972174ca6391731736520401f9159098a0602002c02100120314013800500ca20d44a24005808619ac00480c500b6008400285ab1972585415691730e62008c90f40058012009c37980c5259200840008c65003a0b1c21b8039043a012c4a1814500ee23ec03682ff11c201040028bce80ef03140108a128097007421b800129020024062805b0f6211ec65c96148073007421b8009018a0b1c000948118ca009c02d92c9004200e4025847b139a23ec0cd806d928608ca025c0010042007401c840b01ba10143988c650086002401386f30cd619a4062800d08ca585418382e1156a020c0258137179900e6398801d00120314000948118ca009c379866b0cd200e42329615060e03e48d883df006300c4637804ba996389a01cc0c500b600e423d401d8002520402180270cd619a400480c500b60084131847b287a007410e80398a76148200ec0090de60314964801d0282002406292c9001a103c20a871d03220b2c2498383007207b400291b101562812021c66b0cd20024062805b0042181c9208ae90086019448c840d1822012c103853b1b7a0742021c0c50c0e49042d5953500850196000813a8097181c00480c52482009c48c8c110a76537410e8c0b0a49009e33586690012031402d8021001a009c132860727260cec643809309ce1dba013c66b0cd207dc2f68009018a016c010800d0cb6009c6e689350096488c2ed847f2a26488430f82632c2a10dc10283e31286019417f8ddb00ee104a032c0090ced009e335866903ee17b400480c500b601a4964802105aa46d418280650b56229c000813b2362588c68c8a8d042201b4105836f060e0d94232851d020216041638027014e2f84477818c80db008418296152d0e07b4ac1840b12f2006c1978c89017a3b12032c6690cd60b542f691b503ee0024010800d24a607e4032860306ca1b3c049871b0afe1474135859e80cb002465c866b0cd207dc2f680c5004208741088a8d000220d419881ed086e10143d8870d250245ca021c0c50c0e01b4920403197c204dc01c4027929e20944f8823f22cd008e00480c50a76008c2379481001200842d592c9106a04543d88235045a009c28c88b4804f0024077821c80470024010800d0b56031496487b124e607f411a822d2c2a104420a8685293e07b2000c66b0cd218ac3168021001a002423e8001004e097416a80232c1e2ba43038065048e456c1ae898f023633a4103961507a604d45e384c92296146c3f240238c5600840068001004e19ac33482d50046078438d882d0d01008e315862d0042003400080270cd619a416a8023072216940754023801218ac3168021001a0004013866b0cd20b5412e84af000a0dd401140018cd619a43168009018a289400081e103ee0d22000c0210c5a18ac334866b00860024062800d08fa24d40448a2500b61c6c110801d00020ba40188c2f08c500c631680090c560084006847d0086031449a86690cd6016c51280890e3620b4110801d000246d417486f918f24d2c28e8581099600c44ce8801299600e45b09354806300243158021001a24d433482c70586))) (q (ReplayFast.packedGroup 6 0x17b42f7809d002a13a42388d05004d0056001800b060a003c2938005095e0004004958b2bda006ca4c8e63203e404c00a85428027000c0058305001e00142578001001218c4025861f2b16133400d91c701ae033c5068293005e52642148e63203e3cec18e8bd68023002c00480110e560b04ae9804e8023003c004943d00160014161820503fa078c02380d701ee03ec105803502d20162007c00f001a0004002805d002628dc00f802d002200e462a401f8002002465c8235005a03141ef8021068a490404180310bda007a00bc01b141a567ca4c80228017012400684870016002400b80012592015401d800b000a4c64273400b800201740058f3d192610e463182eb146e187c6a286c1001a0124401950e80170024005805d000200142f6800918c628dc476875b1c2e10fc0fe80512a1d005e00b802900260bfa014c13100120034010803d0189008600080090336067411a8e18802f003402e800111da005c6a2920c802f002400b943d0d02001200bc3df0012031401e800102e635149c8804508720392009c00111d90036004800b818a000e0058021000a002400181f90019000e001800111da00849648009082a104c21b802b18c6018c00b80132b160152009c021000600a40098413000a4b4c0e2402980260084001800111da1054209802b18c610dc964800900c22b5403d81c70335004e0108003000223b420a84130056318c00284cb098a00a4009402b886e000400486f31a8a324c79e80170e1208140d5802c8007000c000804d00b6014c015852080a700ac031805e809b05d4005402b8002000cac58a3711da00dc014c4e70059000e182800100424b2400284af0012000c4d28c93066e3cf4026801b2b3e115c40a8765000e002c0b282bd03f200740d584370fcd001e42694991fd2407c6d58fb68007000451b88ed0042001403285ed19260cdc79e80372a06001c001804b0672015c102802b0e1210e420582eb2a26014a003c02100ca4b2400d959f0002013479e861707b600142578009000e115c409917d0cee30ac0148c15259a1614070849522ed019600486f300e5018e00083df0039017e00092c90012017c00e4049800200b2010c001003a002415b80488027000400486f32b16004c4d2802080c334e427091490dbe451202ec001003900662ce80188097000431895031c5100860258b7c802b08947f4400d801a0054010405b802a05e202cc00d19c1015e00682ba80a700540a94051801a01c2027c01503d9012e00a83ce809300542d54045802a0fc2021c01512ad010600a83f2807f00544b3403d802a250a01dc0150f3100e600687be806f00342254035801a1132019c015137100c60068d0a805f003431c402d802a0b42015c01505a500a600a89ae801b0054006402784f61b3447c400b8016023a012c21f018900862ce92db010e495200ec2d7002b0024062800b80a2083400a8051001601e4ad7811d00421bcc9a4863507ea28dc042400b802a01a49a481dd0015005600e80790022014447195af004a009c0148255058a0424a1e811d0042289c54f811f002900a6090825500a201e48fd803d00c2015c31c81dd2a5a152439585710382018a013c02500a201e4010806f162a01e40288beb058a01cc54f8ab71632031c513402580a201e4012959700dd009600e825501ea583403c814109ce2e3c02895af004218d4476907711b50076034800a802b3bf403f82588017014c004800b002a01e47428a2724ba0074532401580a204741068015153e00749648024803b2a7c00e8079031e497416284050051009603f95b2802b014408e8026801700540058051023a0094013ca9f25920faa012c02507b601446548305003a2a7c01382c5027a00a655b8aef22d22c62013c4af003a014457e875500f2277c1119155100e1f3c54f801b2932008408e80130066556c01a82a90c7618fc13f8c2523ea01641c68a0c804b0f6c028811d0026006c03c8a9f161a277c06184c3149a102c2048afd15de2c6411196888017006c00a837300163a3c182812d2932398c03f8e71054649fc009400b804232b418294991cc6002c1a083351d0a3a844618e54802b00540128079004e014c3c080091d09009e02984351d0a10e4162801d00f22a7c55b8beb019a39c41408aef0f962c641ca8a4c802b0094010805123f6009c1628439159200546318bbf1e79009e028820d23f6047401280791592238c3c08a9f10b20b740e495b2804b003c028811d23f60fac54f401d8042001a00cc34d069210240b4401590b2113c3ee4013802a3acc789801326b23b1a009c25f06ce3cac00c80131dee3ca41308f128033004c77b83251d65004e0058f2900323c4c9b180e904ba45c47598f2b1c821724009801d00d60d3c17f8eec803b3c4c3c7808b10263b5c3ef82e30ef23bb200ccf2500123bdc0c38eb2802b002477b40058c6a0006000800508f9000600080211126001433484e9001232e400487ee800319ac0008015000a192c274820b03fa4f24010800d02d64c5400c862d092e01740048b9f102e1a3c6fe8d331575006600a80050c96000427480fd27922522000c00910ae002400280150c9613a41058021001a05ac98a84cf0cb60064257862d000213240b7801b163a009400e8305126a12ca00cc0150032192c01080090072) (q (ReplayFast.packedGroup 3 0x3c00686eb001e002c0068013000a000451b88ed00060c1425780090cee00443498037090e0054920801709960694003803f00823ebc019804308065362003c01b000e4dec2284017800228dc00680050012003c009801111da00dc0018025099900568ce943d0a32214c266401382ce0082008c00500160c142578009002e000401d40038016003c00280010012000c20481b329ba14142f685ef0031000e000802d000a1674005800300fa001416f800100120044a81805d0462102cb1a81e90abe0312008c5ed00121bcc0058001008a102c00e4003800a0b7c00882bd057e000c0008a370016003c00480130bbe) (ReplayFast.packedGroup 0 0xea)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38596 : (runProg 6 (evenMask 217) (s38596,get4 s38596 0) p38596).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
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
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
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
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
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
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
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
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4121 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4267 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5902 := (m.poolC false [24] [30, 46] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [30] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6189 := (m.poolC false [17, 29] [30] 0 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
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
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h20 h36 h48 h74 h84 h86 h88 h98 h104 h106 h108 h116 h118 h126
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u42 := (R u106 Z2136 106)
  have u112 := (R u48 Z2454 48)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u63 := Z3230
  have u127 := Z3231
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s38596 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3596,Z7244,(R u1 Z3 1)⟩,⟨(R u79 Z746 79),(R (R Z4951 u86 86) u126 126),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1519,(R Z5752 u126 126),Z1519,Z1519⟩,⟨(R u113 Z2633 113),(R Z6618 u116 116),(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨Z180,Z3823,(R (R Z7471 u104 104) u116 116),Z180⟩,⟨Z1025,(R Z5148 u36 36),Z1025,Z1025⟩,⟨(R (R (R Z1867 u98 98) u104 104) u116 116),(R Z6018 u116 116),(R (R (R Z1867 u98 98) u104 104) u116 116),(R (R (R Z1867 u98 98) u104 104) u116 116)⟩,⟨(R u113 Z2940 113),Z6817,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z349,(R (R Z4202 u20 20) u84 84),(R (R Z7713 u104 104) u108 108),Z349⟩,⟨Z1286,(R (R Z5260 u20 20) u84 84),Z1286,Z1286⟩,⟨Z2083,Z6192,Z2083,Z2083⟩,⟨(R u63 Z3140 63),(R Z6982 u98 98),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z578,(R (R Z4782 u20 20) u84 84),Z578,Z578⟩,⟨Z1400,(R Z5382 u86 86),Z1400,Z1400⟩,⟨Z2348,Z6428,Z2348,Z2348⟩,⟨Z3373,(R Z7122 u74 74),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3644,(R Z7277 u104 104),(R u65 Z31 65)⟩,⟨(R u15 Z763 15),(R Z5016 u36 36),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5780 u36 36),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u118 (R u113 Z2733 113) 118),(R (R Z6678 u108 108) u116 116),(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩⟩,⟨⟨(R u65 Z221 65),Z3866,(R Z7596 u98 98),(R u65 Z221 65)⟩,⟨Z1082,(R (R (R Z5199 u20 20) u84 84) u86 86),Z1082,Z1082⟩,⟨Z1912,(R Z6064 u98 98),Z1912,Z1912⟩,⟨(R Z2990 u42 42),(R Z6868 u104 104),(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R u88 Z396 88),(R (R Z4275 u36 36) u86 86),(R (R (R Z7751 u98 98) u104 104) u116 116),(R u88 Z396 88)⟩,⟨Z1302,(R (R Z5282 u20 20) u84 84),Z1302,Z1302⟩,⟨(R (R u106 (R (R Z2186 u74 74) u98 98) 106) u108 108),Z6230,(R (R u106 (R (R Z2186 u74 74) u98 98) 106) u108 108),(R (R u106 (R (R Z2186 u74 74) u98 98) 106) u108 108)⟩,⟨(R u63 Z3238 63),Z7012,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R (R Z617 u74 74) u108 108),Z4854,(R (R Z617 u74 74) u108 108),(R (R Z617 u74 74) u108 108)⟩,⟨Z1433,(R Z5465 u36 36),Z1433,Z1433⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6474 u108 108),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3452,(R (R (R Z7155 u74 74) u104 104) u116 116),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R (R Z87 u74 74) u98 98),Z3701,(R Z7338 u108 108),(R (R Z87 u74 74) u98 98)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z5056 u126 126),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5836 u126 126),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u63 Z2814 63),(R Z6724 u104 104),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z264,Z3978,(R Z7644 u98 98),Z264⟩,⟨(R u88 Z1165 88),(R (R (R Z5221 u20 20) u84 84) u126 126),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z1939,(R Z6108 u74 74),Z1939,Z1939⟩,⟨(R u127 Z3050 127),Z6906,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z465,(R Z4578 u36 36),(R Z7829 u104 104),Z465⟩,⟨Z1332,(R Z5314 u86 86),Z1332,Z1332⟩,⟨(R Z2236 u108 108),Z6270,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3261 127),(R Z7052 u74 74),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z669,(R Z4897 u126 126),Z669,Z669⟩,⟨Z1480,Z5572,Z1480,Z1480⟩,⟨(R u49 Z2518 49),(R Z6522 u116 116),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3505,(R Z7192 u98 98),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3758,(R Z7424 u98 98),(R u65 Z128 65)⟩,⟨(R Z914 u84 84),(R (R Z5078 u36 36) u86 86),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R Z1788 u36 36),Z5966,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R (R Z2881 u24 24) u54 54),Z6753,(R (R Z2881 u24 24) u54 54),(R (R Z2881 u24 24) u54 54)⟩⟩,⟨⟨(R Z299 u86 86),Z4100,(R Z7678 u108 108),(R Z299 u86 86)⟩,⟨Z1247,(R (R Z5239 u20 20) u84 84),Z1247,Z1247⟩,⟨Z2022,(R Z6148 u74 74),Z2022,Z2022⟩,⟨Z3088,(R Z6939 u104 104),Z3088,Z3088⟩⟩,⟨⟨(R u79 Z539 79),(R Z4752 u86 86),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1375,(R Z5354 u86 86),Z1375,Z1375⟩,⟨(R Z2319 u47 47),Z6316,(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨Z3317,(R (R Z7100 u74 74) u104 104),Z3317,Z3317⟩⟩,⟨⟨(R Z718 u74 74),(R (R Z4928 u20 20) u84 84),(R Z718 u74 74),(R Z718 u74 74)⟩,⟨Z1503,(R Z5679 u126 126),Z1503,Z1503⟩,⟨(R u49 Z2543 49),(R (R Z6558 u98 98) u116 116),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3555,Z7226,Z3555,Z3555⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3616,(R (R Z7250 u98 98) u104 104),(R u1 Z10 1)⟩,⟨(R u79 Z750 79),Z4982,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1532,(R Z5758 u36 36),Z1532,Z1532⟩,⟨(R Z2645 u116 116),(R (R Z6636 u104 104) u108 108),(R Z2645 u116 116),(R Z2645 u116 116)⟩⟩,⟨⟨Z189,Z3831,(R Z7571 u104 104),Z189⟩,⟨Z1046,(R Z5155 u36 36),Z1046,Z1046⟩,⟨Z1871,(R Z6030 u74 74),Z1871,Z1871⟩,⟨(R u113 Z2952 113),(R Z6829 u98 98),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z360,(R (R (R Z4215 u20 20) u36 36) u84 84),(R (R Z7724 u108 108) u116 116),Z360⟩,⟨Z1290,(R (R Z5266 u20 20) u84 84),Z1290,Z1290⟩,⟨(R Z2108 u42 42),Z6202,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u127 Z3165 127),(R Z6987 u108 108),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z582,(R (R Z4789 u36 36) u86 86),Z582,Z582⟩,⟨Z1407,(R Z5391 u86 86),Z1407,Z1407⟩,⟨Z2356,(R Z6440 u116 116),Z2356,Z2356⟩,⟨Z3395,(R Z7127 u74 74),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3651,(R (R Z7284 u108 108) u116 116),(R u1 Z37 1)⟩,⟨(R u48 (R u15 Z767 15) 48),Z5021,(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨Z1606,(R (R Z5787 u36 36) u126 126),Z1606,Z1606⟩,⟨(R u113 Z2745 113),(R Z6692 u116 116),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3875,(R Z7617 u104 104),(R u65 Z232 65)⟩,⟨(R (R Z1098 u24 24) u54 54),(R (R (R Z5205 u20 20) u84 84) u86 86),(R (R Z1098 u24 24) u54 54),(R (R Z1098 u24 24) u54 54)⟩,⟨Z1920,Z6078,Z1920,Z1920⟩,⟨(R u106 Z3001 106),(R Z6886 u74 74),(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨(R u1 Z415 1),Z4374,(R (R (R Z7760 u98 98) u108 108) u116 116),(R u1 Z415 1)⟩,⟨Z1306,(R (R Z5290 u20 20) u84 84),Z1306,Z1306⟩,⟨Z2191,Z6242,Z2191,Z2191⟩,⟨(R u127 Z3249 127),(R (R Z7019 u104 104) u116 116),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z630 15),(R Z4862 u36 36),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R Z1442 u84 84),Z5521,(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨(R u48 Z2471 48),(R Z6484 u116 116),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3460,(R (R Z7167 u74 74) u116 116),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3719,Z7349,(R u1 Z91 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R Z5061 u20 20) u84 84),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5874,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u127 Z2837 127),Z6730,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z272,Z3998,(R Z7651 u98 98),Z272⟩,⟨(R u88 Z1218 88),(R (R (R Z5225 u20 20) u36 36) u84 84),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R u118 Z1960 118),(R Z6122 u74 74),(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨(R u127 Z3061 127),Z6911,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z480,(R Z4706 u126 126),(R Z7850 u116 116),Z480⟩,⟨(R Z1338 u74 74),(R Z5329 u86 86),(R Z1338 u74 74),(R Z1338 u74 74)⟩,⟨Z2241,Z6278,Z2241,Z2241⟩,⟨(R u63 (R u48 Z3267 48) 63),(R (R Z7061 u74 74) u104 104),(R u63 (R u48 Z3267 48) 63),(R u63 (R u48 Z3267 48) 63)⟩⟩,⟨⟨Z689,Z4910,Z689,Z689⟩,⟨Z1490,(R Z5598 u36 36),Z1490,Z1490⟩,⟨(R u113 Z2527 113),(R Z6534 u98 98),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3524,Z7198,Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z141,Z3762,Z7433,Z141⟩,⟨Z935,Z5103,Z935,Z935⟩,⟨Z1798,Z5984,Z1798,Z1798⟩,⟨(R u118 (R u88 Z2889 88) 118),(R Z6774 u108 108),(R u118 (R u88 Z2889 88) 118),(R u118 (R u88 Z2889 88) 118)⟩⟩,⟨⟨(R u15 Z315 15),(R (R Z4122 u20 20) u84 84),Z7684,(R u15 Z315 15)⟩,⟨Z1260,(R (R Z5245 u20 20) u84 84),Z1260,Z1260⟩,⟨(R Z2028 u104 104),(R (R Z6160 u74 74) u116 116),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z3101,Z6959,Z3101,Z3101⟩⟩,⟨⟨(R u79 Z550 79),Z4765,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1382,(R Z5364 u86 86),Z1382,Z1382⟩,⟨Z2328,Z6336,Z2328,Z2328⟩,⟨Z3324,(R Z7107 u74 74),Z3324,Z3324⟩⟩,⟨⟨(R Z722 u74 74),(R (R Z4934 u20 20) u84 84),(R Z722 u74 74),(R Z722 u74 74)⟩,⟨Z1507,(R Z5711 u36 36),Z1507,Z1507⟩,⟨(R u49 Z2550 49),Z6572,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3561,(R Z7231 u104 104),Z3561,Z3561⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3620,(R Z7256 u98 98),(R u65 Z20 65)⟩,⟨(R u79 Z754 79),Z5003,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R (R Z1550 u86 86) u126 126),(R Z5763 u36 36),(R (R Z1550 u86 86) u126 126),(R (R Z1550 u86 86) u126 126)⟩,⟨(R (R Z2671 u20 20) u36 36),(R Z6654 u108 108),(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩⟩,⟨⟨(R Z193 u84 84),Z3847,Z7577,(R Z193 u84 84)⟩,⟨Z1065,(R Z5171 u126 126),Z1065,Z1065⟩,⟨Z1893,Z6038,Z1893,Z1893⟩,⟨(R u113 Z2958 113),(R Z6834 u108 108),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R Z377 u24 24),(R (R Z4234 u20 20) u84 84),(R Z7731 u116 116),(R Z377 u24 24)⟩,⟨Z1294,(R (R (R Z5271 u20 20) u36 36) u84 84),Z1294,Z1294⟩,⟨(R u106 Z2115 106),Z6210,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R Z3198 u54 54),(R Z6993 u98 98),(R Z3198 u54 54),(R Z3198 u54 54)⟩⟩,⟨⟨Z590,Z4815,Z590,Z590⟩,⟨(R Z1420 u20 20),(R (R Z5407 u86 86) u126 126),(R Z1420 u20 20),(R Z1420 u20 20)⟩,⟨(R u48 Z2363 48),(R Z6454 u98 98),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3413,(R (R Z7133 u74 74) u98 98),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3670,(R Z7291 u116 116),(R u1 Z41 1)⟩,⟨(R u79 Z787 79),Z5030,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R Z1630 u24 24),Z5802,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R (R u118 (R Z2801 u86 86) 118) u126 126),(R Z6713 u74 74),(R (R u118 (R Z2801 u86 86) 118) u126 126),(R (R u118 (R Z2801 u86 86) 118) u126 126)⟩⟩,⟨⟨(R u65 Z239 65),Z3879,Z7629,(R u65 Z239 65)⟩,⟨(R Z1150 u24 24),(R (R Z5209 u20 20) u84 84),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z1925,Z6088,Z1925,Z1925⟩,⟨(R u106 Z3011 106),(R (R Z6891 u74 74) u98 98),(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨(R u65 Z446 65),Z4482,(R (R Z7798 u104 104) u108 108),(R u65 Z446 65)⟩,⟨Z1316,(R (R (R Z5302 u20 20) u84 84) u126 126),Z1316,Z1316⟩,⟨Z2204,Z6250,Z2204,Z2204⟩,⟨(R u127 Z3253 127),(R Z7040 u74 74),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4867 u36 36) u126 126),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1446 u84 84),(R Z5541 u126 126),(R Z1446 u84 84),(R Z1446 u84 84)⟩,⟨(R u48 (R Z2478 u47 47) 48),(R Z6496 u98 98),(R u48 (R Z2478 u47 47) 48),(R u48 (R Z2478 u47 47) 48)⟩,⟨Z3467,Z7175,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3729,(R (R Z7378 u104 104) u108 108),(R u1 Z103 1)⟩,⟨(R Z885 u20 20),(R (R Z5067 u20 20) u84 84),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R (R Z1734 u36 36) u42 42),Z5930,(R (R Z1734 u36 36) u42 42),(R (R Z1734 u36 36) u42 42)⟩,⟨(R u127 Z2847 127),(R Z6737 u74 74),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z284,Z4026,(R Z7662 u108 108),Z284⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R (R Z5230 u20 20) u84 84),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨Z1978,(R Z6128 u74 74),Z1978,Z1978⟩,⟨Z3071,Z6917,Z3071,Z3071⟩⟩,⟨⟨(R Z484 u42 42),Z4740,(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1343,(R Z5335 u86 86),Z1343,Z1343⟩,⟨(R u48 Z2261 48),Z6290,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R u63 Z3271 63),(R (R Z7072 u74 74) u98 98),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z695,(R Z4920 u126 126),Z695,Z695⟩,⟨Z1494,(R Z5653 u36 36),Z1494,Z1494⟩,⟨(R u113 Z2532 113),(R (R Z6542 u98 98) u104 104),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3531,(R Z7217 u98 98),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3773,(R Z7437 u104 104),(R (R Z164 u20 20) u36 36)⟩,⟨Z960,(R Z5128 u36 36),Z960,Z960⟩,⟨Z1809,(R Z5990 u98 98),Z1809,Z1809⟩,⟨(R u49 Z2917 49),(R Z6786 u104 104),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u79 Z331 79),Z4158,(R (R Z7692 u98 98) u108 108),(R u79 Z331 79)⟩,⟨Z1265,(R (R Z5249 u20 20) u84 84),Z1265,Z1265⟩,⟨(R u48 Z2038 48),Z6172,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R Z3120 u108 108),Z6971,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4771 u20 20) u84 84),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1389,(R (R Z5372 u86 86) u126 126),Z1389,Z1389⟩,⟨Z2339,Z6404,Z2339,Z2339⟩,⟨Z3328,(R (R Z7113 u74 74) u108 108),Z3328,Z3328⟩⟩,⟨⟨(R u15 Z731 15),(R Z4939 u86 86),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1511,Z5717,Z1511,Z1511⟩,⟨(R u113 Z2576 113),(R Z6590 u116 116),(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3579,(R Z7235 u116 116),Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3637,(R Z7272 u104 104),(R u65 Z25 65)⟩,⟨(R u15 Z759 15),(R Z5011 u126 126),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5774 u36 36),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2719 49),Z6670,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u1 Z201 1),Z3860,Z7587,(R u1 Z201 1)⟩,⟨(R Z1072 u86 86),(R (R (R Z5195 u20 20) u84 84) u86 86),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z1900,Z6056,Z1900,Z1900⟩,⟨Z2978,(R (R Z6841 u98 98) u104 104),Z2978,Z2978⟩⟩,⟨⟨(R u88 Z385 88),(R Z4259 u86 86),(R (R Z7745 u98 98) u116 116),(R u88 Z385 88)⟩,⟨Z1298,(R (R (R (R Z5276 u20 20) u36 36) u84 84) u126 126),Z1298,Z1298⟩,⟨(R u106 Z2168 106),Z6218,(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R Z3203 u54 54),(R (R Z6998 u98 98) u116 116),(R Z3203 u54 54),(R Z3203 u54 54)⟩⟩,⟨⟨(R (R Z613 u74 74) u108 108),Z4836,(R (R Z613 u74 74) u108 108),(R (R Z613 u74 74) u108 108)⟩,⟨Z1426,Z5418,Z1426,Z1426⟩,⟨(R u106 Z2381 106),Z6462,(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨Z3432,(R (R Z7149 u74 74) u116 116),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3686,Z7331,(R u1 Z45 1)⟩,⟨(R Z810 u112 112),Z5044,(R Z810 u112 112),(R Z810 u112 112)⟩,⟨(R u88 Z1647 88),Z5823,(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R (R u118 (R Z2805 u86 86) 118) u126 126),Z6718,(R (R u118 (R Z2805 u86 86) 118) u126 126),(R (R u118 (R Z2805 u86 86) 118) u126 126)⟩⟩,⟨⟨Z255,Z3884,(R Z7636 u104 104),Z255⟩,⟨(R u88 Z1158 88),(R (R Z5213 u20 20) u84 84),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z1931,Z6100,Z1931,Z1931⟩,⟨(R u63 Z3025 63),(R Z6900 u74 74),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u65 Z452 65),Z4534,(R (R Z7823 u104 104) u108 108),(R u65 Z452 65)⟩,⟨Z1323,(R (R Z5310 u20 20) u84 84),Z1323,Z1323⟩,⟨(R Z2214 u47 47),Z6260,(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R u127 Z3257 127),(R Z7045 u74 74),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4881,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1470,(R (R Z5550 u36 36) u126 126),Z1470,Z1470⟩,⟨(R u49 Z2511 49),Z6512,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3495,(R Z7183 u108 108),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3737,Z7412,(R u65 Z117 65)⟩,⟨Z889,(R (R (R Z5072 u20 20) u84 84) u126 126),Z889,Z889⟩,⟨Z1765,(R Z5958 u74 74),Z1765,Z1765⟩,⟨Z2855,(R (R Z6745 u74 74) u116 116),Z2855,Z2855⟩⟩,⟨⟨(R Z294 u86 86),Z4070,(R Z7669 u104 104),(R Z294 u86 86)⟩,⟨Z1235,(R (R Z5235 u20 20) u84 84),Z1235,Z1235⟩,⟨(R Z2001 u47 47),(R Z6138 u74 74),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨Z3083,(R Z6927 u108 108),Z3083,Z3083⟩⟩,⟨⟨(R u15 Z517 15),Z4745,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1367,(R Z5350 u86 86),Z1367,Z1367⟩,⟨Z2303,Z6306,Z2303,Z2303⟩,⟨(R u127 Z3295 127),(R Z7081 u74 74),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z711,(R (R Z4924 u20 20) u84 84),Z711,Z711⟩,⟨Z1499,(R Z5663 u36 36),Z1499,Z1499⟩,⟨(R u113 Z2537 113),(R (R Z6550 u98 98) u108 108),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3540,Z7221,Z3540,Z3540⟩⟩⟩,⟨⟨⟨Z172,Z3795,Z7443,Z172⟩,⟨(R Z966 u84 84),Z5140,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1815,Z6008,Z1815,Z1815⟩,⟨(R u49 Z2927 49),(R Z6808 u98 98),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u79 Z341 79),(R (R (R Z4190 u20 20) u84 84) u86 86),(R Z7700 u108 108),(R u79 Z341 79)⟩,⟨Z1274,(R (R Z5256 u20 20) u84 84),Z1274,Z1274⟩,⟨(R u48 Z2045 48),Z6186,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3124,(R Z6977 u108 108),Z3124,Z3124⟩⟩,⟨⟨Z569,(R (R Z4776 u20 20) u84 84),Z569,Z569⟩,⟨Z1394,(R (R Z5377 u36 36) u86 86),Z1394,Z1394⟩,⟨Z2343,(R Z6412 u98 98),Z2343,Z2343⟩,⟨Z3355,(R (R Z7118 u74 74) u98 98),Z3355,Z3355⟩⟩,⟨⟨(R u79 Z742 79),(R Z4946 u86 86),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1515,(R Z5731 u126 126),Z1515,Z1515⟩,⟨(R u49 Z2598 49),(R Z6604 u104 104),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3591,Z7240,Z3591,Z3591⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3613,(R Z7245 u116 116),(R u1 Z5 1)⟩,⟨(R u79 Z747 79),Z4955,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1520,(R Z5753 u36 36),Z1520,Z1520⟩,⟨(R u113 Z2634 113),(R Z6620 u116 116),(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨Z182,Z3826,(R (R Z7480 u108 108) u116 116),Z182⟩,⟨Z1026,(R Z5151 u36 36),Z1026,Z1026⟩,⟨(R (R (R Z1868 u98 98) u108 108) u116 116),(R Z6020 u116 116),(R (R (R Z1868 u98 98) u108 108) u116 116),(R (R (R Z1868 u98 98) u108 108) u116 116)⟩,⟨(R u113 Z2943 113),Z6818,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z353,(R (R Z4206 u20 20) u84 84),(R Z7714 u104 104),Z353⟩,⟨Z1287,(R (R Z5262 u20 20) u84 84),Z1287,Z1287⟩,⟨Z2095,(R Z6194 u98 98),Z2095,Z2095⟩,⟨(R u127 Z3162 127),Z6983,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z579,(R (R (R Z4783 u20 20) u84 84) u126 126),Z579,Z579⟩,⟨Z1401,(R Z5387 u86 86),Z1401,Z1401⟩,⟨(R u48 Z2350 48),(R Z6430 u108 108),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3378,(R (R Z7123 u74 74) u108 108),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3645,(R Z7278 u108 108),(R u65 Z34 65)⟩,⟨(R u15 Z764 15),(R Z5018 u36 36),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5781 u36 36),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2739 113),(R (R Z6680 u108 108) u116 116),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3868,Z7604,(R u65 Z225 65)⟩,⟨Z1084,(R (R (R Z5200 u20 20) u84 84) u86 86),Z1084,Z1084⟩,⟨Z1913,Z6068,Z1913,Z1913⟩,⟨(R Z2991 u42 42),Z6873,(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R Z401 u104 104),(R Z4282 u86 86),(R (R Z7753 u98 98) u104 104),(R Z401 u104 104)⟩,⟨Z1303,(R (R Z5283 u20 20) u84 84),Z1303,Z1303⟩,⟨(R u106 (R (R Z2187 u74 74) u98 98) 106),Z6232,(R u106 (R (R Z2187 u74 74) u98 98) 106),(R u106 (R (R Z2187 u74 74) u98 98) 106)⟩,⟨(R u63 Z3241 63),(R Z7013 u116 116),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z618,Z4857,Z618,Z618⟩,⟨Z1436,(R Z5471 u36 36),Z1436,Z1436⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6476 u108 108),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3455,(R (R Z7157 u74 74) u104 104),Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z88,Z3703,(R Z7340 u116 116),Z88⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R (R Z5057 u20 20) u84 84) u86 86),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5855,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u63 Z2815 63),(R Z6726 u108 108),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z267,(R (R Z3982 u20 20) u84 84),(R (R Z7645 u98 98) u104 104),Z267⟩,⟨Z1181,(R (R Z5222 u20 20) u84 84),Z1181,Z1181⟩,⟨Z1942,(R Z6112 u74 74),Z1942,Z1942⟩,⟨(R u127 Z3051 127),(R Z6907 u98 98),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z470,Z4597,(R (R Z7831 u104 104) u116 116),Z470⟩,⟨(R Z1335 u74 74),(R Z5315 u86 86),(R Z1335 u74 74),(R Z1335 u74 74)⟩,⟨(R Z2237 u108 108),Z6272,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3263 127),(R Z7056 u74 74),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z671,Z4901,Z671,Z671⟩,⟨Z1481,Z5578,Z1481,Z1481⟩,⟨(R u49 Z2524 49),(R Z6524 u116 116),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3506,(R Z7195 u104 104),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3759,(R Z7427 u104 104),(R u65 Z129 65)⟩,⟨(R Z915 u86 86),(R Z5080 u86 86),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨(R Z1789 u36 36),Z5968,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R (R Z2882 u24 24) u54 54),(R Z6757 u104 104),(R (R Z2882 u24 24) u54 54),(R (R Z2882 u24 24) u54 54)⟩⟩,⟨⟨Z300,Z4114,(R (R Z7679 u108 108) u116 116),Z300⟩,⟨Z1256,(R (R Z5241 u20 20) u84 84),Z1256,Z1256⟩,⟨(R Z2024 u104 104),(R (R Z6150 u74 74) u108 108),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z3091,(R Z6941 u108 108),Z3091,Z3091⟩⟩,⟨⟨(R u79 Z543 79),Z4757,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1376,(R Z5361 u86 86),Z1376,Z1376⟩,⟨(R Z2321 u47 47),(R Z6322 u104 104),(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨Z3318,(R (R Z7102 u74 74) u108 108),Z3318,Z3318⟩⟩,⟨⟨(R Z719 u74 74),(R (R Z4929 u20 20) u84 84),(R Z719 u74 74),(R Z719 u74 74)⟩,⟨Z1504,(R Z5701 u126 126),Z1504,Z1504⟩,⟨(R u49 Z2544 49),(R (R Z6560 u98 98) u116 116),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3557,Z7227,Z3557,Z3557⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3617,(R (R Z7252 u98 98) u108 108),(R u1 Z12 1)⟩,⟨(R u79 Z751 79),Z4991,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1538,(R Z5759 u36 36),Z1538,Z1538⟩,⟨(R Z2668 u36 36),(R Z6640 u104 104),(R Z2668 u36 36),(R Z2668 u36 36)⟩⟩,⟨⟨(R Z190 u84 84),Z3832,(R Z7573 u108 108),(R Z190 u84 84)⟩,⟨Z1048,(R (R Z5156 u36 36) u126 126),Z1048,Z1048⟩,⟨Z1873,(R Z6032 u74 74),Z1873,Z1873⟩,⟨(R u113 Z2953 113),Z6830,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z366,(R (R (R Z4216 u20 20) u36 36) u84 84),(R Z7726 u108 108),Z366⟩,⟨Z1291,(R (R (R Z5267 u20 20) u84 84) u126 126),Z1291,Z1291⟩,⟨(R u106 Z2110 106),Z6204,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u127 Z3166 127),Z6988,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z585,(R Z4790 u86 86),Z585,Z585⟩,⟨Z1410,(R Z5394 u86 86),Z1410,Z1410⟩,⟨Z2357,Z6446,Z2357,Z2357⟩,⟨Z3397,(R (R Z7129 u74 74) u98 98),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3661,(R Z7286 u108 108),(R u1 Z38 1)⟩,⟨(R u48 (R u15 Z768 15) 48),Z5023,(R u48 (R u15 Z768 15) 48),(R u48 (R u15 Z768 15) 48)⟩,⟨(R Z1627 u24 24),(R (R Z5788 u36 36) u126 126),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u118 Z2782 118),Z6700,(R u118 Z2782 118),(R u118 Z2782 118)⟩⟩,⟨⟨(R u65 Z233 65),Z3876,(R (R Z7624 u108 108) u116 116),(R u65 Z233 65)⟩,⟨(R (R Z1100 u24 24) u54 54),(R (R (R Z5206 u20 20) u84 84) u86 86),(R (R Z1100 u24 24) u54 54),(R (R Z1100 u24 24) u54 54)⟩,⟨Z1922,Z6080,Z1922,Z1922⟩,⟨(R u106 Z3005 106),(R Z6888 u74 74),(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R u1 Z423 1),Z4390,(R (R Z7762 u98 98) u108 108),(R u1 Z423 1)⟩,⟨Z1307,(R (R (R Z5291 u20 20) u84 84) u126 126),Z1307,Z1307⟩,⟨Z2193,Z6244,Z2193,Z2193⟩,⟨(R u127 Z3250 127),(R Z7021 u104 104),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z631 15),(R Z4863 u36 36),(R u15 Z631 15),(R u15 Z631 15)⟩,⟨Z1443,(R Z5531 u126 126),Z1443,Z1443⟩,⟨(R u48 Z2472 48),Z6490,(R u48 Z2472 48),(R u48 Z2472 48)⟩,⟨Z3462,(R Z7169 u74 74),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3722,Z7352,(R u1 Z92 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R Z5062 u20 20) u84 84),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5890,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u127 Z2840 127),(R Z6732 u74 74),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z275,Z4002,(R Z7653 u104 104),Z275⟩,⟨(R u88 Z1228 88),(R (R Z5226 u20 20) u84 84),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R u118 Z1970 118),(R Z6124 u74 74),(R u118 Z1970 118),(R u118 Z1970 118)⟩,⟨(R u127 Z3062 127),(R Z6912 u108 108),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R Z481 u42 42),(R (R Z4734 u20 20) u84 84),(R Z481 u42 42),(R Z481 u42 42)⟩,⟨(R Z1339 u74 74),(R (R Z5330 u36 36) u86 86),(R Z1339 u74 74),(R Z1339 u74 74)⟩,⟨(R u48 Z2248 48),Z6280,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R u63 Z3268 63),(R Z7067 u74 74),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z690,(R Z4911 u36 36),Z690,Z690⟩,⟨Z1491,Z5599,Z1491,Z1491⟩,⟨(R u113 Z2529 113),(R Z6536 u98 98),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3525,(R Z7199 u116 116),Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z146,Z3763,(R Z7434 u98 98),Z146⟩,⟨(R Z939 u20 20),Z5104,(R Z939 u20 20),(R Z939 u20 20)⟩,⟨Z1799,Z5985,Z1799,Z1799⟩,⟨(R u118 (R u88 Z2900 88) 118),Z6780,(R u118 (R u88 Z2900 88) 118),(R u118 (R u88 Z2900 88) 118)⟩⟩,⟨⟨(R u15 Z318 15),(R Z4126 u86 86),(R Z7686 u116 116),(R u15 Z318 15)⟩,⟨Z1261,(R (R (R Z5246 u20 20) u84 84) u126 126),Z1261,Z1261⟩,⟨Z2029,(R Z6166 u74 74),Z2029,Z2029⟩,⟨Z3110,Z6960,Z3110,Z3110⟩⟩,⟨⟨(R u79 Z551 79),(R Z4767 u126 126),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1383,(R Z5365 u86 86),Z1383,Z1383⟩,⟨Z2330,(R Z6338 u116 116),Z2330,Z2330⟩,⟨Z3325,(R (R Z7108 u74 74) u98 98),Z3325,Z3325⟩⟩,⟨⟨(R Z723 u74 74),(R (R Z4935 u20 20) u84 84),(R Z723 u74 74),(R Z723 u74 74)⟩,⟨Z1508,(R Z5714 u36 36),Z1508,Z1508⟩,⟨(R u49 Z2551 49),Z6580,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3572,Z7232,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3632,(R Z7258 u104 104),(R u65 Z21 65)⟩,⟨(R u79 Z755 79),Z5004,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R (R Z1551 u86 86) u126 126),(R Z5765 u36 36),(R (R Z1551 u86 86) u126 126),(R (R Z1551 u86 86) u126 126)⟩,⟨(R (R Z2672 u20 20) u36 36),(R Z6656 u108 108),(R (R Z2672 u20 20) u36 36),(R (R Z2672 u20 20) u36 36)⟩⟩,⟨⟨Z194,Z3848,(R Z7581 u104 104),Z194⟩,⟨Z1069,Z5178,Z1069,Z1069⟩,⟨Z1894,Z6040,Z1894,Z1894⟩,⟨Z2965,Z6835,Z2965,Z2965⟩⟩,⟨⟨(R Z378 u24 24),(R (R Z4242 u20 20) u84 84),(R (R Z7741 u98 98) u104 104),(R Z378 u24 24)⟩,⟨Z1295,(R (R (R Z5272 u20 20) u36 36) u84 84),Z1295,Z1295⟩,⟨(R u106 Z2116 106),Z6212,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R Z3199 u54 54),(R (R Z6994 u98 98) u104 104),(R Z3199 u54 54),(R Z3199 u54 54)⟩⟩,⟨⟨Z599,Z4818,Z599,Z599⟩,⟨Z1421,(R (R Z5411 u86 86) u126 126),Z1421,Z1421⟩,⟨(R u48 Z2364 48),(R Z6456 u98 98),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3417,(R (R (R Z7134 u74 74) u98 98) u116 116),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3680,Z7295,(R u1 Z42 1)⟩,⟨(R u79 Z789 79),Z5033,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R Z1631 u24 24),Z5804,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u118 (R Z2802 u86 86) 118),Z6714,(R u118 (R Z2802 u86 86) 118),(R u118 (R Z2802 u86 86) 118)⟩⟩,⟨⟨Z244,Z3880,(R Z7631 u116 116),Z244⟩,⟨(R Z1153 u24 24),(R (R Z5210 u20 20) u84 84),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z1926,(R Z6090 u116 116),Z1926,Z1926⟩,⟨(R Z3013 u126 126),(R (R Z6894 u74 74) u104 104),(R Z3013 u126 126),(R Z3013 u126 126)⟩⟩,⟨⟨(R u65 Z447 65),Z4494,(R Z7799 u104 104),(R u65 Z447 65)⟩,⟨Z1318,(R (R Z5304 u20 20) u84 84),Z1318,Z1318⟩,⟨(R Z2210 u47 47),Z6252,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u127 Z3254 127),(R Z7041 u74 74),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z647 79),Z4870,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1447,(R Z5543 u36 36),Z1447,Z1447⟩,⟨(R u48 (R Z2479 u47 47) 48),Z6498,(R u48 (R Z2479 u47 47) 48),(R u48 (R Z2479 u47 47) 48)⟩,⟨Z3488,Z7176,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3730,(R Z7388 u108 108),(R u1 Z104 1)⟩,⟨(R Z886 u20 20),(R (R Z5068 u20 20) u84 84),(R Z886 u20 20),(R Z886 u20 20)⟩,⟨(R Z1735 u36 36),(R Z5934 u108 108),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u127 Z2849 127),(R (R Z6738 u74 74) u98 98),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z286,Z4030,(R Z7664 u116 116),Z286⟩,⟨(R u88 (R Z1232 u86 86) 88),(R (R Z5232 u20 20) u84 84),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨Z1980,(R (R Z6130 u74 74) u98 98),Z1980,Z1980⟩,⟨Z3073,Z6920,Z3073,Z3073⟩⟩,⟨⟨(R Z485 u42 42),(R Z4741 u36 36),(R Z485 u42 42),(R Z485 u42 42)⟩,⟨Z1361,(R Z5337 u86 86),Z1361,Z1361⟩,⟨(R (R Z2266 u36 36) u42 42),Z6292,(R (R Z2266 u36 36) u42 42),(R (R Z2266 u36 36) u42 42)⟩,⟨(R u63 (R u48 Z3272 48) 63),(R (R Z7075 u74 74) u104 104),(R u63 (R u48 Z3272 48) 63),(R u63 (R u48 Z3272 48) 63)⟩⟩,⟨⟨Z705,(R (R (R Z4921 u20 20) u84 84) u86 86),Z705,Z705⟩,⟨Z1495,Z5654,Z1495,Z1495⟩,⟨(R u113 Z2533 113),(R (R Z6544 u98 98) u104 104),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3533,Z7218,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z3774,(R Z7439 u108 108),(R (R Z165 u20 20) u36 36)⟩,⟨Z961,Z5136,Z961,Z961⟩,⟨Z1812,(R Z5992 u98 98),Z1812,Z1812⟩,⟨(R u49 Z2920 49),(R Z6788 u108 108),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u79 Z334 79),Z4170,(R Z7693 u98 98),(R u79 Z334 79)⟩,⟨Z1267,(R (R Z5250 u20 20) u84 84),Z1267,Z1267⟩,⟨(R u48 Z2039 48),Z6174,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R (R Z3121 u108 108) u116 116),(R Z6972 u98 98),(R (R Z3121 u108 108) u116 116),(R (R Z3121 u108 108) u116 116)⟩⟩,⟨⟨Z562,(R (R Z4772 u20 20) u84 84),Z562,Z562⟩,⟨Z1390,(R (R Z5373 u36 36) u86 86),Z1390,Z1390⟩,⟨Z2340,Z6406,Z2340,Z2340⟩,⟨Z3335,(R Z7114 u74 74),Z3335,Z3335⟩⟩,⟨⟨(R u15 Z732 15),(R Z4940 u86 86),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1512,Z5723,Z1512,Z1512⟩,⟨Z2594,(R Z6592 u116 116),Z2594,Z2594⟩,⟨Z3582,Z7237,Z3582,Z3582⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3639,(R (R Z7273 u104 104) u108 108),(R u65 Z26 65)⟩,⟨(R u15 Z760 15),(R Z5012 u36 36),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5776 u36 36),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u118 (R u113 Z2727 113) 118),Z6672,(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩⟩,⟨⟨(R u1 Z206 1),Z3861,(R (R Z7590 u98 98) u104 104),(R u1 Z206 1)⟩,⟨(R Z1074 u86 86),(R (R (R Z5196 u20 20) u84 84) u86 86),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z1901,Z6058,Z1901,Z1901⟩,⟨Z2980,(R (R Z6843 u98 98) u108 108),Z2980,Z2980⟩⟩,⟨⟨Z390,(R Z4266 u86 86),(R (R Z7748 u98 98) u104 104),Z390⟩,⟨Z1299,(R (R Z5277 u20 20) u84 84),Z1299,Z1299⟩,⟨(R (R u106 (R Z2183 u98 98) 106) u108 108),Z6220,(R (R u106 (R Z2183 u98 98) 106) u108 108),(R (R u106 (R Z2183 u98 98) 106) u108 108)⟩,⟨(R u63 Z3232 63),(R Z7002 u104 104),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R (R Z614 u74 74) u108 108),(R Z4849 u36 36),(R (R Z614 u74 74) u108 108),(R (R Z614 u74 74) u108 108)⟩,⟨Z1427,Z5432,Z1427,Z1427⟩,⟨Z2383,(R Z6466 u104 104),Z2383,Z2383⟩,⟨Z3434,(R Z7151 u74 74),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3690,Z7332,(R u65 Z62 65)⟩,⟨Z811,(R Z5046 u126 126),Z811,Z811⟩,⟨(R u88 Z1649 88),Z5825,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨Z2806,Z6719,Z2806,Z2806⟩⟩,⟨⟨Z261,Z3885,(R Z7638 u108 108),Z261⟩,⟨(R u88 Z1159 88),(R (R Z5214 u20 20) u84 84),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z1933,(R Z6102 u74 74),Z1933,Z1933⟩,⟨(R u63 Z3037 63),Z6901,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R Z455 u74 74),Z4542,(R (R (R Z7824 u104 104) u108 108) u116 116),(R Z455 u74 74)⟩,⟨Z1325,(R (R (R Z5311 u20 20) u84 84) u126 126),Z1325,Z1325⟩,⟨Z2229,Z6264,Z2229,Z2229⟩,⟨(R u127 Z3258 127),(R (R Z7046 u74 74) u104 104),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4882 u126 126),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1471,(R Z5558 u126 126),Z1471,Z1471⟩,⟨(R u49 Z2514 49),(R Z6514 u108 108),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3496,Z7189,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3739,(R Z7416 u104 104),(R u65 Z118 65)⟩,⟨(R (R Z911 u84 84) u86 86),(R Z5074 u86 86),(R (R Z911 u84 84) u86 86),(R (R Z911 u84 84) u86 86)⟩,⟨Z1782,(R Z5960 u74 74),Z1782,Z1782⟩,⟨Z2859,(R Z6747 u74 74),Z2859,Z2859⟩⟩,⟨⟨(R Z296 u86 86),Z4078,(R (R Z7670 u104 104) u116 116),(R Z296 u86 86)⟩,⟨Z1236,(R (R Z5236 u20 20) u84 84),Z1236,Z1236⟩,⟨(R Z2002 u47 47),(R Z6140 u74 74),(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨Z3085,Z6933,Z3085,Z3085⟩⟩,⟨⟨(R u15 Z518 15),Z4748,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1369,(R (R Z5351 u86 86) u126 126),Z1369,Z1369⟩,⟨Z2313,Z6308,Z2313,Z2313⟩,⟨(R u127 Z3297 127),(R Z7095 u74 74),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨Z712,(R (R Z4925 u20 20) u84 84),Z712,Z712⟩,⟨Z1500,(R Z5664 u36 36),Z1500,Z1500⟩,⟨(R u113 Z2538 113),(R (R Z6552 u98 98) u108 108),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3542,(R Z7222 u108 108),Z3542,Z3542⟩⟩⟩,⟨⟨⟨Z174,Z3797,(R (R Z7446 u98 98) u104 104),Z174⟩,⟨(R Z967 u84 84),Z5142,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1817,(R Z6010 u108 108),Z1817,Z1817⟩,⟨(R u49 Z2929 49),(R Z6811 u104 104),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u79 Z343 79),(R (R (R Z4191 u20 20) u84 84) u86 86),(R Z7705 u104 104),(R u79 Z343 79)⟩,⟨Z1282,(R (R (R Z5257 u20 20) u84 84) u126 126),Z1282,Z1282⟩,⟨Z2046,Z6188,Z2046,Z2046⟩,⟨(R u63 Z3127 63),Z6978,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z574,(R (R Z4778 u20 20) u84 84),Z574,Z574⟩,⟨Z1395,(R (R Z5379 u36 36) u86 86),Z1395,Z1395⟩,⟨Z2344,Z6416,Z2344,Z2344⟩,⟨Z3357,(R Z7119 u74 74),Z3357,Z3357⟩⟩,⟨⟨(R u79 Z743 79),(R Z4947 u86 86),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1516,Z5741,Z1516,Z1516⟩,⟨(R u49 Z2608 49),(R Z6610 u108 108),(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3593,(R Z7241 u104 104),Z3593,Z3593⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3614,Z7247,(R u1 Z8 1)⟩,⟨(R u79 Z748 79),Z4970,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1527,(R Z5755 u36 36),Z1527,Z1527⟩,⟨(R u113 Z2635 113),Z6628,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨Z185,Z3829,Z7567,Z185⟩,⟨Z1027,(R Z5152 u36 36),Z1027,Z1027⟩,⟨(R (R (R Z1869 u104 104) u108 108) u116 116),Z6026,(R (R (R Z1869 u104 104) u108 108) u116 116),(R (R (R Z1869 u104 104) u108 108) u116 116)⟩,⟨(R u113 Z2946 113),(R Z6822 u104 104),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z354,(R (R Z4210 u20 20) u84 84),(R (R Z7715 u104 104) u116 116),Z354⟩,⟨Z1288,(R (R Z5263 u20 20) u84 84),Z1288,Z1288⟩,⟨(R Z2105 u42 42),(R Z6196 u98 98),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u127 Z3163 127),Z6984,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z580,(R Z4785 u86 86),Z580,Z580⟩,⟨Z1404,(R Z5388 u86 86),Z1404,Z1404⟩,⟨(R u48 Z2351 48),(R Z6432 u108 108),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3380,(R Z7124 u74 74),Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z35,Z3647,(R Z7280 u116 116),Z35⟩,⟨(R u48 (R u15 Z765 15) 48),(R Z5019 u36 36),(R u48 (R u15 Z765 15) 48),(R u48 (R u15 Z765 15) 48)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5782 u36 36) u126 126),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2743 113),(R Z6686 u108 108),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3873,Z7611,(R u65 Z226 65)⟩,⟨Z1093,(R (R (R Z5202 u20 20) u84 84) u86 86),Z1093,Z1093⟩,⟨Z1918,Z6070,Z1918,Z1918⟩,⟨(R u106 Z2994 106),(R (R Z6875 u108 108) u116 116),(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨Z406,(R Z4294 u86 86),(R (R Z7754 u98 98) u108 108),Z406⟩,⟨Z1304,(R (R (R Z5284 u20 20) u84 84) u126 126),Z1304,Z1304⟩,⟨(R (R u106 (R (R Z2188 u74 74) u98 98) 106) u108 108),Z6234,(R (R u106 (R (R Z2188 u74 74) u98 98) 106) u108 108),(R (R u106 (R (R Z2188 u74 74) u98 98) 106) u108 108)⟩,⟨(R u63 (R Z3247 u47 47) 63),(R (R Z7017 u104 104) u108 108),(R u63 (R Z3247 u47 47) 63),(R u63 (R Z3247 u47 47) 63)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4859 u36 36),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1439,Z5509,Z1439,Z1439⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6480,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3456,(R (R (R Z7164 u74 74) u108 108) u116 116),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3706,Z7342,(R u1 Z89 1)⟩,⟨(R u113 (R u65 Z847 65) 113),(R (R Z5058 u20 20) u84 84),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5862 u126 126),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u63 Z2826 63),Z6727,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z269,(R Z3986 u86 86),(R (R Z7647 u98 98) u108 108),Z269⟩,⟨(R u88 Z1216 88),(R (R Z5223 u20 20) u84 84),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨(R u118 Z1958 118),(R Z6118 u74 74),(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨(R u127 Z3056 127),Z6909,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z471,(R Z4646 u126 126),(R (R Z7843 u108 108) u116 116),Z471⟩,⟨Z1336,(R Z5327 u86 86),Z1336,Z1336⟩,⟨(R Z2238 u108 108),(R Z6274 u108 108),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u63 Z3265 63),(R Z7057 u74 74),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z676,(R Z4902 u126 126),Z676,Z676⟩,⟨Z1482,Z5587,Z1482,Z1482⟩,⟨(R u113 Z2525 113),Z6530,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3517,Z7196,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3760,(R Z7429 u108 108),(R u65 Z130 65)⟩,⟨Z917,(R Z5086 u86 86),Z917,Z917⟩,⟨Z1796,Z5970,Z1796,Z1796⟩,⟨(R (R Z2883 u24 24) u54 54),(R Z6759 u108 108),(R (R Z2883 u24 24) u54 54),(R (R Z2883 u24 24) u54 54)⟩⟩,⟨⟨(R u15 Z308 15),Z4116,(R Z7681 u108 108),(R u15 Z308 15)⟩,⟨Z1257,(R (R Z5242 u20 20) u84 84),Z1257,Z1257⟩,⟨(R Z2025 u104 104),(R (R Z6152 u74 74) u108 108),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z3094,Z6942,Z3094,Z3094⟩⟩,⟨⟨(R u79 Z544 79),(R Z4758 u36 36),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1377,(R (R Z5362 u86 86) u126 126),Z1377,Z1377⟩,⟨Z2326,(R Z6330 u108 108),Z2326,Z2326⟩,⟨Z3320,(R (R Z7104 u74 74) u116 116),Z3320,Z3320⟩⟩,⟨⟨(R Z720 u74 74),(R (R Z4931 u20 20) u84 84),(R Z720 u74 74),(R Z720 u74 74)⟩,⟨Z1505,(R Z5708 u36 36),Z1505,Z1505⟩,⟨(R u49 Z2545 49),(R Z6566 u98 98),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3559,(R Z7228 u98 98),Z3559,Z3559⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3618,(R Z7253 u98 98),(R u1 Z18 1)⟩,⟨(R u79 Z752 79),(R Z5001 u126 126),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1547 u86 86),(R (R Z5760 u36 36) u126 126),(R Z1547 u86 86),(R Z1547 u86 86)⟩,⟨(R Z2669 u20 20),(R (R Z6642 u104 104) u116 116),(R Z2669 u20 20),(R Z2669 u20 20)⟩⟩,⟨⟨(R Z191 u84 84),Z3842,Z7574,(R Z191 u84 84)⟩,⟨Z1049,Z5166,Z1049,Z1049⟩,⟨Z1885,Z6034,Z1885,Z1885⟩,⟨(R u113 Z2955 113),Z6831,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R Z374 u24 24),(R (R Z4222 u20 20) u84 84),(R Z7727 u116 116),(R Z374 u24 24)⟩,⟨Z1292,(R (R (R Z5268 u20 20) u36 36) u84 84),Z1292,Z1292⟩,⟨(R u106 Z2112 106),(R Z6206 u104 104),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R Z3175 u126 126),(R Z6989 u116 116),(R Z3175 u126 126),(R Z3175 u126 126)⟩⟩,⟨⟨Z587,(R Z4791 u86 86),Z587,Z587⟩,⟨Z1413,(R (R Z5396 u86 86) u126 126),Z1413,Z1413⟩,⟨Z2358,Z6448,Z2358,Z2358⟩,⟨Z3399,(R (R (R Z7130 u74 74) u98 98) u104 104),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3663,(R Z7287 u116 116),(R u1 Z39 1)⟩,⟨(R u79 Z785 79),Z5026,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R Z1628 u24 24),Z5790,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u118 Z2791 118),(R Z6706 u116 116),(R u118 Z2791 118),(R u118 Z2791 118)⟩⟩,⟨⟨(R u65 Z237 65),Z3877,(R Z7626 u108 108),(R u65 Z237 65)⟩,⟨(R (R Z1102 u24 24) u54 54),(R (R (R (R Z5207 u20 20) u84 84) u86 86) u126 126),(R (R Z1102 u24 24) u54 54),(R (R Z1102 u24 24) u54 54)⟩,⟨Z1923,(R Z6082 u108 108),Z1923,Z1923⟩,⟨Z3006,(R Z6889 u74 74),Z3006,Z3006⟩⟩,⟨⟨(R u1 Z424 1),(R Z4418 u126 126),(R (R Z7767 u98 98) u116 116),(R u1 Z424 1)⟩,⟨Z1308,(R (R Z5300 u20 20) u84 84),Z1308,Z1308⟩,⟨Z2197,Z6246,Z2197,Z2197⟩,⟨(R u127 Z3251 127),(R (R Z7028 u108 108) u116 116),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4865 u36 36),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1444 u84 84),(R Z5532 u36 36),(R Z1444 u84 84),(R Z1444 u84 84)⟩,⟨(R u48 (R Z2476 u47 47) 48),Z6492,(R u48 (R Z2476 u47 47) 48),(R u48 (R Z2476 u47 47) 48)⟩,⟨Z3464,(R (R Z7171 u74 74) u116 116),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3724,(R (R Z7357 u98 98) u108 108),(R u1 Z100 1)⟩,⟨Z864,(R (R (R Z5063 u20 20) u36 36) u84 84),Z864,Z864⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5902,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u127 Z2841 127),(R Z6733 u74 74),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z277,Z4006,(R Z7657 u116 116),Z277⟩,⟨(R u88 (R (R Z1229 u84 84) u86 86) 88),(R (R Z5227 u20 20) u84 84),(R u88 (R (R Z1229 u84 84) u86 86) 88),(R u88 (R (R Z1229 u84 84) u86 86) 88)⟩,⟨(R (R Z1972 u98 98) u104 104),(R Z6125 u74 74),(R (R Z1972 u98 98) u104 104),(R (R Z1972 u98 98) u104 104)⟩,⟨(R u127 Z3063 127),Z6913,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R Z482 u42 42),Z4737,(R Z482 u42 42),(R Z482 u42 42)⟩,⟨(R Z1340 u74 74),(R Z5332 u86 86),(R Z1340 u74 74),(R Z1340 u74 74)⟩,⟨(R u48 Z2249 48),(R Z6282 u116 116),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R u63 Z3269 63),(R Z7070 u74 74),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z691,Z4916,Z691,Z691⟩,⟨Z1492,(R Z5611 u36 36),Z1492,Z1492⟩,⟨(R u113 Z2530 113),(R Z6538 u98 98),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3527,Z7215,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3764,Z7435,(R Z162 u20 20)⟩,⟨(R Z940 u20 20),(R Z5114 u126 126),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1800,Z5986,Z1800,Z1800⟩,⟨Z2912,Z6782,Z2912,Z2912⟩⟩,⟨⟨(R u15 Z320 15),Z4142,(R Z7689 u98 98),(R u15 Z320 15)⟩,⟨Z1262,(R (R Z5247 u20 20) u84 84),Z1262,Z1262⟩,⟨(R u48 Z2032 48),(R Z6168 u74 74),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R (R Z3118 u108 108) u116 116),(R Z6964 u104 104),(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩⟩,⟨⟨(R u79 Z555 79),(R (R (R Z4768 u20 20) u84 84) u86 86),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1387,(R Z5368 u86 86),Z1387,Z1387⟩,⟨Z2331,(R Z6340 u116 116),Z2331,Z2331⟩,⟨Z3326,(R Z7110 u74 74),Z3326,Z3326⟩⟩,⟨⟨(R u15 Z726 15),(R (R (R Z4936 u20 20) u84 84) u126 126),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1509,(R Z5715 u36 36),Z1509,Z1509⟩,⟨(R u118 (R u113 Z2572 113) 118),(R Z6584 u108 108),(R u118 (R u113 Z2572 113) 118),(R u118 (R u113 Z2572 113) 118)⟩,⟨Z3575,(R Z7233 u108 108),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3633,(R Z7265 u104 104),(R u65 Z22 65)⟩,⟨(R u79 Z757 79),Z5006,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R (R Z1552 u86 86) u126 126),(R Z5766 u36 36),(R (R Z1552 u86 86) u126 126),(R (R Z1552 u86 86) u126 126)⟩,⟨(R (R Z2673 u20 20) u36 36),Z6660,(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩⟩,⟨⟨(R u1 Z199 1),Z3854,Z7584,(R u1 Z199 1)⟩,⟨(R Z1070 u86 86),(R (R (R Z5193 u20 20) u84 84) u86 86),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1896,Z6052,Z1896,Z1896⟩,⟨Z2966,(R Z6836 u116 116),Z2966,Z2966⟩⟩,⟨⟨(R Z379 u24 24),(R (R Z4246 u20 20) u84 84),(R (R Z7743 u98 98) u108 108),(R Z379 u24 24)⟩,⟨Z1296,(R (R (R Z5274 u20 20) u36 36) u84 84),Z1296,Z1296⟩,⟨Z2125,(R Z6214 u108 108),Z2125,Z2125⟩,⟨Z3200,(R (R Z6996 u98 98) u108 108),Z3200,Z3200⟩⟩,⟨⟨Z608,Z4823,Z608,Z608⟩,⟨Z1423,(R Z5415 u86 86),Z1423,Z1423⟩,⟨Z2368,Z6458,Z2368,Z2368⟩,⟨Z3418,(R (R Z7136 u74 74) u98 98),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3682,Z7296,(R u1 Z43 1)⟩,⟨(R u79 Z790 79),Z5034,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R u88 Z1643 88),Z5805,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R (R u118 (R Z2803 u86 86) 118) u126 126),Z6715,(R (R u118 (R Z2803 u86 86) 118) u126 126),(R (R u118 (R Z2803 u86 86) 118) u126 126)⟩⟩,⟨⟨Z247,Z3881,(R Z7633 u98 98),Z247⟩,⟨(R Z1154 u24 24),(R (R Z5211 u20 20) u84 84),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z1928,(R Z6092 u116 116),Z1928,Z1928⟩,⟨Z3018,(R (R Z6896 u74 74) u108 108),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z449 65),(R Z4510 u126 126),(R (R Z7800 u104 104) u116 116),(R u65 Z449 65)⟩,⟨Z1319,(R (R Z5305 u20 20) u84 84),Z1319,Z1319⟩,⟨(R Z2211 u47 47),(R Z6254 u98 98),(R Z2211 u47 47),(R Z2211 u47 47)⟩,⟨(R u127 Z3255 127),(R Z7042 u74 74),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4874,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1452,(R Z5545 u36 36),Z1452,Z1452⟩,⟨(R u49 Z2509 49),Z6500,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3489,Z7177,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3733,(R (R Z7389 u108 108) u116 116),(R u65 Z115 65)⟩,⟨(R Z887 u20 20),(R (R Z5070 u20 20) u84 84),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R (R Z1736 u36 36) u42 42),(R Z5942 u116 116),(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R u127 Z2850 127),(R (R Z6741 u74 74) u104 104),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z288,(R Z4046 u126 126),Z7666,Z288⟩,⟨(R u88 (R Z1233 u84 84) 88),(R (R Z5233 u20 20) u84 84),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z1983,(R (R Z6132 u74 74) u98 98),Z1983,Z1983⟩,⟨Z3079,Z6921,Z3079,Z3079⟩⟩,⟨⟨Z512,Z4742,Z512,Z512⟩,⟨Z1364,(R (R Z5339 u86 86) u126 126),Z1364,Z1364⟩,⟨Z2295,Z6298,Z2295,Z2295⟩,⟨(R u63 Z3273 63),(R (R Z7077 u74 74) u108 108),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z706,(R (R Z4922 u20 20) u84 84),Z706,Z706⟩,⟨Z1496,Z5661,Z1496,Z1496⟩,⟨(R u113 Z2534 113),(R Z6546 u98 98),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3536,Z7219,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z3793,Z7440,(R (R Z166 u20 20) u36 36)⟩,⟨(R Z964 u84 84),(R Z5137 u126 126),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1813,Z5996,Z1813,Z1813⟩,⟨(R u49 Z2921 49),Z6792,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u79 Z335 79),Z4178,(R (R Z7694 u98 98) u116 116),(R u79 Z335 79)⟩,⟨Z1268,(R (R Z5252 u20 20) u84 84),Z1268,Z1268⟩,⟨Z2040,Z6182,Z2040,Z2040⟩,⟨(R (R Z3122 u108 108) u116 116),Z6974,(R (R Z3122 u108 108) u116 116),(R (R Z3122 u108 108) u116 116)⟩⟩,⟨⟨Z565,(R (R (R Z4774 u20 20) u36 36) u84 84),Z565,Z565⟩,⟨Z1392,(R (R Z5374 u36 36) u86 86),Z1392,Z1392⟩,⟨Z2341,Z6408,Z2341,Z2341⟩,⟨Z3351,(R (R Z7115 u74 74) u116 116),Z3351,Z3351⟩⟩,⟨⟨(R u15 Z738 15),(R Z4941 u86 86),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨Z1513,(R Z5724 u126 126),Z1513,Z1513⟩,⟨(R u49 Z2596 49),Z6600,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3585,(R Z7238 u98 98),Z3585,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3641,(R Z7274 u104 104),(R u65 Z28 65)⟩,⟨(R u15 Z761 15),(R Z5013 u36 36),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5777 u36 36),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u118 (R u113 Z2731 113) 118),(R Z6674 u108 108),(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩⟩,⟨⟨(R u1 Z207 1),Z3863,(R (R Z7592 u98 98) u108 108),(R u1 Z207 1)⟩,⟨Z1075,(R (R (R Z5197 u20 20) u84 84) u86 86),Z1075,Z1075⟩,⟨Z1905,Z6060,Z1905,Z1905⟩,⟨(R Z2988 u42 42),(R (R Z6864 u104 104) u108 108),(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨(R u88 Z391 88),(R Z4267 u86 86),(R (R (R Z7749 u98 98) u104 104) u108 108),(R u88 Z391 88)⟩,⟨Z1300,(R (R Z5279 u20 20) u84 84),Z1300,Z1300⟩,⟨(R (R u106 (R (R Z2184 u74 74) u98 98) 106) u108 108),(R Z6222 u116 116),(R (R u106 (R (R Z2184 u74 74) u98 98) 106) u108 108),(R (R u106 (R (R Z2184 u74 74) u98 98) 106) u108 108)⟩,⟨(R u63 Z3234 63),(R Z7009 u104 104),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R (R Z615 u74 74) u108 108),Z4850,(R (R Z615 u74 74) u108 108),(R (R Z615 u74 74) u108 108)⟩,⟨Z1430,Z5462,Z1430,Z1430⟩,⟨(R u106 Z2392 106),Z6470,(R u106 Z2392 106),(R u106 Z2392 106)⟩,⟨Z3437,(R (R (R Z7153 u74 74) u104 104) u108 108),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3691,(R Z7333 u98 98),(R u65 Z64 65)⟩,⟨(R u49 (R u1 Z821 1) 49),Z5049,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u88 Z1650 88),Z5826,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u63 Z2808 63),Z6720,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨Z262,Z3886,(R Z7640 u116 116),Z262⟩,⟨(R u88 Z1161 88),(R (R Z5219 u20 20) u84 84),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z1935,(R Z6104 u74 74),Z1935,Z1935⟩,⟨(R u127 Z3045 127),Z6904,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z460,(R Z4550 u126 126),(R (R Z7826 u104 104) u108 108),Z460⟩,⟨Z1327,(R (R (R Z5312 u20 20) u84 84) u126 126),Z1327,Z1327⟩,⟨Z2230,(R Z6266 u104 104),Z2230,Z2230⟩,⟨(R u127 Z3259 127),(R (R Z7048 u74 74) u108 108),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4891,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1478,Z5561,Z1478,Z1478⟩,⟨(R u49 Z2515 49),(R Z6516 u108 108),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3498,Z7190,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3741,Z7422,(R u65 Z126 65)⟩,⟨(R (R Z912 u84 84) u86 86),(R Z5076 u86 86),(R (R Z912 u84 84) u86 86),(R (R Z912 u84 84) u86 86)⟩,⟨Z1783,Z5962,Z1783,Z1783⟩,⟨Z2865,Z6749,Z2865,Z2865⟩⟩,⟨⟨(R Z297 u86 86),(R Z4081 u36 36),(R Z7672 u104 104),(R Z297 u86 86)⟩,⟨Z1238,(R (R (R Z5237 u20 20) u36 36) u84 84),Z1238,Z1238⟩,⟨Z2015,(R (R Z6142 u74 74) u104 104),Z2015,Z2015⟩,⟨Z3086,Z6934,Z3086,Z3086⟩⟩,⟨⟨(R u15 Z519 15),Z4749,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1370,(R Z5352 u86 86),Z1370,Z1370⟩,⟨(R Z2317 u47 47),(R Z6310 u98 98),(R Z2317 u47 47),(R Z2317 u47 47)⟩,⟨(R u127 Z3299 127),(R Z7096 u74 74),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨Z713,(R (R Z4926 u20 20) u84 84),Z713,Z713⟩,⟨Z1501,(R Z5670 u36 36),Z1501,Z1501⟩,⟨(R u113 Z2540 113),(R Z6554 u98 98),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3543,Z7223,Z3543,Z3543⟩⟩⟩,⟨⟨⟨Z176,Z3799,(R (R Z7448 u98 98) u108 108),Z176⟩,⟨Z969,Z5146,Z969,Z969⟩,⟨(R (R (R (R Z1865 u98 98) u104 104) u108 108) u116 116),(R Z6012 u108 108),(R (R (R (R Z1865 u98 98) u104 104) u108 108) u116 116),(R (R (R (R Z1865 u98 98) u104 104) u108 108) u116 116)⟩,⟨(R u49 Z2930 49),Z6812,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z4194 u20 20) u84 84),(R Z7707 u108 108),(R u79 Z344 79)⟩,⟨Z1283,(R (R (R Z5258 u20 20) u36 36) u84 84),Z1283,Z1283⟩,⟨(R u48 Z2050 48),Z6189,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u63 Z3128 63),(R Z6979 u116 116),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z576,(R (R Z4779 u20 20) u84 84),Z576,Z576⟩,⟨Z1397,(R (R Z5380 u36 36) u86 86),Z1397,Z1397⟩,⟨Z2345,(R Z6422 u104 104),Z2345,Z2345⟩,⟨Z3359,(R Z7120 u74 74),Z3359,Z3359⟩⟩,⟨⟨(R u79 Z744 79),(R Z4949 u86 86),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1517,(R Z5742 u126 126),Z1517,Z1517⟩,⟨(R u49 Z2610 49),(R Z6612 u108 108),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3594,Z7242,Z3594,Z3594⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3615,(R Z7249 u98 98),(R u1 Z9 1)⟩,⟨(R u79 Z749 79),Z4973,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1529,(R Z5756 u36 36),Z1529,Z1529⟩,⟨(R u113 Z2636 113),(R (R Z6634 u104 104) u108 108),(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R Z188 u84 84),Z3830,(R Z7568 u98 98),(R Z188 u84 84)⟩,⟨Z1044,(R Z5154 u36 36),Z1044,Z1044⟩,⟨(R (R (R (R Z1870 u98 98) u104 104) u108 108) u116 116),Z6028,(R (R (R (R Z1870 u98 98) u104 104) u108 108) u116 116),(R (R (R (R Z1870 u98 98) u104 104) u108 108) u116 116)⟩,⟨(R u113 Z2947 113),(R Z6824 u108 108),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z357,(R (R (R Z4214 u20 20) u36 36) u84 84),(R Z7717 u104 104),Z357⟩,⟨Z1289,(R (R Z5265 u20 20) u84 84),Z1289,Z1289⟩,⟨(R Z2107 u42 42),Z6200,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u127 Z3164 127),(R Z6985 u104 104),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z581,(R Z4788 u86 86),Z581,Z581⟩,⟨Z1406,(R (R Z5389 u86 86) u126 126),Z1406,Z1406⟩,⟨(R u48 Z2352 48),Z6436,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3392,(R (R Z7125 u74 74) u116 116),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3649,(R Z7283 u108 108),(R u1 Z36 1)⟩,⟨(R u15 Z766 15),(R (R Z5020 u36 36) u126 126),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5786 u36 36),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2744 113),(R Z6688 u108 108),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3874,(R (R Z7615 u104 104) u116 116),(R u65 Z227 65)⟩,⟨(R Z1097 u24 24),(R (R (R Z5203 u20 20) u84 84) u86 86),(R Z1097 u24 24),(R Z1097 u24 24)⟩,⟨Z1919,(R Z6074 u104 104),Z1919,Z1919⟩,⟨Z2995,(R Z6884 u74 74),Z2995,Z2995⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4310 u86 86) u126 126),(R (R Z7759 u98 98) u108 108),(R u1 Z414 1)⟩,⟨Z1305,(R (R Z5289 u20 20) u84 84),Z1305,Z1305⟩,⟨Z2189,Z6236,Z2189,Z2189⟩,⟨(R u127 Z3248 127),(R Z7018 u104 104),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4860 u36 36),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1441 u84 84),Z5510,(R Z1441 u84 84),(R Z1441 u84 84)⟩,⟨(R u48 Z2465 48),(R Z6482 u116 116),(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3458,(R (R Z7166 u74 74) u108 108),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3716,(R Z7343 u98 98),(R u1 Z90 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z5059 u20 20) u84 84),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5872 u126 126),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u127 Z2834 127),(R Z6728 u116 116),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z270,Z3994,(R (R Z7649 u98 98) u116 116),Z270⟩,⟨(R u88 Z1217 88),(R (R Z5224 u20 20) u84 84),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨Z1959,(R Z6120 u74 74),Z1959,Z1959⟩,⟨(R u127 Z3057 127),(R Z6910 u104 104),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z473,Z4686,(R Z7845 u108 108),Z473⟩,⟨(R Z1337 u74 74),(R Z5328 u86 86),(R Z1337 u74 74),(R Z1337 u74 74)⟩,⟨(R Z2240 u108 108),(R Z6276 u108 108),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u63 Z3266 63),(R Z7059 u74 74),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z688,(R (R Z4904 u20 20) u84 84),Z688,Z688⟩,⟨Z1483,Z5596,Z1483,Z1483⟩,⟨(R u113 Z2526 113),Z6532,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3521,(R Z7197 u108 108),Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z139,Z3761,(R Z7431 u116 116),Z139⟩,⟨Z934,(R (R Z5087 u86 86) u126 126),Z934,Z934⟩,⟨Z1797,Z5980,Z1797,Z1797⟩,⟨(R (R Z2885 u24 24) u54 54),Z6768,(R (R Z2885 u24 24) u54 54),(R (R Z2885 u24 24) u54 54)⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z4121 u20 20) u84 84),(R Z7682 u116 116),(R u15 Z309 15)⟩,⟨Z1259,(R (R Z5244 u20 20) u84 84),Z1259,Z1259⟩,⟨(R Z2027 u104 104),(R Z6156 u74 74),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z3096,(R Z6943 u116 116),Z3096,Z3096⟩⟩,⟨⟨(R u79 Z545 79),Z4760,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1381,(R (R Z5363 u36 36) u86 86),Z1381,Z1381⟩,⟨Z2327,(R Z6332 u108 108),Z2327,Z2327⟩,⟨Z3323,(R Z7106 u74 74),Z3323,Z3323⟩⟩,⟨⟨Z721,(R (R Z4932 u20 20) u84 84),Z721,Z721⟩,⟨Z1506,(R Z5709 u36 36),Z1506,Z1506⟩,⟨(R u49 Z2549 49),(R Z6568 u98 98),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3560,Z7229,Z3560,Z3560⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3619,(R (R Z7254 u98 98) u116 116),(R u65 Z19 65)⟩,⟨(R u79 Z753 79),(R Z5002 u36 36),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R (R Z1548 u86 86) u126 126),(R Z5762 u36 36),(R (R Z1548 u86 86) u126 126),(R (R Z1548 u86 86) u126 126)⟩,⟨(R (R Z2670 u20 20) u36 36),(R (R Z6644 u104 104) u116 116),(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩⟩,⟨⟨(R Z192 u84 84),Z3843,(R Z7575 u116 116),(R Z192 u84 84)⟩,⟨Z1063,Z5169,Z1063,Z1063⟩,⟨Z1886,Z6036,Z1886,Z1886⟩,⟨(R u113 Z2956 113),(R Z6832 u104 104),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R Z376 u24 24),(R (R Z4230 u20 20) u84 84),Z7729,(R Z376 u24 24)⟩,⟨Z1293,(R (R (R Z5269 u20 20) u36 36) u84 84),Z1293,Z1293⟩,⟨(R u106 Z2113 106),(R Z6208 u104 104),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨Z3196,Z6991,Z3196,Z3196⟩⟩,⟨⟨Z588,(R Z4796 u86 86),Z588,Z588⟩,⟨(R Z1418 u20 20),(R Z5406 u86 86),(R Z1418 u20 20),(R Z1418 u20 20)⟩,⟨(R u48 Z2362 48),Z6452,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3412,(R (R (R Z7132 u74 74) u98 98) u108 108),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3665,Z7289,(R u1 Z40 1)⟩,⟨(R u79 Z786 79),Z5027,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1629,Z5794,Z1629,Z1629⟩,⟨(R (R u118 Z2800 118) u126 126),(R Z6708 u116 116),(R (R u118 Z2800 118) u126 126),(R (R u118 Z2800 118) u126 126)⟩⟩,⟨⟨(R u65 Z238 65),Z3878,(R Z7627 u116 116),(R u65 Z238 65)⟩,⟨Z1129,(R (R Z5208 u20 20) u84 84),Z1129,Z1129⟩,⟨Z1924,(R Z6084 u108 108),Z1924,Z1924⟩,⟨(R u106 Z3007 106),(R Z6890 u74 74),(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨(R u1 Z426 1),Z4470,(R Z7769 u104 104),(R u1 Z426 1)⟩,⟨Z1315,(R (R Z5301 u20 20) u84 84),Z1315,Z1315⟩,⟨Z2198,Z6248,Z2198,Z2198⟩,⟨(R u127 Z3252 127),(R Z7038 u74 74),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4866 u36 36),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1445 u84 84),Z5533,(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R u48 (R Z2477 u47 47) 48),(R Z6494 u98 98),(R u48 (R Z2477 u47 47) 48),(R u48 (R Z2477 u47 47) 48)⟩,⟨Z3465,Z7173,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3726,(R Z7363 u104 104),(R u1 Z101 1)⟩,⟨Z882,(R (R Z5064 u20 20) u84 84),Z882,Z882⟩,⟨(R (R Z1733 u36 36) u42 42),(R Z5914 u98 98),(R (R Z1733 u36 36) u42 42),(R (R Z1733 u36 36) u42 42)⟩,⟨(R u127 Z2846 127),(R Z6735 u74 74),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z282,Z4018,(R Z7660 u104 104),Z282⟩,⟨(R u88 (R (R Z1230 u84 84) u86 86) 88),(R (R Z5229 u20 20) u84 84),(R u88 (R (R Z1230 u84 84) u86 86) 88),(R u88 (R (R Z1230 u84 84) u86 86) 88)⟩,⟨Z1977,(R Z6126 u74 74),Z1977,Z1977⟩,⟨Z3068,(R Z6914 u116 116),Z3068,Z3068⟩⟩,⟨⟨(R Z483 u42 42),Z4738,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1341,(R Z5334 u86 86),Z1341,Z1341⟩,⟨Z2252,(R Z6284 u116 116),Z2252,Z2252⟩,⟨(R u63 (R u48 Z3270 48) 63),(R Z7071 u74 74),(R u63 (R u48 Z3270 48) 63),(R u63 (R u48 Z3270 48) 63)⟩⟩,⟨⟨Z694,Z4919,Z694,Z694⟩,⟨Z1493,Z5623,Z1493,Z1493⟩,⟨(R u113 Z2531 113),(R Z6540 u98 98),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3528,Z7216,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3765,Z7436,(R Z163 u36 36)⟩,⟨(R Z941 u20 20),Z5127,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1808,Z5988,Z1808,Z1808⟩,⟨(R u49 Z2914 49),(R Z6783 u98 98),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u79 Z328 79),Z4146,(R (R Z7690 u98 98) u104 104),(R u79 Z328 79)⟩,⟨Z1264,(R (R (R Z5248 u20 20) u36 36) u84 84),Z1264,Z1264⟩,⟨Z2033,Z6170,Z2033,Z2033⟩,⟨(R Z3119 u116 116),Z6970,(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4770 u20 20) u84 84),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1388,(R Z5371 u86 86),Z1388,Z1388⟩,⟨Z2338,Z6348,Z2338,Z2338⟩,⟨Z3327,(R (R Z7111 u74 74) u104 104),Z3327,Z3327⟩⟩,⟨⟨(R u15 Z728 15),(R Z4938 u86 86),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1510,(R (R Z5716 u36 36) u126 126),Z1510,Z1510⟩,⟨(R u118 (R u113 Z2574 113) 118),Z6588,(R u118 (R u113 Z2574 113) 118),(R u118 (R u113 Z2574 113) 118)⟩,⟨Z3578,Z7234,Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3635,(R Z7267 u108 108),(R u65 Z24 65)⟩,⟨Z758,Z5010,Z758,Z758⟩,⟨Z1553,(R (R Z5767 u36 36) u126 126),Z1553,Z1553⟩,⟨Z2700,(R Z6664 u116 116),Z2700,Z2700⟩⟩,⟨⟨(R u1 Z200 1),Z3858,(R Z7585 u116 116),(R u1 Z200 1)⟩,⟨(R Z1071 u86 86),(R (R (R Z5194 u20 20) u84 84) u86 86),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z1899,Z6054,Z1899,Z1899⟩,⟨Z2976,Z6838,Z2976,Z2976⟩⟩,⟨⟨(R u88 Z382 88),(R (R (R Z4250 u20 20) u84 84) u126 126),(R Z7744 u98 98),(R u88 Z382 88)⟩,⟨Z1297,(R (R (R Z5275 u20 20) u36 36) u84 84),Z1297,Z1297⟩,⟨Z2135,(R Z6216 u108 108),Z2135,Z2135⟩,⟨(R Z3201 u54 54),(R Z6997 u98 98),(R Z3201 u54 54),(R Z3201 u54 54)⟩⟩,⟨⟨(R Z612 u74 74),Z4827,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨Z1424,(R (R Z5417 u86 86) u126 126),Z1424,Z1424⟩,⟨(R u106 Z2379 106),Z6460,(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨Z3420,(R Z7144 u74 74),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3684,Z7320,(R u1 Z44 1)⟩,⟨(R u79 Z792 79),Z5042,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u88 Z1646 88),(R Z5806 u126 126),(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R (R u118 (R Z2804 u86 86) 118) u126 126),Z6716,(R (R u118 (R Z2804 u86 86) 118) u126 126),(R (R u118 (R Z2804 u86 86) 118) u126 126)⟩⟩,⟨⟨Z249,Z3882,Z7635,Z249⟩,⟨(R u88 Z1156 88),(R (R (R Z5212 u20 20) u36 36) u84 84),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z1929,Z6098,Z1929,Z1929⟩,⟨(R u63 Z3024 63),(R (R Z6898 u74 74) u116 116),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u65 Z450 65),Z4522,(R (R Z7809 u108 108) u116 116),(R u65 Z450 65)⟩,⟨Z1321,(R (R (R Z5306 u20 20) u84 84) u126 126),Z1321,Z1321⟩,⟨(R Z2212 u47 47),(R Z6256 u98 98),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u127 Z3256 127),(R (R Z7043 u74 74) u98 98),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4877,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1469,(R Z5548 u36 36),Z1469,Z1469⟩,⟨(R u49 Z2510 49),Z6504,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3493,(R Z7181 u104 104),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3735,Z7411,(R u65 Z116 65)⟩,⟨(R Z888 u20 20),(R (R Z5071 u20 20) u84 84),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R Z1737 u42 42),Z5954,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u127 Z2852 127),(R Z6744 u74 74),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z291,(R (R Z4054 u20 20) u84 84),(R (R Z7668 u104 104) u108 108),Z291⟩,⟨(R u88 (R (R Z1234 u84 84) u86 86) 88),(R (R (R Z5234 u20 20) u84 84) u126 126),(R u88 (R (R Z1234 u84 84) u86 86) 88),(R u88 (R (R Z1234 u84 84) u86 86) 88)⟩,⟨Z1984,(R Z6136 u74 74),Z1984,Z1984⟩,⟨Z3080,(R Z6925 u104 104),Z3080,Z3080⟩⟩,⟨⟨(R u15 Z513 15),Z4743,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1366,(R Z5341 u86 86),Z1366,Z1366⟩,⟨Z2300,Z6300,Z2300,Z2300⟩,⟨(R u63 (R u48 Z3274 48) 63),(R (R Z7079 u74 74) u116 116),(R u63 (R u48 Z3274 48) 63),(R u63 (R u48 Z3274 48) 63)⟩⟩,⟨⟨Z707,(R (R Z4923 u20 20) u84 84),Z707,Z707⟩,⟨Z1497,(R Z5662 u126 126),Z1497,Z1497⟩,⟨(R u113 Z2536 113),(R Z6548 u98 98),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3538,(R Z7220 u104 104),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R (R Z167 u20 20) u36 36),Z3794,(R Z7441 u116 116),(R (R Z167 u20 20) u36 36)⟩,⟨(R Z965 u84 84),(R Z5138 u36 36),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z1814,Z6006,Z1814,Z1814⟩,⟨(R u49 Z2926 49),Z6807,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4186 u126 126),(R Z7698 u104 104),(R u79 Z340 79)⟩,⟨Z1273,(R (R Z5255 u20 20) u84 84),Z1273,Z1273⟩,⟨(R u48 Z2044 48),Z6184,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R (R Z3123 u108 108) u116 116),(R Z6975 u104 104),(R (R Z3123 u108 108) u116 116),(R (R Z3123 u108 108) u116 116)⟩⟩,⟨⟨Z567,(R (R Z4775 u20 20) u84 84),Z567,Z567⟩,⟨Z1393,(R (R Z5376 u36 36) u86 86),Z1393,Z1393⟩,⟨Z2342,(R Z6410 u98 98),Z2342,Z2342⟩,⟨Z3352,(R Z7117 u74 74),Z3352,Z3352⟩⟩,⟨⟨(R (R u15 Z741 15) u47 47),(R (R Z4942 u36 36) u86 86),(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨Z1514,Z5727,Z1514,Z1514⟩,⟨(R u49 Z2597 49),(R Z6602 u104 104),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3589,Z7239,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3642,(R (R Z7275 u104 104) u116 116),(R u65 Z29 65)⟩,⟨(R u48 (R u15 Z762 15) 48),(R Z5015 u36 36),(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5778 u36 36) u126 126),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u118 (R u113 Z2732 113) 118),(R Z6676 u108 108),(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩⟩,⟨⟨(R u1 Z213 1),Z3864,(R Z7593 u98 98),(R u1 Z213 1)⟩,⟨Z1081,(R (R (R (R Z5198 u20 20) u36 36) u84 84) u86 86),Z1081,Z1081⟩,⟨Z1906,(R Z6062 u98 98),Z1906,Z1906⟩,⟨(R Z2989 u42 42),(R Z6865 u104 104),(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R u88 Z393 88),(R Z4270 u86 86),(R (R Z7750 u98 98) u104 104),(R u88 Z393 88)⟩,⟨Z1301,(R (R Z5280 u20 20) u84 84),Z1301,Z1301⟩,⟨(R (R u106 (R Z2185 u74 74) 106) u108 108),(R Z6224 u116 116),(R (R u106 (R Z2185 u74 74) 106) u108 108),(R (R u106 (R Z2185 u74 74) 106) u108 108)⟩,⟨(R u63 Z3237 63),(R Z7011 u108 108),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R Z616 u108 108),Z4851,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1432,(R Z5464 u36 36),Z1432,Z1432⟩,⟨(R (R Z2398 u112 112) u126 126),Z6472,(R (R Z2398 u112 112) u126 126),(R (R Z2398 u112 112) u126 126)⟩,⟨Z3451,(R (R Z7154 u74 74) u104 104),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3697,(R Z7336 u104 104),(R u65 Z67 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z5050 u126 126),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1655,Z5835,Z1655,Z1655⟩,⟨(R u63 Z2811 63),(R Z6721 u98 98),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨Z263,(R (R Z3907 u20 20) u84 84),Z7642,Z263⟩,⟨(R u88 Z1162 88),(R (R Z5220 u20 20) u84 84),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z1937,(R Z6106 u74 74),Z1937,Z1937⟩,⟨(R u127 Z3049 127),Z6905,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z462,(R Z4565 u36 36),(R (R Z7827 u104 104) u116 116),Z462⟩,⟨Z1329,(R Z5313 u86 86),Z1329,Z1329⟩,⟨Z2235,(R Z6268 u104 104),Z2235,Z2235⟩,⟨(R u127 Z3260 127),(R (R Z7050 u74 74) u116 116),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4892,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1479,Z5563,Z1479,Z1479⟩,⟨(R u49 Z2516 49),Z6520,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨Z3500,Z7191,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3756,Z7423,(R u65 Z127 65)⟩,⟨(R (R Z913 u84 84) u86 86),(R Z5077 u86 86),(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨(R Z1786 u36 36),Z5964,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2876,Z6751,Z2876,Z2876⟩⟩,⟨⟨(R Z298 u86 86),Z4098,(R Z7675 u116 116),(R Z298 u86 86)⟩,⟨Z1239,(R (R Z5238 u20 20) u84 84),Z1239,Z1239⟩,⟨Z2016,(R (R Z6144 u74 74) u104 104),Z2016,Z2016⟩,⟨Z3087,(R Z6936 u98 98),Z3087,Z3087⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4751 u20 20) u84 84),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1371,(R (R Z5353 u36 36) u86 86),Z1371,Z1371⟩,⟨(R Z2318 u47 47),(R Z6312 u98 98),(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨(R (R Z3316 u112 112) u126 126),(R Z7099 u74 74),(R (R Z3316 u112 112) u126 126),(R (R Z3316 u112 112) u126 126)⟩⟩,⟨⟨Z717,(R (R (R Z4927 u20 20) u36 36) u84 84),Z717,Z717⟩,⟨Z1502,(R (R Z5671 u36 36) u126 126),Z1502,Z1502⟩,⟨Z2541,(R Z6556 u98 98),Z2541,Z2541⟩,⟨Z3553,(R Z7224 u116 116),Z3553,Z3553⟩⟩⟩,⟨⟨⟨Z178,Z3800,(R (R Z7469 u104 104) u108 108),Z178⟩,⟨Z1023,(R Z5147 u126 126),Z1023,Z1023⟩,⟨(R (R (R Z1866 u98 98) u104 104) u108 108),Z6016,(R (R (R Z1866 u98 98) u104 104) u108 108),(R (R (R Z1866 u98 98) u104 104) u108 108)⟩,⟨(R u49 Z2932 49),(R Z6815 u116 116),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z4198 u20 20) u84 84),Z7708,(R u79 Z346 79)⟩,⟨Z1285,(R (R Z5259 u20 20) u84 84),Z1285,Z1285⟩,⟨(R Z2053 u36 36),Z6190,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R u63 Z3136 63),Z6981,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z577,(R (R Z4781 u20 20) u84 84),Z577,Z577⟩,⟨Z1398,(R (R (R Z5381 u36 36) u86 86) u126 126),Z1398,Z1398⟩,⟨Z2347,(R Z6424 u104 104),Z2347,Z2347⟩,⟨Z3372,(R (R Z7121 u74 74) u104 104),Z3372,Z3372⟩⟩,⟨⟨(R u79 Z745 79),(R Z4950 u86 86),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1518,(R Z5751 u126 126),Z1518,Z1518⟩,⟨(R u113 Z2632 113),Z6616,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3595,(R Z7243 u108 108),Z3595,Z3595⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38596 ok38596)
