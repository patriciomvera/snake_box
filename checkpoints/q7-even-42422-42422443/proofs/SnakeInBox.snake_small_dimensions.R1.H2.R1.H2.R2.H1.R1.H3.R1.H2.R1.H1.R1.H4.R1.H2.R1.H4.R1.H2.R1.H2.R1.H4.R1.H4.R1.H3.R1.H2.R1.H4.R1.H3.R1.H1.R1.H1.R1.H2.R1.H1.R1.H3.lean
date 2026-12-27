import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s35794 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424585) (lf 909818390368567334) (lf 57349)) (node (lf 2214830097) (lf 7527172381168909221904) (lf 2214830097) (lf 2214830097)) (node (lf 1663051) (lf 7896107289032050409536) (lf 1663051) (lf 1663051)) (node (lf 7584211023) (lf 1044950569250971730) (lf 7584211023) (lf 7584211023))) (node (node (lf 110510650499207) (lf 3309941) (lf 882806688208945208) (lf 110510650499207)) (node (lf 1400973) (lf 981894675969933336) (lf 1400973) (lf 1400973)) (node (lf 12470512453668770955282) (lf 105012487553032) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 2007221) (lf 7305793433487435923464) (lf 2007221) (lf 2007221))) (node (node (lf 13892968591) (lf 963859940924637212) (lf 1062958370959065158) (lf 13892968591)) (node (lf 135802102669491) (lf 8043708243428550230044) (lf 135802102669491) (lf 135802102669491)) (node (lf 12839366271999406604316) (lf 105015708942372) (lf 12839366271999406604316) (lf 12839366271999406604316)) (node (lf 139105000128748) (lf 127552744914956) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 48929945329673) (lf 1008919577168183374) (lf 48929945329673) (lf 48929945329673)) (node (lf 680003) (lf 963875885453852736) (lf 680003) (lf 680003)) (node (lf 16040927463) (lf 105015709204536) (lf 16040927463) (lf 16040927463)) (node (lf 3293461) (lf 129749620326436) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1335431) (lf 3227987) (lf 101166478721066) (lf 1335431)) (node (lf 1335331) (lf 963856087935844376) (lf 1335331) (lf 1335331)) (node (lf 129206509461643) (lf 8043744292016778559552) (lf 129206509461643) (lf 129206509461643)) (node (lf 13577380161132323242088) (lf 7231754255613330292744) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 13624254603) (lf 79167186206736) (lf 8707908139066776682552) (lf 13624254603)) (node (lf 16040452263) (lf 1080987063388209176) (lf 16040452263) (lf 16040452263)) (node (lf 16376168596) (lf 12818907144) (lf 16376168596) (lf 16376168596)) (node (lf 16577781975) (lf 134149546344456) (lf 16577781975) (lf 16577781975))) (node (node (lf 1204243) (lf 1135002774548742190) (lf 16375513176) (lf 1204243)) (node (lf 12416639157) (lf 918833291707645998) (lf 12416639157) (lf 12416639157)) (node (lf 106390194929471084095537184) (lf 127550328922148) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 2023663) (lf 828743701471100948) (lf 2023663) (lf 2023663))) (node (node (lf 14698111123) (lf 837748699420622864) (lf 14698111123) (lf 14698111123)) (node (lf 8412634141899923931268) (lf 1080976072835465292) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 132506789404873) (lf 14966882372) (lf 132506789404873) (lf 132506789404873)) (node (lf 3260709) (lf 14093533220) (lf 3260709) (lf 3260709)))) (node (node (node (lf 4630683653) (lf 3277149) (lf 134151828045866) (lf 4630683653)) (node (lf 819750800901554310) (lf 100067638165528) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 59928551661581) (lf 8855365006862502707272) (lf 59928551661581) (lf 59928551661581)) (node (lf 7986896947) (lf 1062924286098178056) (lf 7986896947) (lf 7986896947))) (node (node (lf 9887797112474236461060) (lf 1008895936393117712) (lf 15570108476) (lf 9887797112474236461060)) (node (lf 11289920815357025861650) (lf 927840489754443804) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 48934106505241) (lf 1004393985764278284) (lf 48934106505241) (lf 48934106505241)) (node (lf 2056315) (lf 882782497342259212) (lf 2056315) (lf 2056315))) (node (node (lf 1220629) (lf 981884785264377910) (lf 1220629) (lf 1220629)) (node (lf 855786745484361882) (lf 7896071250339426730030) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1876131) (lf 882810541734133802) (lf 1876131) (lf 1876131)) (node (lf 17249050817) (lf 828753594659684388) (lf 17249050817) (lf 17249050817))) (node (node (lf 85837127663781805736230924) (lf 9297861653864642740240) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 118211393151111) (lf 7527109351664846848054) (lf 118211393151111) (lf 118211393151111)) (node (lf 16846250187) (lf 122608834805830) (lf 16846250187) (lf 16846250187)) (node (lf 3227955) (lf 7453250308979743342630) (lf 3227955) (lf 3227955)))) (node (node (node (lf 13355786375) (lf 3244397) (lf 129754318340146) (lf 13355786375)) (node (lf 1400875) (lf 864793387331960856) (lf 1400875) (lf 1400875)) (node (lf 12322920488879339945998) (lf 8265123241897275113548) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 1675407238955417700) (lf 7231925392399170682888) (lf 1675407238955417700) (lf 1675407238955417700))) (node (node (lf 1140973579) (lf 112163272884248) (lf 134153572876356) (lf 1140973579)) (node (lf 134702322573461) (lf 8265006121918684200988) (lf 134702322573461) (lf 134702322573461)) (node (lf 1126021967331868874) (lf 860285395295158292) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 68727732019293) (lf 828739301277106188) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 810733704834072708) (lf 927847081589604387) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1581247) (lf 900819993112412214) (lf 1581247) (lf 1581247)) (node (lf 7315693605) (lf 1004411580500721714) (lf 7315693605) (lf 7315693605)) (node (lf 3383707) (lf 11945787428) (lf 3383707) (lf 3383707))) (node (node (lf 1319063) (lf 981883684477681680) (lf 1319063) (lf 1319063)) (node (lf 57730333745161) (lf 8265006138411358617658) (lf 57730333745161) (lf 57730333745161)) (node (lf 139104127639757) (lf 1826904) (lf 139104127639757) (lf 139104127639757)) (node (lf 3506497) (lf 9002839861568947552294) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 548869) (lf 3244363) (lf 127554489745446) (lf 548869)) (node (lf 4362346521) (lf 7896125277042280857616) (lf 4362346521) (lf 4362346521)) (node (lf 99740291233317385855918146) (lf 9298059838636526469184) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 7449731119) (lf 127556167467096) (lf 7449731119) (lf 7449731119))) (node (node (lf 900799099506311300) (lf 3187075) (lf 111063023042616) (lf 900799099506311300)) (node (lf 15839084684) (lf 927853678659469336) (lf 15839084684) (lf 15839084684)) (node (lf 16309248211) (lf 860280996443275272) (lf 16309248211) (lf 16309248211)) (node (lf 2023543) (lf 8560172030501967134728) (lf 2023543) (lf 2023543))) (node (node (lf 10035172900632860393480) (lf 1134996726765027356) (lf 127556905664586) (lf 10035172900632860393480)) (node (lf 135801968320663) (lf 8265105201110486532124) (lf 135801968320663) (lf 135801968320663)) (node (lf 1826911) (lf 108864469516324) (lf 1826911) (lf 1826911)) (node (lf 1007727) (lf 747678904554389524) (lf 1007727) (lf 1007727))) (node (node (lf 84628054144109948558278664) (lf 1008923975214694486) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 1728707) (lf 1135012671294242880) (lf 1728707) (lf 1728707)) (node (lf 16040911047) (lf 1564732) (lf 16040911047) (lf 16040911047)) (node (lf 3490073) (lf 13153894436) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1335443) (lf 3359063) (lf 93464662868010) (lf 1335443)) (node (lf 417827) (lf 1134992876326060056) (lf 417827) (lf 417827)) (node (lf 8634004080183119200394) (lf 8265123235300205346880) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1657395039200706664) (lf 81372987424776) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 13624369291) (lf 98965710462992) (lf 107758045659196) (lf 13624369291)) (node (lf 1433745) (lf 6715398554930970476572) (lf 1433745) (lf 1433745)) (node (lf 48934106488855) (lf 1004418174752014344) (lf 48934106488855) (lf 48934106488855)) (node (lf 16577896633) (lf 1044909887320719368) (lf 16577896633) (lf 16577896633))) (node (node (lf 5570256915) (lf 105565197197376) (lf 129757942218856) (lf 5570256915)) (node (lf 1531963) (lf 1008905284255219758) (lf 1531963) (lf 1531963)) (node (lf 15101313184) (lf 134155384815652) (lf 15101313184) (lf 15101313184)) (node (lf 1958079) (lf 107762072190996) (lf 1958079) (lf 1958079))) (node (node (lf 8043618171440365453450) (lf 927820693310210064) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 98531217821735768226848834) (lf 1135020367875637326) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 16175145161) (lf 122608700588100) (lf 16175145161) (lf 16175145161)) (node (lf 3424553) (lf 15838576676) (lf 3424553) (lf 3424553)))) (node (node (node (lf 13221568645) (lf 3375457) (lf 101167015591986) (lf 13221568645)) (node (lf 8486322024707295297670) (lf 112162266251288) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12249124504285601103884) (lf 8855401035659521736776) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 16577896691) (lf 747672308961034248) (lf 16577896691) (lf 16577896691))) (node (node (lf 13758472331) (lf 95668450738200) (lf 6174736444) (lf 13758472331)) (node (lf 133603213615283) (lf 1135006072613863452) (lf 133603213615283) (lf 133603213615283)) (node (lf 1549287205854838808) (lf 1004410478438940684) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 8255135803) (lf 6567788564747913576460) (lf 8255135803) (lf 8255135803))) (node (node (lf 10182728842672787832836) (lf 864793393975787578) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 9224227823600260169882) (lf 9298023799943902789678) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1892515) (lf 12819185706) (lf 1892515) (lf 1892515)) (node (lf 17248952545) (lf 91265370996772) (lf 17248952545) (lf 17248952545))) (node (node (lf 720662262378037388) (lf 7379481334988652527632) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 8486466154191170060422) (lf 8265006136212335362102) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1941613) (lf 13557555274) (lf 1941613) (lf 1941613)) (node (lf 3424567) (lf 801731997163995174) (lf 3424567) (lf 3424567)))) (node (node (node (lf 13355901063) (lf 3285391) (lf 891813885987225656) (lf 13355901063)) (node (lf 10994736874783047434250) (lf 1135009369000722456) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 131405532684431) (lf 8855446074954330406990) (lf 131405532684431) (lf 131405532684431)) (node (lf 204517485224036) (lf 101164197019656) (lf 204517485224036) (lf 204517485224036))) (node (node (lf 3154239499) (lf 131948911812632) (lf 1098986069003272260) (lf 3154239499)) (node (lf 1098979476296319124) (lf 7600959364060951412764) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 9224371956382669815962) (lf 1004411578487455764) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 68726792364093) (lf 8560117989505461846028) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 3691192343) (lf 981890282822516800) (lf 3691192343) (lf 3691192343)) (node (lf 1581121) (lf 1008906384169500726) (lf 1581121) (lf 1581121)) (node (lf 15906709733) (lf 1004418177570586674) (lf 15906709733) (lf 15906709733)) (node (lf 3244301) (lf 12348489764) (lf 3244301) (lf 3244301))) (node (node (lf 1269911) (lf 7084387473004291375120) (lf 1269911) (lf 1269911)) (node (lf 12101532535098123534344) (lf 7896107285733515526202) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 16175177957) (lf 15570821224) (lf 16175177957) (lf 16175177957)) (node (lf 3195205) (lf 91265371176998) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391821) (lf 1044926379995136038) (lf 77978150488493595035746308)) (node (lf 6510092321) (lf 9298167898639304491024) (lf 6510092321) (lf 6510092321)) (node (lf 99740291233317385788735498) (lf 8265060184905422045248) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040943823) (lf 129749620588607) (lf 16040943823) (lf 16040943823))) (node (node (lf 1138699) (lf 3416479) (lf 127555697705016) (lf 1138699)) (node (lf 11142112669538808283150) (lf 1080976068271767576) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 14161584277) (lf 105012487749640) (lf 14161584277) (lf 14161584277)) (node (lf 7986798647) (lf 8707754990291166740488) (lf 7986798647) (lf 7986798647))) (node (node (lf 1224996691971784712) (lf 864786796906020910) (lf 14093582418) (lf 1224996691971784712)) (node (lf 9076653869361651826838) (lf 9298140883638609985564) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 778319) (lf 778276) (lf 778319) (lf 778319)) (node (lf 2105591) (lf 7231871355800711905300) (lf 2105591) (lf 2105591))) (node (node (lf 3959660571) (lf 1135026963804553306) (lf 3959660571) (lf 3959660571)) (node (lf 97926681079912863791333380) (lf 981894682009878600) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15503777959) (lf 127556167467068) (lf 15503777959) (lf 15503777959)) (node (lf 3359007) (lf 1062957271447273508) (lf 3359007) (lf 3359007)))) (node (node (node (lf 872488965) (lf 3277145) (lf 107763548586026) (lf 872488965)) (node (lf 1315106069256880132) (lf 900815587817930776) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 51132458688581) (lf 9298167925027583557696) (lf 51132458688581) (lf 51132458688581)) (node (lf 16175177961) (lf 828737101985251336) (lf 16175177961) (lf 16175177961))) (node (node (lf 15944059559947) (lf 837759150552727568) (lf 1098986069003108412) (lf 15944059559947)) (node (lf 1974465) (lf 7895990175650529263644) (lf 1974465) (lf 1974465)) (node (lf 103367511432038939215052822) (lf 122604674056200) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16443580601) (lf 666609713080860684) (lf 16443580601) (lf 16443580601))) (node (node (lf 12013707411) (lf 117660831875158) (lf 12013707411) (lf 12013707411)) (node (lf 32439015923739) (lf 7527091332868290822190) (lf 32439015923739) (lf 32439015923739)) (node (lf 942181) (lf 12819152934) (lf 942181) (lf 942181)) (node (lf 8658067553) (lf 9932865556) (lf 8658067553) (lf 8658067553))) (node (node (lf 51129237020685) (lf 1134986279256260624) (lf 51129237020685) (lf 51129237020685)) (node (lf 98531217821735768159698950) (lf 1135024765922148438) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7315742763) (lf 1098986074036666436) (lf 7315742763) (lf 7315742763)) (node (lf 3309867) (lf 129749620555812) (lf 3309867) (lf 3309867)))) (node (node (node (lf 882786900221427845) (lf 3490145) (lf 107764085456946) (lf 882786900221427845)) (node (lf 3825524745) (lf 123157382692888) (lf 3825524745) (lf 3825524745)) (node (lf 130305886822541) (lf 9298140907827865796680) (lf 130305886822541) (lf 130305886822541)) (node (lf 16577880275) (lf 8560036922513145774088) (lf 16577880275) (lf 16577880275))) (node (node (lf 112710479126669) (lf 102265520603160) (lf 8707755023276515573828) (lf 112710479126669)) (node (lf 133603213598867) (lf 7600896313666168111132) (lf 133603213598867) (lf 133603213598867)) (node (lf 104575551798932480008470554) (lf 14966423564) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 16980598971) (lf 91268860657676) (lf 16980598971) (lf 16980598971))) (node (node (lf 1243008891927830532) (lf 981886984287633466) (lf 1243008891927830532) (lf 1243008891927830532)) (node (lf 68723839311901) (lf 8855355985369596788782) (lf 68723839311901) (lf 68723839311901)) (node (lf 1597603) (lf 1044940128319766570) (lf 1597603) (lf 1597603)) (node (lf 3219847) (lf 1098969576328445988) (lf 3219847) (lf 3219847))) (node (node (lf 87971467526284) (lf 8855220860888101011472) (lf 87971467526284) (lf 87971467526284)) (node (lf 57729259987013) (lf 9298059833138968330294) (lf 57729259987013) (lf 57729259987013)) (node (lf 110016824881924623630630988) (lf 122609103241290) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3244349) (lf 801731999311478822) (lf 3244349) (lf 3244349)))) (node (node (node (lf 1140924423) (lf 3457393) (lf 101160975827000) (lf 1140924423)) (node (lf 11745452171) (lf 963875879145439256) (lf 11745452171) (lf 11745452171)) (node (lf 1071978770998018190) (lf 8855446079352376918102) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16980549875) (lf 9002839845076273135624) (lf 16980549875) (lf 16980549875))) (node (node (lf 5301985295) (lf 783715955829489692) (lf 8560199086184591867974) (lf 5301985295)) (node (lf 1499191) (lf 8855337961075482624028) (lf 1499191) (lf 1499191)) (node (lf 68725718605901) (lf 122605479329812) (lf 68725718605901) (lf 68725718605901)) (node (lf 114852675792889672121417788) (lf 882782498684698636) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 14429642899) (lf 1135012670153392192) (lf 14429642899) (lf 14429642899)) (node (lf 11806492703664705601568) (lf 900822192135667770) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 15906676933) (lf 122607492628530) (lf 15906676933) (lf 15906676933)) (node (lf 3375377) (lf 1044936275599491108) (lf 3375377) (lf 3375377))) (node (node (lf 1237135) (lf 7379562399781945344016) (lf 1237135) (lf 1237135)) (node (lf 128106595147913) (lf 8855355991966666555450) (lf 128106595147913) (lf 128106595147913)) (node (lf 139104127590605) (lf 15839518828) (lf 139104127590605) (lf 139104127590605)) (node (lf 3342661) (lf 1098969576328626214) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1335429) (lf 3490127) (lf 9003056034351061729318) (lf 1335429)) (node (lf 12953329809) (lf 837755296490422296) (lf 12953329809) (lf 12953329809)) (node (lf 129207314784459) (lf 8043708263219759530048) (lf 129207314784459) (lf 129207314784459)) (node (lf 16040714415) (lf 1099008066416705644) (lf 16040714415) (lf 16040714415))) (node (node (lf 5033517067) (lf 3383707) (lf 1044936275599753272) (lf 5033517067)) (node (lf 91277957943849737030778894) (lf 1080981565829988376) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 14094467220) (lf 1004410478170505224) (lf 14094467220) (lf 14094467220)) (node (lf 2023639) (lf 9127526408) (lf 2023639) (lf 2023639))) (node (node (lf 9731940489) (lf 963865988708352046) (lf 134154512400466) (lf 9731940489)) (node (lf 35737953558553) (lf 819754099905314862) (lf 35737953558553) (lf 35737953558553)) (node (lf 1827023) (lf 12818513956) (lf 1827023) (lf 1827023)) (node (lf 2056439) (lf 93468420816916) (lf 2056439) (lf 2056439))) (node (node (lf 10537361547) (lf 702640708586242064) (lf 10537361547) (lf 10537361547)) (node (lf 15369576645) (lf 927853685504589900) (lf 15369576645) (lf 15369576645)) (node (lf 7584161893) (lf 1004411581708681284) (lf 7584161893) (lf 7584161893)) (node (lf 3522847) (lf 1044943972181000228) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1409392645) (lf 3490139) (lf 11409227818) (lf 1409392645)) (node (lf 56628540203047) (lf 981880382318559256) (lf 56628540203047) (lf 56628540203047)) (node (lf 51132458688525) (lf 8043699260418551283784) (lf 51132458688525) (lf 51132458688525)) (node (lf 1990771) (lf 9127100424) (lf 1990771) (lf 1990771))) (node (node (lf 9887580933094851559428) (lf 900827137522073616) (lf 111056849027132) (lf 9887580933094851559428)) (node (lf 32439284424723) (lf 837768497206870044) (lf 32439284424723) (lf 32439284424723)) (node (lf 1108007568553951382) (lf 1098983321566609416) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 140753999134904) (lf 81373255860236) (lf 140753999134904) (lf 140753999134904))) (node (node (lf 12013756563) (lf 138550546030716) (lf 12013756563) (lf 12013756563)) (node (lf 102816351084699) (lf 7527109347266800336942) (lf 102816351084699) (lf 102816351084699)) (node (lf 1892581) (lf 1044926379995160614) (lf 1892581) (lf 1892581)) (node (lf 8657838145) (lf 1062930883168370708) (lf 8657838145) (lf 8657838145))) (node (node (lf 85837127537679366701088780) (lf 7379400270195359711248) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 127008023060679) (lf 1080987067951743072) (lf 127008023060679) (lf 127008023060679)) (node (lf 15906726091) (lf 13288333382) (lf 15906726091) (lf 15906726091)) (node (lf 3457327) (lf 1099005860212703268) (lf 3457327) (lf 3457327)))) (node (node (node (lf 4765048839) (lf 3309923) (lf 115460666966066) (lf 4765048839)) (node (lf 7046897701) (lf 918834384642424856) (lf 7046897701) (lf 7046897701)) (node (lf 129756131049612) (lf 7896134317226884448332) (lf 129756131049612) (lf 129756131049612)) (node (lf 16309182643) (lf 765686707470549000) (lf 16309182643) (lf 16309182643))) (node (node (lf 13758472325) (lf 109964249595928) (lf 13154058308) (lf 13758472325)) (node (lf 8929061900174174208146) (lf 7379562406379015110684) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 138003407855819) (lf 1099000914021089292) (lf 138003407855819) (lf 138003407855819)) (node (lf 16846250171) (lf 765688906493804556) (lf 16846250171) (lf 16846250171))) (node (node (lf 99516339626117) (lf 900825489529700416) (lf 99516339626117) (lf 99516339626117)) (node (lf 532543) (lf 8855401021365870575662) (lf 532543) (lf 532543)) (node (lf 7047258181) (lf 105015306321970) (lf 7047258181) (lf 7047258181)) (node (lf 3293443) (lf 1044928579017981988) (lf 3293443) (lf 3293443))) (node (node (lf 188431) (lf 864790094165835792) (lf 188431) (lf 188431)) (node (lf 57729259986953) (lf 8855446061760190873654) (lf 57729259986953) (lf 57729259986953)) (node (lf 13429788191944845590604) (lf 14093639762) (lf 13429788191944845590604) (lf 13429788191944845590604)) (node (lf 3375425) (lf 101166210285606) (lf 3375425) (lf 3375425)))) (node (node (node (lf 40133852274697) (lf 3178869) (lf 7305793459875714990136) (lf 40133852274697)) (node (lf 15771984011) (lf 1135012667535654936) (lf 15771984011) (lf 15771984011)) (node (lf 63228026183699) (lf 14965997631) (lf 63228026183699) (lf 63228026183699)) (node (lf 2072821) (lf 74772965195784) (lf 2072821) (lf 2072821))) (node (node (lf 11745222795) (lf 837759151358033948) (lf 127556637229126) (lf 11745222795)) (node (lf 93696104730989123407855638) (lf 8043699236229295472668) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 53332555702301) (lf 122606686879780) (lf 53332555702301) (lf 53332555702301)) (node (lf 1153060609606975724) (lf 909804096448970764) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 963870385950048390) (lf 1008918477656555596) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1153027620231119008) (lf 1135009372759359546) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 7047274567) (lf 882810542673657912) (lf 7047274567) (lf 7047274567)) (node (lf 3490065) (lf 491556) (lf 3490065) (lf 3490065))) (node (node (lf 1826959) (lf 8043645186436697161744) (lf 1826959) (lf 1826959)) (node (lf 1044945627757707400) (lf 9298167921729048674362) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 9298240007368016167116) (lf 115455096979538) (lf 9298240007368016167116) (lf 9298240007368016167116)) (node (lf 3260743) (lf 8707745999584586399782) (lf 3260743) (lf 3260743)))))) (node (node (node (node (node (lf 90117) (lf 3457353) (lf 115459861659686) (lf 90117)) (node (lf 4362346525) (lf 8265042144118633463824) (lf 4362346525) (lf 4362346525)) (node (lf 50033081294923) (lf 8043681241621995257920) (lf 50033081294923) (lf 50033081294923)) (node (lf 7584210991) (lf 1062964968028889170) (lf 7584210991) (lf 7584210991))) (node (node (lf 110510650499205) (lf 3342709) (lf 8560172056890246201400) (lf 110510650499205)) (node (lf 1941675) (lf 1008916274136809496) (lf 1941675) (lf 1941675)) (node (lf 14698602707) (lf 74773166325768) (lf 14698602707) (lf 14698602707)) (node (lf 139104664461493) (lf 107761266884616) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 7600842263877932630150) (lf 981874339434151964) (lf 115462277578826) (lf 7600842263877932630150)) (node (lf 101717107859607) (lf 8265069172313467502620) (lf 101717107859607) (lf 101717107859607)) (node (lf 12839492374438441861148) (lf 12818284580) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 140754468897004) (lf 129751768203276) (lf 140754468897004) (lf 140754468897004))) (node (node (lf 48932092846101) (lf 1080977171206242382) (lf 48932092846101) (lf 48932092846101)) (node (lf 1614019) (lf 981890283963367488) (lf 1614019) (lf 1614019)) (node (lf 16577798375) (lf 122607895248952) (lf 16577798375) (lf 16577798375)) (node (lf 3326229) (lf 134148203708452) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1597575) (lf 3277139) (lf 828755796099006506) (lf 1597575)) (node (lf 303139) (lf 981870486713761816) (lf 303139) (lf 303139)) (node (lf 129207314768011) (lf 8265105220901695832128) (lf 129207314768011) (lf 129207314768011)) (node (lf 1657386792662171752) (lf 76974940848136) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 11476787339) (lf 79169333690384) (lf 9003074058645175894072) (lf 11476787339)) (node (lf 96218744414351) (lf 1135030259721961496) (lf 96218744414351) (lf 96218744414351)) (node (lf 48934106587207) (lf 9127583752) (lf 48934106587207) (lf 48934106587207)) (node (lf 16577781943) (lf 1044909887320686600) (lf 16577781943) (lf 16577781943))) (node (node (lf 3422724115) (lf 100067639058486) (lf 15570108508) (lf 3422724115)) (node (lf 12953526455) (lf 927840490962403374) (lf 12953526455) (lf 12953526455)) (node (lf 12987084341976450695200) (lf 129749620613156) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2023647) (lf 8560117993903508357140) (lf 2023647) (lf 2023647))) (node (node (lf 12550627467) (lf 864770297587499024) (lf 12550627467) (lf 12550627467)) (node (lf 1630279) (lf 1135019268364009548) (lf 1630279) (lf 1630279)) (node (lf 15638257865) (lf 1004418178778546244) (lf 15638257865) (lf 15638257865)) (node (lf 3309861) (lf 720932) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4630814725) (lf 3293533) (lf 1062942977796276266) (lf 4630814725)) (node (lf 1035927981531652258) (lf 102266661453848) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 59929625468941) (lf 9298086864632337252424) (lf 59929625468941) (lf 59929625468941)) (node (lf 8255332435) (lf 1098953083654012936) (lf 8255332435) (lf 8255332435))) (node (node (lf 86321394720907) (lf 1080953530431176720) (lf 15838576700) (lf 86321394720907)) (node (lf 102816619602099) (lf 981883685282988060) (lf 102816619602099) (lf 102816619602099)) (node (lf 53332287234073) (lf 1004400582834143244) (lf 53332287234073) (lf 53332287234073)) (node (lf 8389615731) (lf 9395535884) (lf 8389615731) (lf 8389615731))) (node (node (lf 15944596496403) (lf 1008906383028650038) (lf 15944596496403) (lf 15944596496403)) (node (lf 1126004372998078634) (lf 8043645202929371578414) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1925351) (lf 1004410480452206634) (lf 1925351) (lf 1925351)) (node (lf 2105585) (lf 91263491948580) (lf 2105585) (lf 2105585))) (node (node (lf 86322065875085) (lf 810743600102359056) (lf 86322065875085) (lf 86322065875085)) (node (lf 8486466157489772093634) (lf 7379562420672666271798) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16846250155) (lf 1044943978019749958) (lf 16846250155) (lf 16846250155)) (node (lf 3277107) (lf 93469628776486) (lf 3277107) (lf 3277107)))) (node (node (node (lf 11208351879) (lf 3260781) (lf 134152364916786) (lf 11208351879)) (node (lf 32438747488267) (lf 900822184887795736) (lf 32438747488267) (lf 32438747488267)) (node (lf 12322920488879339913230) (lf 9298140910026889052236) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 204517485224050) (lf 97865662087176) (lf 204517485224050) (lf 204517485224050))) (node (node (lf 1140973575) (lf 113260637044760) (lf 107758314258500) (lf 1140973575)) (node (lf 134702591025301) (lf 8855301932278463594524) (lf 134702591025301) (lf 134702591025301)) (node (lf 999919527894007962) (lf 1004400583371014164) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 68727329366109) (lf 7305739392490930634764) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1237015) (lf 927847087293972544) (lf 1237015) (lf 1237015)) (node (lf 1564859) (lf 918834391621926966) (lf 1564859) (lf 1564859)) (node (lf 7852564549) (lf 12819251250) (lf 7852564549) (lf 7852564549)) (node (lf 3211529) (lf 101159096746020) (lf 3211529) (lf 3211529))) (node (node (lf 1319055) (lf 1008905282241953808) (lf 1319055) (lf 1319055)) (node (lf 12101460469257547055112) (lf 8855301948771138011194) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 16980484331) (lf 1564764) (lf 16980484331) (lf 16980484331)) (node (lf 3522881) (lf 882796790993616934) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 90119) (lf 3260747) (lf 129753513033766) (lf 90119)) (node (lf 6509830169) (lf 8265060158517142978576) (lf 6509830169) (lf 6509830169)) (node (lf 99739700883462732043010058) (lf 7600977398250670227520) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16175194347) (lf 127550328922200) (lf 16175194347) (lf 16175194347))) (node (node (lf 109960357789828) (lf 3219847) (lf 115461069619256) (lf 109960357789828)) (node (lf 1433647) (lf 963882476215304216) (lf 1433647) (lf 1433647)) (node (lf 14698569875) (lf 860285394489851912) (lf 14698569875) (lf 14698569875)) (node (lf 7986896983) (lf 8707745983091911983112) (lf 7986896983) (lf 7986896983))) (node (node (lf 10035172900632860393480) (lf 98967724777518) (lf 129755928952906) (lf 10035172900632860393480)) (node (lf 7010591510958326464662) (lf 8855401011470265925660) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 794719) (lf 122608834625572) (lf 794719) (lf 794719)) (node (lf 974959) (lf 882786895388770324) (lf 974959) (lf 974959))) (node (node (lf 84628054252200188107210772) (lf 1135024764781297750) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1613893) (lf 918844287226576968) (lf 1613893) (lf 1613893)) (node (lf 16040911015) (lf 778300) (lf 16040911015) (lf 16040911015)) (node (lf 3391773) (lf 107758045659172) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1597587) (lf 3424599) (lf 1044928579018129450) (lf 1597587)) (node (lf 1368227) (lf 98967723819032) (lf 1368227) (lf 1368227)) (node (lf 8634058123378647646346) (lf 8855419045659984740416) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 132507192107241) (lf 8559955857719852957704) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 13624500363) (lf 98966986424336) (lf 107758314094652) (lf 13624500363)) (node (lf 1974447) (lf 7379481341585722294300) (lf 1974447) (lf 1974447)) (node (lf 47834326425623) (lf 74773166751752) (lf 47834326425623) (lf 47834326425623)) (node (lf 16577798329) (lf 1062924286098636808) (lf 16577798329) (lf 16577798329))) (node (node (lf 5570453523) (lf 105565196410944) (lf 134155988795496) (lf 5570453523)) (node (lf 33539064487979) (lf 1080962878293278766) (lf 33539064487979) (lf 33539064487979)) (node (lf 140752589668512) (lf 1004400584578973734) (lf 140752589668512) (lf 140752589668512)) (node (lf 9445859000902036996286) (lf 8560172037099036901396) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1286173) (lf 981863889643962384) (lf 1286173) (lf 1286173)) (node (lf 98530627489893313900199942) (lf 981902378591273046) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1080992019110461640) (lf 1044942878508122180) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3162411) (lf 16375513124) (lf 3162411) (lf 3162411)))) (node (node (node (lf 10000375941) (lf 3408225) (lf 828760194145517618) (lf 10000375941)) (node (lf 3825524773) (lf 113261777895448) (lf 3825524773) (lf 3825524773)) (node (lf 130305886871749) (lf 9298122893429356281928) (lf 130305886871749) (lf 130305886871749)) (node (lf 16846332147) (lf 91268592222216) (lf 16846332147) (lf 16846332147))) (node (node (lf 86321394720901) (lf 12080930840) (lf 127550328897596) (lf 86321394720901)) (node (lf 133602810945683) (lf 7527091322972686172188) (lf 133602810945683) (lf 133602810945683)) (node (lf 1794139) (lf 1004411577950584844) (lf 1794139) (lf 1794139)) (node (lf 16980599027) (lf 6789149493632830849036) (lf 16980599027) (lf 16980599027))) (node (node (lf 1243008891927830546) (lf 900822190994817082) (lf 1243008891927830546) (lf 1243008891927830546)) (node (lf 35738222026781) (lf 7527172397661583638574) (lf 35738222026781) (lf 35738222026781)) (node (lf 1990891) (lf 11409285162) (lf 1990891) (lf 1990891)) (node (lf 17248821441) (lf 91265639432228) (lf 17248821441) (lf 17248821441))) (node (node (lf 87971467575444) (lf 7527055287578597376016) (lf 87971467575444) (lf 87971467575444)) (node (lf 8486466157489704943750) (lf 8855301946572114755638) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 68727060930667) (lf 13556768842) (lf 68727060930667) (lf 68727060930667)) (node (lf 3359035) (lf 7231925408891845099558) (lf 3359035) (lf 3359035)))) (node (node (node (lf 13356032135) (lf 3375473) (lf 909828284765143096) (lf 13356032135)) (node (lf 10994736881380117200906) (lf 900825483422728216) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1071978770998051014) (lf 9298167932724164952142) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16980549875) (lf 828737104132898824) (lf 16980549875) (lf 16980549875))) (node (node (lf 5301723147) (lf 131952334995480) (lf 1062957271447470148) (lf 5301723147)) (node (lf 1098979476296319124) (lf 7896107269240841109532) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 53332555817037) (lf 9932890132) (lf 53332555817037) (lf 53332555817037)) (node (lf 114852675792889672658419804) (lf 9395732492) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 5838675991) (lf 1008911880586788928) (lf 5838675991) (lf 5838675991)) (node (lf 11806208975238779568160) (lf 1080963978207559734) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 16443580645) (lf 105015306551346) (lf 16443580645) (lf 16443580645)) (node (lf 3260685) (lf 945857082320945188) (lf 3260685) (lf 3260685))) (node (node (lf 1269903) (lf 7379535378184181071888) (lf 1269903) (lf 1269903)) (node (lf 12101532535098123517960) (lf 8855337977568157040698) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 139104396091597) (lf 15570108511) (lf 139104396091597) (lf 139104396091597)) (node (lf 3227973) (lf 91265639612454) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1106053) (lf 3359055) (lf 1062940778773053478) (lf 1106053)) (node (lf 10805813393) (lf 783712100156669976) (lf 10805813393) (lf 10805813393)) (node (lf 120410416455883) (lf 8855355995265201438784) (lf 120410416455883) (lf 120410416455883)) (node (lf 16040943791) (lf 129757338239068) (lf 16040943791) (lf 16040943791))) (node (node (lf 1812045835) (lf 3506557) (lf 129754720993336) (lf 1812045835)) (node (lf 11142328850567594852390) (lf 1135019264605519896) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 16443400341) (lf 122604673794056) (lf 16443400341) (lf 16443400341)) (node (lf 7986667575) (lf 111059801817096) (lf 7986667575) (lf 7986667575))) (node (node (lf 1224996691971768328) (lf 900815593925050414) (lf 14093615186) (lf 1224996691971768328)) (node (lf 9076653868811560468630) (lf 8855446047466539712540) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1843423) (lf 1826852) (lf 1843423) (lf 1843423)) (node (lf 2105583) (lf 91269397528596) (lf 2105583) (lf 2105583))) (node (node (lf 6107144219) (lf 1080987066810892384) (lf 6107144219) (lf 6107144219)) (node (lf 11953940559313576148996) (lf 1008916279774150728) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 9076870068535266164902) (lf 129757338239036) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3408159) (lf 1098986069003108388) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1409359877) (lf 3359067) (lf 8560172049193664806954) (lf 1409359877)) (node (lf 1368103) (lf 918829986595848216) (lf 1368103) (lf 1368103)) (node (lf 59928551710789) (lf 9298239982621621616704) (lf 59928551710789) (lf 59928551710789)) (node (lf 17248952557) (lf 74770817515528) (lf 17248952557) (lf 17248952557))) (node (node (lf 42332338626571) (lf 864770297587589136) (lf 13288128572) (lf 42332338626571)) (node (lf 1974417) (lf 8264925057125391384604) (lf 1974417) (lf 1974417)) (node (lf 118211661586583) (lf 1044940126038065160) (lf 118211661586583) (lf 118211661586583)) (node (lf 17248886969) (lf 6124985642184786214924) (lf 17248886969) (lf 17248886969))) (node (node (lf 14161191059) (lf 123157383241824) (lf 14161191059) (lf 14161191059)) (node (lf 67623924949035) (lf 8264961095818015064110) (lf 67623924949035) (lf 67623924949035)) (node (lf 942183) (lf 14966636582) (lf 942183) (lf 942183)) (node (lf 8658067521) (lf 127553281785876) (lf 8658067521) (lf 8658067521))) (node (node (lf 51131384569877) (lf 810733704497561616) (lf 51131384569877) (lf 51131384569877)) (node (lf 118211393167559) (lf 1008926175378800730) (lf 118211393167559) (lf 118211393167559)) (node (lf 7181262891) (lf 1099000917779185732) (lf 7181262891) (lf 7181262891)) (node (lf 3326251) (lf 127550328897572) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1105927) (lf 3514795) (lf 882803389405626418) (lf 1105927)) (node (lf 7046897703) (lf 131953475846168) (lf 7046897703) (lf 7046897703)) (node (lf 129756131049668) (lf 8855446071655795523656) (lf 129756131049668) (lf 129756131049668)) (node (lf 16577880243) (lf 8707610875103090622472) (lf 16577880243) (lf 16577880243))) (node (node (lf 13758505101) (lf 105557411520536) (lf 111063828348996) (lf 13758505101)) (node (lf 6863008549520194945170) (lf 8264979100320919928860) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 104576584825608357357961242) (lf 1004418175020449804) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16846315739) (lf 747674510131773452) (lf 16846315739) (lf 16846315739))) (node (node (lf 99516339626131) (lf 1008908582051905594) (lf 99516339626131) (lf 99516339626131)) (node (lf 1423205656265465914) (lf 7896134300734210031662) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 8929278100447367282850) (lf 1098983323848310826) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3227907) (lf 93462515236900) (lf 3227907) (lf 3227907))) (node (node (lf 270363) (lf 9297942718657935556624) (lf 270363) (lf 270363)) (node (lf 40136939708425) (lf 7600977392753112088630) (lf 40136939708425) (lf 40136939708425)) (node (lf 13429788193594314408036) (lf 1044946177043005514) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3277117) (lf 8707664934791293583398) (lf 3277117) (lf 3277117)))) (node (node (node (lf 1677795335) (lf 3482023) (lf 101161244262456) (lf 1677795335)) (node (lf 15772016811) (lf 981890277923356696) (lf 15772016811) (lf 15772016811)) (node (lf 8781650092016033906830) (lf 9298167937122211463254) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 139104664576181) (lf 882780298319200264) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 9731956875) (lf 783712101566103580) (lf 115462009143366) (lf 9731956875)) (node (lf 31339772796967) (lf 9298059818845317169180) (lf 31339772796967) (lf 31339772796967)) (node (lf 51133398229021) (lf 1044940126843371540) (lf 51133398229021) (lf 51133398229021)) (node (lf 114852675792886373586534460) (lf 8560172032700990390284) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 12282159239) (lf 918844286085726280) (lf 12282159239) (lf 12282159239)) (node (lf 11806492703664705568800) (lf 918836590645182522) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16443547845) (lf 1044940128856637490) (lf 16443547845) (lf 16443547845)) (node (lf 3408145) (lf 1062950674377408548) (lf 3408145) (lf 3408145))) (node (node (lf 1564823) (lf 7527136352371890192400) (lf 1564823) (lf 1564823)) (node (lf 128106595131529) (lf 9298077849736501100602) (lf 128106595131529) (lf 128106595131529)) (node (lf 16980484325) (lf 16376127604) (lf 16980484325) (lf 16980484325)) (node (lf 3162439) (lf 107763280150566) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1597573) (lf 3539279) (lf 801734196187250730) (lf 1597573)) (node (lf 15100813457) (lf 864776894657298456) (lf 15100813457) (lf 15100813457)) (node (lf 120410282221707) (lf 8265069192104676802624) (lf 120410282221707) (lf 120410282221707)) (node (lf 8855513644349823500462) (lf 630578717038575624) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 9597722763) (lf 3506559) (lf 1044936275599786040) (lf 9597722763)) (node (lf 11745452199) (lf 1135024762163740696) (lf 11745452199) (lf 11745452199)) (node (lf 16376283284) (lf 891817738707189768) (lf 16376283284) (lf 16376283284)) (node (lf 2023607) (lf 9127559176) (lf 2023607) (lf 2023607))) (node (node (lf 10805715085) (lf 981880387217866798) (lf 753752) (lf 10805715085)) (node (lf 3825655833) (lf 837768498414829614) (lf 3825655833) (lf 3825655833)) (node (lf 1843297) (lf 14965997604) (lf 1843297) (lf 1843297)) (node (lf 2056431) (lf 97866467393556) (lf 2056431) (lf 2056431))) (node (node (lf 12550643867) (lf 783705503086870544) (lf 12550643867) (lf 12550643867)) (node (lf 13490495621) (lf 963882482523619404) (lf 13490495621) (lf 13490495621)) (node (lf 7047258185) (lf 1004413780731969604) (lf 7047258185) (lf 7047258185)) (node (lf 3178789) (lf 13556596772) (lf 3178789) (lf 3178789)))) (node (node (node (lf 2483134469) (lf 3539291) (lf 11409260586) (lf 2483134469)) (node (lf 100617059360903) (lf 1008901980485435416) (lf 100617059360903) (lf 100617059360903)) (node (lf 59928551710733) (lf 8265060189303468556360) (lf 59928551710733) (lf 59928551710733)) (node (lf 7852679251) (lf 74772696563720) (lf 7852679251) (lf 7852679251))) (node (node (lf 9887797105876965343236) (lf 918823943845543952) (lf 14093533244) (lf 9887797105876965343236)) (node (lf 63225878470707) (lf 864790094971142172) (lf 63225878470707) (lf 63225878470707)) (node (lf 1108007568553853078) (lf 1099000913752653832) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 135256306679992) (lf 747674506507878412) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 14161240211) (lf 837769597188259894) (lf 14161240211) (lf 14161240211)) (node (lf 138001260109995) (lf 8264979110216524578862) (lf 138001260109995) (lf 138001260109995)) (node (lf 1925349) (lf 1062972118746890278) (lf 1925349) (lf 1925349)) (node (lf 2105597) (lf 1062930883168403476) (lf 2105597) (lf 2105597))) (node (node (lf 85837127663781805736280084) (lf 7526974222785304559632) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 118210990497927) (lf 1135030263480287328) (lf 118210990497927) (lf 118210990497927)) (node (lf 15906726059) (lf 14966898758) (lf 15906726059) (lf 15906726059)) (node (lf 3506479) (lf 1099008059235991588) (lf 3506479) (lf 3506479)))) (node (node (node (lf 9597689991) (lf 3342691) (lf 11946098738) (lf 9597689991)) (node (lf 7046733833) (lf 963870381587218456) (lf 7046733833) (lf 7046733833)) (node (lf 1062962225558880396) (lf 8043744298613848326220) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 9224480056519836713138) (lf 7231889363602151653384) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 13758603405) (lf 112155286593560) (lf 13154091076) (lf 13758603405)) (node (lf 8929061901273685835922) (lf 7527136358968959959068) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 120410684874907) (lf 105013292859412) (lf 120410684874907) (lf 120410684874907)) (node (lf 16846119099) (lf 93467883945996) (lf 16846119099) (lf 16846119099))) (node (node (lf 10537312389) (lf 918839882200645667) (lf 10537312389) (lf 10537312389)) (node (lf 516155) (lf 8855446057362144362542) (lf 516155) (lf 516155)) (node (lf 7047258149) (lf 122607492366386) (lf 7047258149) (lf 7047258149)) (node (lf 3318163) (lf 1062942977795899428) (lf 3318163) (lf 3318163))) (node (node (lf 516111) (lf 900818891184865296) (lf 516111) (lf 516111)) (node (lf 57730333745221) (lf 7379562422871689527354) (lf 57730333745221) (lf 57730333745221)) (node (lf 13429788193594314358860) (lf 14966997074) (lf 13429788193594314358860) (lf 13429788193594314358860)) (node (lf 3408193) (lf 828753596807315494) (lf 3408193) (lf 3408193)))) (node (node (node (lf 4899086345) (lf 3195253) (lf 107764488110136) (lf 4899086345)) (node (lf 102816082649227) (lf 918844280247222296) (lf 102816082649227) (lf 102816082649227)) (node (lf 12470512453668972421186) (lf 1004379691844468744) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 16980549813) (lf 1044909887320457224) (lf 16980549813) (lf 16980549813))) (node (node (lf 13892706443) (lf 864780749122306076) (lf 129755660517446) (lf 13892706443)) (node (lf 93696104730989123407757334) (lf 8265060165114212745244) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 68725987057693) (lf 122606955348004) (lf 68725987057693) (lf 68725987057693)) (node (lf 1153060609606975724) (lf 115458116829196) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 13745439023113) (lf 1080976071694614604) (lf 13745439023113) (lf 13745439023113)) (node (lf 565315) (lf 900825490670551104) (lf 565315) (lf 565315)) (node (lf 7047274535) (lf 12819300408) (lf 7047274535) (lf 7047274535)) (node (lf 3522833) (lf 5906071588) (lf 3522833) (lf 3522833))) (node (node (lf 8191210140627507527822) (lf 8265006115321614434320) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1044945627757707400) (lf 9298239979323086733370) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1957999) (lf 122609640079442) (lf 1957999) (lf 1957999)) (node (lf 3293511) (lf 9002893904764476096550) (lf 3293511) (lf 3293511)))))) (node (node (node (node (node (lf 155653) (lf 3162443) (lf 11140792358) (lf 155653)) (node (lf 6509830173) (lf 8855337954478412857360) (lf 6509830173) (lf 6509830173)) (node (lf 50032947060747) (lf 8265042170506912530496) (lf 50032947060747) (lf 50032947060747)) (node (lf 7449960495) (lf 1062972121699680338) (lf 7449960495) (lf 7449960495))) (node (node (lf 79174032212100) (lf 3252619) (lf 108863999754296) (lf 79174032212100)) (node (lf 15906201741) (lf 1080973869248479256) (lf 15906201741) (lf 15906201741)) (node (lf 16309215443) (lf 122604673597448) (lf 16309215443) (lf 16309215443)) (node (lf 16980549813) (lf 882780299661443080) (lf 16980549813) (lf 16980549813))) (node (node (lf 1187857) (lf 1008895937198424092) (lf 13556711498) (lf 1187857)) (node (lf 135802102669479) (lf 9298086840443081441308) (lf 135802102669479) (lf 135802102669479)) (node (lf 12839492372788972978204) (lf 107764957872164) (lf 12839492372788972978204) (lf 12839492372788972978204)) (node (lf 1056891) (lf 134149814779916) (lf 1056891) (lf 1056891))) (node (node (lf 48932092846089) (lf 1135020366734786638) (lf 48932092846089) (lf 48932092846089)) (node (lf 1630403) (lf 1008911881727639616) (lf 1630403) (lf 1630403)) (node (lf 15638257863) (lf 107764957872188) (lf 15638257863) (lf 15638257863)) (node (lf 3375385) (lf 891820483057057828) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1204363) (lf 3293523) (lf 882798990016872490) (lf 1204363)) (node (lf 319523) (lf 1008892084880637976) (lf 319523) (lf 319523)) (node (lf 8634058124478226456770) (lf 8855401031261475225664) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 1657395039200723052) (lf 8559919828922833928200) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 13624270987) (lf 734172510832263184) (lf 909834881834975292) (lf 13624270987)) (node (lf 8781505959233624260750) (lf 1135039055815114776) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 65426915254355) (lf 14966390792) (lf 65426915254355) (lf 65426915254355)) (node (lf 16577650871) (lf 1062924286098604040) (lf 16577650871) (lf 16577650871))) (node (node (lf 5570207763) (lf 102266662314042) (lf 15838576732) (lf 5570207763)) (node (lf 12953526453) (lf 963869287981432878) (lf 12953526453) (lf 12953526453)) (node (lf 12987084341976450662432) (lf 129757338239012) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 2023615) (lf 9932603412) (lf 2023615) (lf 2023615))) (node (node (lf 14698111115) (lf 900799095143333904) (lf 14698111115) (lf 14698111115)) (node (lf 47834058006599) (lf 963883582035247182) (lf 47834058006599) (lf 47834058006599)) (node (lf 16175145189) (lf 107758515585092) (lf 16175145189) (lf 16175145189)) (node (lf 3326245) (lf 753700) (lf 3326245) (lf 3326245)))) (node (node (node (lf 9463472261) (lf 3342685) (lf 828760191998033970) (lf 9463472261)) (node (lf 1035923583015338118) (lf 105565196386328) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12249124504285601153092) (lf 8043744296414825070664) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 8255332403) (lf 6272640657369000624136) (lf 8255332403) (lf 8255332403))) (node (node (lf 9731940491) (lf 1134996725959720976) (lf 16375513148) (lf 9731940491)) (node (lf 133602945179827) (lf 1008905283047260188) (lf 133602945179827) (lf 133602945179827)) (node (lf 1549291054346977352) (lf 105012756185100) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 8389615707) (lf 1044912086343516172) (lf 8389615707) (lf 8389615707))) (node (node (lf 15944596496389) (lf 1080963977066709046) (lf 15944596496389) (lf 15944596496389)) (node (lf 1126004372998078618) (lf 8265006131814288850990) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1990887) (lf 1004411579963850794) (lf 1990887) (lf 1990887)) (node (lf 2105569) (lf 882796790993436708) (lf 2105569) (lf 2105569))) (node (node (lf 88521223348365) (lf 6715398548333900709904) (lf 88521223348365) (lf 88521223348365)) (node (lf 7896134315035445444742) (lf 7527136373262611120182) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 15772246187) (lf 1062972120894373958) (lf 15772246187) (lf 15772246187)) (node (lf 3309875) (lf 765703202292449318) (lf 3309875) (lf 3309875)))) (node (node (node (lf 13355835527) (lf 3309933) (lf 945853784457363506) (lf 13355835527)) (node (lf 58827831894059) (lf 918836583665713176) (lf 58827831894059) (lf 58827831894059)) (node (lf 131405532717255) (lf 9298167931624653324364) (lf 131405532717255) (lf 131405532717255)) (node (lf 204517015437412) (lf 828737102253850632) (lf 204517015437412) (lf 204517015437412))) (node (node (lf 3154255887) (lf 119857706909720) (lf 1044942872669519940) (lf 3154255887)) (node (lf 101167217918100) (lf 9298023790048298139676) (lf 101167217918100) (lf 101167217918100)) (node (lf 1126021967331868826) (lf 882810540257738772) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 68727329366077) (lf 101164465455116) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1677910035) (lf 963875879145439267) (lf 1677910035) (lf 1677910035)) (node (lf 1564855) (lf 963870387895713846) (lf 1564855) (lf 1564855)) (node (lf 7852564517) (lf 11946156082) (lf 7852564517) (lf 7852564517)) (node (lf 3326217) (lf 882806686598234148) (lf 3326217) (lf 3326217))) (node (node (lf 1564833) (lf 1080962876280012816) (lf 1564833) (lf 1564833)) (node (lf 12101532526851584983048) (lf 9298023806540972556346) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 15906726093) (lf 778332) (lf 15906726093) (lf 15906726093)) (node (lf 3547567) (lf 909818389160493094) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 155655) (lf 3293515) (lf 134151559610406) (lf 155655)) (node (lf 4362346513) (lf 8265123208911926280208) (lf 4362346513) (lf 4362346513)) (node (lf 99740291179273090748661770) (lf 7896125303430559924288) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16175194343) (lf 129757338239064) (lf 16175194343) (lf 16175194343))) (node (node (lf 109960827576454) (lf 3375485) (lf 12348751928) (lf 109960827576454)) (node (lf 25841409253391) (lf 981896874993221656) (lf 25841409253391) (lf 25841409253391)) (node (lf 8929206034056095482002) (lf 1004400582565707784) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 7986896951) (lf 9002893888271801679880) (lf 7986896951) (lf 7986896951))) (node (node (lf 1224988445433233416) (lf 819750800632234030) (lf 134153975529546) (lf 1224988445433233416)) (node (lf 9076653869361651925158) (lf 9298122869240100470812) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 778331) (lf 122609103093796) (lf 778331) (lf 778331)) (node (lf 115457138689183988937637950) (lf 9932406804) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 84628054252200188107210760) (lf 1008926174237950042) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 11953940561512800755778) (lf 927851486481334344) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 16577781959) (lf 122609640030268) (lf 16577781959) (lf 16577781959)) (node (lf 3490077) (lf 107758314094628) (lf 3490077) (lf 3490077)))) (node (node (node (lf 7158066364012550996100) (lf 3178841) (lf 1062942977796046890) (lf 7158066364012550996100)) (node (lf 1400995) (lf 819750793317302296) (lf 1400995) (lf 1400995)) (node (lf 8634058124478159274122) (lf 9298140903429819285568) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16175194349) (lf 8707529810309797806088) (lf 16175194349) (lf 16175194349))) (node (node (lf 7453250302387237781643) (lf 98965710725136) (lf 1044942872669356092) (lf 7453250302387237781643)) (node (lf 16174669969) (lf 7527055294175667142684) (lf 16174669969) (lf 16174669969)) (node (lf 103366625961301253300994070) (lf 122604674023432) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 17248985321) (lf 8707908112678497615880) (lf 17248985321) (lf 17248985321))) (node (node (lf 10134659219) (lf 109964250480712) (lf 134156257230956) (lf 10134659219)) (node (lf 33539064487963) (lf 1135006073821823022) (lf 33539064487963) (lf 33539064487963)) (node (lf 843877) (lf 1004410480183771174) (lf 843877) (lf 843877)) (node (lf 2105473) (lf 111060607123476) (lf 2105473) (lf 2105473))) (node (node (lf 33537319477269) (lf 1008885487810838544) (lf 33537319477269) (lf 33537319477269)) (node (lf 98531217785703672605851654) (lf 1008923976355545174) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1925227) (lf 1062957277017636932) (lf 1925227) (lf 1925227)) (node (lf 3244331) (lf 6174736420) (lf 3244331) (lf 3244331)))) (node (node (node (lf 13221601413) (lf 3440993) (lf 11945869362) (lf 13221601413)) (node (lf 2617548809) (lf 117659824472088) (lf 2617548809) (lf 2617548809)) (node (lf 112713566560397) (lf 8265123239698251857992) (lf 112713566560397) (lf 112713566560397)) (node (lf 16443662547) (lf 747672310840082440) (lf 16443662547) (lf 16443662547))) (node (node (lf 9731940485) (lf 13087703064) (lf 108864805060676) (lf 9731940485)) (node (lf 102816619585683) (lf 7379535384781250838556) (lf 102816619585683) (lf 102816619585683)) (node (lf 51133398278219) (lf 12818939916) (lf 51133398278219) (lf 51133398278219)) (node (lf 16980599019) (lf 747674507984289804) (lf 16980599019) (lf 16980599019))) (node (node (lf 1243006692703223812) (lf 918836589504331834) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 68723839311931) (lf 8855337970971087274030) (lf 68723839311931) (lf 68723839311931)) (node (lf 1925283) (lf 1004418177033715754) (lf 1925283) (lf 1925283)) (node (lf 3162371) (lf 1044926379994693668) (lf 3162371) (lf 3162371))) (node (node (lf 87971467575436) (lf 7895990169053459496976) (lf 87971467575436) (lf 87971467575436)) (node (lf 1646665) (lf 9298023804341949300790) (lf 1646665) (lf 1646665)) (node (lf 68727060930661) (lf 14966931530) (lf 68727060930661) (lf 68727060930661)) (node (lf 3522875) (lf 7453286337776762372134) (lf 3522875) (lf 3522875)))) (node (node (node (lf 7305658333200028598407) (lf 3408241) (lf 12348522552) (lf 7305658333200028598407)) (node (lf 90068884532267569981440010) (lf 918839882200645656) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 999912930287337614) (lf 8265123247394833252438) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 2007283) (lf 828737104401334280) (lf 2007283) (lf 2007283))) (node (node (lf 3154239495) (lf 131948912074776) (lf 8707908145663846449220) (lf 3154239495)) (node (lf 134152566751380) (lf 8043681221830785957916) (lf 134152566751380) (lf 134152566751380)) (node (lf 68725987057755) (lf 14966489108) (lf 68725987057755) (lf 68725987057755)) (node (lf 114852675792889672658419772) (lf 76971720015884) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 5838921751) (lf 1080969471201902627) (lf 5838921751) (lf 5838921751)) (node (lf 11806492703664705601592) (lf 1135007173736103990) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 15638241477) (lf 122607492595762) (lf 15638241477) (lf 15638241477)) (node (lf 3293453) (lf 101160975794212) (lf 3293453) (lf 3293453))) (node (node (lf 1564827) (lf 7527109330774125920272) (lf 1564827) (lf 1564827)) (node (lf 128106595147973) (lf 9298059835337991585850) (lf 128106595147973) (lf 128106595147973)) (node (lf 16980517101) (lf 15571083368) (lf 16980517101) (lf 16980517101)) (node (lf 3260741) (lf 1044926379994873894) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1138821) (lf 3408207) (lf 1098969576328888358) (lf 1138821)) (node (lf 12953329821) (lf 98966515712024) (lf 12953329821) (lf 12953329821)) (node (lf 129206509478091) (lf 9298077853035035983936) (lf 129206509478091) (lf 129206509478091)) (node (lf 16040911055) (lf 134155384815708) (lf 16040911055) (lf 16040911055))) (node (node (lf 2885787659) (lf 3539325) (lf 134152767569976) (lf 2885787659)) (node (lf 11142328850567594852366) (lf 963883575726948376) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 16443285653) (lf 882810539452432392) (lf 16443285653) (lf 16443285653)) (node (lf 2023667) (lf 8560199052099731406856) (lf 2023667) (lf 2023667))) (node (node (lf 9731956877) (lf 918829992434565166) (lf 127557442535506) (lf 9731956877)) (node (lf 1515577) (lf 9298167905236374257692) (lf 1515577) (lf 1515577)) (node (lf 1827035) (lf 115461539381284) (lf 1827035) (lf 1827035)) (node (lf 2105567) (lf 747678908178284564) (lf 2105567) (lf 2105567))) (node (node (lf 6107389979) (lf 1135030262339436640) (lf 6107389979) (lf 6107389979)) (node (lf 11953940561512599404548) (lf 1080973873812209736) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1908841) (lf 134153237332028) (lf 1908841) (lf 1908841)) (node (lf 3473695) (lf 13288128548) (lf 3473695) (lf 3473695)))) (node (node (node (lf 2483101701) (lf 3391835) (lf 108863060230186) (lf 2483101701)) (node (lf 3691372583) (lf 927837185984806936) (lf 3691372583) (lf 3691372583)) (node (lf 42336231399437) (lf 7600977402648716738632) (lf 42336231399437) (lf 42336231399437)) (node (lf 17248952553) (lf 882780298319003656) (lf 17248952553) (lf 17248952553))) (node (node (lf 42332338626565) (lf 864780748316999696) (lf 13556596796) (lf 42332338626565)) (node (lf 131954281660560) (lf 8855220867485170778140) (lf 131954281660560) (lf 131954281660560)) (node (lf 1108007568553951430) (lf 1044909887320743944) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 140753999134952) (lf 6789068428839538032652) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 12013723795) (lf 123158390014048) (lf 12013723795) (lf 12013723795)) (node (lf 94905178124558541550665754) (lf 8855256906177794457646) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 942187) (lf 1004418176765280294) (lf 942187) (lf 942187)) (node (lf 8657969249) (lf 129752305074196) (lf 8657969249) (lf 8657969249))) (node (node (lf 51131384569869) (lf 6862891436130552741904) (lf 51131384569869) (lf 51131384569869)) (node (lf 127007486189767) (lf 1080983769416859738) (lf 127007486189767) (lf 127007486189767)) (node (lf 16040960235) (lf 1004413780866187334) (lf 16040960235) (lf 16040960235)) (node (lf 3359023) (lf 129749620588580) (lf 3359023) (lf 3359023)))) (node (node (node (lf 2617319431) (lf 3539297) (lf 8560172053591711318066) (lf 2617319431)) (node (lf 7046750217) (lf 138550545711128) (lf 7046750217) (lf 7046750217)) (node (lf 112713499443340) (lf 9298167929425630068808) (lf 112713499443340) (lf 112713499443340)) (node (lf 16846315731) (lf 9002758780282980319240) (lf 16846315731) (lf 16846315731))) (node (node (lf 10537246853) (lf 105564055535640) (lf 909834882774548548) (lf 10537246853)) (node (lf 8929061901273753084066) (lf 8855274910680699322396) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 104576584825608357357895706) (lf 122604942458892) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16846315707) (lf 8560036924712169029644) (lf 16846315707) (lf 16846315707))) (node (node (lf 10537312403) (lf 1080966176089964602) (lf 10537312403) (lf 10537312403)) (node (lf 1423205656064114716) (lf 8855364992568851546158) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 7315726437) (lf 1099000916034355242) (lf 7315726437) (lf 7315726437)) (node (lf 3260675) (lf 909820588183601188) (lf 3260675) (lf 3260675))) (node (node (lf 270351) (lf 819754097892048912) (lf 270351) (lf 270351)) (node (lf 57730333745223) (lf 8265060179407863906358) (lf 57730333745223) (lf 57730333745223)) (node (lf 13429734148749317144652) (lf 1062972121162809418) (lf 13429734148749317144652) (lf 13429734148749317144652)) (node (lf 3309885) (lf 828753594928267302) (lf 3309885) (lf 3309885)))) (node (node (node (lf 1140924421) (lf 3506545) (lf 1062950674377441336) (lf 1140924421)) (node (lf 12550758539) (lf 1008911876090232856) (lf 12550758539) (lf 12550758539)) (node (lf 1728595) (lf 9298167939321234718810) (lf 1728595) (lf 1728595)) (node (lf 16443662517) (lf 9127297032) (lf 16443662517) (lf 16443662517))) (node (node (lf 9731956871) (lf 98966986522652) (lf 13288276038) (lf 9731956871)) (node (lf 93694038668630720082395158) (lf 7600977378459460927516) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 68725718605853) (lf 1044916484390510612) (lf 68725718605853) (lf 68725718605853)) (node (lf 139105067245805) (lf 108861046964236) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 14429642887) (lf 1135017068199903304) (lf 14429642887) (lf 14429642887)) (node (lf 12953526433) (lf 1008908583192756282) (lf 12953526433) (lf 12953526433)) (node (lf 1099008067021611204) (lf 1098983324385181746) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3440913) (lf 1098979471933243428) (lf 3440913) (lf 3440913))) (node (node (lf 1826967) (lf 7600923328666862616592) (lf 1826967) (lf 1826967)) (node (lf 127556839325892) (lf 9298086856935755857978) (lf 127556839325892) (lf 127556839325892)) (node (lf 15906676941) (lf 16375513183) (lf 15906676941) (lf 15906676941)) (node (lf 3211591) (lf 882796792604295206) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1138823) (lf 3162451) (lf 97867943788586) (lf 1138823)) (node (lf 15101075617) (lf 900805692213133336) (lf 15101075617) (lf 15101075617)) (node (lf 129206375243915) (lf 8855365002464456196160) (lf 129206375243915) (lf 129206375243915)) (node (lf 1974385) (lf 6124949611188743929864) (lf 1974385) (lf 1974385))) (node (node (lf 10403029131) (lf 112161125400643) (lf 1062950674377703480) (lf 10403029131)) (node (lf 16040452267) (lf 1008926169741606936) (lf 16040452267) (lf 16040452267)) (node (lf 134154513055892) (lf 1004411577682149384) (lf 134154513055892) (lf 134154513055892)) (node (lf 16577880279) (lf 127552476479496) (lf 16577880279) (lf 16577880279))) (node (node (lf 10805715081) (lf 1008901984982138926) (lf 15570108504) (lf 10805715081)) (node (lf 4362543129) (lf 864790096179101742) (lf 4362543129) (lf 4362543129)) (node (lf 12987084341976450695256) (lf 14966030372) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 2056415) (lf 828743699323617300) (lf 2056415) (lf 2056415))) (node (node (lf 14698127515) (lf 98965710372880) (lf 14698127515) (lf 14698127515)) (node (lf 15369609413) (lf 981896881033134156) (lf 15369609413) (lf 15369609413)) (node (lf 7584161865) (lf 13154902084) (lf 7584161865) (lf 7584161865)) (node (lf 3195173) (lf 111056849027108) (lf 3195173) (lf 3195173)))) (node (node (node (lf 4630618117) (lf 3178845) (lf 127554758180906) (lf 4630618117)) (node (lf 127005875364007) (lf 1080959575597105176) (lf 127005875364007) (lf 127005875364007)) (node (lf 59929625468997) (lf 8855355999663247949896) (lf 59929625468997) (lf 59929625468997)) (node (lf 7852679219) (lf 74772964999176) (lf 7852679219) (lf 7852679219))) (node (node (lf 9887797112474236461066) (lf 927831143100301328) (lf 720956) (lf 9887797112474236461066)) (node (lf 11289668611578869858322) (lf 900818891990171676) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 53332287348809) (lf 1004384090159480844) (lf 53332287348809) (lf 53332287348809)) (node (lf 140753999036600) (lf 828739301008506892) (lf 140753999036600) (lf 140753999036600))) (node (node (lf 14161436819) (lf 864791194952532022) (lf 14161436819) (lf 14161436819)) (node (lf 138001260109979) (lf 7379562416274619760686) (lf 138001260109979) (lf 138001260109979)) (node (lf 1990885) (lf 1099000915765919782) (lf 1990885) (lf 1990885)) (node (lf 17249050865) (lf 765703198936973348) (lf 17249050865) (lf 17249050865))) (node (node (lf 85837127663781805736280076) (lf 8043483056850111528976) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 127007083520135) (lf 1135039059573309552) (lf 127007083520135) (lf 127007083520135)) (node (lf 16040943819) (lf 1004418178912763974) (lf 16040943819) (lf 16040943819)) (node (lf 3522863) (lf 765703200144965670) (lf 3522863) (lf 3522863)))) (node (node (node (lf 10134560903) (lf 3539303) (lf 11946131506) (lf 10134560903)) (node (lf 7046897673) (lf 1008906378532012056) (lf 7046897673) (lf 7046897673)) (node (lf 129756131000460) (lf 8265105227498765598796) (lf 129756131000460) (lf 129756131000460)) (node (lf 2007157) (lf 93467615510536) (lf 2007157) (lf 2007157))) (node (node (lf 7526974222789667537028) (lf 112161125400600) (lf 127556503011396) (lf 7526974222789667537028)) (node (lf 101716973740181) (lf 7600923335263932383260) (lf 101716973740181) (lf 101716973740181)) (node (lf 138003407855771) (lf 122605478903828) (lf 138003407855771) (lf 138003407855771)) (node (lf 9298289549712696230074) (lf 801717703512834060) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 12147990677) (lf 918839888039215168) (lf 12147990677) (lf 12147990677)) (node (lf 516151) (lf 837769598329110582) (lf 516151) (lf 516151)) (node (lf 7852630117) (lf 882810542271004722) (lf 7852630117) (lf 7852630117)) (node (lf 3326211) (lf 97860561813540) (lf 3326211) (lf 3326211))) (node (node (lf 86441664369572614215221262) (lf 918833289694380048) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 48933166948361) (lf 7527136375461634375738) (lf 48933166948361) (lf 48933166948361)) (node (lf 132507057873101) (lf 1564760) (lf 132507057873101) (lf 132507057873101)) (node (lf 3440961) (lf 828753597075750950) (lf 3440961) (lf 3440961)))) (node (node (node (lf 4899151881) (lf 3228021) (lf 7748515317645549535288) (lf 4899151881)) (node (lf 129205167055019) (lf 927851479636181016) (lf 129205167055019) (lf 129205167055019)) (node (lf 12470404365078690807826) (lf 666607518017028104) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 2007269) (lf 1062924286098374664) (lf 2007269) (lf 2007269))) (node (node (lf 11745222791) (lf 918823944650850332) (lf 134153707094086) (lf 11745222791)) (node (lf 101717107957927) (lf 8855355975473992138780) (lf 101717107957927) (lf 101717107957927)) (node (lf 68725718491165) (lf 105015306240036) (lf 68725718491165) (lf 68725718491165)) (node (lf 140754468946164) (lf 9395961868) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 48929945346069) (lf 1135019267223158860) (lf 48929945346069) (lf 48929945346069)) (node (lf 581699) (lf 918839889180065856) (lf 581699) (lf 581699)) (node (lf 6912794663) (lf 12348809272) (lf 6912794663) (lf 6912794663)) (node (lf 3178773) (lf 6174507044) (lf 3178773) (lf 3178773))) (node (node (lf 1318945) (lf 8855301925681393827856) (lf 1318945) (lf 1318945)) (node (lf 127556839325832) (lf 7527172407557188288576) (lf 127556839325832) (lf 127556839325832)) (node (lf 7584211051) (lf 122609640112210) (lf 7584211051) (lf 7584211051)) (node (lf 3375433) (lf 108862791794726) (lf 3375433) (lf 3375433)))))) (node (node (node (node (node (lf 286725) (lf 3195211) (lf 11140825126) (lf 286725)) (node (lf 2214797329) (lf 9298059812248247402512) (lf 2214797329) (lf 2214797329)) (node (lf 50033081278475) (lf 8855337980866691924032) (lf 50033081278475) (lf 50033081278475)) (node (lf 7449927727) (lf 14966030424) (lf 7449927727) (lf 7449927727))) (node (node (lf 900799099506311300) (lf 3449251) (lf 7748524324844804292664) (lf 900799099506311300)) (node (lf 1941645) (lf 1135017065582231576) (lf 1941645) (lf 1941645)) (node (lf 14430134419) (lf 1004393985495842824) (lf 14430134419) (lf 14430134419)) (node (lf 16443547829) (lf 882780299929878536) (lf 16443547829) (lf 16443547829))) (node (node (lf 9346855575561) (lf 1080953531236483100) (lf 13556744266) (lf 9346855575561)) (node (lf 100617327796375) (lf 8043744272225569259548) (lf 100617327796375) (lf 100617327796375)) (node (lf 12839492374438441746460) (lf 122608700391460) (lf 12839492374438441746460) (lf 12839492374438441746460)) (node (lf 1056879) (lf 1062926485121859596) (lf 1056879) (lf 1056879))) (node (node (lf 84626873552489231146975240) (lf 981902377450422358) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 1663171) (lf 1080969475765698624) (lf 1663171) (lf 1663171)) (node (lf 15638257831) (lf 122608700391484) (lf 15638257831) (lf 15638257831)) (node (lf 3424537) (lf 909834881834975268) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1335435) (lf 3342675) (lf 11408998442) (lf 1335435)) (node (lf 352291) (lf 1080949679992307736) (lf 352291) (lf 352291)) (node (lf 8043708269824413548682) (lf 9298122889031309770816) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1657395039200723048) (lf 6124985639985762959368) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 11476885643) (lf 783715955024183312) (lf 13153894460) (lf 11476885643)) (node (lf 1581231) (lf 810743600907665436) (lf 1581231) (lf 1581231)) (node (lf 65426915254343) (lf 945830694914506760) (lf 65426915254343) (lf 65426915254343)) (node (lf 16577896681) (lf 1098953083654438920) (lf 16577896681) (lf 16577896681))) (node (node (lf 3422740499) (lf 105565196386339) (lf 16375513180) (lf 3422740499)) (node (lf 105565532897460) (lf 981883686490947630) (lf 105565532897460) (lf 105565532897460)) (node (lf 17181712606) (lf 134153237332004) (lf 17181712606) (lf 17181712606)) (node (lf 1958111) (lf 81369766526996) (lf 1958111) (lf 1958111))) (node (node (lf 14698373275) (lf 918813493921251344) (lf 14698373275) (lf 14698373275)) (node (lf 47834057990151) (lf 981897980544761934) (lf 47834057990151) (lf 47834057990151)) (node (lf 15638241481) (lf 122608700555332) (lf 15638241481) (lf 15638241481)) (node (lf 3375401) (lf 15570108452) (lf 3375401) (lf 3375401)))) (node (node (node (lf 10000343173) (lf 3318163) (lf 7231952437086679138354) (lf 10000343173)) (node (lf 1035927981061849222) (lf 109963242962968) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 12249124504285601153036) (lf 8265105225299742343240) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 7718199347) (lf 6789149491433807593480) (lf 7718199347) (lf 7718199347))) (node (node (lf 10537246859) (lf 89620666875928) (lf 115454627168316) (lf 10537246859)) (node (lf 102816485367955) (lf 1080962877085319196) (lf 102816485367955) (lf 102816485367955)) (node (lf 12691792317210438467608) (lf 882810539720867852) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 8389615675) (lf 6272640659568023879692) (lf 8389615675) (lf 8389615675))) (node (node (lf 10182728842672787832836) (lf 1135007172595253302) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1126004372998013082) (lf 8855301942174068244526) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1892547) (lf 1004413778987139114) (lf 1892547) (lf 1892547)) (node (lf 2105537) (lf 11140382756) (lf 2105537) (lf 2105537))) (node (node (lf 720662262378037388) (lf 7084333429808762830864) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 8486430125394151096454) (lf 8043645207327418089526) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9224444023324234301610) (lf 1099000917913403462) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3359031) (lf 8560054953404329705510) (lf 3359031) (lf 3359031)))) (node (node (node (lf 11208417415) (lf 3342701) (lf 882806686598266936) (lf 11208417415)) (node (lf 10994736881380318601250) (lf 1080966172666970136) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 131405532717199) (lf 9298239989218691383372) (lf 131405532717199) (lf 131405532717199)) (node (lf 1675407238955417700) (lf 7231952413996934955016) (lf 1675407238955417700) (lf 1675407238955417700))) (node (node (lf 5301739535) (lf 123156241842200) (lf 1062957271447437380) (lf 5301739535)) (node (lf 134152768102578) (lf 7527172387765978988572) (lf 134152768102578) (lf 134152768102578)) (node (lf 1126021967331803290) (lf 1004410478975811604) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 68727329235005) (lf 828739303424589836) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1677910023) (lf 963875884313002048) (lf 1677910023) (lf 1677910023)) (node (lf 1564847) (lf 981884786405228598) (lf 1564847) (lf 1564847)) (node (lf 6778560549) (lf 14966734898) (lf 6778560549) (lf 6778560549)) (node (lf 3178765) (lf 891813885987192868) (lf 3178765) (lf 3178765))) (node (node (lf 1826977) (lf 1135006071808557072) (lf 1826977) (lf 1826977)) (node (lf 99135754527523827993837576) (lf 7527172404258653405242) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 132507057823949) (lf 1826908) (lf 132507057823949) (lf 132507057823949)) (node (lf 3178821) (lf 11140562982) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 155659) (lf 3342667) (lf 1044926379995103270) (lf 155659)) (node (lf 6509830161) (lf 9298140877041540218896) (lf 6509830161) (lf 6509830161)) (node (lf 99740291233316286277107722) (lf 8043699256020504772672) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16175194319) (lf 134155384815704) (lf 16175194319) (lf 16175194319))) (node (node (lf 109960827576452) (lf 3391869) (lf 12348784696) (lf 109960827576452)) (node (lf 61026049810471) (lf 1008918473160097816) (lf 61026049810471) (lf 61026049810471)) (node (lf 16443400389) (lf 860288693024784392) (lf 16443400389) (lf 16443400389)) (node (lf 7986798679) (lf 108860778528776) (lf 7986798679) (lf 7986798679))) (node (node (lf 1224996691971784716) (lf 837765199141748782) (lf 1062960569982320714) (lf 1224996691971784716)) (node (lf 9076653869361651925142) (lf 8265123215508996046876) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 778327) (lf 1564708) (lf 778327) (lf 778327)) (node (lf 2105595) (lf 1044916484390027284) (lf 2105595) (lf 2105595))) (node (node (lf 1269787) (lf 1080983768276009050) (lf 1269787) (lf 1269787)) (node (lf 11953832472922519257092) (lf 963880283500363848) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 16577781927) (lf 14965997628) (lf 16577781927) (lf 16577781927)) (node (lf 3522845) (lf 1044942872669356068) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1089541) (lf 3211609) (lf 1098971775351881770) (lf 1089541)) (node (lf 1466531) (lf 837765192095219736) (lf 1466531) (lf 1466531)) (node (lf 1679437) (lf 8855446067257749012544) (lf 1679437) (lf 1679437)) (node (lf 16175194345) (lf 747672307484622856) (lf 16175194345) (lf 16175194345))) (node (node (lf 1155085) (lf 819744752043212816) (lf 1062957271447273532) (lf 1155085)) (node (lf 1581201) (lf 7600842270470639566876) (lf 1581201) (lf 1581201)) (node (lf 103367511432038939215151126) (lf 105012488011784) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 17248985273) (lf 9003056017858387312648) (lf 17248985273) (lf 17248985273))) (node (node (lf 10403094675) (lf 112162266964044) (lf 10403094675) (lf 10403094675)) (node (lf 33539064422427) (lf 6863008546213539004462) (lf 33539064422427) (lf 33539064422427)) (node (lf 876645) (lf 1004411579695415334) (lf 876645) (lf 876645)) (node (lf 8658067569) (lf 9932832788) (lf 8658067569) (lf 8658067569))) (node (node (lf 33537050976269) (lf 1080943082922508304) (lf 33537050976269) (lf 33537050976269)) (node (lf 98531217821732469624815622) (lf 1080981570393604182) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7315742795) (lf 1062972120760156228) (lf 7315742795) (lf 7315742795)) (node (lf 3260715) (lf 127550328864804) (lf 3260715) (lf 3260715)))) (node (node (node (lf 13221666949) (lf 3473761) (lf 945853783786094642) (lf 13221666949)) (node (lf 7046750245) (lf 119858847760408) (lf 7046750245) (lf 7046750245)) (node (lf 130305886871693) (lf 8855419050058031251528) (lf 130305886871693) (lf 130305886871693)) (node (lf 16443662515) (lf 747672311108517896) (lf 16443662515) (lf 16443662515))) (node (node (lf 10537279629) (lf 100066497314840) (lf 891820484265033796) (lf 10537279629)) (node (lf 133603213631667) (lf 7527109337371195686940) (lf 133603213631667) (lf 133603213631667)) (node (lf 104576584825608357357961290) (lf 9396019212) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 16980599003) (lf 7231871351402665394188) (lf 16980599003) (lf 16980599003))) (node (node (lf 1243008891726479364) (lf 927843788759089210) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 68723570860061) (lf 9298059828740921819182) (lf 68723570860061) (lf 68723570860061)) (node (lf 1990819) (lf 122606955757610) (lf 1990819) (lf 1990819)) (node (lf 3187075) (lf 1062940778772611108) (lf 3187075) (lf 3187075))) (node (node (lf 86321998758028) (lf 8264925050528321617936) (lf 86321998758028) (lf 86321998758028)) (node (lf 48933166964805) (lf 8855337975369133785142) (lf 48933166964805) (lf 48933166964805)) (node (lf 68727060930637) (lf 122609103208522) (lf 68727060930637) (lf 68727060930637)) (node (lf 3178813) (lf 97867675353126) (lf 3178813) (lf 3178813)))) (node (node (node (lf 1122313) (lf 3441009) (lf 945857082320977976) (lf 1122313)) (node (lf 12550791339) (lf 927847081589604376) (lf 12550791339) (lf 12550791339)) (node (lf 1071978770998050958) (lf 9298140915524447191126) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16443662517) (lf 8560117987306438590472) (lf 16443662517) (lf 16443662517))) (node (node (lf 5301723143) (lf 138549404860440) (lf 111063962566726) (lf 5301723143)) (node (lf 134152768102548) (lf 8265042150715703230492) (lf 134152768102548) (lf 134152768102548)) (node (lf 53332555816989) (lf 81370236518420) (lf 53332555816989) (lf 53332555816989)) (node (lf 114852675792889672658288700) (lf 107761535320076) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 12282159251) (lf 1080969474624847936) (lf 12282159251) (lf 12282159251)) (node (lf 96718788228421268288241696) (lf 864793395116638266) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16443613413) (lf 105015306584114) (lf 16443613413) (lf 16443613413)) (node (lf 3326221) (lf 101161244229668) (lf 3326221) (lf 3326221))) (node (node (lf 1826971) (lf 9297996761853464100880) (lf 1826971) (lf 1826971)) (node (lf 110514274869385) (lf 8265060181606887161914) (lf 110514274869385) (lf 110514274869385)) (node (lf 16175177933) (lf 15838576735) (lf 16175177933) (lf 16175177933)) (node (lf 3293509) (lf 1062940778772791334) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1204357) (lf 3457359) (lf 8707908129171172032550) (lf 1204357)) (node (lf 15100813469) (lf 819740897712504856) (lf 15100813469) (lf 15100813469)) (node (lf 113813212455051) (lf 7896134310629814681664) (lf 113813212455051) (lf 113813212455051)) (node (lf 16040911023) (lf 1099008064269221996) (lf 16040911023) (lf 16040911023))) (node (node (lf 5033271307) (lf 3359103) (lf 101161244491832) (lf 5033271307)) (node (lf 11142328850567594819598) (lf 1080977167783411736) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 16376283332) (lf 882780300131205128) (lf 16376283332) (lf 16376283332)) (node (lf 2023655) (lf 115457848393736) (lf 2023655) (lf 2023655))) (node (node (lf 9731956873) (lf 927837191689322542) (lf 129756465823826) (lf 9731956873)) (node (lf 4362543159) (lf 9298239962830412316700) (lf 4362543159) (lf 4362543159)) (node (lf 1827031) (lf 122609640030244) (lf 1827031) (lf 1827031)) (node (lf 2105535) (lf 8560036929110215540756) (lf 2105535) (lf 2105535))) (node (node (lf 10537361555) (lf 1135039058432458864) (lf 10537361555) (lf 10537361555)) (node (lf 13758963909) (lf 1135017069340753992) (lf 13758963909) (lf 13758963909)) (node (lf 7584161895) (lf 134155384815676) (lf 7584161895) (lf 7584161895)) (node (lf 3490079) (lf 108857557303332) (lf 3490079) (lf 3490079)))) (node (node (node (lf 4630585349) (lf 3473755) (lf 111062083518506) (lf 4630585349)) (node (lf 30239724199943) (lf 963865983540641816) (lf 30239724199943) (lf 30239724199943)) (node (lf 59929625469003) (lf 7896125307828606435400) (lf 59929625469003) (lf 59929625469003)) (node (lf 1153054011731837160) (lf 891787497707962376) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 42333143965709) (lf 864770297789153296) (lf 111056580591676) (lf 42333143965709)) (node (lf 1466419) (lf 819754098697355292) (lf 1466419) (lf 1466419)) (node (lf 999917328870719638) (lf 1062954524547579912) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 1153056760913526968) (lf 7231790286609372577804) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 14161207443) (lf 131953476264048) (lf 14161207443) (lf 14161207443)) (node (lf 94905178124558541550600218) (lf 9297978763947629002798) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 106994141370981130044981282) (lf 122606687289382) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8657969217) (lf 134150351650836) (lf 8657969217) (lf 8657969217))) (node (node (lf 85835946946058649289785356) (lf 7084252365015470014480) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 113812943986823) (lf 1135026964945403994) (lf 113812943986823) (lf 113812943986823)) (node (lf 16846266603) (lf 13289119814) (lf 16846266603) (lf 16846266603)) (node (lf 3440943) (lf 1062977062656868388) (lf 3440943) (lf 3440943)))) (node (node (node (lf 4764803079) (lf 3162467) (lf 108863597101106) (lf 4764803079)) (node (lf 3825508361) (lf 900819985864507416) (lf 3825508361) (lf 3825508361)) (node (lf 1062962225558880396) (lf 9298239987019668127816) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16846315699) (lf 6567806576947399835656) (lf 16846315699) (lf 16846315699))) (node (node (lf 112710479093893) (lf 109955994902552) (lf 115461874925636) (lf 112710479093893)) (node (lf 8929043885775664726162) (lf 9297996768450533867548) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 104576584825607806998102042) (lf 1044957718492545036) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 16846250203) (lf 9002758782482003574796) (lf 16846250203) (lf 16846250203))) (node (node (lf 12147925139) (lf 1135009371618508858) (lf 12147925139) (lf 12147925139)) (node (lf 1423205656265465884) (lf 9298086850338686091310) (lf 1423205656265465884) (lf 1423205656265465884)) (node (lf 7852597349) (lf 860288695843356722) (lf 7852597349) (lf 7852597349)) (node (lf 3285391) (lf 11408850980) (lf 3285391) (lf 3285391))) (node (node (lf 221199) (lf 837768496401563664) (lf 221199) (lf 221199)) (node (lf 48933166964745) (lf 8855355989767643299894) (lf 48933166964745) (lf 48933166964745)) (node (lf 13429788193594314408012) (lf 1099000918181838922) (lf 13429788193594314408012) (lf 13429788193594314408012)) (node (lf 3350935) (lf 7231952430489609371686) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1677860873) (lf 3539313) (lf 1098979471933276216) (lf 1677860873)) (node (lf 15772115115) (lf 1080969471201902616) (lf 15772115115) (lf 15772115115)) (node (lf 63228026216531) (lf 122609640030271) (lf 63228026216531) (lf 63228026216531)) (node (lf 16980549861) (lf 74772696760328) (lf 16980549861) (lf 16980549861))) (node (node (lf 13892722831) (lf 819744752848519196) (lf 13288308806) (lf 13892722831)) (node (lf 93696104730989123407855654) (lf 7896125283639350624284) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 68725987057741) (lf 1098983322371915796) (lf 68725987057741) (lf 68725987057741)) (node (lf 141304224719085) (lf 111060070252556) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 14429905047) (lf 927853684363739212) (lf 14429905047) (lf 14429905047)) (node (lf 17248559289) (lf 1080966177230815290) (lf 17248559289) (lf 17248559289)) (node (lf 1892455) (lf 1099000916571226162) (lf 1892455) (lf 1892455)) (node (lf 3457297) (lf 107756703416356) (lf 3457297) (lf 3457297))) (node (node (lf 1564815) (lf 7896071233846752313360) (lf 1564815) (lf 1564815)) (node (lf 110514207752328) (lf 9298140900131284402234) (lf 110514207752328) (lf 110514207752328)) (node (lf 16980484301) (lf 16376389748) (lf 16980484301) (lf 16980484301)) (node (lf 3227975) (lf 8560172046994641551398) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1204359) (lf 3195219) (lf 828755793951522858) (lf 1204359)) (node (lf 1008911880453062800) (lf 918820090991050776) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 129207314800843) (lf 9298086860234290741312) (lf 129207314800843) (lf 129207314800843)) (node (lf 13577380161132323242088) (lf 630578718649188360) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 11476770955) (lf 123156241842243) (lf 1098979471933538360) (lf 11476770955)) (node (lf 11745419407) (lf 1135026961187029016) (lf 11745419407) (lf 11745419407)) (node (lf 134154513055892) (lf 909832137216704520) (lf 134154513055892) (lf 134154513055892)) (node (lf 16577880247) (lf 129751499767816) (lf 16577880247) (lf 16577880247))) (node (node (lf 720655664502898824) (lf 1080959579020197934) (lf 15838576728) (lf 720655664502898824)) (node (lf 106115288719541) (lf 900818893198131246) (lf 106115288719541) (lf 106115288719541)) (node (lf 12986944728738600517664) (lf 127556167467044) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 2056383) (lf 101165002326036) (lf 2056383) (lf 2056383))) (node (node (lf 12550627475) (lf 819734300642705424) (lf 12550627475) (lf 12550627475)) (node (lf 13758931077) (lf 1008918478797406284) (lf 13758931077) (lf 13758931077)) (node (lf 16175145191) (lf 13154115652) (lf 16175145191) (lf 16175145191)) (node (lf 3227941) (lf 1062960569982205988) (lf 3227941) (lf 3227941)))) (node (node (node (lf 2483200005) (lf 3244381) (lf 129753781469226) (lf 2483200005)) (node (lf 127005338427527) (lf 1135002771930857496) (lf 127005338427527) (lf 127005338427527)) (node (lf 51132458639373) (lf 9298077857433082495048) (lf 51132458639373) (lf 51132458639373)) (node (lf 7986896979) (lf 1044909887320260616) (lf 7986896979) (lf 7986896979))) (node (node (lf 9887797112474035109892) (lf 981874338628845584) (lf 753724) (lf 9887797112474035109892)) (node (lf 11289920813158002606098) (lf 918833290499686428) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 53332287348761) (lf 122604942032908) (lf 53332287348761) (lf 53332287348761)) (node (lf 140753864818872) (lf 76969840771084) (lf 140753864818872) (lf 140753864818872))) (node (node (lf 7748434236364146507923) (lf 918834390481076278) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 138001260044443) (lf 7527136368864564609070) (lf 138001260044443) (lf 138001260044443)) (node (lf 1876163) (lf 1004400584847409194) (lf 1876163) (lf 1876163)) (node (lf 17249050849) (lf 801731996492808228) (lf 17249050849) (lf 17249050849))) (node (node (lf 85837127663780156267462668) (lf 8264843985735028801552) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 127008023109831) (lf 7379535399074901999670) (lf 127008023109831) (lf 127008023109831)) (node (lf 16040943787) (lf 122608834773062) (lf 16040943787) (lf 16040943787)) (node (lf 3162419) (lf 7231889380094826070054) (lf 3162419) (lf 3162419)))) (node (node (node (lf 11208302727) (lf 3178861) (lf 127555295051826) (lf 11208302727)) (node (lf 1333122668064718856) (lf 1135007169977434136) (lf 1333122668064718856) (lf 1333122668064718856)) (node (lf 1695823) (lf 9298122895628379537484) (lf 1695823) (lf 1695823)) (node (lf 1675407238955417700) (lf 8560054936911655288840) (lf 1675407238955417700) (lf 1675407238955417700))) (node (node (lf 1171471) (lf 112155286855704) (lf 129755526299716) (lf 1171471)) (node (lf 134702591025331) (lf 8043645193033766928412) (lf 134702591025331) (lf 134702591025331)) (node (lf 138003407790235) (lf 1004393986301149204) (lf 138003407790235) (lf 138003407790235)) (node (lf 2072701) (lf 97865930522636) (lf 2072701) (lf 2072701))) (node (node (lf 12147925125) (lf 918839882200670272) (lf 12147925125) (lf 12147925125)) (node (lf 516143) (lf 864791196093382710) (lf 516143) (lf 516143)) (node (lf 7315693637) (lf 1004410480989077554) (lf 7315693637) (lf 7315693637)) (node (lf 3482023) (lf 882803388063301668) (lf 3482023) (lf 3482023))) (node (node (lf 1319067) (lf 963869285968166928) (lf 1319067) (lf 1319067)) (node (lf 57729259970569) (lf 7600923351756606799930) (lf 57729259970569) (lf 57729259970569)) (node (lf 16175177963) (lf 778328) (lf 16175177963) (lf 16175177963)) (node (lf 3473729) (lf 8560118003799113007142) (lf 3473729) (lf 3473729)))) (node (node (node (lf 79791760533807327459983364) (lf 3277173) (lf 882806687940509752) (lf 79791760533807327459983364)) (node (lf 8633913991695749628042) (lf 963880277192015896) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 12470512451469747699730) (lf 1004384089891045384) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16443547829) (lf 1098953083654209544) (lf 16443547829) (lf 16443547829))) (node (node (lf 13892706439) (lf 927831143905607708) (lf 1044943972181147718) (lf 13892706439)) (node (lf 101717107957911) (lf 9298077833243826683932) (lf 101717107957911) (lf 101717107957911)) (node (lf 12839492374438441861196) (lf 122607492284452) (lf 12839492374438441861196) (lf 12839492374438441861196)) (node (lf 140754468946156) (lf 9395994636) (lf 140754468946156) (lf 140754468946156))) (node (node (lf 31337759285257) (lf 981897979403911246) (lf 31337759285257) (lf 31337759285257)) (node (lf 614467) (lf 927847088434823232) (lf 614467) (lf 614467)) (node (lf 108203214782563847118569510) (lf 14966784056) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3277077) (lf 127550328635428) (lf 3277077) (lf 3277077))) (node (node (lf 2214830105) (lf 9298023783451228373008) (lf 2214830105) (lf 2214830105)) (node (lf 127556839309448) (lf 7600959383852160712768) (lf 127556839309448) (lf 127556839309448)) (node (lf 7584211047) (lf 1044950575089516626) (lf 7584211047) (lf 7584211047)) (node (lf 3408201) (lf 111061815083046) (lf 3408201) (lf 3408201)))))))
set_option maxRecDepth 524288 in
private def p35794 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x11c9228160a413048c15f9209029d4a160c59283909a1e1e4438786a50344fc123858707f509162c88244a4ff01041c9527da4360e4a93dc125249d1efe3df888910f219923d4c8870f511f2644387c8a2bb457415f527984de0d0293bc19b038d49d63329273872649c63f788808f4f47843d3526f8f022202936c06324ce475a935c05f00d60fea934c06b0b220f2a365c22f0da21b2c16d526781fa03e4016439386f60e4a932c50b0e721482899c1a322652f0e92b863694af2f0c18e8a56a4c70c7418b8a16978729ac18d8bc2a4c3080c1a5925f832206ea92ec1a501e607ea92dc20510aa06ec3c7c7e50f1d496636883428a4b142c29252578c1a182c2a95255819e073a929c05f24a3011c042524f86f601040a6921b072549361c483830939492e39e85ed0df549261c385c50aa53c5678a8ed3035e3faa923c5470046091a1a2c36306891ece3eb87b2a48b007c042524383460d1a920c05f048d48fe2c7858b0e5548f61378342857f08a415f523b8da20d1291cc5b1044e464a1bcc74106f1295e52b831714d548de1888173011548d6115858704851fd6072835d0c061cd48df86270f6b1fd43da523381ca0a5a1a3c363068d48c61b186d1068d48be0cd81cca45b489c87f522b8c2e184c2a944c98946132287fc227012a09aa295c7490a55433e87f90e507b2433a87fc3df07a643fa914c3df0ab20e4a913d1550ecd489638c870f0d79488e39786eea29b0dfc2d9914d243d43ae21c843521d5488601e8394a43f089c04c826a872b157c1ca47ef908e1fba3c0c8470f01487631a862f0e55486e3f887838fae1e0a90cc5430a8a1b7289fc591227d1d2e38f871b0e3208f418981f1054908fe38f871b047e0a92237c51301ee11ba10ec3610e9608741bc52178e821bfa436c625111e224443652158e660dba909c50b0e6a148a381c0db019e031c3818063005948462ae8035231546562ae9194a41f15842d88227012a463c134920da2aa1e6a905c63d0246053415f9209a3fa1df2903c6cd0e761caa902c3850a32145c1e551fb8e9647ea901c6ab0d661caa900c181029947fe04c8268a3fb22243df51fb8a26087429551f981ee047a8fbd1f521be158c89651f58aba157c87051f38aa619ac2fc51f1827a123217cc35d05f146b61ac91aca3df00dc1c851ed870a019408083caa3d7089c114901c848b08ac03582a1048947a617e913ea3cf028421351e5833a066421351e386b21cd48d791bf0fb2478644c87b4a3bf07940fb811ea3bb212c3c5c8910f15476e3fa88128d9b1b343658552a3b316f430d51d7845609128eac0a1085144fe115913ea387475486f91c321a547568ea843508663c0a8ead10b08823bda8e9c5c10852109401386d30aa547461268fa8a39f3a0c8e6ce9f08663a4a8e5c36106f147260eb810ea38f1b3c37f51c5832613528e1c43b08663bba8e0c6030c4d46fe3018235052d456e28c810122b546f6050842aa3771b4c24484e4a3733a0c74f84411c4546de8db90df087e3c0a8dbc43d08863bba8daceff224a110486d51b38a1608448d6852323631f84428c85310a146be1ae8317235b08441b951ab8d92065419a51a98a2a0d8c36d872aa34f013c1d051a58b461ad28d1c6790df9074632c813d05ad073e0e781df03a1464e29b91930bb14686091814ea33f0c7418d8bc4a33b15f402c83ae8f3b029c2a485470a8609fc0cf802c8ec71e7444587628d7f1f9c1c946bb8d7e1c4435d519b90c21e7a8ccc6e3088617628cbc74f0fcd0e361bd838ca32b1b942ec519390be222442b51918dc6199a8c7c223007608c28c6c1ab029d462e1118230a3130dec1ca51878dca175a8c2c3910bb2460e3f58861910a21828bfc6e50ccd1eae8bf87aa8eaf1d5c43f8666a3031a940bb830ea2ff22243f3517d8ac601041ca517b8cae1b6c16c51798aca08c28bbc6a502ee12e28bac20503ba14843c88899109145ce1c0863b024a12028b8c7a10eff21a43bf479383ba20d44488792900b20144448766a2df1a9c356872aa2db01341d0516b8362110c060408f8d9e1392046c08f002602328b4c5130a55458e1c391628bb7161c1818067048d175e2ed852f0bad459e8af8160a2cb16bc21b85d8a2c717140558428a2c31b641a1515f825e04b40fd515d8f7e222443c515b8c3211ba898c5190c3211ca381c1c3038a031c0fd812d22611c06380870f0e0544c611580dd005a070c0e29130a2b301a4016513b845e0b8489d51578a3211ba3fdc8470ff51fd644c886a8fe72224402474f8e9e1fca003c007000a1fd27d8c2871f613d562d885af1ea9455644487aaa2a71d4440348238eae208a8a8c57907591fd6195863d05811f0e3ab87c28ea31d443fa514f90122214410514d881a20363ad87b08f831764402888910bd1d6e3ad880c8f5b1f0444287ac80130024002847ea297082c28580770a4645260899147909e1dde4398776a28b05c40ba802ca28705cc0b7802ca2830394088513f80d6091a446c515082611ba3b0c7cb113222321b8c35906e11d7e30187350a1a039410785231092213c3b0875f10661ddc43884d5021e10ec312513d85ba04c416b513b8262193c16b513983c207a40e6513783320674215513583c607ac0e651338e2e1c3c13a8346a263019c0fd438f86f60e3a897c21106dd) (ReplayFast.packedGroup 6 0x47be363819106b613ec39882050a16212442587cb0f16216c19b8335037606f437886ef23de02542d8863d024602dc2ea885f22aa47f429b8269057e1a443038856a60f100495dc60125754c16073846307b2189a981c0e525fd4c0602580dca5ff0dc4960810ea5fb180c97dd2c925f34ac431252f78de24bd63c78894a5e713ec94052f1832a1352977c39708ad4bb602f91d6a5234a4429151c9a39206f2975c58723ad4ba60b5818ca5cf1ccc1b852e5833a139a971c60108c14b8603d8110a5bf07ac08f52dd843614a296dc19309ea4b6636284d4a5af096c74f52d5842e14a2969c41309cd4b462b0928923361762967c41322b54b360ec8186a597104c314c1a70db6139a311c6290e0e188a964c203258f1cdc1b852c58de21c2431252c3872e1172960c7790fc14afe39c8370a57b47740de52818e724a0295dc0e708c14ae63bb8110a56f217431352b5837a477429152b38c020e9423152b18fc621da957c31d06d54ab610d9168a5574a9c29247898f121f82954c523254f214443a52a590261dc2951c2af01194a862ce91c0a53f182414b529d8b0e490294dc1110ef6189a94cc8230fd94a5e36284d2a52b10d47c45293829e003c05f52918de2216c425528fa43e4a368a38110a51703440e45279a4f20dba940c37124f31f844288522a4eb1fbc3cb526d8eba212292ec05b00ba07ea91ec7590f2d45268a4921ea46f043c312877b8ef621da919c01d010948a62b19274a443183c31b5215876612ea444c6c51111482e0738110a4031cc427d8520a3ff217431247cd8f9a21528f9c13d0cb20b628f7c6ef0aba1bc2381c04b0e051afe2b186bea3a715bc8f951758a1645d28c2c37b23091d7e275875ea38b08ac94051b786ca48da8dac229241546ce115926ca35f00cc900516b807245aa8c8c55d232146962b2917ea33315748cc51a386b246ca8bcd1b7236945461b19278a29b145492e50eb887643aa8a0c441244144be01b9228913702648a6489986be48ca44bc367247922461ac9214872b0dec1ca488f86f647ba445c5b323fd222628691c4910f0df48a84885807e45e243fc565231521ce39c91ae90e30e1c8e948698d2e4692429c73b23450af611482bc86e70d641b9429586be0a52133c22704cd09ae113826a84db089c1364269844e09a2208c37f0821211e10691408a47142c29143a986fa0ea21d7c37d075d0bee1ae82fa852f0d7c14b429186be0a42206c37f08190bde1ae82f685eb0d7417a429986be0a62149c35f05250b0611482c090730d64897436f86b20dba1b6c35906d90dae1ac836a87230dec1c847e580820e3a23fc38108fd0eae1be83aa875b0df41d643b186fa0ec223dc38108f511f61c0847c89a3143426844d58a1a1352230c51108c1133e28684ce8f231f943c847e38fca1f8a3e6c7e50f991ef63f287bc8ef71f943bd41dd90a607723c6c8530f19206642988188faf214c41c477990a61de23c4c8530f1100463eb80108f4b1f5c3d2476f8fae1dba3b2c7d70ec91d6642387589087211c421476d908e1db2412c847104921764398870902f21cc40b480390e6200a3dcc8730f7120ae443882a9003221c400485b9122223a41ac89110692046448881090af226442b475d91321d72419c899106520a644c88289027226440947cb91321f2a3e3c8990f8d2166434887e908321a4420483190d220c23e9c8690fa520fe442883e9013221440447d1910a1f423b4c8850ed120be445882e8a6f222429b474d91121d3240ec88910391c3644d870c90af225c386457f90ba15fa29bc8570a6d1e6642d85368f2f216429b41dd8f2e07723cac79503b91e463cc81dc8ebb1e440ee40118eba00423acc75900211d563aa80108ea71d4c008474d8e9a0042118c2230aba08c219ac35b06690cde1ad833689af143426b44d38a1a134a257c50f095d12b628784ac8963143c25844638a22118a205c37f0815103e1bf840e88130dfc204448187021202290c50b0a411476285851c8a3f142c28f52658422499292cc36324b1023e28a808e8a57144c295437986c20de2920c22b248149261169248a4770d8c91d51e98b2247a290fc20f242546b639c91ac847f16cc90f40fd81fa08fa8f2c38723c9479e1c391e6a3e319648f851bd870e46f28bec37b22f94a262b0918ea4d3085c8b4517b845e45ea8d5c35b235547561c391d4a33b0df48ce51a78706469a8b6c38322d946ee28a91baa2c30d8c8b042a586ce0a92239c51908e50e861c183a089c31454270442d870e10b2213c387084d10961c38424a27b08bc89e446d8a3211b2235c51908d511c628c8470861b0d94186431186ca0c42189c36506250d261b1834886870d8c1a1434186c60d02123c22b048d090e1158242849308ac12442d3845e0b4a16bc22f05ad12361c4848c848308ac12043c9870a0f2225dc517097512e628b84b886170d94185430f86ca0c3a16dc22f05b50b5611782d485b308bc16c427f845a09fa1e5c38507950f1e1c283c687870e141e143c5870a0f12214c387085110ae1c3842a896b145c25a44b78a2e12da446c60f111913a628a84e889cb145427244e38a2a138a273c51509cd44de1c391368a53144c29445278a26149a923c38524d115462a89246a2ef145c8bb41d1845e07428c0c3652301176e11585daa50f)) (q (ReplayFast.packedGroup 6 0x32241958b709a2b36ac12d8c9e875f3464a3b8d092842320402b80371a3e0f442bc90cf0fce124c3a78d1509460eba867d47707260f748674c91a842364412d8c90849309246b9825b2842322aa4bc36306ca0d9c120801f05b61514121424986c60d941b382d505a6151400f8248a92b0d8c1b28db1289a3572a49c3d107be5232a48c0950175327ea108c94910f51dc1b283670482090ca108053003a150c64d8c9f08520f4422f8886a91f51dc1b283670aee15e4124805f19355236a108c9aa9170d8c1b394898b8a02ac13f54799a6251e41b383650a72090aa43d4751a61521600983a0a8fb150c21454799a6251e41d0942128f9520e93791aea863155ca18548188fe51fe41187f8a8fb51dc1b28367246a0ff2a3dc71706ca1c941b083270d021ad2a3cc36506ce004c120547786ca0d9c2c8806b049151d61b28367246951ce2d486b4a33715848c5919b22c94f9e04b93e7017d51c600e80dca8df4624a14d4290fe151ae01a856707ba51aaa36c55b00860f6ca35d36f231551a62bc83a8a8cf01841e45465813216cc2075463812e02faa30c36306ca517e09e865905b551762dc85f8a8b70fcca2cc04907411d5e3ab87a0a8af21842e954558ed202eaa29c45107415146001800504d61eb416047bf8c7a048ca2887bf057d514618d814d24de1992a27c32b15ad513632782d496f30d2c5bc544b812a02faa24c32b288f16c487f47698ed21e7aa22c3dd07252ae655d8ab9069a2b22a21c4950d71510638b87250d794fde02193f6a87f16141e4543d8c8e04ac23f543b94a250e652784ed14a950de42c8664a86b1994a19c8590f4150c631e8664a85f159431e942d8cca50ae44194298f4a462aa13c5a9056950961b28361064d508e38b87250d6950861b28367283f017c120541d8c061892a0dc35b0d8e215aa0ccb7b069a2dc23e3c7c70fb1505e39b92ff841a4bfaa0acabd172e0d3c5b846538cae194aa09c6c70de150462b9916ca81f45a40f19156a6b303c49ac53c9841e039c9e48524a81b034410981cca2b307ec09b9158a817069c36d84e4a8131cec33c86b8a80f1d1435c540581e603d40165403a5820dcaa00c19127ff1b1c19a53fd8e6213b429143bd877a168c1fa53fb8e721a4a9b9c20f26e51a4e107852482db1a4c0b682faa7f313ec0de53f78ace0e4a97bc34f25ed4af695e8520a643082c99053f589da28a29f9c6c525214fc6105818c826f04ec09b81faa21f443c783843521cd4fbe2ce83e8962313dc27c84eb16214fb624184b4a7d74fac27b84fb143d4fae54984f914514fa69418186a7cf13d420753e586c6066c0fd53e383360d1a9f0c19d0832139a9e2d31f278a00b29efc619020211c29eed2710cbd4afe10892bea6831b2497851ff89fa173c3978205268247fc94851c984021de43c691c8a7b302dc9ec53db81ce4f66100934127af451c08753d584de0d1a9b6c735041e4db23cac795021d05f6107850b02221dc43bb875d109e05f429253d3890612e29e8c07903194f3e1029340a79b1b1437853cb808e021a9e4c461102f205c42753c781b648ba9e2c19702aa07229e1c8750c494f0609882d2a77f05dc25d52918e624a429ddd3bb09061c6427253bd87120e1c27153bb8906138c25c841b22894ee620d81a509cd4ede04393b5803e05829d9c79110354a969528110a5ef064436392f7037947fe427870923fd4ec623184610af21d6c20753af8f021ec29d6c48322ed4eae3b787f0a7531d643d853a7839e44d40e6811f008e02049b453a58db209dc1a353a3808e497401653a1808e4e7e92e8084a5a71b3c969539d8e92149a9cdc4130a52149c0ef870f09cd4e661cb8454a72f0edc23653959fde09347c05393a46a44fc1fe5391a3c20a4a9c7c4950e014e3639f92aca71712fc0b58525095a4e26415884ca70f3a7471c824f1c954e1612d885d0c45023e249808ea707148c8a39346a703095c7d2537f906a212a10bc2170a554df696091aca6f7081c9bcc07702214dde1b89375837a1e343f0537381ce043a9b8c73f0a4d4dbe98e8392a6db18040739236a6d71cfc93441678802456a0b2c16702ca0afc3e18754a673064499c47b58c0646fc3da8624a6d3065c0cc802ca6730d3c99c5367833a07323cac7770f29205641a8814a537167403d929aa6cb065c0aa81ca8ebf0654364875ea6c71c4438c86fea6c31dbc433535f84fe0a229aec733069a4bfa9adc40326b3182423046538ca61caa9abc60905294d563f088510a491d6e3ad8796a6a700f405f53518b8609fa9a7c6d9068d4d3624184e50e3212e29a5c79b23154d260728603246d4b9e1a892e6a3df0d3c8f7534781ca043a9a2c23b06224d0e39082a4a68313ec99fc7310a454cf6427885d0eee21248f080e50c06470499dc89904aa0442979c35125e54ce63638336a66f1ccc9995335872e114a999c3710de24cc642d87daa65f0e5c1ff488d911a104c07f80fb09c6122c016532d80f20442995c6cf26530674969532784224a02992d2ab0c494c8e107807909864c86292928303194c7e06b815b03914bee39b92faa63b1e943f8531b80f2130c0899319a28e149298bd1e10ee14c56364840309a94c4e13985c6a623450c188530f81e2118a979c20325e54c362f48552a6170334062802ca6130e94349816d0961) (q (ReplayFast.packedGroup 6 0x1dbc3f387f3088200f46f685551b86331c6864dd5815e116c28985170a2a37547098e0d1c0a36bc21a84cd298f316c63084bf151953160da80be998f156c3f887a5198d530e17e913aa9831fc43b780be8eab208c3aa54bf8ea62024206452182d6082c25f8731250a1482a5ec5af086e133420454b98a2e1464a5c54bb973e2afc2778b9ca97301841f783c4a96f1fb41c754b5886a4622a59c54b0919354e6a987f0a963145428c94af8156171421640ef8c9e0b62075c0eb01de1d32a56c4ed14e54cc699886eca957144c28a943aa953145c28a9478a94f145c28a851907860f142a1801d0859529621f9188a9471a1437e4a9d829a49bc3334a239446528c54e84fb153d528e27784f5154552860ae81caa6af03c49ab549f840a527695b85228fd3131c41787e8a47b049431d923ca9371cdc300820d198333041b954998bee485aa4ac735243e4ade953862699af1cdc1b64cc1a56e1f7a65ed3310ddd31ee65e838b19ae145c28c8cbf049e096c6608c7b2927017c9238047291f0fd4045548d8e2a1c8c35a54518266123265eccbd19ae0104a28855907261fc43d28cc7197d521e17e8326a8f30e248f8547785e20afaa30c5150a3216e421254518a2e14641e683df07a231ec665944b80c20f12379c7310de550de36d81a7068d4fd61a8834f14c14cce39986c52665288e51193f5144950d63a186bca5bf077c96f51e38446478aa10c29b23ad114604b843908a14d7629a84809c4316141e34dad829e1dfe3bf876a904b20943e24d858e861ad46bcc7210c6d35d636784e09ae716e42144d6f8b8a10aa6b5c097087602ea094c3810252024c3a6440d812e16bc2064d5d85fa091a6acc6d10df5103621d840c9aaf0bf416b4d538f0605326a0c441072133de38c87110d071a0c37d47c1812e16bc21d87c108191f468c583550fa21e7a670c03b006a38825aec12b05820af6a1a918a846f00fc195812304d61ebc8aa87c30f360b04298918a83cb343c33282bd046e36245ae8567008609248c587a30fde0e4c34081e505e635ec3588ddd07b637a25aec567008633846ac918b0f461e043f7839316ba06cc6b74b5d9a8235cc6ab41e583ca07b45ae42378ace010c0f281ed05da08dc6ac8d7523161e8442c8cf716bb072c5ae4cf799ee35646a9834f0cd1354e6ac81e503da0d846a981cb1575354e1a6866899ef09241b19420846f159c021837b04920d8c1b38d5d19ee3654091918b0f361e8c3d28781029e06ac5ae935d03562d7419582371aa5357631e8567008650b26a0c151030635aa672c567198f010c8c542bd9a1e19946638d5d0492339415e82f31af20d941b083270d020bb215ec123007e0a1c6d682810ac236146a0918b06561e6c8fe82bca86b47f43cd537784064dda11cc12b0c8e120211bc249044a0d8c1b3836105760d2c58e8239046e1e643a685ad012209fa6b9c6b11ad60f6c6b94bf7801e0b0256bcbf717f213bc56b542186ce4d7611a8b1a8ff7216443147d58ff61f525aec36306ca0d845ae8b5f06962ada5e0cacb178a0d2c5e04d3181ca08349ae46658cca343a3bec74d0ef9199615b82490cca159c2b28d30a7cf005c01280dca5330e4c8bfd29908fd1996124824b0cca45fa91bc50f08fd45fe6bd946122fe12728f1cdb1110945fe1b18365219f193c16f82d49b6318eca1a4d31a92a36c416f8d309c1318ec8bf4dff89620e8c238466584920d8c1b293c105ba1994698c24b1af133ce15985aa8ccb010ca158365227633cc31c86651be5347e2e79236993f16c48cc4451899a103a124c249193e347c22887290e2e521c31b836706c236aa68fcd311a3d370e8b285af27cd36461b38361056934c61248d312842477c1b383610bde0ad264fcd311b86327c6c88dd384b6343a6e1cdc31a1e36442ad918b1a1e36442ad8249085e34c4a3b87a30fde524c1c84dc39a6250846878035194136ae06982b49b23521c6f44d51812e1032693c32b28a1347e698948728421ca438b836706c2477c31b82b49a3351243d8876d289534561b3836123be0ad2684c0f123c53416374919a849334c4a3a82489967152c13f4c958e9e0ebe3f38392849351e412483af0ab6156468243af9b56159c68f4249a8f234c41d78249284251dc6e18dab19660f4c02b804306ca0d9c1208243292e00742a185771ae60d8c1b3827f1aa2462c6c8879b065645543a7823f075a374c22f8428910f06cc0a742499a6251e41d78887049132262a185f8910f34c4a3c88872842096c3408cb8910f5084443825b1929221e021837b04460d8c1b2836704b609041219421292e523c00e8543191609fc31e8c8923161e6c3a785370b66221a67ec2ef05ce33ce1b1836519b704c416d43af84920ebc6824c918b7247521d7d4771a12347c1e894211902525c01b8cfd0d020e4c69387ed0c7a50da124c2491a0a508ca3b8d091a3e0f44a1083af1902336c68c83fb0302291a124d4231a2a3244a3b82491b86096ca3b948c849309241e883d3219d09261248cf3219e0964a109425191d33ce091825b249e06047044c91a8ee3454648806f29320f4c12d8cf303e61c9425d83fb1c122e3c25184931bfd5266a3b825b1b853246a3b90cf19225232867d4211965324668a824928ee0d8c1b2836707a232441208243284200742a1827f07f6) (ReplayFast.packedGroup 6 0x51129d3c213274d530620b80fb08d94efe35293bea97316042c1872aa843161ca10545b8ada516aa4ac56d22d9523e1379436a8ef148c40b8462a8df120ca18c19d09c90f1603483c4a6bb07a40f081c8a60b16f421652998b6a15a42a9527f80ca07ea740c21301ea07ea706ce811c1a42941ec90dc9c1b38347414e81a4fe3834740527fa14a43328f8c3210485468e1e88f94a2ff39747118e9f241e38e2852c3df07a643e2706ce9d07a23a3a703c65305b137ee28c80f703f5062e104818a9baf080c10682091331375641f88209b9f373c21e84332171373e85584372149355630080e70fc21f7c3bc881910ba4c140884cd38c22154a661c0e527ae487a658c7392345324e073860108c531ee021946e98f31c4c38d86f898ef1cec35a4c6d842a472a62dc6810d75311e3009494988b064c53e4a7f840a06ea53ec2050379235e6eb94b11aa9202e2898515189a2bb427d8c5089570f4493f40eb81d6378215ec4cd08722be2075cde70af60f5415e80eb0a26145c0f381ef0a2a12ac251880b092a072446b8a7d18ba13cc6364a7d8a2e145427c84ef18b5235e28985170a2a2bdc58384eb1611202e251851703ce07bc46b880b092a072246bc4a30a26145c28a8397188a13bc623480b872e2baa255c0eb091e376a15ec0eb091e15ec6f082bd0956376a284c4ed152512ae24a8de72992144c28b81e703de14542518dcd099a31b462d84f903962c1a15ed4c91bce0af46ed84cd1b990af61ea85170a2a376c2518397188903ae2bd837d057a145428c8595298236842ac80eb101633b463d84930956142466a8d1b1c1a37ec6b682230086191c46b85370fce0e44217843323ce373a46bc5ad0b5e532c6e74509895616540758ced0926202c6d085590af653042848cc319a632fc323812b0946010c94c450981d6142467647938946191c095917e8ecb128ca1e45099a6614246a78ca504b6344a284c57b1a660e8c2ca917107f512ae0758ced1a6644ec17e94d6880f1c8ca6a43a785be0b5a0a4c64d091903ae69980eb0af60e8c28b85150b2a0524326848d002e017ca4741499bc215ec0a484a31bb505262bd94c10a2e16546ea8681171d03ae6d0857b2982156402083930fe21e0c0a080eb029212641d38cad04b6346a1d3c5150c9a145c24681210302053c0d98c92829303ac7038181196103ae2bd83a30b2a0fec6d094c10ab201041c987f10eca1e0c3f38d330e2a144c28b87230a2a146453f8a8114fa2a0c46b91f126ba03ac0908125024635a432786bd0d02355a075c3a706fa14240a480eb0e9a08140c984070f2631e46568dfb00fe12ac05887948f27142425484a318ee1e4c268535d8a2a145c326848d0242493a8f8c1410a2e1454277849902921934090848ca2e3011402f915d823202126fec4cd26ba11426eac3a307e9370600083929ae3048c31e915d2861321e1118885241a222a3e2c5170a3237523aad17129b515ee6dd85170a32491c699453385fa44f215ec5790af635c439185950e2a1ad42bc857b0a5a14cc2bb85170a2a0af4a69838923e2124c247864d1b821d54246804107b6048400f8393249e48143f381811a5e32746b091fd28ed0af6a6b85790af614b4299857729b21f146fe94cf024a00fc0c08c87297234bc92082f105fa358415e82be8f8b53643e28dfd0af615e412d8c868f8b535c2bc857b0a6615dca5c8d2f2482017c6ae82f11ac237f409582bf0f8a1e04a6794db807e0532a3bd477248153663aa946d1bf9535e391859529ab1c5435e54d38a2e146469a92471b795346022808a990f145c28c8c9d248e321a939c667008649ca6fec5170a3237f2a67c49519d931ee676880b050e31eaa66c2fd05a9514e2b8804d28a5532e28a8519014210b2a64c5150a3211348f354c78af2464aa60c3d507a2369aa5ac74f2339452610791489c2b3864a5a8e1498f731ec24a8cc89017202c68954b58dd2365aa49c02502c14ece17e8240a4cb1fc4663c76f2921202e4058cc7296238160578288998f202ca30842f007637b42ad8cc70fe238149324cc79bda1e94663526590161464a30844b1bda145c673825b049e3264a498d2ca31f04c40b050eba9824622709c3df111d38161c883db1bc137f62bd85791bab33e49238d0a9ba3084439c8373236249926e1d3ab072111e63a684790a6d370628b85190af615e466f924719d136a69d984609b1b039c107931902211d5628b85190af615e469692471b3108e61bf823902561d526b8c5170a3234dc9238dbe9a9f011c6a6c05f011534fe28b851528a1347609882d8901752344058cec998f156c8c74239899a08e2405cded092a124c6638d1d012a089c4058e071bfa37446d483810b66156401e843523121f9c3f89155103a34fc6a38d710256191c23f80110a6e128c0298577240a3702405cded092a124c6638d1d1b9a16cc6a68da3099a1144407880b0f66208c11c8d5f1a7e351a6a6c5b30872156401e91890fce45543f984511a7e351c6b48d8d065608fa6a3c64f02620b8416c4d3f865243fa68ec71d03de350c6a38d4d1a9e156401e84cd296a1f9c40e82391a7e193c09882e1068e0b62663c493092a02bc28985170a2a0a0c22d8dd5198e369c6d18d9b1b52133487594c6998f37b46e18d1d06f6331c8a04dc386f645043f588610fe2)))) (q (q (ReplayFast.packedGroup 6 0x578e74c825b1f45527639a949cabc33a647d1824d20095776aee8f59abbe3d6471c55df84a2095c7a355dd9fb23da41268e68a70f18448de957c9f8f576c9c34f598496392a79ecf5904aa096c79e4f599eb209347e355dbabb6095412d8f46abb73e9c1269008a3b311948ec4683845e1a0aab2c0412451198631d866080ab015c02a8ffc97f32fe4ab252b78e6a4adaaecc81726b1575e0c89376aacb55dcab255d58e421624a939568aba708441048a82aba30844ae7c20911cd57360c984ef14fd572e39b8372ab931cdc3125505aa0a4a9e9538622a6ab4d548d655c782ba0bba992c735264957160f480aca363084439c852523624afaae1c7370c41570633d86b6ab7f19ec35c55bd8e6e1884addd2b1258d56e60f081f1023d56de1c2838307ed2fe6abb820904062892569cbf9069a0d445694bf997f20d2c58a55b581a6115aad9c13d093956c613793e2a5eb1b1c0c892f50de156be408884a8f9b4f3c3e69338ab5b10d484454fb8b1253eaac4c4f70a451c9ead489fe81471ca439385bf04fe562405181faa56b083c05b84f9256956ae0ae81ceab5326d44db834f13d11d863b09338a0d7419c83a843320d5569e02280dc936b0d341a889b4ab4b08240ff89b6ab4716d42fc4adf89da2b7aad0c2110a4956362f985528dd7216c3754683ab1a00b2085c10b0a4519ce38d86730bda1a0c92b55578586555c1a254efa9de45a21d8c0590761567e3989476ab3b279c1a889b2ab370f040365599a3e645daa96c7212a5a334aacbc133092d565600c802701b951c60099470aad73a64ab5908cab270b1432d55918922196aac7c153038d56363948727026a53e2ac5c27501595626053957097c32b845f0834f1861561e2778c0e959f0d345674bf586962fd2ac2c71b0e26528aac1c16905e92b361a68accab0316241e552918b9e4a42abfc64f05ad55f607b846caaf703d40365579890e12e287ace9921ea0f6488e5577842208141058a1a97232e5c5c984ed172155d6a3c849aaae72b0c56284ed159155c62df827eaadf3a6486c83d321e955b674c90d907be4472ab5c17f1e5d55a62c483c2aacf03d40b9806caac714e4ab14be398662b8c1a78be29e5b3cb479a84331e51492e57284ef185919ce339924aaa3b5494a8e556594ea07fc57055558c9e5552ab1c53b0c3555865de8351158d557e27e84f518c1557655383511659556e2de8428aab3004c00a8102aaaf07a41875555aa461272aa9c1772a460c4aaa8d52305d9553ea97893c8ec31d84a09554d834e46ea5cec4f709da2e728bac4ef032645d2aa5c05d02f1552624481a8aa8f1c4c3909472a61f0e949878524aa8b16042d5530f902e4c3aaa1c021078d55061e583f6aa7f15142a5861aaa7b078425c553b861e0c340b991d68bd717ac37c55398d02501aa9bc397094154d61d984b4aa67012c0b0553183360b0c1a2552f845608bc186552d8766546a669c61519a554ae1648344a5074a0c0c45529891250c233ac71b0e42121433a865aaa4f12e425a8175078d54961c483850969548e11783890cb2154aa90c38b08ad547e364819509a554768a284baaa37121425a5519890a45daa8bc73109ee147298ad11d21b20f4487a4815a62a20549ad52f5a5ea06eaa8ac7312641544e0bb8312aa231c4c39086b4a4b7496c291550f86461adaa86c06108d937ee1098dfaaa1705a4990550983d20c4a93cc73924f1541e39a8524aa0b1cd428e55039c723e241ef8fa6aa03010c8c454ffa2be05e2a7ec7290e4e1c84189833903f51a1e3438574a9f70ecc30d54f9827207eaa71c73529c5427e37486e5213d0ec62be83b0a9ef05dc18854f5803e021aa79ce9f22520f6487d54f189861a4aa2bd4570f3d042e8a3810aa9df078425d5101a0f639a41e99084a1cf080c868c35111213a4641a87da838307047528e91079e3a2a0e0c1c121a20f5c87341c187a60f7488041bf837e074c0e046838e361c4c341400180020e42a76cc07179e0c645424a9980ce091a54bca99074a2a5a7dad1f306253e7e7d18f8907ba38e2060c0c11f3e3e442188fb4a9d701ac8eb54dd80ce5372a74c483092d539e00a801d0115539602f805d0625538e2619320a9c3460c1ca54dd8606091a7c2c3cf1f2920a64148f851c6a0f3c71b4f8587ae0f747c24839842220e27c5c01529b920a671d8f8b07a63e5a3fec8290ff94a1694285249f3b04c416b4f8da2aa222a41cc73926aa20e27c3c137091903060608f8d086e3e1a060c433087a3e7205ec0c1000602f2710c3f100c2388230fc84f10ba187aa6fcf8908823b0a3bec77d029d537600e8086a9b3084c0e354d78c7a048c160470384561c0a35fc37b0d7d08e6114823896bb191c5ae531b840e4c6a8c2c55f2309429685290dca98b0254a6253f389da4fca9fcc20527f14bf639b92fca607083498152998b024a62661c20f198531162778c448957156425554a5807a52929adc0f126b54c560ca9314a68f08349a35281841e4a02957c207255d46fe1af91bea9ab159ca6a4ce180863382a00c34f28014b9e10192e6a2830dec8a0512f86f644ba445c22711152216111888490731ce441c54d580860e42a69d4d329aa255c1a58908a9ab0d341a888f8a9a725244b8834f11f5384e2ac8e1298f7159c63d54cf812a16c413454458ac6) (ReplayFast.packedGroup 6 0x73295ec20525790f0e2c283c2ad8f14a40ef848f09ca1c3c29356bb834a5aeab4ac0452d29225644a86ec870f1b4c1c384e6ad8b0a04a1b56c38ade17e2b60c32318d95afe3698553083e139ab5ec1a70db60d1244ac8950fc60dc290ac58528cd21ee34c9214870f0e1c2b7887aacbb1c4c388965cad77068401644238906546c9f684b70e321a840f491450aa6108c27456b988321382b5bc60f2a8954f629486992a79594eb298552ad6b0ed430a84708da71b4c36b8552ad67120c63056b18aca1b9c33056af8ac65292b56c0f708e15aae2c1869d0aa55aa614d93bcad4f0aa49de47f78a2214343fb56a58b6e16e4270487b8b72154a417c82f10f55a8e316872aad4300ec43f569f8a22143404c85b3082159feb46967f09fd5a763a18636ad371d0cb30569980c20fbc04547f78fee1d3c40487e70816000c1c856978c761434287847a9bab1434287863b09fe375423d44ff8a1a142c27f4827904e1e944425695814200b227fc6e309fd20b62638057105a1d3c1d556938a1e142c0c084c72d065a4640e882cad1f20c43fc568d8a2214342d78408a8d314442879468ad1701241f98088ad1320c4263514fa29e5a0ab43c1b12d063754280568583621402b41c50d0a1e049423e5681881659fe3f9883ca713015c1d542bf8c8e0afa207c5af081d12c6a839389096159f6372855d0ba558a60789628a4f3084493c567b86ca1a6c395530d8bbe4c326b7c0ab1add397e0358e5eacf316942cf8552acef1c4c238520d83620af274aca4700ee276a72fc591078d389671f8e951c4a397c2b2803b111648348c5567580fa01ec4ce56738d4212eaa16c565285959c603b8a1c8cab13f42788ac28ca31954328872aacdf161c123464b94f601dc50046498c961924395566d8db217141a3566b8b5218da970c20d25c157360aa815b24cd4a7e078929e9b070d44ae64d819b0636040fd56698c1208d444c53558e7208449aa56678d2e1a542a94789863a1e22ac6c5e32b1959963a3832518d9598e3008624a7e308349f856618d321ad2b2fc6992cbb0ecc90a81f108e1596e2d494349ad735ac402840ca807083403b93f1a80604423c4c07727e21e248d652aba55647029e8c20727a159662d19658a9c701f4a7146938e6a1a4ab2cc5a70d99595e39d86f8acab0ecc9ef5653804e10aab28c66b18ed593e34c84baac9b1d14293564b8c06039494d56498b7210b2ab4c3c32ad216362c6872aac8f08ac1525645841a4dba9a1d3430625052625081490931590e1068370ac5318249ac9629052d5906a01810eaa871524aa1563f8c024dba0a8c60102a158f6044805b00c211c2b1dc07b13cd58e60308088ac6f17dc380558f83c607ac06794d92b1e0564a0256358b821092b19c70f0e321ae2b18c6790e015666acc91809f6b05dc9df9177277a3ed2b17c67b0e0158b633c8c76ac5716942cf86ccac5320643dd52f981d637b20a8c73725f20db20a5c151000a052ab13c58507e216aab12c5b72405527e39a949e88c3075c230561b870a586a5f0c31d062e29725efcadd17be0d3c60f4b17869a2c5a569cad317c1588e39a8731186558865708c3109ea30a2b0fcc55180a0d4457755ed8b3a188a704c55d1c11490e13a9242ab4b159caf65529840e5692a8dc69d2a35511601b9444a9ef1b4ca9454eb8d9e4b929f0c6a529ed4ef62c894ea88f31b5c9f04381870211e28acc38522b136a62888da8a7774ef49dd47b586be1ed20b2c16902c922369de888ca56f4adca8355e98c5657a2b0ecc53189e13bc578561b8b12154ab0cd0911fb2093c7b45617a1263b94220907a8ba317448c1838ca4cb49941c8528384164a0ab0ad00904963e9ab09c017003e022ab08c5810ada16aab07c25f2c1b1ea43ee4bf198262fc41a58afcac17093c7805553aaa645dab03d607219a0f5486e5609803200840455607879e0f6c87c56059f464014127911c8c37160430d560387664efab00cfe71ef2093c86055ff80be3fb2afec1e909c920fe27f883f0fd557ee2188ef6a96b52d43f350ad9d9e06bc7884f779fc63ddc12790ac9e233c2c788824f1e5557e602080431e1957de7c490f39fe6093c86e4ecf9d9e3b041278ef2a023445487983d91d2d3d3e1a58bee9c9f393c7a7825b049a4042afac0f1237d57ce2c58242abdf57bcae555f1897e3092954ca6d097e30327f4cfe91cee09347bd51d1849a3d8a80bc7352552189276aced52b95187e39a861f0a453ede31e8ead807a48a2729d00b23a23a7a728ce51202e3edc1268eac9ca33944720824f1ca5394612d8e50abdf4ac4ae1536fa58e3b5695895c89c9f393c71e824f1d513b16762824d1da93f8612b824d1fc14c761288f509c3b38741278e249fbf3b1412a8eba9e9f3ecc12a8f4a9cdf33942b3804326dd39467a782551f6d391e42c87ed29a938c6672931d29a91d8e17782fd05d901fe01a807f0ec6462a717cf4d1c8e38fc71782531c61391e723825904963942723ce471cdd3d367ef825d04a2095c7a64fdf9fbe3d0412a8f709fbf096c1268fdeabdb157c2ac8fb6abd7156c2b0856721d93fb62c591d69c8f093c7234f7f806e48a273dc63d0ccd38ce7bf8e7b1c66093c7244f7f9fda3dfc12a8f429fdb093412d8fecabd31604af3c5690b5557967358f6d049a3f6aaebc34b2bad)) (q (ReplayFast.packedGroup 6 0x5e7e0f091ca9f07242c1928f83121e08bc48582e705ca1a14490834f2f3d5e8e173890aaf430c94485579f82ba23c2bcec20700ee061abcdc15d05d95e6636794989f0708bc116890b0682077c1a1870f064a472a73fcff11f06093473f4349834e0d226c1c4fb040a05041168325122243443f0878d0dd6360c487943712355e5e117822d24b15e5630982a4aebf51cc35d869b064d31b618f8c6ca7f71c64388975f0689211e42393faaf270c8442986cb05d95e4630c955aaf1f006c33c87192cb231dabc6c2110c0233025e1c01b0e8616a45e1418b897e062abc0c0a12601313662a8aef09ea3132ab7c6970b2532f6024808886db1ccc65e836ca19b55bc747d781219a0f3c747578b8e724fc2bc4c4fb19615e1e00d86d50db259e24a5c8b100f6252abc2d1190c8e418abc1ce9b07ae43dabc0ce83219b0f5c1ee90ccaeff16c401b9184aefb0d3c5c4577b9dd642fc0d88f24aef30814101820113f50d26117822d0db60d22bbbc203040222d2ba4c4fb0de1330639b8cc0ae3315a42fc4d559aaa572ab48c563072557061079348a8e71d0ca3951db8c06476cae455b78e765702a92c74718d9211e8a38846a61f1b4442952858d360c4292fc7190df9493610495caa2eb082c942418b82d6062a498c20f2519236616182e4919b1824987446190321f5c201846125b11bae1a7925e8713077c1a3438381b6073a015c6eb1095006e00d9525070600ac96a88d887070e0c1c48497126212fc34088cc92630e241c184970d0224c2887c3512e0d0b0632382c0a1ab0d44993447f8992128c09586472d2211fa807c261051124d639b86268c3f180430f48d991b224d27c6c20700ee5c0a46cc15d0d0249323d6c69b0d7106ee10181930375154604b85b304d5151e01d9718855b0ab4044453f83de1caa1c2c69b06190b06095832b05821eb411f402383360d0200dc8d907060e1498a88d9079a1544011853f0a8e006c7c640118022203c2084f8d99e60222228c7670fe611425bcd74916f122e688788b921aa10ec7784ef98e6245d246cc8d91cde3e8a45cc433117123661c190d89173110477c455187060e14ab788d90aa23a647c6853f2b6e151c45c8e989f1b3e34807824d1f5d3e3612d82551e91236674c88d90642423412b8fa2925b0a2c7c648d9ab6e24b245cccf3117201dc46c55bf8e7656fabbac209063a572abb9c7190df520562758814aee30394bb7c20f021d5db62d483f4aed70394bb4c20f27af4f5c29157678c06405abb2c777109e148abb1c16b1fbf12fc9904ec59fbe096c7625761a28e487abafc1df23955d767288e4f0dd238cabadc21506f15d662199106805700ac1c1801b0712126424b868102c147be8f793cea4db49b428f575785860b9aa92c6992a495d561a79412aea702dc8a457518c1e11aaba7c34d264d4c5e9b9931726ad44c60809130ae9b0b0cb754789897e1e220cbc19702a6072ab4dc5a92d355d2e2e79016ae930d4455c4b7996f22ae2ba3cc7b20f5562e0d1958aa4b70814277925aae8b0d34a0957438b6a16dc395555387721a94aa957418bea17942a9573fa2423cbc8828fa3190e40e2b9ec6f509412fee34d940897c71cec35e47618e6213ec3b04b1797c62b5658b8ad506a22fea58bc34b162d57c653b95f1185d5ceea89813d22ed5ce62199088abd72dac5298319170d55e634c9578ab4b1c8438986bc884303ec2104f91abd656947c885551f1d5cde33586770aa55c063a39700ae6b06bc77e4d598e823562b7cd6f91e015cce34d83129923113c6485519870a0ee4a8c8552ae6301041c84bf786562fdc13544218842455ab97d2dd01095cb634c84b8ae5709bc152537f83264dfa959c0e7097a4acc40b86928b4316841fa5729840a13bc29157279ef2095c73a572589f2405ab91c83303ae134a9f7d507109a20049f75721ad9a5982955c59d0e6a130c955527da4fa052aa89c6a52a255c7e1d996acae3b09dc36c8348ae371694b335689ad121fe2b8cc63b285901fe442807f0f4602dc3c0814aa5834b0408652c986964b22b8bc3191da906f60c8834f03794dfe10284ef24264dfc2695715835e2ae2b89c1b315715c4604b81b5087202fab87d44922aa1e6c944570d8b921162b85c65305b5347e3978d1eae1314f42fc41a18342122c27141d5853e475a086c10d03aa044a1aec35d02d21e42b83c733032613d49bb56c181ce505a952c0e7254a324aa95c52326fe135217ac6d52a550a6611a82f505ee07643858298a54f4a9c90f535b8e8e5b028edd1db26b55c160ce91c7050e0732b81c23501ca180c44c931702215c0619196ff8d361af2b7ec4c30a495bee2a1854b05b254ea470c8e111ba00b215fc12b057d4a5694a8f9aadf343742209128adef16e421554ffa9fe07ea6e4c4351b9156b677295ad20f55bd61168288ade71154b24845c8ed311047d440b98076462c3b480b8ade3447c882843b1df95bbe2a685410bf1591e1169646addb4efc9de93e0a9f30d940b794f92dd71a6c18756e9a6d2071ab73c039035e02fab72c34f17b95b8e1b1836505ba0b4ab70c209041a26b2b6fc5b10bb15b7628b851907da0f0ab6dcd3f092d5b6631d8480adaf15c4a2e56d5889a5b4e02680dcada3137424c56cf8d3212d2b66c67d0cda154ab65c3670c2e1caab64c213019e) (q (ReplayFast.packedGroup 6 0x25bc2e7895c8eab08ac1168fc486bb08ac7a385b1045a172414480af045e08ac2b08fd1069212a44b4850d045e08b41a0818f06861b04194811316ba134c41d878f037208dc01f812301d2462c1ae875496bb191c6938b5caf6324f41a888f6a66f12a40899337046a5ec299bc22f045a0d040cd83430d8254241a4893d128223dc10184f52e0e5e9c99b57b1869208bc11683430682066c11581df0e1e5ec44818feb2f6b13b48b48904af6308acbd88feaaf67080c99b57b1845e08b41a081df06861c3c1a484fb09ea45a44c657af8802455a254c2af09515426117822b045a0d0c1a087192a1112a6089822f045647ecbcb82b1095223144cb820f0e6a4cf434988ef00ee12fcb81898b2a26251a254c2b109525eb648e8936895347ecbcb891909522474455575d81b64d9a254c1130c061cc411580e5041e4cf49e793fd11ca02bc9a4810f0b921de4bae88750951239608980e50c0608b414485c90c4a21d43bc937b11ca231c9b3c21526cd5e9e2e48e04af4708ac1168fbd049a3d4abd0c5410a9a08b42fc959505115e5e48e8932adeb0c541b54f4984a23d2248ec22f064a2472b23c321045e08ac1c2563f862a5856117867b05cd582e33c86baa59b599446544a98b2a189a089c113055612a2930ced12c163b0a868c7432cd53e0e344831292ef1ccca09933312a60d244c64921886e110c77b44a982260aa425448c38456394a254c0210456006425480852bb922f645e822b1186586248ec68105cd230e1159614917b08ac2ca961904a609647a344a99242044c11780210456006418a84a91186544c47885950d560c8c18988bd010a07c4af096470bf6245c1068cc0922f25ac46a84bf12cd23c6010822b003202147e348eb845e08ac7e78f61049e417a471c0e727e112a608982a71242264c254897b022624742a688f1004e10a4868896f196213e4275890729d6263a461c315022612a449088f1045e00841158019010a3f1c2ca86b1054e0c9c17688e31186260c4c9896f11d6039c39c890c91c70504490811311e222f447186230b9258bc48b85cf12f225dcbc6895c917b248408988f1118222f4bc688b491c73e0c46a949b11c53e0e43a877910de1e1c1038077259a4dea254c113054e12a248ac39707e912a67c18921022623c448a84a91186260c4c9896f120e039c39c891d21a225542fb834b2dea02bc97f44a9922a3e0c490811311e2247493094d30bee5bd405795c3095225acaefc9050696254a254d4d30a16083caef896311f62524073937303220d6c3b887770f2a204c427816319261a4c1d184a912ce4d8c25d55df8e6a577c1a588ff01ce243446355df8e6a253c073890d11a1570e45a88b10696229248acf83045a036cbd682890bee4984ad58914a807180476a5261804208ac00c8f791fce09340428e74a1a3248408988f10456230c4c1899312de25544cb80e7069a3de47f3824d04965e2a7c1c2a90225335eae192b119ad3b16246849a9c4b082418e8cc09aab083439b8d549c3b0834ae54d839c4a3aba490c527045a08ac0898713123f0a940f18528923b08bc1168341068607ac38d964692373b1470e8e1a9233008400c8084922f23144c2897111de039c39b9402922b24a449c834d1249244e106963e92230d34b21490f8b920a22486c31d280523c608086192c8d232630095c886df0574a9b418b833a5bca089c11311e23e0c488890d12420d440c5802104560064159836f2dea229e31897a686df24344908f831222044c47892e70fc21de43c6818b0566229c1a8836f123a080c1ac80af2b2a5c1c48d83492736243c48b81910a22039c0db81dd021205ec464490d86de4dc448e436f822623c40c58f83122208b439c836f12425e5c39e85ed121e0a2405795d709de1bfc367891a86df3e0c4888739022623c4101822f045a0d4427d836f121e0d241a1891b0d825c1c99b80af0b925bd21b7cf831222044c478820306de02bcaeb41138316044c10b891c8227044c0c5890b122a13dc275892112361cf42f691c69217036c2f796f482275eb4487818b1f06244415988a7041a085c48e836f015e3e0c488820d0e72148c4278777045632c4aef811286df062c7c189112dea17242f68921069a1b1c99b418b845e5ebc0c588f12f36242a0ddc6cf10a5062e0c59797121e5ebc7c18911123e1cdc117820312160d2c17682e702820c541b787e10f1a49840c597af1f06244438085f7122a5eac279891d12361cfc36786fc8317242c4908f831222062c478835104065ebc48f822f121a43443f087df0f1a217417682e70282360c48e8913121e0d2448d84f50375244e7c1891106a2080c39b819124c206dc27e84f5015e245448d96f527361724b318916921b3e0c488822f04560c5446483191219062ebd7822f03160c54bd1418b9242247c7c189112f5a243c1a68cd72f425eb448786c71f0624441a687370fba1f843ed87df0f0e214442d885d0de24b5448e84ed09ee246c48a819d01b650340e79139114e23240a0966329e2062c48b891310f62462486c38512195ebe340890aaf5b08bc1168022af5713e499357a98bee036cb7a57a7810a38cabd0c22d0b92173c14480db12293e0e7c197a5121a0c6c4644f83af4223247c1802100320abc453808500ee3992bd2c323045e08ac186830b0e22) (ReplayFast.packedGroup 6 0xd344a947c38f7212a4a69811305161f0c41d82b5019e5b240ce8889069a56ac49c488992ae13b44a8483b8e7212a4a6981130566242c41d84f7118a039448688ee907725f41a6894c8f871ee411687c3056620dc144863119620c5445e48378e72084408980af106e0d349c188b0906f044c9c188c48f871ee4254811305160ad425494d3019e1ebc3e187d7ab5624923e1c34d132224e41a686c925e220ec3f188732c8e251a3dcc4a929a625c44b58731052e24a429595aa8f5f0674b6446f182260a2c11588b5056a039410786310a46576c94643338176001c254833312e223ec4a4896b0de20a5e089828b09da13dc4b4895d033a242c14b46f1895225c439886c702260a2c115822d0a560a242e4941311261f5c9788969033a3fac7be96c9049e0ad431890ca8a57044c05780cf2ed622d2199c0bb000e14ac4ab8909132a4afc3ef885d0fb21ce4089822d066602bc14486f10b920acca0e899686671ce4285811306be08bc115822d0aa244e47668ed91dba08d41478333128e3e0c42b45518e72044c0679303118914ae05d80070e6615443f087db0ef2216c29587af015e1ee406d80cf0f861816089860512a5206e11593948f87044c0148021004e006410884f711760394084807711c11ee6057811311f2241427b88fd01a634c445247af81761ccc2a887db10b614ac3ef885d022608b414485c90f5e241427b88fd0bde507448347af8e6615443ed885b0a5608bc11591390de25b24b99819d022608ac3d782351fcd1ebe4a184ed12811d5618e8317119d1bc611682890952044c14580210456006445382b48aa30dc495f95ce8a571ccc05d8007022608b429586f10b920a24057932712a6241406786048a571b1c9938952852f503415a40bb800e12a408981ab29a602ec2a8852b03ae06444a4895325ce13ec3f087d90fb61e348f0885b0eaa1c2414b82350f1f24ecb2389248eab1ccc117822d2f661bbc2e4865d051202bc0df81410ea914ae25480070356534c05d85510a561f8444992e712d61bcc3c5884b279d1bce116894912d61b1c39893f92f4e5d22295c8510952001c0d594d30176154429593cf12d514ae3c6822f045a4b9c3ed885b0a56254c27d93f914fe02bc0a082890b921bcc32e875585da2492295d2e70fb6216c08986c70e661e34116834909f613f44bc852b0dda172414480af01a6181669888c08a570d2427d84fd12f224cc32e8203022608bc11682ed05ce05040db80af051214ac11a832112851546254939d02260a2c96e82b48a5710bc1158f431fca112c63d8fe289af044c145822d1b560a2226ad2dd2f4111be318828886bb08ac11682890c6238ca1a4d2e70fb6216c3998191045a5d14bd39376817712a400381ab29a6255c05d90be847f01dc47740bb832212a44b882030176251c1a4899509de13e44c8897d06ba08fc4c2435d882642d21a4c22f045614a40f083130e22149a11fc11301e218241af822f04564d646d4881b02c61f8cb7a830a8177064425489710406044c117822b045a08d418b8fbd1f923f941b583330fba1f843ec87c90fae47840b6929f1316261405d823f132213bc26b899508ea54f211fc1e1046f120cb9640bb846e2644209897d09f202ea11bc4ef017714a44ca4007895208bc116834906860d04a8486c10e1e063c0ef819b06ba25c44a3899112120c5c1018007046e02ec26a423790761f8c8d695cb132a14ac4cb400782260d74a848947046a12a4117822d0682066c48483491322077c1a1870f0456001c14480bb1e961d54116832904563f142b08113051608ac11f85b322aa1e6c42f85d32316187401a82b50232392a05dc4ef22d22652003c32906ba54244a3822f045a0d040cd89090802044c11a84a904560a1c0038fbd1e863b3411f92270175001e1ae9509128e08bc1168341033624241438113046a08ac0038ec7036a3f12003c35d095225c4117822d0682066c4848939065254244a382870802044c11a8317045608fc2d980990f621db4003846f01763b247658ed7046e0b8c75940bb8a82153401d80bb0bf225f415980b7118911be1158ebb1e823d440d782e31e11001e194823f22aa1e6c3d787c306ba08bc11683410336242449c9509128e0a1c08982350456197417680071d7606d45ae4007845e08ac43f800700763b221aec22f045a0d040cd81df031e0d0c38795090952044c99b97b1046a0d7447d83170c0a08bc11683430e360d040cd84a911f61ccc200846f0692240ca8497b103d2077c0c7870f0d821c642a884d308ea1e3c65889048f1f1e3c1b987dd0f9205b425c89008f1f083495688a488df044c41b883b0f721f8c94f91ad06e623fc482820d08de2292302c349120645a448284ed10e63a4496c4551af6a240a1aec113095208bc116834103364cdca8497b1046a0d241a8896909ea0d743c785508177044c145822b045a10bc2f782b5020a524405d80971f81154600d822d06a20d244b484f5022608bc1a0819b2a125ec411a83290a9e15042a6822b0a923f147a58ed31e2a025401d8b5d0f361e8c8aa876d0aa243fc44490010c0a20dcb2987b9085e226405d4b5d84563d2c769803b19ca21fc7fa849520291e3e14387558456404a1aec34909520d444b484f52a1208bc116834103365ec42e482890eaa0d74bbb82b301a6))))) (q (q (q (ReplayFast.packedGroup 6 0x46fc3de857e8663044c11582351d990a360038113045a02bc14485c90bee17b44bc8993016e180c46082af25f625aa0dbc22d000e044cbd2828d12d6241410181b711820acc4c986030e6e0cc405782890b9256f42ca869b2c590cc61988979045e08b4003925912a6575c27981bb131906de14697a512d624141988979045e08b4003925912a60224089822b020a02dcaca8ecd05120a3c2f68993036e4b22198c22f0456544c4c4850f040608b4003925912a6064408985f70512034c46080e506621f841a4836a8663001c089835f045e08ac26b81dc851b5e94117822d000e4964146818f0aa20cc42fb8289015e034c95f87e10ef21bc447c88a5032a4dcc48192d311fd1bc60c7822f045a001c92c8191032622c44a8937325a6253a198c22f045a001c92c8331129a064447e4331845e08b400392590aa21ce40eb8331020a565497f9327051202dc22185ed0de115464a4819111f50cc60e98089022608bc115855103220cc447d88a51eba3f24159828f120e092c1278cc08aa308bc116800724b223e4bd58948851b08ac08980890aa20a347f3475390c21d4a378c2110de2044a379c8fb09f225722a8d7a5000e044c1458551056a17b430244d782c6135a302d631000d154628597a5045e08ac003811306be0acc2a885c90bee181410892bf0fc207740b197328de3241c301936e8c0b044c47d896f12ba08141484551800e08bc115822d0512046471983850d621c0226bd3630625085eb0a8006811302241578021045608b400c8f571f8609340428e5c8113044c145822b045a022447d896b040a085c15a833312de257430184f9293e405c2ca85c91e7a0a2408c8e5c842f001c089822d00321cf415985ed116a0a24057931712c6183cb35963d12b201ec72e4089842e08bc116800724b202241a5890504221ce426b82b30bda570c14480af02260394115822d021e3d5c7e1877704961f7c1b944d7842e02241a588f502260a2c115822d056a241c26b85c9051204647e18e5d049a3d5a26bc1130c0624141088ed5062e591c47b4089845a3d4c117901b04563ef4089828b01120ad4bd1824b049e396480f902b02321ac476c902f095300eca174333852e001a044c22d000e1b7c30e82b30bda0a248169595085e175c43287ef045a3d4c1158fbd00420064bd1824f1cb240ac044968b079a535481242918c065c9210bc22f045a001c92c8953045e08b4003925911f2085c4a4811305160ad4117822d000e496408988b101ca23e4102873d0bda0a240579317129e183c1998291046a24ec25484d58fc21de4084807711a112a6117822b235a0d2618a83848667044c45880e50f761de4084966b1295085e117822d000e49644a481130566255410b894d052f17dc26b42178c06081427c9213293e32c44248253272106de3ef885d0fc21de4089822d2b925e9c9a340bb8a1e14344c34007836e085c05d800709520a5c0d594d306660acc08984d70b920d244a4896f0c061cbc26a84f510da4f3226ac105085e4b744b584fb040a1d8497a92f728ca00e4663880e8693135c2e4842f06924b7497387db10b61f643e582030e660dfc089822112a6264c4bb86c728024ce430195bd09ea1bb431e85b328ca16642cb875a86934b9c3ef885d0fb6216c399842f045a5d2427d86c712aa232444d9028866712a400382970356534c0db8217022625c415984d7132e172497e4297836e085c05d84010952044c069829712e2242415992d5132e265410888ef25564e644ba4297842e06dc069800709520a5ca6983332b5624a2199c34d0fad0a5e10b81b701a602ec20085410a920a5c9cc8cf2852f008411580191c664e64045423faba225ac10588d4836f085c00384a902260a2c11682b5121617bca698289015e06dc47d8909114a1ccc072820d06e21f843bc87b8836f044c0db88c501ca001c25489712eee0a2c15a8217121608b42f78289015e534c11f81090eee1f7c95788ee847f06dc11f88c4836f12a4003811305160ad410b890b29a606dc45a8297022622d4072894903225ddc145822d056a17bc14480af02121dcc3c5885b273a1bca14bc07711a906de2549777000e044c14582b5042e242c11685ef051202bca69842f01764b9cb8387e10ef206dc45880e502125e8c2d9809928ca203413541b7a5ce1f643e587e10ef21e34b8384a92eee0dfc0898221069206449ce9401267213ec0db809928ca2304091880901ca042403a80710ea5085e05d8007095215042a6822d066625c44ae8217056625bc2fc85cf051204644614217895225744b88113051608b415a835d29a6085c4b58731052e1bc4295828886bb08ac7f38f79049e09348608e750c62516c8618433214d0cce05d8007066612a4089828b056a08b42a0854d0bf20a2406794d309aa0d7425494d312fa25344bc88fd09f60d221aec22b21863f9c7bc843b049a3bac08c8e748667001c159822d06ba0a24aca821706650d76159863111e10cce11682b3051202bcaca835d132a154441d833286bb02bc08987330c0a0ccc41d84f7260622ea199c837264d02ee00384a901760ccc1ae92d511f50d761ae84a925aa534a1aec35d25aa24221aed2dd0e6612a4089828b056a246410b88a501ca0834b2187e106ba1de405787b9821201dc4634333800e0ccc3dc87c3132a) (ReplayFast.packedGroup 6 0x88445d895d113a039410792bf0fc21f643bc81dd0f9604248d5833700ea01c440d812704c61d4c2eb42b9822625a445f873926050a4605d90b4836f02ec1158fe701763de404481b7019e08b414485c905720a4405d824b049e0aec089893d128a180c66b42bb811208bc115869b22720c4a15cc21702260ae413181b7020a02ec04481ab000e08ac06782351e863b3405c85650cf23fc215cc0bb022608ac11682351f790a4615781b7852202240db9665126d0a4604481b726b6001c04481b7022608fc14882150e825c1410b82bb036e0a4408980e5011246fc3dd877926f64b32148c089036e5994455423f81125ea40034217845e08b40039259042e22c411f82b1069108fe116822f000e496414880af0226085c45880e501762554a0b823e852308bc116800724b2085c45880bb02260a242e485ed12aa180cb22823f85ee252210bc089045a001c11f80d1042d08fe117822d000e49640448331022608bc116800724b20acc4aa82af1292180c4a68089042602ec2a6821126de1724067842f039e073489b938f238502ee197823f011202ec0678007045a0a242fb85c90566041408982b912f6180c76a8291125d0cbe044800726d602ec19794eb047e033c11682890b920acc15782130a820dac26a91f92afa0cccb1385fb2b0a22f418a89371daa25ac237896889ab044c4c1898112fe180c237c4eb202d0dae117822d000e4964089860901e20dac237896b23b62632237c089022608bc1158735202e1ed4275913912d2250476a831506150dae0898955132620544c7433381ee455a197c007045a022406782890bee153489b96c8847f022405d8007055e4dac11f4291ac7e001a076c19501da259c4b5850b02260d7c46a891702d649b2076c0070e7a49a404440bb89aa0ccc00380ed0e7a0224089822d01760a4449e82350bda242c14491c712ba25a4196936b12d50cb6057811301ca083c275810f0a561dc438391e111310a46117822b2a2602ec19989670a1e0a4408984d501ca0dac044800706be008400c88d5010a081c03b816b065a1d743c2818d26d6245a196c22f045a0cbc1968e568523235418a822f04560c6c1c2893c817708bc11580bb062a0e143aa40bb89aa044c07280bb235a1f843bc93472f1602bc03780ed045608b42378fc681771354089800701da08b405d8291046a17b414480af268e154610687710eee47843ef88990e0e0dca148c0890522001a05dc0ed06d61354044800726d6001c39e85ed238e02ec0ca898c817708bc11595130176154226bc4d712f11546106811301ca001c1af822d0bda0a2405784d70f2a08bc1159513131205ac47344d781124dac00344d586d6044c45584d5046a591c45744d5845e08ac26a832b1f9d1356115822d1f850dae07682b1045e08b40039259116203b41a4c949000e0224117822d24b20d243bb87df06d646b4198436b845e08ac18a8317070a24ea1a4c22d000e044c2f68289015e4d1a199c2b101d90cc69b5895281db06dc07682f7822608bc116800724b222c407289552f4a24ec8df87bb0ef24dec46840ed836e247407642bb928224fc3af8291a6d6250a076c1131156039449b8007011206dcbad83152f4a248c8df87b70f9203b2132c7352b81085e2fb82888113001c9b88088836f044c14582b481db044c11a81050042006404288cb01da0cacac140ed822608ac116823500ee3912044c0892f2e03b404482172f5903b630287350226180c132808906d203b400385c90bee405c0db82b911fa06d49a441b784ca022415781130c06172480b82870e6a13e427588e5114902260448007125225ac132821712de58bc08986030b9217dc37990168113085c0db80ed045e08b400392590226577c1328089051217242fb8291120e180cb8b88c68523044c1a5895505222532044c22f045a001c92c80ed01120d2c4928297850e58ba146c31719610226117822d000e496407681b7011223e41958113045e08ac11a8fce842f06dc0768089045e08b4003925902260ac42f682b30512570c05782172bbe0a3447c832b046a0c5c43987dd0fb21f248f082f70e162262146c20d022603941a584d510e5085e159822d000e17b41449595085e0ac430e81b701da022411792590dbe044c013822b12d623ec4a4832b046a3f4c79f85d710be219c3f987a519ca3f2cb6a8fcd1fa213bca3241b7800e06dc10b828d056217b449e89290642001c9b1954e842f06dc4a1896b042e24ca146c1b7051a25144b78937042f0c7c10b428d836e0a340768089045e08b400392590226180c14b894906560ccc379949f0b2a23aa14bd7a5123a248a146c8fb2f4a23da0dbc1b711ee591c47a41b7845a001c076822f24b20d2c3c740ed845e08b40039259036e03b4146893b11ee0aec49e8739052e1cf42f68289015e575c27786ff0d9e250214bc93d000e5eac14b893e857708bc116800724b224ec47b819104ca044c15782b1115e251439a933d2e524ad44a09799127d0ae64ae82af11750a361158fe7046a044a132c211041e081447d82af114903b60db89430112044c117822d000e49644a98263120a0a341988265113e1b7c010822b00320a1c11a8fc91e863fbc15d82b901da457472440ed8ac2044c11a822104b600d48c5879b0f3e1d3429b886101da015c30386910ba6)) (q (ReplayFast.packedGroup 6 0x5234499838b0df21b8c6e288d792e225d237cc933085e08942b295010fda21641c5839512b252342be8497126652a46b08ce312ea34fc4b3845c8afb159473d4395844a1be449e88d706fa24e431c89550afa34ec6968043072925562b28223126610bc4aa95011b5e199c43c85370b5e16c46cd94b11a8525562b293dc91af089437c837d044624cc2178d3d1c3236cc2be91f52a021f9c49c863911ad24f611286f906fa088c499842f127218e449e91f50dc634f46d9857d2a021f9c46bc5370b5e16c446b493d927a386237ccdf10e2a1c7437c8df70dc625266f085b392660e5c28985170b661e5e6398953153516ce49983970a261e5c2d984bf150d1e5e2898519097a0e94635422592b21c5438e86f9291a145c28a8d2919f2349466e855d12ba0894371896912aa34344bb837f0f2e1fbc4ba8d0b12f2341c2488d171292346c2518c6e92f324cc217838d079e346a4bac975126525566948d250dc625742ae8933085e255468596dd12e3117449c89678a96532a4aac969044a25524acd48d126610bc0a089671a5233e4692855d044a1b8c4b4895912e234344bc8d0b12ab0df44aa4979926654dca5349719a5225641128d25080225dc4b849598c7618f44ac8d1692ef24cc2be8d0b12eb5b74229497186fe25a4694896f8aba14dc4b5c879232125a62d785b11a1a52c467d496792ce15842b28e1892cf259c4b494a91aee048c01f8933085e31ec8c58db30f460e5c3c08e0f029a053c0c081b119763364069808c92d3050424d49679be21b8c334803f2855258e33385352329257631c863b1a7e345a4acd4a919fd255e4e089bd09da26fa492c92515e525562be919292a712fc2618c4a92a33604656817f19e1253e6b484a31ac12536371893d8dce364a499c9330e3a214a499c93d03ce07bc4a594a11265252e38e87152945252668684cd1a2d251eac38ada928b303c2768c14928705ac8ba45098a122a32499c9330a2614544a08c6518c213d457d4941927e2bfc2768af8927f13bc27d8c62927b24cc28985151277240c5d14939adb6128249ac181236924ce49a89331b9a10e449c4935926a24cea30893292730a1c668493792022eea49acdf1086e3732499c5150a32479c6f8844319a124be27b8cb092531c8438986150c2219fc35c4925959a2b62446d3f514320d3450d40d7833a22341cf80d692470c7c9fd9557061e1c3cbcf45e78c665a8a2eec5dd0bce154a2f8c5f72c5d178628a95850cf61cec36786f90e5617842f887d6923b00549194919808a4e7a33fc67f0cde154a48bd3bd277d16ce1cb8c5488a316cc2289710922318f42ae86e5121716c4333887922aa47f45fb49098ace49ca1cac563087a1b8c9ee8394920f50dc16d469d8d3a05c425b4903973a2e7c2788bb292032b1427a8bb291cb1f7c42e872f0c06239431348ff89ee4c9a47dc6990d7123e636284f506d923deb30870f28dd23d639a862691e3039445f48ef8b9e3b52475c745281d239e0f1916891cb180c10780e50fc21f643bc91e12675232e0ce88ca80d301a493f48e18b4e168c2a948d5816e4722468c489092d233e27b9212919b1d04a5148cb84264a2a1d7c5a92ebd0e061c083ae919303fc01648c781aa031c36448c5a81258b433c92030f0a31e2461d3bd22b6397a460c193040a54aa45fc20f251d1a7625a93bf0d3a0b5a45ec2ab291115262a485870b0a01b401648bb8b4a5e1c36981a888c313c43008460916b13dcba548b18b0e08ac304458d8b12163206bc19d111a104c06b84548037006cb9b48af80365d02455c01b2b19229e00d971a914b006cb90489f80365b321c3c01b070d227600d96949137006cb5f46d380361b4a211c01b0845222600d96aa90e7006cb5d486d80365ba241dc01b2b9920de00d93689037006cac7481580365962407c01b2c551f5e00d96668f87006c98847bd803659e23dcc01b26191a0e00d86828ce7006c33947b7803654b23cac01b19a51e3e00d93a68f0b006c94c4773803650123b0c01b27891d7e00d922a8eb7006c9d1475580364c2a3a9c01b23651c1e00d92568e07006c38146ff8036481a379c01b23a51b3600d86cc8de3006c8a146c980364512016c01b0059154e00d85528d2305ac39c8fde8c13006c8b785c32d99181e8b586e30ed61dbc42c88670cce181629a91988aff18ec64f87fb2321153e01f942e8a9b183c868453f849e44a2295c03d071d135e0f6853e89ab08bc115973282cb14f40b2446f841a0dca210c73312210dae399974486bb180c49a434986d22de2198c20b2df90cbe10592aa865b1b3c37c42f781ce4b8215dc3212e990ae639c95a085230844b70426381425b5211fc44b2dad088634a9650842f1ce4b1141dd8c2210820dbc1312dc5065600d828b0226499a085c20f021505962a29554824f08a40b24109a70e5ab2076c4bd119902ee75581811e7502267e1824d1cb9001e00d8089036e001c11f84d70a9e15242a0854d0e7a17b48e3965301760d741484089800e06dc39e85ed238e08b414480af05620acc05d82b9021213ac044932711690226275822d036e001c2f682890562085c05d8089022608bc11580e5041e4c9c0769513065a08d449e4109842e02ec11f8007036e1cf42f691c705660ac41168289015e0ae436481950a16187436f811306be) (q (ReplayFast.packedGroup 6 0x240427d84ed158503ae17982be8013053428c8e210012144c07587c504a23212075c14d126603ac1cb85191c42144c207887c829b079c0048513126603ac1cb805903ea145c3918515029a07bca3c84972276342c188805f04ae32720f7c0090a2601640fa872303dd0536004893301d60e5c6cc814d03ce144c1e6857b00b210bc0fa85170e46145413d8d61045e51e424b913b1a8e193c6858311065253542c387e704ae154c8aa91d7193a50842d6828b008e35144ac826c84f70024289805903ea1c8c15b81ee829b079c004851300b207d4391801f026205340f7c30f1a16092c12b8d2f253a32720f3c0090a2624cc0758397079a10bc28b85150292048400f814d1b3233a413d8dbe829b145c28c83ca8013144c49980eb072e01640fa85170e46145400494a9061e07bc0a4801f029a079c6738d5f03060ab4179966f1a59079e0a68517126603ac1cb851503de05240908513079a10bc0f3827b19b90ab61568a4084f7060c0208d530fc9079e0a68517126603ac1cb851503de052409081f500b21c8c00494a9061e144c1e685670496095c0f38cdf253a31fa0f3c183249d053628b893301d60e5c28a81ef0292007c090801700b20f342178da719e2010446b838f03621fc466a8783029a45740f341ef80121c8c02c871509261ae2004c93301d60e5c1e6842f0012346c6d394d50fe21e946d38ce51a3500260758933072e126424b8513001201642f581f50e461d941878d4702620e8c1fb858704561c740f7805f008e00b48eb827b068d1d960758933072e126424b8513001217ac1e6842f22764a743c98d171a0e33fc6428765006e208ca5b47938f26095c65447938f2621f612b8c988f2724cc21794d50fce20743b28257191917ae4998397079a016421781f50e460c4469a8cf91a5a44eca6a87931a5500264998397079a00242f5865f10f9002624b8499126610bc3a787e70012369ca6a8d1a80131d3c3f387f91046016439181f504660c4489d83a3126610bc49c894f1abe35a41c6838f0a62002249cc7f910461d9443ec24b1a2d144e02c8d7e879716141e541f98946197ca3f943c81d701646bf895d01d621f449c80590e4607d418887150d725024340851303f234bc1258d0a8a27144c28a8b90927321f449c818319d924e6391805928121c5435c8681295521f60758d370bd7092c68d41f98926125489d81f8855b016438a8723044b1a0435c41f98a2e0f3c6968d5f1b460bcc2518b6483cf07e40fa81e703de2542075c5870af616ac4ae80eb044a252c6dd422580b207d428b87230a2a017c92092ed061e0ab4a3c8049008e1262075c72300b2502411281e7126607bc98f8d4d01d515ee2b5887c81d701644ae8dbb12961c5428987230a2a1ae4a0486811721016602c82330af601644b880ea8afb011c0b040eb80b224cc28b8519248e03ac1cb83f7126603ac1cb80592a6e24e42a2925305524bb2075c0590e2a1c8c4b886b500b225c40758d4f0afa144c28a858710fa16ac2f58b91129732941eb8de090fb14f42b6893881d715f40758ded0bba01642c389330a26145c28a839d0b561ac443e85eb172252ac26084c3175917ae499871d0e2a17aa43ecd13093652a47078cf10a9e35b2075c05904661c54391859501d61ad22eec6b1094115f628b851900b2491c49987150e461a0435a8321253a202c02c87150d021c8c35a8321253a15f436f85dd0942057443e82248bbb016438a86810e461ad42c3857d045624cc38e839d0b5625dc16e8491129a196c2ee49498b0e16aa2d9cc5512a62a1a2bec57d028225da2bec94b1a2624cc217857d12ea31ec673457d8b66252c6898933085e1c7428981ef0a2a0b8c0ae82dd14460d1456b894912f20f34192897b1c1e369c6b68e470af925ee289851715a612fc586834b184d25e66898059126610bc1128d4f18f6369c1eb8c989293252c4a445b39296344c499842f1b1e25dc17182dd1b2e356c2b2857d11021fbca8085b31b0d25de34085170a2a55d417649758b6633c24a6c94d1c2925c611986b125f125a629a918492cf52cc216405980b2344a4aec5170a320f0a43ecda107a6329202cc05910fa37b24acc0910059016602c859501d6093c6f64955808249f249ec2a50569235e020814f24360e3a43ec6b100b1202e1cb83f68cbf128c8ce4239894652d2112c5130a2a313440584ef09da2bca02cc23900b2523411285691266034c49c85450c7233cc1e6887d1a0e32fc01e865e90fb39bc6d98cc90df300eca16465f9a5248a46834239844a52342b4887d00b208e432f86f9074624e41fb85450b55197e49985150a32011c32f808490fb0894318948c8473128402cc933044a112c1cb94530df2145c28a887d0922344c6f08ddb19a234cc6e684a3099a00ec04b8059175608e416e8d6690fb344c43e8ca5049a34ca43ec225291a24cc1cb85690a2e1454b0986310b56151476246f9a91a1be4b6e8dba8df31be46858933085e31ec6cc46f9844a523449985150a321614902865f803a0a1cb79440f92660e562178c7a844b52344998395044a371cb6e88d6844b0e541128959291a24cc21785650df224f4b6e8ce91b8a12443718dbd0c76197c43c887d0fe6207443089551b6a1334207800f2db12556a5894c91a8a327c665493d9266235c6cc46f9872a) (ReplayFast.packedGroup 6 0x5b242f883e5199a378c1b181b51be6358c6a486e7289d0f961768d031b2a3314248803b0aed0bae38b87250d71079e3e2811d193a03ac499836506c203b438b8725064e1ae2076ce21193a0174b2787c5023a03ac4998717255a0d8c1b3836102320fcc24a86810cf2072415981e71b1103ae3e28119023a32742b683f309ba017c02e8e21009207b407584952c9e1ac434088d70d4e1ab433c91b701da073c792977b217a41b40c18a1481db4b740e791cb01da0aa46308a1905d62eec1a88b8485d7085c5d2835112a629520f3cb1715a60d2455c8735174903b600f8021003a167c45d40eb8f8a046408e8c9d020a017402d8e2128b610bc1f9856d0b2a01241c5806f05d61244b2792dd0f7e16ac2a280eb0b92112c39181e702ba114415782a917f203b456982bb07ce188c435887723c21f8c1f28be12b950f965a28c1b2bea2f22076cc9d07e60abc5fc82a900ba16541c5806f081e085c58b81a70576160c42688550fc603b440091ad14ae0fac26183e481db2d1c60e8c2501da301a2c1c5250a46288c2618c0112a511460f6801f004200742f0440f8b2a172431188770fc621d4428886f10021cd408c945b08960fcc1c5806f055e0aa41418bf90a4a148c2c1837308a20c84412840e88a33b94844902121163da401d84508b0715b41f985ab0b06327402f859500920e2c0378315236e295c412c33107c9079e0f6887d035625040ce8d1d03ce3e6c7ca8fa11f4a20947d141e783ce44648818efb0aca025c05c41e783ce3bfc77e8ef71dea209625184cd1755079e05e87670eda1e8cb50912720c6443409581e68e471f1408c82eb09221c8a2f0d30f0bc206a2391cf790aff42ec775854721890f9e5508c7118d2314c5ec84c107cd15dea17942d0c76413a075c56d07e61efc2d585830aee15142a187c505d6388464e849103da046426e805f003e008400e945b085e012422c8a7f085a132ca05819d09be253c48088c50e8e46dc16d80eb216643f487d90351222415a075d2dd06fa15fc56991eb01d625bc3919021207240ec52b81b50dd2130c51440eba22e44b4849900b20c203ac09588252db11c8e2d88723224e418cbc281b51a4e3462391c9110aba1b9439190588aff430c85d8eeb218a42fc2bf902692df3bfc77d8f051db616c44b748cb89be33223dfc2b30f8910662608c7285d71f1408c856d07e6137464e805d003e0084710945b05d6160c2d5964f0d2a1f5c31884590936106424644dd8c5e5512175c1ed0f8a327402f805d003e38841f9945b0ada1654024838b00de137438786350b56593c96e89010e8e1cec2a2849b236e123446581a705b60bac3df8bad1ef113763e2811d09b933262e0842c975b2eb4a0a44dd83da327402e805b1c42593c26e849a8f8b0fcc04644dd8f8a137426b4cc78dd2175a65fd11120b640e485e82c1220932ee8058fe70dd2401a656cfa91f4a1ba47bc4ca9846a1ccc18b960f06e52b5e18b823515ad15462a882f6952f06d455c477f812e06c401c80bf0efe052a54ac6d309cd0cfe19f827e94b71b4c3e24a3786c65e1c39543e587ca0fac54b84bd152a28dc5388d0914b5329604b857a993b012464cc3f3011525be31d896e991b47cc642c62928f131fe25181250c76520432f4c6f883602b25d2cb8517022dec5bf8b1d040a03b23dfcc6f174a413483690c50f7e3c925d2cba5282931be82d8f2f22421efc8464c6b9f4a06c47614c638836138a630cabb156e2b1c5608aa71a122b12600c4fb09da2bb25d6c349174a2d7c5bf83e717012e965698349097a2e023fec56d07e65adc0248acc87cf0e9498487fd07cd2e7683d81831e512de6b03931496cb57649e74551862e08d42a84b5d89864d52586c20b00fa4fba56bc25f2c1a46b2566d6ad2c7929fe08e80ab295e022c49981a7055209fa525c8892a39248e161892294335cd479749bda49216ec22b49b589065ae22d0c3b90b41265e2b39500932b0654152499380ce018c0fd499183d6479489b861108e1263e09e86591aad2636023887c93171b4437e49898d92056c9ae49878d36543a4c2c0e70c024a6a4c1c429084e170427247bf8aca00fc3df46a58d321af2034c6a502ee3ed4b9d802d0ee6068c0fd4009801201a24c0c009273d2466004891891630024458458d80121632462c0091189179e00485e68c130024304497f80125d0a4bec00929fd25ee004970a92f30024b654977801253e24bac0091c0d194600486508c9300243244971801255a24aec0092c492566004967a92a30024740494f801252e24a6c0092439194e0048652929700248ac494180124f9209bc009026d1d6e004875a927300249d0493380124972484c009247d1c0e00487029203002490146ff80121bfa46bc00922dd21f600491668fcb00248af472b80121caa0fdc00903f51f1600486511f0d1eae3eb86b88f2701148ae47838012070c8b3476596222502391c63b24711c761c583f48e2b017c97545eba8b61ad22bdd2890076515229ec5450a7a16aa28cca4b097e2e92004c0091bcd145e31d89088a2b064c92d451385360a22207c325080f300425f8a6a871f0f3473742f393e226d450342bf9eaa1b948c242ad8f560e4a13dc3d703f107d61ea81f883df004c9da405997062e142768b888013002402c840683cf1fcc40e8dfc829b)))) (q (q (ReplayFast.packedGroup 6 0x3b2a6fec007010a37f42a948d191a222ba716c73b1c593f46116813d28be09d40164fcfa1c638c47d64fcda1b238c47d14fc98f2a11c27e2c60117bd3f0e2b8844b28b13f062a597089f7b005c9224fb5973605ac5244faf9cde3662406c88b101a51927c3cb7d17362e7c3488a489ebb1aa44bf889e9dab1274176813d120e123251bc743146d250e25f8942918313bc4604bd984123d72586c4c316190f16aa183c48c5718ac5ec493f89f224fa0b2c54b02c91b5636a8ed49f0b081490049b58dae26d23fec7fd01d50e9e32783a698c70694631498b8e82262a19ec65706793e0e1f8921482e305c4abc4909846624227bdc58f0e5500461bf80109ebb180cb8b4f55aaa64efa4aec5b512b91e3e003878e9ea717a400387b90e0e164a5e2cb3f046a2f1272cd3eb063a39627a5d73921250b460cf82d09e8b196c6984f43a86e51e279fd45f04ee548a698c0071a613cf6a2f849c9adb35b47d14ecba33e3b2a79dd4e51b653ce65dd8b8506a22b12797cb851e2b0c745284f09863a291a77dc30f2a5e1bc269dcd3b04560c2a222c4452b5e148a77bd1071dfe10d486d4edd835e2aea3e1d52f0f853b6e8c185d29db32f8400d82ea85a3001c16883469daf04e40fd4e5f863a223472f4ed585920d0a765ca6d062e2962764d07b079e42125e6cbcd14f1397e18e8e5f14d13b1e626834291231ccc99888909d8b29d42608c229d7728942608b089d67130462e42d184ee0b441a24eb1aefa2dba743c6c909712fb61a58bec9a631c1c6984ca588763292740c20b14d9350e4078d429cf7029c13f4e6b893204dc0a44e17957a2dec1a88b96996f32dca228e169cbf0d2c5144e5989ee13e4572402b8e6200ac2914e57a39a3a1a61bcc37097a130c5454c37986e29ea726ce9b02fe3cc2725cddd1c5939263eb962c9c8f3d847d08f9b1eae0b047bc4e459fce3de41268e749c5b1f5c68686f50e5538667bd8c7b2151385611a8fda9c1f0ed444d4e07863a4d520a9c15302b200b26fec05f2add0346a0680d125bd37de8618eeb0882429a034c36500d137c673a90bd07ae42ca6f6c6370c16183444f4d018d02343233fc60b0c1a19fa3b5c1e90ed625f41764c8f8492323c128824b1901323e1248c8f049a34026f3cf6d2132096c7354de3a8ae462a6f0c24b1fe5376e12b824b1c9937361198243121309244844dc78e8618bc3558a36922f245ca894dc58e1e1c6c31b4dbf8c6e34263068d08989b0b241678326980331346008af309de314210dc21b023d20de00381cd039e011c41b4dbd83d202b43784dbb815231a219ec33d02720b6a6dac347033e03b41a14db386ca1bc401681fb02720c4a5e6c31b179936be736909b04b63dba694c0d10426477cadc92df023e25446944dada55230426d5ca3b046a2972634c93318d136a627984ef1875369e0208eb09b470124b4c4da19fae3d9412790829b37094c12c8f449b334a547614d978ae251626cac7d7146d364e33c96569af31c446bc4d8f8fca04dc24e4d899f2a3e8c1eb8e389b0f1134a4a4d819fe610cc7ff45d18abe1b8c2e84d7f9f4606047864c37897e30da6bbc459234d35b67c28f889ad3001c0164d678c7a3eaa6b1cfa91d8610ec7cd4d619d3e095c7d44d5f814e00b26adc4032c51354e7d7825d1c75352612182410a725212514c88d1451351603688369a871cf437d4d3f8c92194c1764a81950e29ac50e910f150134f65fe9355187534ee671830e9a6f16dc36e4d3599c60c4a699ca95144534c62e385529a5f1b6436a88e09a5b1924328849c9a57235c2504a5b94b61caa694c0f30ec1349639087130d71346e2c296729a33055c0164d17a23e3a7c1ee90de9a2739a41ee907a9a1b1f5c35a4adf89f62b7a685c13709193426305889f2a8d05e600e81789a0f105c8ab49878e8e261a681c993048133fe671872a8cff5444ad2867f064d33ee34d83212b6d33e639d895899e32424123469d83a21a72613cc27186133b62db86d50aa533a627d8abe984f29e425f8c2699cf082c4d14c9d993a38b40c18ea4878f16341e34ce38d461a7c2a94cdf8516044c30b861319bb227ca884cd98b821caa66bd2830661335635486af0e5505e6012817899a7194c89e4407880e30121e2c6c90789334673a8cd121811ade3eb86b699a30f648594ccb990a1c64adb4cc98da23212662c0a91ae532760c2817f1e71321633d965698e7091c41b86f103f531c638c870f0d6d0b1e163802c98d305e40fd42d185a2154a630d0b31cea0f4c8534be18fae1bfa5ecd53f0f092f26a1a86bb0ade1f5a5d6c13100592e9608d811503f52c2e02d950c956348b4a484a7f9d863d5c01c9490827f07ac0f8813e92df03bc16a816f2509231605481fa917721cc272486f8fae2096ac286fe8f8b09dc2e344e18da613823dfcc8528bd1e5e01c87810eda4a4a3b5c13502f11c8e37486e7225914163d188430a09178678f84952129160e3e9876a8aef1b2425b4451ad1e1312207c6992a4d0f9e44f87aa865f0cbc26084bd144a2a8c1a88a74865f0f9c19783510f2d0cbe5388b41184a0cbc61143e794422c24558832f16150f9609281af007236b405e41e786720a22076c65305ad03ae3e282b301da32743e2811d01d624cc1b1836506ce04642b683f3003e0074a2d85ab0a86151413f82db03ce) (q (ReplayFast.packedGroup 6 0x41840fa90fa82c7020c040811d022e001c6dd841b064e1a6c6af879d03f61bc4055841b064e020c003811d022e02046dd869b1abe1e7408c878f02c51e760f4831305361e749764163810236ec08b811d0106001c20d83271abe2634034869b25ba058c08c831500de07ec0bb830325de3e1c8e187fd18ee1c3c1a28b532c025c54b898efe8ed7359c7b0441b823a045c6dd8083010201a4003841b005a029c0fd83210ed65b3c003802d04f23f44176951b092223841fa4dbb82c62fd608c828882c704643c7828302c52d4e7898f33049e3c32557c35117e9282e8889039220a0b0482d48738c061804557461fa22640ec88382c120b9058e0038083022e046415980690c3e1ff40b186992c9e54748c295c482c7187c1cb80690ffa54443878571000e020c040811d022e0acc0b18327131a1a6c67c91850bf221cc2a58d0b0935058e08b808100d2187c3fe8397055215c40038083023a046418a83210836282caa5802d2b16453408b951108e24b7400385c90566507cab790250bf2152c24682db2c022b4c3b28163200e093c7234a0b800e0c8420d8dbb0059187e1548069000e0fd4159895d0b4e187c2fc881510a5187e03483f5000e257447086b30106020408e81171b1e00b4a60862b04eb194424b416397f22c5c569861f17be3744af7860316a628d2034c27500d20184042804524a2073a034c06104ea0214022925100d21abc354816307e2368c7db8a0b05120a6c139826f053a3354324845d2c5a1b7480f91672385407e26a96009f6f001c3578dbf056913565be8abf06a22e8a13ac0690d52018408b811d0106282c193827502ee45dc26a8137005a5a9c41b427582321e3c15493bd1416045c08e832725ba020c08c806902c60fc46d18061000e0a2490080ab04ea115c8e186792c0a58048ac8f3894171a040344a09934e282c25f8a0880d301a403092511c5b368c25045e7849e3fe2034c2a9277a04742f3832700c2020c034811702320fc483181631b460c54037800705124804055845723863e1a2f3c16300c20c842f3925107e236140308085008a0ad47de8da305120bb4137816505b5179e08e81170232368c0b183f10e1e020c190857500c2001c144841b005a09e405387d718d207ec1dc84b30aa6196c2d0c2dd02c9106e3f2813505d9058e6d18061000e058c08b811d01061684193869b0bce0aa49de8069240220dc08e811702320184141841a906f00948e381fa88370acc357869b000e36f441b887d0835340681285891c59106e8da841b1cd51d2e862904d285e3de22f3cda30942058c2d0811d022e04643c7898c8b431a040b183f101060c8408e81171b4601842d082dd0bcd18b610593e92425179e1f883cd1b46046489f95f71cde3eac7b08fb71d851686387800705da04d401692431e79058e6d1891d1f7a01849288085008a0a0c6808163056a1684193800709421abc7ae83b50b1a1d2c8bd96f28b430c9c250869b0d5e46d20b1cd01064e1a6c0308085008a494448e800707e2368c1e687430c5a17bc2ef85e905560ebc2f386490aa64ef42d083b5203e4e741938fbd02c645ec0a441638626058c913878993ba2df45248b9b0f122e7a680c28300c249441f88da3064244fc68082b50d02337c176870f093a0a94a2f81eb068d340600387430bbe17a4680522b9c6257da913cd99243b39bcafb521b9d6e462a67fc6f70dea33fa90acd6f22b5357e17f81351abe07ea903c43f2bf548161da84150aa5480e470827705b5480634d8db2a3eb1aec24796cea3d71b4c2725099a13209fa8f3c68109410dbe340836e9daf0b64a9f8974826b04d476b51e589660fd28edc045038607144c046f38dea242437951d38e8a5bfa8e6c6d1129d47264f1899d097e277a5d7cbb914a612fc5d7423d847a55ba8e3c313034603ba8dac97f22e946ce5c98a47097e2e3a8d5ca49063a2df269ed0ff1a79467e8f98496a33b336421551998ef6598a2c5c56f0bf21bcc2c58e2c8b7b16f42e089008ed33e243b48ec2a32715a4af496272d593fbe35d8d251fdd461611f915d18ed45d633c96c2a2df54fc3244cd98b7a33628b5c5bd0c2a33728b3c4d90931457e9e996f290e3556c438515d8cf208fa558c5b1156145661a492a8a28b3bbc21c90d2a2875d1c7b45137842649da814d0dd2052442288ccda30ff93c267848b7aa20725646784b53897e082c30f8b52982f29bc25f8c16a1ff30dc61d50e3826615f286cc1312b6501a6034822f2a25432e7868fab2aca3e22859c46d08d64f7c0f181f1014542a6a728326a1371e1cbce50998b8616fc66a5063aa221d1435d870f12b20c9a82cc3650d3625fa644c53919113d763578f5c9d6f010c75b505789f22bca827cff52e3140d639d86b6a05f1cec37e4cff86ca33fa816d0bf1dfe06bc798502b863a0c5c52f5029886a3c02813c2072e05409611088aa90e721cc273487190e21caa80fd55b0852109c36b8cd4a0373fcc76884351ffd40569de83f4a0270ce4659ccb305b53f6ead58fdaa0032474a8e4ff58a8614ec2d54ff1a9ce35343e14eb3986e3acc5474fef87e25ab26d3c03d1b4d3ade01d803f1d6d1c3e38c870f0d693f7e7ef94889fd735bcb5e94889fcb11c4390871b0cb61e523cbc1af0f2d3f7eb5e94ae9fb706a424484e097b70d445ed4fd3a50a) (ReplayFast.packedGroup 6 0x1c941b3808d28e60ad2139c0690e521c5c392836704e604643578289291656d419980eb0d691abe03483670e5209cc159842f0bea3774a1196270ffa3674254867f879e36da254cd9d093338c46874273811a0ad42f790d0831726340c5875a83cf30fc5fe835115cd05de5bc8e6e82932fcc60a834b15fd01a6034808d023a045c08c961329ce58240bb82730d52079c0a4804705c6353c79d8326829301a4b09808d0232045c08e817704e6079c35482a929ce1a04193814921320a220a4d4e50116012404682a9122e584cb5e814883cf0b7c1d380ef05fe079c0fd427382ee01a404682a9023a045c08c961329ce582413983270d3612a4023898d1a9e1bc44a084991e7512a613983270d3605dc034808d0552047408c961329ce58242508049005a24cca7281e709330b642a5935e883730cc2768c2a875f302460284ed180509ce0bb8069011a0aa408e81192c26539cb04831506424b7424c8273008e0b743ad802d03d20184b27867f09521ff41d084912a222b341d78cf718ed0ebe046811905120aa47ef941f0566041435787b92de20cbc1d7841a8f733accb0246afa83e023408c89211a7912a68bc8d3d1d6612a233fd4e72c12584c023802d00c2023408c8289055219fc3fe839d1aee54445668fde89533e8c63d90e920a612a4778427380d2539cb09808d023204741548177064258248f38049005a09cc499467f811a046422e449982ba1264144427384e60a2224cc1c704e7404c176417780d2023408c82b32c26539cb0482730d621aa4357856f12fe12640308da31a02022cb6180470d0219b47ae83272c3605dc1998413077e05220bbd44b02ee457a24cc2730d521abc4bf856f00d2023408e811702320acca7396090d0219b48ba8fc9093212544c687af2de512661398681064e4efc034808d05661aa4357897f22ea15bc08b96090cda3f247ae867925ba1ac414182a924aa12645bc80491a9a5804197960489331a04193867900d2023496e86a90d62047408b961329ce582424c80491a9a3cec07794371802359a24cc069011a1a0433c86af0d620464a73845509325bcc26c9437121219fa139c06904e6018404580471c591e761ed8fa68f131b2c37e4273850601a4046811d02320accb0994e72c1209cc3fe80491b2e15c40168d4d0bee112c96e805d1266593c38795112ade22bc31c8ec71fb619fcb028baf0b3a3c0489586f91f4d19feb00858ba8322e5a139c069011a047408b961329ce5824139869b06421284023898d0eb6353c0cd919f1e7509ce03494e72c1209ccaf486ab1202162ca8e80470941162e04682b3232614f47fa811d022e584ca738c691196162cb8c84970d9e12322c5c08d02321152139c069011a0aa4a0f83270506539cb0492dd0e1e5444b56956f04e61a64b67951d2c9e011c0f482ed068e517a139cb79064e01a404682a9283e0a0c08e81170232584ca739609062a31a425082dd02ba0d0c0d488d11a7a35cc91341638daa06a2034c27302c601a415980070d621aa435783f5009215cc042805f0b1618dc5e1867f0c9e53922c5c66d1ea50ebe85a8f79194a3baa139c2730106020408e81170232058c03486b10d520ebc11682830f1e1a041938d5f0f3a07ec18186f1015619e448a9601124213521d7c27302320a240b180690d620fd435786a904e6020c040811d022e04644bf915d000e1a041938dbd075e20dc6d943af922a162a139c16300d20ad435886a907ea01242b9808504e619bc32790a884e7021402f8fbd032a1ac4003875f19aa0a942e18dfc82c71ee41d78fb50f720c9c34d81631f7a0ad413985290e8a418c0f083f30b4e168c696826f053a0a6c4ba831284e701a40b182b527be3ed43dc8327277e09cc3fe8dd1072e0a0414d91630f1224866b18d67124214fe29f900a84e701a40b182b51f6a1ee4193869b1f7a0fd42d385a304e634b61448fbd008a1e4c8b8819529ca5e54a91849684e71acc34d800704de09cc14e897511c234b4a7292509f6b1ee41d791048f133ed43c45105a20a058c00385a307e601a415a93df123a445c6b988d12c91445e882895d000e1acc1f9828722231154b8c88150df944160b18283056a44146e8cfbd1ba13ede022917113291ee63dc81631f7a2474003806906421a64b67969b2a3a593c15a8047009201148f285a70b461acc88882891f6e0bb2888c95d2aa13bde77b92072289441603483f48f7359343dc50258c72296c7188fab1d5a3b0a52dceef21c21be47c446738bda19cc31b47b994b616a43a180071a1221a431b94730d2a1ee252dc00714b636ee39d978f0df9296e0b182b5204a3ef4003806914b61ff4024839919be1c3c042819500be0a94ab7827305da154c3eb959094b7058c15a90251b763ef448e800700d20fd42d385a30d661aac80f82ed008e06540ae84972602087c144829d14b5409600390250e8616a468488690c6e194c3dc5039832a5e52812c2dd0642058c15a849b28be523ca3c501f92fe5c626ddd64d072e36ec16e84a09f6f480c14e86529ba3012404281952a22017c1524dbb80d236ec0b182ed00d237448ed95aa9f0f436c7188fa49ba30ad4928805b1f7a2474003821f0eb60e5c24b83bd07ea169c35986ab14b61c6c3af88972a9136ee1cb976c9acf448c803824f1f49106e88b900b2252))) (q (ReplayFast.packedGroup 6 0x39ce7f1824d1ce54916750824d2019490689590e107be3a827c3d4bb1f0d3d0e7a191f2a47f1c4492f48ab921222aa91ccb1f148e2e544ed8f8d16c148ceb48856327b948b62b48c769ebf39847e5824d1ebd48ae7c48ff3049a3a0a913d5b923be4b7c109881b03f5481e05686c8a407093472d47578aca1d5c8c547d58faa0d52900c0070be61b3437e51e7a78244f432bc65727c547965c28b69165229445ec8bb8a3b71bc418951d598122d3c62b8bd117b22a1a832d42d285e18ec8324bed97da3022179c88d00fa01dc17951c7a1960ad28aed15d2b9546d693591c4a157432473c8f7d28d642aa521ca4314aa0d34522427384e62e128cfd71f15e9464e4818bbaa30b06742714ffb85ba521a7dcd4971f713e4e7c98e8d049a3fea8bdc20f26793ee61218d03067a24227a8ce431f7209547a8515f816e04323dac9dd17462e845908b630e5e03943da4d1f8c02347a8aed2b10c4545668fd8068a29b54fc69f43bd877a45161918068877b0ef41e691168f3b1e747c45117a54601a21dec3bd22230abc034416382c612321dec3bd220b0c94034502792ba5c62812ca15158e2a9c55b902713650ef6046806906ee0dd41b08fbd000e0a1c1de88cb204a15f4928893900c226441fa895d22214096034836106ee0ef425088cb8d5246d21dec069011a0d840038287085e232c92883bd1eba409445750ff807a3b0a3facb2d13ce2ef45dd87f516d9232e00385e5085e01a4153941f011a0ddc1ba8361123a3ef414190ff113e1ac41d3866d077a0fd404283b507721634aac954b03f65b44465848d2456391a87fc007085e0a1c43488af0c7242b25bacbbb158a0d3c5ba50e9a7be44fc6f350d1863e01a2865cde7227e44c25bbcac7177a0d3c5bb50ada19638c452d4f4fa14e39bc7bc473d98223d3c57d45c18b8247522eac73d0ba93ece12b825d1f6513a636984e8a15327fc27d89b696cb2e145c48abb16fe2d9458e46fb8d9a1bea851d4e10bad25d60988974a13f193c1c24fd383c23f4a6b1c6971ac537b60038deca13301e4107928d0661424684f90a30dce427244ac73311291b7619d86dc9a631a5c69850638e86001c51b8974a07305d481c5053a14e42d421990c2a07303fcacd502bab3a27627edc4f700551cf68c183908ce7001c39e86729b7b07c46de4fb582aa070c004802c8917122ca184faf81b64b0a7b2c20113593d6610782051331019603280071d8b18c42ef8bc8880f101c538cec5098612f453842c7a4860b1c1a14e67a106399c12d8f649db70aac9de406580ca38ee3a195a50c6d11be23787e10ef24d1a66dc385148101969ce80648c6b060c0c28e288b8b09dc2a9441f85ce336c17743c9814209e42e3422580d61f0a0eec55f1db60e4a032c2ab0b5207742d280650742004c97595dc80cb001c15582b10b5216942cf863507ce152c31785c51bba42341128e3b219a0f0c1e4801f00ca455c2e0841f11ae123424b45c585560ac42d486350b8a089486693bd1eb138ee34c96ed0d72344e3408a40844b295c1128f088b8b001c15585a903ba16942cf863507ce344caee9475246a340434d90ff19b228a20eec1dd0c5e18d4155859f0b8a1254b19895904865772490cebb15dd171600385a50b3e18d41f3862f0556114caee85c11c7507762cf85c50ada18bc31a82b10556001c1cf83e71f5e07742cf8007191e290434d953b146e25d468580250f85077684685a90b3e0acc00385c50ada18d41f3839f03ba3ebc4908e689f5f1a0417741dd8d321ae4247952703ba3a1a695c3c90786019420a91568b8b001c2d2859f0c6a0f9c31784530b8a170414480af03ca34aa7a5d11f1dfa110c88d4a6988863b92514cf4b20f522364468a2914f20d2c5344f97803e06a27bbc43b21113dd673481811e3d2f368158bcc8dbb170c36e4f53848e0a927a4d0f70946444a304c22d0c1134c638c86951a613cee692856b2a893bc6a1790489d8f3db4718907e9d6740849078ee49c77256491a4bc3978657926fecce30621379e30c8dfc844b1a6c1124d638d320f226a9cde71aa609646b14e2d9c760f647cb4dfd82020a92351d3e103e247b4351831084fb09f481c41a9803a06a44c945bbaa7648d21c4c5bb0e8e472c82c838912f5376e47085bf0b86235a6e8cc850e3256fa6dbc13505b519a69de83f68cc719a429886629a33057c68c4db3a12239a412d8f689ae713b49fe88bf1092075c41992969ac7095c7514a419ac6291418b8a409ac70c7418d8b5e9787376c5e14d5f9fc23dd269ec795066534b64c992ea9a174bac00f96fa953344fc54c964e941b13d4506458fa2ee44fc25a84b70b1e2a62526c4bd09862932680d6ed04824ef412181752ce533de301932498ef16142d54bf389862eea5e1cf491c752486b3a91b2922f04e41a3483796c20c6c52347b9a86e46f2357c2190cff1d1c8e545eb8ffa43fa254d0ad1eed127e3ca846a8933342c24f427396ea0d345dd41f39a5e0d0a034c06906ca0c9c340806903e61ca438b82730d5e0464254828929160ccc6ee9423255a03ac7108d9d2386593c3fe8498895301a413986af0e2e1c942f582b300d207cc6ce87b90ad2589c6ee964f0cfe04646ee8717255a12a4159871f106e1bf4a2e48379f5e3672254c4a90ffb0f3475947b98492343c1278de88d5f) (q (ReplayFast.packedGroup 6 0x53ec25a4913aabe3192483c3b909691c9e39395a913de0d2c4e0465594922d8c5be8b2117b22e820a8c1510caa244a429d1ed248e0a9213ed64d04f915fe39b8373121a1f740ec909a853f18043018a3484fb0a1c14f81cf00120a1c13e829f0efe08fc14195ab000e013c2488155227244d488b8199005a5cb44838e470afe008c429858a920f479c17e82b500da456caea899490a7008c5058a4d04e51dfe2b885f705e7469c0e7429f85e60a7c004827d05060a1c18a8853047e1dfc55c8f39286e241c7bf9572920f3cc477f8cb11db9214e004827d0506001c2b885f70bc60e8400b89071c92214c29e922d0d9e0ad4246898f03e2593a483c29f09351b2e1ec90f685e70024179823f053e0bb413e8283050e0c5419082b5238e0a2cb9f849b1eba04f432c8f7f120e288c60084c316062c4c4df8d5515c10bce004827d0ae217dc1d0801728b2178c14f82ed050e001c1908e491a2a1b2c5ab429f85e60024027918f053d2b0e0a68bb0853f00242b8827d234e17940038287009e0bcc3eb8ed5056a345410f8161064e21f4096829f06250bce004857104fa469c2fb844b009e0a0c14382dd02ae445c15a828b032a263c1798eba931f2524af482a485e71c3c1a182f304ea2c5c2ce8d8284fb0a1c13e81cf001215c45618397050609f4ad1839b215a08fc143800702aa44d40cc802d056a0c9c11d899484fb00242b88ac3072e17e41cd90ad050642d424d90b323e604f44c7827d056942ce8b08ab9216542d60048283158642b41cb839b0ae217e411f85c909225a948c7831522c22ae415a915b217e240c0a850b39e4a4134862854f1ef142b60048ac3050615c41909105056a0d9c1cb839b2b4617e4644902707fa44fcbca899502e247b20ccc19901592bae57582d49b7716dc1b191611b6a2bae1b2830112fd293e52794ba9587001c6dd4a4f89d613e45614a21976a2e0c5b38a4f17b22c9a0a8cbbd171205445d4477f9dd65dec85f90bd216a3c945628abd09861dfa490ca2112422bac25f8a1c997b017c65e43f9a2b64ef41fc501981f63f163ca91569f6b44cc016477f88721dfa7bfcbdb2ef53d768838fa52076449c6438f3085470a8c12042bd836a0af27aacd570a8a357276ac1ef27953ae600b94f49d5f438c24b4e7b81f611c2713c36305a5341e01680fb1a0d384e7bc81b51d85227600393e7113904be0978ab89a53125c5b8848c93bf278c4ce894313bd31d60e28fb498cb31942798c7498df52248594bed9a5e0d125edc1b3036a3ae25b8d59709412d5eaf4890096231c2480b491397322e844ee891316f9296e9d58e12924b07349178e7a90e7031c06a802c825f012ca99918f025e0d023b0cc891eb919d65b88b7b06962af2235ca4512862e021fcc46d08d603fc7f64009ac9a00221ded56d077a0f6c1f08e82877b43741ee8e9c84eb24945f68bdb06520d3c492423d980e315c1a88af082c718043018bdf10e60d445ab41339d5e093480c40fd84b6093c72a40f986862ae2004c3bd01fa00241e6823c80130ef41438d1501fa257409990270d6200241918325054e0abc91c842f01f103f614383bd1a2a03f41de8009055e0a9c192832302c63f1a122c24f1c4d058e89f83f9247100261de8009079a058c11ed22d2199058e0048287077a345407ecfc7050e540c6708e0d000e44fc8f493bd0b220c841548f5d248250bcb3a8e6280130a1c1de8d150266001c141823d0d6215a4813895d048a09d400495b925be34a407e922d0a7a13742d58e172af6593c48083211daa44f40ab815f06821dcc0168c6f243103f621786b101f3001c470863924b6296c63d8f7f1f55002613a8007077a0a1c68a823d048a04cc81385690d620a0c15a8009245a14f426e85ab12020a9407e81eb03c607c407c964f0ec2385c190925b1daa44f48a882f280130ad400383bd050e345411e824512ba04cc81385690d620a0c2d183f711c22344004836f064e44d424b91390cb24d0a004c00711c218e46f386ab0d622c442d0821f05da055c0af89950e3619d4ac0865b003a058c0044b119bce10bc856832703de3d541e54275800e0ef41438d15047a3914122c95d0d6615a4358894907ee23841228274847b0ef47e38fc50b920a1c14183bd02663454003831507fe08f415495b925be4ef4b279259064e340c12195f30d02489c0fe85450d2e5ab438786b52c3e3b541a3872d02822c5c58891d4a4b30c8417e83410b1508f61de8fc5050e345400382b519be49643408f5d064e164411e5259877a0ffc0998283050e1c3c92c8327227e496c92e95ab05e5497636a8343068e0b740f4964f1da9496e71c8e6f1d05496619082fd0686162a7e2c3bd1d77430473a825b1ef1288675d84c3097a2882758c56912912c4658884fb143a250c5754b1199623f1480b4ab986923ac455c48c99c9e38cc46484d51e7250dc5884a9790e64c92464ce4f1c662a5c48d40fb81f6232292bd4330cc5493e19282b482673f8c2f98679077a0a1c68a81332b72492429e84dd0b56346c480973d0d9e514424b5249800e178c2f98e4882670a1c1de8d151fc6001c2f185f30fae19e42fb8283249258b4916853d09ba4334480973d0d9e125c099848d2c9e07c47e482a52c6a0ad477b8325171549267f180070bc617cc3eb89492c593f8e003978f10a5) (ReplayFast.packedGroup 6 0xc04b5e49df80ee29224c1c29111e229d24bcc7310a4925164fc89fb09da27fa4a1cadf249524ee7378f9b0866394a497c4e10d6d244e85f9127224a4174488903a920705749804487804a121c743469da77e1a723b0c94509ee1d82478c20f19cd03b671380ec91d7260c27141038136040a468c7312295232e5d884bf177523266eb8a1a815b5174056472d8e5a464a457d0ad2c9d006e00d87d712f11ed65278ac48ecb19bc4704761928a13ac616472d9276240c2758bb68dab360c5c246b792261d9457d8b1509e22c3a351c2432be648647bd444589ee13f456243cb841e11120aac1550e050af61e583f682a3054415e86338bde4222163c88d00ee1c9a15ec151057a0ac41bb82c706c2232a163c151057a0ac4004857106ee001c16385e31a1a168c900438980ee2942163c151057a0ac41918325001215c41bb82a706c20c5414382831f82409c64495a30bf21ad41218dbb15d61a6416391fb1f8e01bcb00960523922ebc1c48bdb039e40921c4c389145623c45284389840e0e24594970316d10e2645f84bf01ca2c92163cc890ae251740038141092247ec2708547197e240c5d78a5517762ec439a8942857b05441438283057a0b1c2f68631055601a41ff83fd092a4ef49ce8681039e2322163c2bd0cf20af40a882b506ce001c3b042bd82a209f42ef85e9000e18cc3188d0c8353094c7d3415182a20a0c003868118b6169c2d182ef05ce18c469282eb02ba057c0ab82bd0bca0e5c45787d7070e234436a82c5280e1d1c10f82b5132a06a4b3742bd800e054462d85a70b461a0469282eb058e0bbc0ab96330c620b9c2fc838905790b1e2f18be0857b054462d8631056a001c2d385a30d02349435182ef02ba0a1c14185f9058e1244b52964d057a151c4898a230eca0c7457042c7a2b61a04177815f1a4a055c4ca925302ba58cc62d85a3079a001c1fb885307763bdc1638f9d1f9a3d3c92d818511191a8e2dc8ed928b9164e6d985931d3a096471c459384ba095c7d3446bab5a366412c902883333ecc75482591c7905460cc81510bea17940038747070f1f5c35e85a307cd04fe152813f132906660cc800702a217d42f287d70bde0ad42fb8287050619b444f88e10ebe48941c381cf072e0f3423582a50b2607ac351834714822ae44f78f6288d7164448a4387872e34520ccc00702a217d42f287d7280e001c0a885f50bca1f5c2f785f7085e0a1c14185c90d7658cc35c85950b462384396839711a2128424b84850cb20d0c0cc8eaf157242ac70c8a23126e12fc561419982820e5c21783cd227234ec5208ec713be2ebc31188770fc638742354151833215bc14380071d8a05441b08747054e54941c385e30dea006c3eb894f17c50e1e2b78c892d86568c2db905911ae355464482431e9a3dfc81242d78c622f220a8c1990cf206642b795a3056a0d9cb6185b711ae51747e08c89050e0a0c2e4800705ae073c35b874523a623ac8b48a411b6a077c55c838702a241ca35bc287039e3dfc55f8abb15922854562831d125d0b5e0cc856f2b460ad41b396c30b6e235c24a8d148333066431985e90bbe18c4160c0070d6d02960528fc88333001c0cc87470582178c2f987aa858306643a382a7050e172435d8d252c66169c4ac8dcd28ba1ed4aee945b2b5a3664125901a8333001c0cc85e30be61cec3d54199850e0a0c0038fc10d7658cc2d388e128ba066424d84a1039e0fb485982d7277e32320ccc0071f821aec4708d2519120ad414181990e8a4b548b4905903de078c7a941998d76169ca2e96331f82322415a82870506066494381ef18e2225c1608ab9048e3912638c3cd1a3a463ca1b839b1dee3e1a160c69b000e3d641cd8fb483331aec2d3945d2c6634947e08c89000e44d40aa815b18e24b9415281991a3a2a64520848d058131c667693e30ad231c285bd13f07ed3ed669291812dd60e140f8817324a6455caa04dbd839e432477690c7216e48347934a25a7d62892166c2cd1f6936566de9284915719c437a86f7115526f62d28d94927f152c4de478383da1e0a44ed4711139244e49f8912a027029c80940d7800e035a889c735254103fe07f93968547018c15149078d42241a87bc0cf226d2eb61178bac865f0f3419750e38e6a4cf2725c73b1c9525be327896e98e708ac6394d958e86365266bc4c319ad26f62a189bc8f07077c3c143878ade0e1a2e8c43d0ba1127e2fe85ff0a6d0b2e24f846d059603ea757ceaf2a6d37f66de8dfc99db33b49f150b5876e39ea856c1e903e2481a75acf1d036a06cc75a5089872e0022160d021211241b484582c12091426e711825b1e01420e06d95aaa05b0054a49491782b6055401642d785ae245c16a4f7f9efe40b278ecf1d20e606c477046578262195a7cecf691c6241ea32bcf9d0cae0b4a833c0d900a10af68368ee52112423c15e908a9eb336f41874f31a42a379a39fc73f0df911ae2358b849dbb082c7ac4d45a26a44e46a281cc833336f40cc934500593b562a2869f2a751c0e11982490e052a7e2758a9e9c8f2e8c5be834d16e5360e10789d89aab07bc94391d71c5d151e7d291271dfe151c8894d1587ea0ffc030925098cb3eac73790e097b349bc3314b5789f25d4a589cf631cde419a505cced068d27be7379083049e3f5a4e0c195056926fe09a82d2931f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x9c1f896389c4318c49164dfd80be53426e4c1512bcd370e19096ea9a8b18bc73d495583020f744aa4cff889a45b2662c9932cdd32163e9835497c74b0470e401b803624e49b18be298d3006cb184bf5800e231c9ae4a21ac5e006e00d8bf529ce17dc04687af2dee0a0c15482870bda1dfc004975b0bc617cc2e4800726d649540238d4d1bfa05745208a208de71cec3799034803717b4634877f12720024bad85e30be6001c39d90350dea006c15a4c698426033c89a811e8eff58c43bf8bf582a22b5e067878e94972e7c5258ba0821f043cbb78982927b0a0449e441d800e107249cc9390cf21c0491f8ea92811292e62389dc927f001c40a8c84927324e406780db292a0544b1849398ada073c24a804f2c6e1c041d0878f02a11dfea29877e8fcb15b44a44159800e3512028c15900a1171e2e387e4838f07a410a83611272071c08c8918927307a410a8361055e24e215cc4c30571100e20192ba91df100497748e7909e076495c48af87462c321b9c31d06e513060b584c127a1222639785cf2cc51f961d9965d11ce11c2315c60111dd118623093c28b8f0ecc389872129dd0af615e83fe834b0f34045806116f1009e01383f11c423e0c1e0808b008e0accb13856b015b44642504027823a009c05685290b8e18ac9df9145034a137e2f5908c834b18ac8a28081010618ac2e38007023a06940568117023204144bb802d0122137a315c5c7015a44643159105211a3b247ce475b925211c2315c5c7023a14a4013859500de2e7c5b182af16fa2b5c1548b208b8f02b40d2911902324444b0b44858e225dca0d2c1a52232001c2b482b30012178c63841a5823a009c2b482b3050602b488c811702325bbcb8c8fc1209e5174ad185b70106020400482a9115e1c546ca81a51af6235a0d2c2eb1b1e00b463481a51a5102b62e3800702320aa438a82af0ad2009c88c82b3015a121435386ad0c5619ec80f945d1b3a3724666462b8d5a1a9c2b483150566336c520864f06ca41643c28cff203d121608e82a90e2a171c157802705660a0c18a81171a4a0bacb19848519b6290409a869b250a33e40f49719068e5bea242c2b3062a171c2b48d252d5a009c08e811705ce0bbc098862b198a517439d84848c57046488c8ef6815b04742e3800702320aa438a82af004e15a41598283062a045c76591ab0fca0d944bb869b250a0bbcadf81e9015a1d6a2e3c5c7004e222434d862a91130aa438a83151112009c2e386b90e8e3b2c8d5811d000e0bac08b8977250a07a402e830d058a2fd417780470eb6022c13c88e09113009c2e382af0fcb1a048d5462b855e3b2a2e3d119023245e2295d52f061a193c2a944859a4a58cc17588fb12b231a220ec8152cad062e2d8826a81534234802824b1f45009e0c580a91db2446408c845508ba009c00382a90c5612848b388d6804f3b64054818b083a046488c845d08aa16e4b79802729ce546c470441da232047408b8e6a83170d84034823906c201a41b28f268153062c054836100d208e634082ea81530abc05441f983f231ec6b68f6d1ece3af47a08f6b047214aa0fcd07f208e3f5c83c907d1d9207e2170c03d1b864d4a054c2a90e2a01a40c5842f22320b840548d6d18f63784764907e85c3001c08c82a90e2a01a488c8047250a0e1434d86f1058a0b848db88e11a4a58cc2d3841d127e17942e340a9890a001c08e81170fca011c88c811918d2222452b8081005a02a422a488980d210bc88c8f9c890b001c08c804722323bb414485690bca292c44494e7096a12144704eed850611720c5ced92232047408b8119000e3bb40c5836106ca5094793ca411af5062e3f2818a9ddb0464a73878f20593b6608b8471298216043088ed9010602048888fef1ad200a444f4da79d6e369a76cd117022e11c41598f3a86bb56ec1ae4e819d0230441048a8e9d0308447404ec786322d8a762c43d2eb13abe2d388a497c315a45f04ea98bda00223c4c78905d93a261df84ba9c7f2ba4b148aaa860b0c1412141b9840202dc0dc4d8395be360c71f4d9987360142290ca4717262e5c5c88521171d28861598d990caa47942758a209c7b013c7134e37800e245a716c3d707c243c250cca191e4e3bb40d890c89c4f15b41d04e19a8a600226ebc21325be071a6ddc571001116262c491d89b6b3a8489583d921f936ce6038af1189e443c62b4daf87b23bd26ccc2b3149e0acc8f28cb1148a2c74105976688470e6c2114d8387ae3e6236ec2b32be119d632986dd0e5515ee70b923b0ce9137e8498ee50af63da226bc25904ae3a2219fc0a909be135a053c0a709ae170c19f4d55845601ac0164d0d9d3e3ea412d91289417001c5054cedaac655120ccc1991b5d137e26f842a99d3001c366902e8bb315742ec918322f9339e750942f1cc5322e7048e9699030ef4a1f90cc962b3204222c445162932065d18ce9173d31c63eb940897b7092c7fb4bc9a6c650224b3d78f2cad136e6458cb9285e320209dc13b0152136c4b34bb38ab6155c2aa8fba962b2b2427c8bba95d70bf491a4a4f970e32c45dc47b5949e1ed4a5d46078aba181a17ac00705ea48c49d28c890aa52b7e71683e107aa38da283c1b10a0d2b160fd813520251ed63da84f3176523c614888f093070a444c1820713f52b0e0ff8f648cd31c5433449efa352) (ReplayFast.packedGroup 6 0x10960eb92b4814b10ac052842490df07fc100820313451d0656f8fa68dfb3ad478e8ee7035e3c82047c08f0dfa492428fc6b10a3d1bf6b05808f0de719e428f43798b4621ba047c6f306f2023c4b985ed0be6178c39d86fd206a24e42d5853d02922e2c67e91cc8dfb19ec5c546f38bda1bf40044379811e2ff400d8ae7040617b461e85c926de0de4141808f17fa17b461e873700362b9c10183710fbe21744b985f30bc6172497e8623169616543798de68dfb2e2c2f983a1234e1a1400b979305dd0de63008c34811f0ac41578a010b9230f45678b39050e087461d8abf011e2b9cbad9367187e13b461c408f843a30ec27d8da9187e30e43a083790d9e077c04786fc9673087461d8735041e484c427885d283a0a9c5a54acf801236eca2991a7157f073c7bf8ae6953f1a044c348f582221dec47a4a0d8cfa169c35d49ed88b21ada4a8c035007e38a24a3ce5d07c240f2484c20f2632043a462cbdb1f1d21b64368fa70ab23e22436c55b0ace4372434c8690e6e1ccc633486998261cbc60a47259c4636bc780471f8e3e13f427b8aee8e3f415c62a43bf877e5b3a38bc7b5223519be79180391dd119960f581e303911426396891289b713ec506430b8656099a13dc50909ee2a7a11cc7430d7107e683890451cca3f54837827b20d107b63f783cd27ed069612481a5023232841268d0e834b36440f68287034a1c7c392828103f215b417581b70b52167c67f84911e8907e638b8287034a37743928d9d0cca343c8fb86b9008650a41b080691be6511426d41ed8e2e1ca41438636834b0694a2082e32849069635881a5004e323a0d2c36706c21ac40d280650569069635881a504724a1a0d2c1ed023206920f6c1ed011a054414481c50386246438b87292cd636420f6c2830502549424a8047034a0214030808d2eda12548bc845d227206949298289056a09bc6a3830b1d96011c0428061092607e20d2d139092a011c0138081042606946a6922f08ba45e46a3830b055e3b2cb0c41a58ade44e402380811a9a084c9178d47061607340f6808b00c244d424a8007055e21a47e481a50cde2902434d139008e02046a68213245e351c18581cd033a07b4a7384952de6592477b8ecb034b4b540d28825810205420d2d139008e0504045808d00c2254401381a5033a124c25b95ab0cf214823d6d09120ee41cc37190748e7b00f487546dd8336195c1a046739b3636822fac29d0c35147e2f18569000e23842a28ce881df480c7df4081a222020407780272c310fd61158135060e231401643a5a1263ddc772408392865882040c2a901060204b97822b01de046408e8027277a1aecb058915244a0fd424a848f10da22ec35b908e859b1da412c96f881df0abc0038315004e316c18a80270d76569491280ef023a0464154808301025cbc08b8a4112ee5bb467c8959005a0b342478da3117611c424a886d17f20a2489980ab1572116435b8dbd1e5e4c9c36e8c27182e0e5c30088b523550b368bc845d23550b161628ed481df0c540138c5b0a3e17d42f28007074a0c5408e81170102020c66d8a4112ee03bc166838681df009c07786ba8a3f0a0c1d28315004e147c339856f0d7519ce0038083062a046401382b328ba365462d8a408a3f001c18a85e30be61cec1c343a5800e0aa418a802705664bb429c8543074a1bcc2fc43a585524ef40138914860b1c64388890906090c06388830101d9065e3a0821502ba1a1463681970f110d2e3a383230f59052628f814906960e920a4c14914c913060a8873e8293147c2608acf0292001c4a38bc10cf61cec1d2834b0ce62f9c4b388690be6178c3eb882506ce092411a8b388ce719cc4a383a5157e1cf439c851f06962f040b4831519f64c8c5f882b313d92afe5678149098219cc33d8abf0bda4e3413e4abf959e0524b1784c0928f130419086738a3e13045678149000e0e941a5867317ce1cfc2f985e3128d1cfe33d841d199519ce28f83a506962b3c0a484c10cf619cc5f796330e7d19ce1d287390a3e07fc15c88550fc60dca28fc6731376287c55f8af702d62b3c0a4938d0e7a12fc260867b05662fc4ac28ddd16e62b9c67d851e96e7377439d800712ce5e3c43485f30bc6392c48083e6957f2b3c0a4867313764e3439e873b098219ec50f82b317e2561456d86992cc256fc2ca831506422b2c0b494e32f1a2b9cb2f8af4928f1f5cadf467389822b3c0a489470bda19cc003867b1a85251e56d8acf0292251c18a831717f62f024a3cadb17e213045678149020a001c33d89470b3a2b9c0a88966928f38743ef885d0c461724b17451f8cf6001c6e895bf0d76178c34b8be089832df455f834b16e50e965be8acf029219ec260873d074a40ba260cacf26e205221d2cacf02921b3c607850d0e362b6c5ee819106b608144a38ed917fa3bb460684bd14da05ac28f884910661d749a080df080213045f88b0d07460e942398c0a99f70c54a7144c1959e052436789471db22ff47768c0d097a2b6c102800716fa147c426878714da0acc40789f319f63b2c2604eed959e052476c8bfd0e321cec5be867b000e5984536880f2812130c5f88315064201f439a950b17813b665678149000e5e3a567ced9159e2b6a76cc3512dc90cf62ed8ba505fa48d419e82a112013b260d9814a9d7b16141f685aa9cd7)) (q (ReplayFast.packedGroup 6 0xa7411680ff03be07841ba82b51bf6463c8169571189a23840d18b8a81ff04c416e83010fa204e42fa86b3053a1ca407f846508ce0fdc051853d227904e60d286b305ba24044ba86d10271028e17f82fd29fa028a09cc1a505ba04c418081b712ea27bc33a40ff834a0b74359829d0e520a0409883010fa208b42df85f523f20ad419181d1227a04e429e80ff08d2263c4be47d1834a18bc83147b98d660b743dc829d834a09bc14e89748f733afc3948e1f049a2bac7664729834a009c0349251228a0dd409c893288d311a407d804f07ed1a0e10581ff15f519be5ed85f88c4306945ed827d2b46335230dcec716f9183e0a894528bb348147e2455188821b942ec4509807e1f42218cec5221610c4892449980d650821a4c56d1d790a6615092ea852b1a04ae3411d809e463a08bc581063a160410482b32ac20da4ae587e110a2045c96e8550822f160410482b32ac2572c3ef885d0fb247843ee87c90f0e0da4154955d0e6e034c08b811d1c2e4b7c1a48369274a001c99788e11a5e133c1a382b7059e098414c8498823b034c30185090b3a01f40c6862103b217248078294822f06941b480d3085e160410482b32ac2572c3ef885d0fb247843ee8787055255743018737020a0d24194806f00d2045c040811d004e263470b85090b3a06343108ee90cde076455882948b0329541a88a148aa33ce458a92128a13130c96e8f3889332adc5af835116d9068e027804b08b9067e2c491c308ae1352097c19f157204bc38d834703d6077c2c082891b92009c08f419f850e2ae438d812f068e068c0cf81eb03d2001c24c80d901a600b415a82a10a1215441f983ed00d9154655c812f286e1c6c1a381a3260a114a284cab90e3604bc1a3819f2a8a58442b595330941126655c812f286e1c6c1a381a3260a135424c85091c2e33b4154902b2b4e01ec8e74509879a126426a8ab9025e50dc38d834703464c141a18509056a569c150893b245514260d2802725ba1adc72b80c1049a095c514833d1b02449224cc1a50e362ae4097834703d607a40ef8343286e1c4c390901f0b02001ca2d856d05a258441f68289013a01348b480dd005a1adc036833d06ff423c9c08e9a825f09bc13b861a81ef183c30c82b5004e069438987210c1e407c30c86110e362ae400382b501ee142414080cd018a046ca1b837f068604bc34183f90aa240e407f95450a7a15ac24c4509834a186430782b50e261c8480f871b09aa2ae400392df068a15448e185890a1115462b68795189a193c6924509a19a0fdc70b437f8f720a221b3c8eb0a110d9655c81f88493085419341a584920694a204249a8f6069668781a504910d8e1bf8097297d069688c81a486c3034ca4a42499b2232820fbc86f2a5223220d2c1a51bd2374c65081a5196e51020f2c2b300ca16a404641a59a1e07940d28ccc83cb07dc3588d911b3a079467287a30fde159ca528cae83cb06941b1836506ce0d840f28631051252248e184571d9635ea0fbc1a51b3a09241b1872903ee0d941b383611936323c01381e50c620a24a4491c308ae455c7188bc5079a3e2c75c8cb305ce2e644ee8b630aa22c82647cc8f193736446ce8cb71936377265bc36100d1326e65c96a10f4639bc63d87ef079a0f3c2208c9b1c4232da6c8c24d0491353e091814683cb0d9c1b080270569069605781a503c934b606d845c9a5751d469645bb8b0e16ea68dc05f1a9e020492845338cb214ca34ec69d1e85342e07d846c99fb285403b89b299f701a41ba89808c97192c03d807d134d2c1621d8b0499f311044b14a9d90c2258a019c18100662a72582c5af012e46549b096e695a32c141a68ad099d339dc75386e51d49334e37285d70ff71fec3314ccb95a6130c74c49638dca15744b140858d6e244a029c0530109176633385350bb131d60918039035e51249d7814e98e3157c39e4c6d81020212633d6711371160e37381b5298a160c1aa4c3b879e3ab2333c55d0cce49c48a04bf78dca15742d896df10be2e968aa91fd0c7a2fda181c3031a05259e33c896692a3254478680331c7124e606181c30de22e923c4c31b046a097a38bc32125090bae00385e30ad231c414385f70bc645d41758e27002e15a48d38d970506252449c8e210d561cec26e85ab0a7a1cac24d86cf091a346c9df81e103e21e248b482a5064e0abc91c87b52f061c5a175c5f71b2e0d8417591df04f930e68d382ee986b21648d2407f87ae01fa1d3c2fd074d2fc6002918a97df15848f14beda21210dc8914a9d824618f454e4125824a520c704407f830201fa5f3d4332d61209e4139172836f06dc66945f58b7e17d21b9c20906e5121e00b84868d3f1a7cac946fb80421bea455c22b1155202e040880a8f0707ac3c1408f8bee023a180c7210601075603181d48d431a847444be18716369a4c1c98311e3146c4784ac3840a2b0a09cc13920252f76013808c97b717a46dd4bc1841e438a5b9cd0b24690b2e2178e58845f08bc1654b39809631d22eac55f0ba92b7e2c28d2a959f0da472f46fb802642d2267c00717d90cce00386fa83e7001c0f941a18d8a13b426740d7833a001c995932908264e6c06b8c570e3646140d08c530e620ccc23a8483159e28146248473041e0e8c9c58a84959f078c98f80fa8667104c1994abf86425bb24b9c40125b5) (q (ReplayFast.packedGroup 6 0xf5c64b40f587a60f3c65540018a22143c2af843301ea1fdc3f983ab0fce000221cc423050e380a142c827005d00360178827000b377c0028d9f005e15cc0068439103e1d444108809084633ac2838ca3050a113467f945b079a51a46f54285884637942888dcb2d3e52f46a582851bdd10e6002876c801b0014b41876d19d50016288850d0a1e377c1e7843908fa11ec002800c88731444287881f10461d443f683a9075614b46e0400d801a14c464a83aa8847362c6f284230716206c667850d0a1606d422885008847333c0178d9f092a108c2178ceb005e1434285848f1bca5a1c6ec44238846367c21c8ddf005e15cc1e6945919460f846f544399b3e333c21c802f0b8e00bc24a8ceb1bca37bc0d884430a1a142c280802f107e20f22e3c44b0b7218c48ba44399b3e333c017849519d6372c21c8de488471db4667802f0a1a142c6cf8ceb039e37940d8842315de5b1c5764423999e37940d8802f0a22143421185c72d8e2c022e3cccf1bca06c4017850d0a1e171cb638b06884706c401785730a221434287850b160624145878b090766108a416c82d194520fe40e9683104d20b6b498827891e37623b6c76d005d1f062aa87c08edb12546cf44ffa8d213fc65a44ab892600ba095c647025648da1e8c3d10eda12aa302c5b70bd1141e287850b03020f5cb4484ff8a22143c9c44437806e010463e402f9bea00bc6f78de5086e367c21e84ff08a321043f689971a2110de6f2802f1bde37d42838ccf107e33ac302850d105a14e429d856d073237ac6888843086e209c6e58dd9237a120c6ef845104b636e4a338ca290871b8c27f88431102198a302c42f089a1812416d16d105a37ac42283ef1bbe11446dc4845994637ac12d8d10905b0f34288850f0a16516c1f68ddf194636e40c0882c907f37940178def1bea12446ec863b2d2e20744b54605acfe372a283cdf5005e37bc5e28dd91bca1b8c41f8d9f108a1b8c221850b0a0e21044318843110218148c84bc59bca110c6ea4bad8a1a143c28596b318b90ec6288850f076110e604b85110a1a10e4b408bac88a3143c28583d508a251a2403c5110a1e201c3f987510fce37041d54bad8a1a142c21c9684907f143428596af087e20fa422c49119d5206e6678de5087e367a3b6d19728d100be6fa8bad050e1db401745038aca36c2017c28302a20a1c6fa802f199e352c6888d8b1bca367c04a8565103500be1438df50a1a142c2b883a1234e00bc6c58f7f1bca1b9c2818d1110fe1e94422476d885e0a0c6678d4b1a22362c01d96a10f461db4a628de4975b37d41438283020a333c6a58d111b1602542b280b9036a379240dc43f036a1cf2187c3d128d10b3601e855f1a81047e288850f00ae0f4c1d540f588665a32079c0f3062a020407a869b1fe2011c08c81ce81eb03cc01382a9178903ce10980cf000e03cc15780f5148103ce15780f281eb206c08f40f398ee1a6c1548c6918e6033c18a80d12356084c1598dd7023e56e496f80f301ea07541878d2b175a322402782cc98ef033c003922698e70c5406795b925092fb6543831d18112f1618a81a9283e164a5afcbed22512ce6106964085e701e4103884d109e1e1c3bb818d03b20bca575c73b2f1e11a2562c53d0d2a08e24a6c93b12990cd60c88334918b06a4b0c46739b4219cc46241a98352092c12c9008835306a47a342cd859a585a49cd055049e3f2a0d2c1a512710c0e0d2830286f306941bc4ab1834a33ea4f7c1a51b6d0fd60d283f4867b069419e49ed834a331233ac1a50ce926fe0d289be8d4706943514993834a2ce24c7c1a5229926360d29026930306947cb4609834a18224bfc1a5233925f60d28d8e826b069409a45bd834a16f24bdc1a51dad21c60d2887092eb069466c4971834a45ba4aec1a52205253e0d28d3e878f06941e3494d834a33c24a5c1a51a0524ee0d28992926706946394925834a260248cc1a5123122c60d288b08b1b06942c6487d834a21f2480c1a512fd235e0d2897a8ca306943284649834a1922464c1a512e121be0d2895c8f7306944a7472b834a2532329c1a50ca51ca60d2894a826f069409b46ff834a240231ac1a50dfd17a60d288d688d3069439541fb834a07ea233c151051111962be92870102584a19cd3d3090657f2180c06129a108b60d2822d1bb50ade15b865d02820bb217fc4fb040a4f3c8ee81bc85e7081c996429da77a3fb4b5641b78c6a55aa0d1c3bd18ee43320cfc287039e067c15982b102a218c414185ed02ba0acc04683bd1f8e3aec2c580231ff6164a0cfc287056605442f485ef05e504e603b8a6c81ff2474ad340f78dca2952051c13105ba0c043e886b3045a0a0414e8729027216fc2fa80f72c22013c470846901460784492816081ef069409882dd06021f4409c85f508be0a0c3588c790d660a74394828101ee03fc0d181df03c20dd41e682b5064e04146fd92ad231e07bc68b90cd190200bc0cf8465275a1ee44f68d6b217103de09882dd06021f4409c85f50d660a74394822d01ee14f423480a303c203fa051c1a50b7e06dc0518ac4836f069416e81df06ea0ad46268dfb205a09fa07bc1a5085e0a0c358813918f204c416e83010fa217d4359829d0502347489e833905fe0d2c15a8dfb01ee37da0d1c1a5050604e409882dd06021f442fa85bf0d66) (ReplayFast.packedGroup 6 0x426084856d06c20fb4117810906c20fb49ef85312ea2493a298c04d06c20fb4084853104c60574176813d093514c600393df1a8a493a117c04d05de0b9c117844d0142240a244d3df18dd04261b083ed0ada55f4b56844d02121c4c39086b9000e1c6c39087950912196c16e849a87cf430c37190be86c30d8488c85310ada45b42179453009a0f9caee8e5309ba0a04722854d02ae2654927861d19a5153672295dd05da334c24d861d027a265492743e79b0e161c3f2874307ce0aac8f8944305dd14c6a298d87221a44b48938fab0a623a8401a919b0dd24312298c04d01d62c2c64c452f850e44b479b90c51f56158401f918b0f461e0488c8ea12242060476491268a5b260412345118e8636fa287c94b033a1a8a286ca530b9e2952285c20f11e9141eb3487a70f110f4e1e986711f81140615095fe89ff1bdc23444dbaa4634ea266c23511321c2c17d44c78c7a010c91444c58d4e25d400544ab807a00dc0218e1a80d716440358932890342fc23ed1250dca449a23dc0db2929019615985a9011a0c54032444f800e18c46a14399a3760e642d385a311350e661ff83fd0732383a1b9c06f07f90ae624084ab15fa1cd450f847b057221dc3f1837309990ae626284810a3612ac15c844f143e12fc57b84c315ce11ec23e88fd0d320c5457e87350c4e1654b1684c7196213361578ada898b11ec240844f143e130c57384bf15ee12ac57e85fb0c02467a23ec5a70cfa0e64004857488f712042558afd1376113c50f84bf15ee1a642618ae70a361a0c15c83150e6a23f403b847b15ea11f4300920b01ce2b6c3bc88bf0e8e21d42288627098e1654b16447b943e01dc24084ab15fa113c25f8af70d32130c573851b0d0623f4b019535159611d42418f8d15f22ab46b9861915d62bfa227c2b9062a1204227935515b5114629c853b1d5d0ae62558afd0902287c2288acb08f62b6c18c924d0fc2214415c8693098a26ea15cc47b15b6287c2558afd090211445658319249a1f8442882b915ce146c341873511fa12fc57b8699141a502429184c78d6e0ce424189070da5131623d8adb0902287c2288acb063212ac57e924d0fc2214415c8ae70102354c15492351c2a2ab223dc4511596287c2558afd055e26ec153847a88a31314263844f88a2120428d8a1f0d0612ac57e87350d264cf422744c795b6131450f8e0709011316240851b143e1a0c2558afd097e130c57b8ae7277e45dc9d6960317f60e8c23a8af915ea2bfc35b86c50c024ff4acf9723109112ae15884c515ce12ac56d82b3137612041558aad00f6211a262c4c7098a2bd2255c4c715ea0acc26684ab15cd133624084c3143d131e15989bb01ce120456d8739121a287a262c2b3095705442a64481ac9a2bea23ec9bb15fa1cdc4718af488f73e345564451855e26ea227c2a7155910de2ca83fc884702dc50d44118aca18ecb5884cd10f2220c40e87a517e21202112c01d0449102e37287fb2cf9102624b86511a510f9e2d28287000e1a54453869b0d5634c413b841e87a31b4c4c0410380c6040a185c5b106150f0e76d8fc6876310f47d243ab8dc61ba485843a99d421b8c74f439392ae136c50784ef14210e367b78c7b21010c3e2b1918880430084009856d07da16141a48e270e86349447d8adf07cd0a162b587b90b5504ae00f88d6823f451c34940f58516044c3af40018002506a043c0010eb9014e000879080830004386402f8002215a006c6472411002e2b586490aa500162c2840f078500066ef800d000a010400083dd0a1e142c0c084c710621fb41c9855f0016108c1438d228003002c0008c82801700046518005001a0f740c0800a800300040308793084500060008db8801b00046dc8d9f000a00bc00683cd07de20b2006c02f084637942b9851128a633fc1428def1b96453ca5e400599d61db40178005092633aa002cceb00a60f7468893f70fce20743f9802f000a15ac00681850846012c00085110a1a143c0038dd91b7235f423e847b02561614171800f0a6a18e46b287830822154c6a3966d1b9500160028dea80a700146f58ca3000a021c0008db907e2014a043cca3004e37aa029cca300024f2c0308db8801b0014211804b000200341e683dd1bd636e46518061004e021a006cd110017143c28587e927ed0016a368d1080030e8c002800d0002002c0298e0d09fe1d3c3f380f5194e44bc70040f58956014c0058437000200341d18e0d09fe1d3c3f383930ab2382c67a85071969014e0008005005e014c07a8e01092633d207ac00b01ea0f3c18787f91062143c28584c481eb014c002802f1bf2124c67740538016000402983d11c15014e005800107a2348400583d1079e000421193f70fce1d3c1d891711a71002e0068d9e80030004005842f001a108c288850f1b3e377c6f7855f079e03d40228027071a1f9c3a780530755002e217800d08461444286850f089e367c6ef8dcb079e002c297852d0812454c1d4400b8a22143428787f7100e0eac005840a800300bc000811f0c9a37bc31883d387a610e4003878487a75bbc64483d288731bd42f443d38f0a15ac3028552823f00040028438800300146ec80f5004e00342118d9f1bbe0f3c0008dcb113a4b541e98bac81eb03d40068d9f1946157c08f874f0fce223c1e9c43d1bc903d600680f51b4a)))) (q (q (ReplayFast.packedGroup 6 0x1a04042945b0736593439f85a30b520fb416482e909365b3c0ae815700da42348479093210a422c131909480db0504b6780072c661cfc03688691d96153c34d82790586151c0a493eb1cea061485e427985720c34a9d8efb0476490c45d81490d6e15c428a406d8a9658cc39f874706960a9c8e5939303be07840f1806d274a139401682db0d6e09e448942e989be0fbc3408085092215da164c17f09be0fbc3408085000e58cc2b688e1070e1f5c3a382c90922196417442c98c72126c32d869f02ba0b2476581491ec63b8437c907689bf316c1f7440b8a8625d427443ef87de05fc8fd840b0b520abc1538595173e2c844ee8ba10c0603944ef850a88170fbc3a392252e020a9c6e688c487df137c24783ef235642321f7d1ab013a102cad2969d244a137c24a817f1e3e422c52481b7030202041f7800723ea4214b268d931412128c6d6886927e2238c06f846d18b1102e26f849528b6102a26fc17f013a137c0a084910d760fb4b1996cf2356595c84685e1210a422c847909304c7128c1314571a2364c9c7a48c5c89bf292435d84d5a8b606da0bfc17f0ada13543408c3889ab05fca2d8e3d081706dc524417f8d7615cc24a848f0d025044a2c83a1002a00642b8817f0e8e1af434c85eb039e286415c417f8d7619e432e922509be1c448d5908d1e3e17acb96833913121adc15c84d51cda05fc20544dfab4a489435e89590d32170c26f45718d761254a08868125aa474c8fd82b90b861bf204ec09d056605442b84577839e15da2b8c57122da469c04e819f0aed18860248530813b15c404e815128b2195482785f90b6e1a8c31085928d471954644809d02a2413c2b883a1002651641538695a3ae3f1a32ac571013a05448d382870efe15da04ec287000e0a0c2b882af05520274a2c91a725be536432a923105d6023c0a48cd1277a38ca32ac5710742004ca2c904f1912282c8eb81491c6502761e6808f0ae208fc04092df19122a542fc85b714163f04ad195b90b92042434a886f0bd2195434d831116e60a540a4809c8cab107c32a469587fa4ef47e34683804a027c4ca45658aca158489640ff823203fa30dc261121d14566088515181d170e30d8a488b7f16fc2e186fe8ce319b411646638bee2f22326c26f051109de13b83428c2b1854021803b1ddd191e8828c5a8c2b43fc7c4400587da0012255c4ab19c238d40188ec08c1f54443088615113d182675b8ec100723c2a2bbcf7f0571158e23492250c121ae22a7ca8f063a304227fc69b0f8511c6091877c85e7130c17994f087e71b4ca3740eba77a57cc238408b87e64444046854f092a022c0e78577072e430c27f8eeb217e110c15c408b811603ac2b1454f8a9e346c04580eb2c01153e04580eb0a9e158e8b896008a9f0fcc2bb82891e4a022c07580491ef24314861854f2c022fbc826805f21760bf47e843f3811603ac2b1408b81160fbc04083f30092001c23681e303d62492236c46d22d611c22e3c119011916460f196768117012404580072232368c8b58acc811701240454577809220947e1857701172c2c045457781d620940248d4d2c01158e8608f7904b241b22a6ca69212514c6636808a836f55ac0db8f7489ff12547bf44bd8dea13fa184c6230ef6457a172c12327510a6629a875684571d54adc400b801612f403385db0b0e091c183822b2232254484a8ef11ed108ae25e84a10017002c03385db03c2161c115829925d6091c44f868117f614a42f482ab0dae1f941cb872d211d002e033966f00ce0a64356800b045605bc25e806710e64d72005c56b0456161c18484690d9a002c0f483072e3a12f403385db25d60a9c1558949079a0b94297cab9162512f62c3806725d6508409681f103c208ac15482ab1b9212f4144804b10e61a0443e44bd80ce50842c392eb05520aac6e4822b03c207c42ed812d048e0c1c144804b10e60b9c43e448194da2a444d396c11511102e5368a9311f22a321bfd2190f710d865208364865b1cec196433d953612f4551414b8306052a0bfc17f0302425a165cec90dce2f62162c1191231098e3718c5e83333a6c365912282c7393ca6e8198826b00fc68241098e8a4ab40a8409d8d6e42fa042c09d019e001c1b08397009a0a0404e810907e60fb42b68595018a0abc1548287026a05042488d1925ba1c042bb80850b46098c16297570aa616b41bf81632e4e05241658ad282c71c043d685e120da4234849888d0816309c0b18e2484c71c0491a957b03d223ac35b826309022f32131cfdd1ede0934736408586c2168c2b6804d06c20fcc003839705020fb4084809d018a0aa409a82dd050e1c0496e8d1923e21aac359957b10e207a454a8084826b001c08a811b05660bb4177833d026a00b4ab3957b03d2168c359898f0aa64d3c16d422f8d56547204ec3610b520274307893f06c102761178361072e59341f9826312060574248801d0142027427182a70d6e4bac7d28e9b049a401a131c22f064a0bba117c22f06c20e5c0ae81510502031c1b085a30a5e04241f9856d056a0bbc4a8828b0d561acc43882630aba14c433186e31eb914c643c888322aa1e948c58f9b11163d5a131cfa9221640fc6438f34845f0d841cb81512c9a001c026856d04c6037404f809d0b462a5435b9127217e449481d91070dca198c43c892d0569) (ReplayFast.packedGroup 6 0x6749b3809b039511b67de891d0092017c016442586ee01a2207d2e71d224b6a204c731084a4f621f9c69b0d020c84a0343e789fa439c1a8937486cf294450a84fb14a9069662684ce8137001c0e181c5009605749b2809b0186033c19380fb138214440fd410387ce431207dc743050e37b46c240c3813605743558327009607149b280070386069406381550de2476c0fd87d110760ad204dc1c526ca001c0e1804b058a030c41d80fb0ee6040c04d8fc682f34d6c0bc409b800e012c0e2936501861dcc41d80fb0206026c4c9815d03e2103c0e182c525aa4d6cb2781792bc20fcc24882870e0211ec1cb828106cd0fce74783f72365030e0e281c3081e0b149ad874701861c3c4a68fc682f3028c32b40c3a6b607140e181fb0186124496a815d081e0a1c380847b07da5b3c0bc83970ada001c140865712263f94475872c81871d1c9ad81c5038607ec20782c526ca0574003804b092e102406180a102f25984259859513da0fdc8668d0b09ca0fcc4ed8a4716c22e3458f80770a0d10263a3935b038a070c0fd840f058a4d940ae80070096245c4c986c912760fdc86682af08da0a041578747081218bc27293df2471139631782a719d9102624b800708121bfc32889950dae1ef491c446d838a070c16290cd07ee05749b280070096544438786b508da10249728c91050235e44ca9238881f07140e182c526ca001c0258495092613a40fd935b0e8e19e4336867d0d621aa489d83ff081e245c49d84e4881f001c00e80a1013e05e48c29019004612d42079219078d144606386f089d307140e182c5000e012c9b28773107603ec08184e58d623f1a26fc7bf0935129e3728356890f25044df448186fa155ca634469882e115a19bc31d066d114636c87c488571504228430383d20c0a210c00712cd0cfe4ba833e87e7005434143ef97c2182213bc6d904ed0efe2d48bdc865b19e41964225802608921ccc62f0be90e1e08c891c805300a42434379803e1bea1b1c9710aa50d662d38378866f08242bf42f7841e35ca174c31519b50b96506838684cb3c3412c8f3284c727bc1764213a2ae1c6c972417f8d9e23320abc4f72521043e398958881e759d474a40cb8e6253c2035d64d151e05fc03593eb05d229b454990d5057101ae0bf8a9305d229b4087806b069a29941378a33019659347408a8f02ae2a446589213178203cc4d3410f81960ba4536964d264e2a3a065c06b04c20ba453683592c9a2a3c0ab8a9102fe2a4c397827b0196117c300916325ca461431486c109062994545834d257e46c43f087d910321f2c0178337094e075c23140cb85ee05fc54980cb0dc21ba4b268a8f04f60674b6482e914da593454792bf0fb21f2c3f0877900d609840bf8a9302ae2a444d3810f11ca075c1318a3281972a2403582e914da5934547817f1526055c5488213134e0b941a680cb14ca02bc137826514650b96b268a890426269c0bf8a8f04f60b9417bc0af01950b961748a6d2c9a2a3c0bf8a9302ae2a4495f88e514661f643e596450e1201ac130872f25fe075c131c337291e2992109c2e914da5934547817f1526098c95f87df10ba1f6c42d827b033a3a040ab8a910e5e23749b791b10c461c242ca86ed0cba23dc2f58081073101ae03580cbab562922035c2e914da59345478157152205fc549872f11b6237c057806b0b96033c4d380cb04264afc981928125fe1f843ec8a3304f61b840eb80e301c21de43e58de7291e04340aa8a6500ea3c9419b93ff05ca09a2109c0af00d605fc5498157019e032c06382e914da0d345248a65033650dc9d2834108560b0c8e340cb934e0ba4b268a8f02fe2a4c0ab8a91151212049b986e92ec101ae057964d05d23a045368a8f02ae2a440358a890c024db49b78263134d01ae057964d151e055c548806b1466099406789a680d7040430c8de705ee084c06580c300d65ab217bcde702aa0a1c52482f72c9a0ba47408a6d151e05fc5498a8d04f61b14658802b062a197417742f79bce45c40ab89a705d229b40bf8a931522523c532834d084239f47c093850fbd0ba6157964d151e05fc54981571522269c52482a714662f049e7966505710b2613097a684f3038c1b1426382fe2a4c1a683511492299415c815d21ed097e96a82b882ff2924b17867b0e7623742f985e30f5602747544157856223740ab8d090e86055c0bf82b302a218da110c6992d361d0cbc782210cee1c1c2344157856605fc32581570566269c12f8a8f14da1ce40bf88dd00da0c549aa8cb111c630dc54487432cc21a6433e848f2c5a0efc13c425f84be05fc46e8263013a055a131c7490c6e182c3068cdc84bf05fc46e81090a2105fe12f826302fe0c54a9c91aa82ff16a4159864b011a39a40bf8321149105fe12f85a925aa098c15c859f0b4a16545368a590c5e0acc3258749134e083446e863508d22a4c3698ca925ce05fc5194263856616a4325808d0d361aac7658e6884bf29b4547862f04be16a41318a7a84f309ec1f993ea84c71a6434d86ab0ffa3b2c846425f8b3e16943a188dd0c6a11a451b8a930da6299413d974e82ff1f843bc87dd0f520acc4d38a7b0c960bdc12f8a8904663cc20abc2ab14f60acc0468e0d11ba4ef43a181571b8a18dc910858d0c1622944644157856602343188fc680db02740bf84df07de)) (q (ReplayFast.packedGroup 6 0x7bc0aa8466827f0b543588359054e15ac353828b0226168c2c686ad0d0219c444f852f148251346f3979512ea423473481f10b6a214c2db813f10760d9209fc359054e3c7c09f81810736419c0358a4320d516de24783f68b6b1a9c358964f09720fb42498a2908a606dc03545b38d0225ba16ac6b117ba15ac16a45a59dca06bc836459fa0e6095c7be458d8cd603d431a45838ac2378a2bec2b100d1153e07389088a8315a43804263863e098a227c62f089e001c40785e88a0334bc9124427a332482a20cc4f92ed10cf6107833111ce335a175c73109ee4f5a13ec7050e12189a11fc00906b20bd20dac407112205462d9833d12a6106204ec22304523d82004d64d0011006667186751a6900261ac8008802f388c0da8e9a8013054404e82eb00320c545ed8e1900120a0c65e8427056a09f41458495039e3dfc4a885011d7615041d0848f1156005c11f866f074e5a9435b861e8a83172421785f70896230c1fc85412c3e2bc456c8ae92aee500a2a0c7250a3e518c3b391551116251a28fce2d1d25140604e80090032054465e82eb033d109e00c8151013a002465e8e1905d60ddc1ba82a706064ef418284bb084e12540e78f7f12423a6487a8c66884f0c1435a4151884e00640a89116884f0bac7e343679f36096c884419fabc64472075c375043d02765ed801905d60544046819f050e0a0c15885ef0bda03ac04e91a71efe0d9c35b871f144a50dc75d82c719950d9e046836681d73aec07594370d6e0d9e7d2912304b63a6a075c2b101d50bae318801902a21ac413e83252bd21bfc00491191c3221bc17583290da25c64217828301e6388c74d8e751c723a8472e803b0b050bae00c81510d6209f419283230d66002488c922d1b9221bc175971906fe5d74153923901e637c474c8e9b16ea130c1b342eb80320544175800880331724159828301a24b74157801900d23864004844b0bee4b7c154940d084e125435880691efe3f1c75d83f90a020d0416f9486884f006406882af00d20acc0048e1925be50342fb844b25ba0a0c2e484271f8e3aec28f8f7f09223fec1a08ad304ea22342618cbe8a3f0abc03482a925be3f1c1fc8ebb0566140438783468a032fe45698275162e22342618a96884f034415792dd003201a415980091c324b7ca0682a92b7217dc5ed922d0fca33ccb39832f9c8a5784490832f080e0d442d9401981a20acc004801905d6413a00cc0d117b60acc00483a10032147c15980d117b60024157806907420aa40098c890d290fc618a821d2a4a1d1c8e581fd07e21cbc213843109f610e490f933d054e28ac18d8b188873275418d899c8863294418d8b68884f285418d8ab687e3294c18d8b6a87a71cecb0595e72bd21a5c21c86b8878709bc6f343a9810247e2120c3a91d3503ae13a83c316f1018e120806301d5097e31883d283073e7c44741358232011480040a9826a01140548027123a4b5406e4135804e247409a8bdd07e202a48fd8027056a4f7c12f805f0a0214c40c18429084e1b5c3a2895c83071504a2d91c30305097e2a080a928b6153c8e1843104bd153e5ee83f1015247ec01382b527be5e448b1891e886306ac09a80a923f6009c15a854128b6470c218906d23f63f4c29444318c9a052209ad159015315042a780450152516c2be8e6b01fe085416289910386030479690530862436c869813521bd15f6013854f056a0a040038fbd00d215c62978fb68a9f153c2a0c02702a2516c00485408a9f516c8bc80a98a9e02a473586b10d0215c2054c54f0a62016c02e8027011a0f342cf8d1b123a01ac2c6857d1cd6001ca2d806f0b2a0544b2792850eb602a450485a5063641ec842909520da424c37285b512063b922dac03d12d230ea2d2cbd717aa15fc5e9459f8afa4414177857c8b1b44142bec54f1cd6009c03785950afa2e649ef8b9f17422774590850b8c06142a2bec58d0a9e516c0138595011a3ef45588359094215f4380819d0e5a292a2c6c54f1cd615c65cf85711741142e072850a8aff039c300850a8ae31cd4037806b0a62017402f964f250a2e6c5b1831b2ec515067fa97192bce0f4c39d86970d71060e013808d079a01ac023945b228615045ce81831c623c322a0c0270a8202322a7c047008a15da2a0c3cd22323f32297c6131a4a185c44f451f8bc6392200dc069003508ee009801d04761f0a273c2a7169d107e300873527910b3e2a582cf04fd0d66068815085eb164c16ac9492bb9042620f82d481a3020406883fd01020aa49de8fc701a3034428f80d1056618cc4c640d18212034415480810d360ba691a95dc8213001c38985b505c9034615480d10b72181456b81090102577468092eb0b7632340f7849a81a3001c06885a3113d034604086f305665c6406992df01a20aa415781090ad20f34141953703de0bd4975839706820ba429741098212178c003835882130a1c00381090bca1d9408485e50ad20b9c17ac3971016125c2c2952282130204084878f05524b7c2b48283056617e4ad1945d1f820bd42db84e70bd21adc17782e7083e04c455f848d0a8d145627e88d48a2317647e44507aeca457a274c6990d021d1c19286b884bb1a64a9a425584ba095417d41dd8b620772272cfab1f523b0c7ab94cf22aa217c64f8fa489673ea471890de826704cc7a841cb842a) (q (ReplayFast.packedGroup 6 0x149c2c8852884731534847402187da0d240108d630471097ea568a78845b02941a5417982f202940f284a084574c746af4159849205620f7c09b2a6505e60528179064a1abc3a391cb03be0b9c0988d250696235c9d280070ca623841539235011a57720bcc1792a4a07bc15392eb055e4a1caee4179855e0794004832302f20ac4153822b051208b46968feb238627745b18ba116423e34035422d80120abc0bc81e523f60a9c11582890b7e40b4943827f09565af46ac845d0d6e41747d2942f224d08ae04d8b712a6505e609881792a6600240fcc0a30511079615881e5001207e20f2c2a703ca0c8c91a86b10e020c948fd9119055e16543fa8241195a093465d41e5a23202940f241fd8a1a01aa0fcd119014a0a9c0f2c34b05d1078e07982408393001c02784911d0e12e489c902c836b173c64e415982b6056209fcef521f610ec877412f8b9e13dc95340d984e22652064c0c908d1029605286b103c90296358859501b204bc05282af043a072409f81b51b5626b45508a3b0c0610c444c867b23c22a8c435872f238104fe09f81b583920294157812f04561a0418d83f116d904fe35680a50d62472c0f181df03fa087406c9525055e1a9c2b58595036a023405485a3000e19b433c82e50a2225d49d2813e836b06d43408a52836b029415781b50d0226720dac59501b206d42858681145506d606c812f246a06d43588bc2836b1ac400386ad036a0b9406c812f014a1ac40e481b503f21ab48e581e3000e15ac2d5853d0b0a3f220fcc007246a1ab42b5897106c623842c282510d023ff41eb8836836b1ab405286b12396078c0ef81fd043a0364a9282af0d4e15ac2ca854312ea4e940fc9409027f001c699813f11da06d20fcc61122ad072634086b1014a0abc0e48bdd01e639a20e4c6b10d5a02948e581df043a549415780070d4e15ac1ac867905ca25d40e48f1f250e12542498e691452102c1c68a2300ee0e4a0e4c6ad0d4e1ac405280070b460b944ba867906b2472c0ef821d2a4a15ac0e48a95266a1ada0e4c0d9025e1ac405282af000e549410e86ad2396077c2d183590ce219e417286a712ea4e94a2681c903f2412c84e9023065631d45bb8b1b1986275a0fcc6b120d90726358856b16ea41cc54a8936836b3b7409f88e9135e289c55291ef14cd04fe14f949c814b036415a812f0d4e1ab4358856b014a04fc96e81c909ba16ac142853d0b0a1b040fc85c9097a34dc3d78bf90cba1a049f68a41157206d484641f98ad6036409782b5014a04fc0e485ab0b0a1ab401392350d6207e4115837f0f5e1a04247896f06c108ae35386b1281107e609f80d9056a034c22e41c981a6001c01386ad0b460d641cb845707ee1624262413f814a001c06c82b5004e04bc91a86b1027e072440a81f907da1a04247944d14822b5c1b241f981b20ad40e4813f000e1ab42d1871b098a2054052812f246a344c1ac80270d6239a43408a290459072635386b128121ac406c82b5004e0724734908d014a04bc91a868103f2125478f8181148608aa0fcc0d9025e48d415a80a5027e072434086b1004e39a41ac81f9045b391c115d1d11fa907e62f480270d620fdc2c48a28839304bc689413f825e344c3568285025e036415a80a50ad616ac09f92350d02009c2c286b11cd2072484686cf04be1a9c4b7858b25ba4fb40fc90750bd6123c26c8dce827f1a9c35686b128120dfa052c00701b20ad4013812f0d4e1ab4358856b045613742d582851fea14f48d485850d821b443408a411cd204fc12f81c9045a001c0528a29171508b612f86b10ad6525403680a507490726358908d07ae421209fd08d020a10bc069813f22020f5c24a848f210e3b8c83483e51e3d04fe96e80d3211a08b4b2796cf03d2078424981c91c2e123c09f422d8cba0544203822d21ee300470b836c845b0504290422b800e036415a812f0ad6168c69782d10bd208ac340957e84570d0c1a282810732077c1d4412f81b21a9c35686b10ad654bc11585a32a76193c11688e1120225d434082bd056a009c96e8d3d05aa34bc22893e3286e0a240698679025e1adc13d42d592f62dcc0b78310857b1a9c35886ad057a5e7c18842bd8d4e1ab43588b732396077c9d2427b8b3e39e2115c6a70d6215ac4a4831102de05cc0f08bdd0d5a54bc06c91cb04560ad209fcc6118023c2483940d98d4e1ac42b5813f05aa03644a48385062207c4152826f0b6503662b586b1027e0b542f486a704760a2c08985a30b1a0b6c3c982a701b2140436982bd092a593434081b7148641b485f827b1e5d0af62b586b1027e0af416ac0f50542427a15ec13f05b61ac4353823b0516044c2d182d5061a1a042f486b10a021e4cacc82bc861b04048ab40d98d621a9c11d82a70552168c14581130d5a036406d80c90f8600b40ea89770a4e087a16dc13f0d4e1ac41ac82db061a0a84458828885b70d64327822d05110b5614581130d4e1ab4358856b098a25d4150852a827f0a2c08986b105aa04fc697852f0bd104fe16a85a30ad604fcb1393df05b61a9c35686b10732158a16dc6b105523ef414581130ae2119a09fc56b0d4e0a2c08982d50b46163415486ad054e04fc15088b12cde2a642f48649003e1b4c16d848d2cde44fc35883cd0d0229048468e6907363c7c0c08a4320de41a423f90448737) (ReplayFast.packedGroup 6 0x508400e85bf099e09fa00cd6a907fa004e07b8009000e00647e38ebb2d52027c29c853b0ae607548eb824305021d8c009801d003e0bf4191827f01560ad40048d848157041487b92df043634342bd834524761d04392871b022e329473d8b64813f03dc00c8fc7013e0a04055801323ae4ecc2a1827f2d7a5aa40cc823300120fe41cf81cf1efe15dc7a58b5f027e0f545558ae91ab62bb20ccc39f1add02ae07b80191f8e0c1404f82812d52002400383a1039e02ac247819f2a3a3dfc22c9489281652bc13d8920815703dc00483a10e0210bc00c8fc72d5208cc75d8951039e02ac2008f7f035a1d8c03194af0996067c71f8d831b6a53cc0cc856523161b9428241ad957a2b246da86e7033102ae1d080f70012116204fc0f70012027a00cc0f7001215b400c809f802a027c05584590741006600380f7035a15b426e80a50b7e1acc0bc86ab0dfe06dc13f86d1009a0cec8d48dc705da0ad419395b9003106de05280f700121c0400381ad0b7e05e4b26827f0502371c0e78349045e0cba0d6c56d09ba508418287e5003a1cac2df89bd26a103de4a880072bba164ca1080a5047e007400f82ef01f609ac91a82f10ada161c0db81ad0b76074424280f6835b0b3c2e282d8811700fc001808b035a0af60528592835b57742c993bd047e09ac0d6828fae4e41b2135cd61212508fe2b68631047d06b607d82ef12a215740d68e5d1c7216c443f81ff0f42398c42c869d191506b607d86e50aba0bbc4a881ad049e1a740198fa2849f3c347d081251f4506b62ae918b04ae1e8481088590b6207fc70490490d3a422a07dcfab1d42095c84a408b807e001c00180090116029407d8e531c8a06b437281ee835b002404580a5035a021414441ad9c8a06b405280090e0106b60048315165a0a24057824f02f206b45c481170569093e15982b113ce2e240728b390e7259345dd41f58b6207fa019cf0d00663d820f7d2451f5503ee001895101f507468628e75209a3c9449a90bc81f7029491a876305fa161c2b680090d6605e4199828901f606b455c874a835b033ca13847a81f7371c0f98948811700247e393bd01160bf412195f30a7203ec14481a901a65a7415a41a987fa45b207dc2fd06ea0ddc7dc408b8116002407cc0fb0511022e7e393bd07fa067c75d800901160ad414480d3019e3524a0887630e1e595c07c408ba77a0ff418282af06ea47ec18184bb064a0c8c5d780f3247201262ce8e9c807f000c88c8049007e022c004802d0c420074034911706ea02044928289222e0e5c88b808100d247ecb69877f033a359c882872c81170c44462403f8006446401f802d035100fe00180492232368c01f8f691e1a3e547d38fa307aa00b47a3808b220a45140e88fa118fe3eacabf801f0a61022e01f8f69005a3d1c7d191191f4e368c7ca8f0d1ec207d47d0808b091e0bb2045d1191f4e368c7ca8fa31ec207d47d080090116123c7d48fa71f561c3cb2b86e51ae208d4596403fa232001c01f82b308da15f4462403f811644646d1802d16a600fc0d688c5201243e400491292c0a15848c5879b0f421d3c3e99117079a020432f82b5222a0a041b4848f1e0244ac0d784a6835b00fc2ad824f1fb2462c3d087d3222e00240458081056a0a041b48ed1035e32ec1ab402d80920c42001cf89000640c401690dd04b60964afb8e8320f60a6c8a2941e829f011c298402d814a43847c4800320620a0c14090a721be3bbc30a86e50eae14d48bc92d0800700b400190df06b2002483d8f89049609647f98eb121b900b67c4800321be002483d863105b5000e7c481ef005a053c74190a70c3604640d6907b00060b9487040038b621584372828f22aa09ac001809123161e843cf87d310c20d548ca81ab085e4c02147c6e50f9e217c1aa9195035610bc07f41ff8c7a349c5d2934a835b053c741861b0232429c016809b250e0b741719051122243820a7cf89035a3e2401a802d0b621584853814f05ba0b8c8c5905121c22e943cd414f9f12053c87080a504b643720a7c02d029e3bbc853809b00963e2401a85b110fe1e6c5d2918f20a1053e7c4803503de511c8aa879b04b64374052887f21c100b67c4802d1d06053c0d6c25720f5053e794814f21ba00b415e8e82829f0c540f785b11f1215842ca80a521c222143cd87a10f3e45543e9886104ce429c372967d0a120d4c30181ad198100b67c48f29007e07bc2d88561005a0c54853918b0f361e8c3d0879f22aa1e043e9886104d6099c007828b05921654052871521c23fcc372967d29b6053c147835303fe3302164c1ef1f1200fc2b0918b0f364554a238eef0b62099c14595f7027b40546fe402d9f123ca401f81ef0b62158483d918b0f364554a23826b1dde024416a8007008a3e24794803f20f6462c3cd91fd21c20d0ca6b90d720a204f4016805f1bc107be19482d105d207bc164834321ae0bbc8f943439f124384794850311090b261648eef009607bc83d8f8904ae092c7418ff30623017c29841ef85a20b24777831102620b740f743119e520ba487082d106520c4486b91f30642517a188cf89110a1e8442c8e09214d0ba61688329014a193c16a907b05be5334afb42e5814a0b6e12c90dc85ab029486e82591f110b46828832b214d0af612d8f88853f02549d494ce850b4aec40b921e84f7))))) (q (q (q (ReplayFast.packedGroup 6 0xf341c884b31c621fb43f58ec31f5621644308cf91ef10216040807f014a0ffa03fc38b000901ce1c591f70abe1564052912880af02947824055807a4992015cb110055013e52d80bc809b305c60d4035a3ee02947c84033a3a61a6c0529406805b0acc0358b4b17fa30f43018e24803b01e419e40138e4611f2006c5551f5100160068003000a007c009802d000e00cc1f680090d62161c8f88321083a4f7cb378491003a1aac35986b1010a15b4b26815d072e151c438892e8067161c2b687e502ba1aac190964d0566371c395966f01d60f42016c01f0026176c2c386b12232002402784910e02163c019802d006a1f94b2682b303c60542016c6b1223200247d1905b22423a6485e802d223d00d6009801f0d62013c2c385db006612442c780090e0244641cb964d004207942d48cad048200d40268b1520ca449a026c00901861e3c28982b4806704c417e918f0ea60924243402191962952002c00d0006007c00986b1223200240278e531c8a578400281ef09221b94380802102c204b452a803307da0e5c25b8ba317623d24b26844480672e5cb268bf280431ac4004870101864b5401081510d320722010c0c32272446400483ed02b21a6c0fc8312800b004c004801f0d62021416e91192bc23914003856d062a013c35981790d565934248815d0a8e1c0439180211c4e35dc0a896cf1d0e105c002402197f2001c2b6859507da0e5c2d185a9096a1adc61396bd23d6138456a8cc10bf60cfa00fc013003e441400f801300d2125488b808123f6346c0049287072e359c38081cb0e59007e75d80131f8e0024010813105ba14cc8f482fd2986355c7aa93c1003e067c1fe85450a96007412187012a9a0a6c15093df0dba03b421683771c2e1d0480897830822147a010c013092a007c00480211c723a7474f8e630ab600cc0fa8e5c8067007c731863d0012090471c82811c4600ec3ab4021803e00240108fa72252417c016c0350dca18f43ab4021803e3f1c004825b17663ea47b0876b0dca0084016890b1ead00b621780091f520a6c7f5836708760a04761402180123ea43728f61013a2fdc7ab829b2d521d047ca80570af212042d782811f3652247ef83291f4a117c70987d50759007e7d5912b04b63a82009c0130b26346c4624013a2320a3c88c823f04d600fc3728013003e38e472e82811c4600ec24887570c763a5a00fc013223200fcaee823f04d61b942ae801f04ae3e8c7ab818509323e546c484911f42198441784c8803f1b942ae85870ada3da4810800b24220a0414d82390f423b9491a885925a219842d684db2115004e0529119007e577411f826b0dca0984144808502aa1244380858f12222ec4009801f1ed2423c8458be72421007e12b8fa31f42128c0108f9480270474731400d8006003401680030026003488c88c5054e01a200cc5612315003e1328f1e801b004c145800312a20034aee8593007e0a6c11f826b0032007c007902104ae3972007c0a5010a157414585b123161e6c3d191550f02222c134800f0066095c74982ab089a1c0426a81fc80673c7c73491af2119007e135917f04ae3aca00cc5932bba08fc052829b0516006404284e48033577414d8f570b26029411f826b007e3de400f82ab0692244434e8f60801b004c00180191c7200340268fa100aa00247d480a51f563de4372855d05560d247d1803323e609bc34e4055801a02947d58e3900123ea4786828b010a3b0c7bc81af1f4a139438081cf0c0e110c13782a7057201ec1cb8274809b003405280091f5211d400fcfab1c72093c7bc400d9f8e0a6c7ab82271c7200247d48f0d12a20a2c0068ec3299e02543d88781009a007c09081231ec20e9c272401f8f02007c3ac404d9f8e38e41be8f9523d2067c7b08c6b0302353a00fc07318d6051a006cf5700123ea47d38555001a11347d28f9b1116455442f8cad22c900367e38f0d12a2067c7bc801f0ae606a47d2848f23d244fc0d98fa11ec20bc4006401f9ef238e478681811f560b2c7d2401992a2004c0018019009a3f1c14d828b0552007a026ce2904b63cca00fc01f001201542d885611f8e013403f8ea123161e6c8aa8ebb04ce0cac1948e6305fa433a03fc00900aa096c2d8856123161e6c3d191550f0209a475d9123001e221a02ad2d722510136442879f10c21e8c3c0879b22aa16c490782692136003c048804d1d764654217918d01b9006600480130516000c05285650116006472982ab069257849ef80550112027c1268ea1190e45fc03f8e92813f4034643920f1ffe3b4403fc0a10b7a027a02ac01912a20a04722918b0f421e7c42c88610156093402a900d1ffa3b4403f896281573a847118963160a10bc8b18e92813f1134214408b8b0e0a8414d856d0516044c15589490d661bfc697808b014a00244a88ce7013e15944a8918b0f461e043cd91550156416c830901d235e16c40078268815715944a8918b0f364554a179041218a0c2c896409f8aca3c6479a8f370b623c6c0ff8f2481170bf40958d5c807f164c05280fa803f40f412d8e5c803338a4786824d1e25004e0038003007e022c07b801300323f1c72281e507da0a0405280090b7e1acc2d4841d11c20ad46eb92df034a12244c78ab880335aa4009801903ca0ff200cc01301ee0a0400c801f25be509a00fd23505fa) (ReplayFast.packedGroup 6 0x10bc03382dd004e09ac2eb886510ce1fbc3d28ce51c7220a4447406780060aac97585870486019c6e14065800602940069127001a02fc03290be817f0254006912480cb001403280bf2bf2030630e80c2817f00347d24091800a000c04a8057014a03347d58fa91ef2154478640658062000c032800d0136423a042c95507ba39bc786403f9f523de47d586e5214500c602b80810062000c052800d012a187485f8fa5224a030c893400d801a001201bc0a500050036006803f18f5003601f80950c3a3ea4656800d2bf2428a006c00d05020034025803f0c3a02547d48f79198e21943f7838b00063d5c05285b11f5600dc2e88e6b1ad900fe04a8005087a3ea404a8005087a0e2c15982ab1cde0f3404680d0801b015c0608057010200c400180a5007e00347d54031807600c471c403f812a000c0528013010a00fc3b787f1061e0012042c00d1c2500fe04a82890556015ca3180bf01220214194800d1ef2321401f4085812a187445e827f1f36442c2d68582807f015c04a861d0f42218cb5091871f5100de04a8fa90abe0e2c0c18e388007000c04a80f88007000c7d382810019009e147803f0dca09aa009c0130205005e057976880070aac00180170019007e0e281c30589005e0018005002e339400f87a303da0c0200fc00500060e2c2ca8176802f00141c580030b2a3f1c9de8176801b03340024003812a000c0138005012a020471c80d3001a18741ef888f0fd6218465685d68007165400f8003002e1d02001c0370006368c0428e38806f0f342ca838b23460c04a81401f8b2a007c71c82b1012a35e406c80691ed1007e00f806f12a2034c1408f570b62187406e8004803f165400f80d305023d5c2d8861d000600dc06ec3b10ba9034e04a8fa901a6001206cc595062a50d2069c595012a14fc066838b0b2a034c155813c81a7025496b40d183824ef472940cf888238c2066c38b0102025402b80cd18f6110468b40cd9c620e2c062c09522f102061df857d0189005e7d1808107aa005a006c55b0019031604a8e3a818310fc00240579d86001402b8efd28da3c0202bc05701820254781861d000a0e2c30a8ec31dd6030e118802d0f4214d461a40c1800a3b0c77e80c11dea0f3c73740c18182030c7728ec304ae388a061c0c11dca3b0c06182591e01030e7618005072a02a2060cec301821ac484d86b1228a44fc93040c19dfa3c1406180c11c45030e0028ec307ba09342638ed123d23b7a060c005222e0f347378ec2815702ac0ce80c1269a51bc24181e10e32318c98f83c527d90306061975d0181030e05c94f708f2067400496330d76122c9dc92e50ad2112c250815b000e503489a91390aa602342a440c18182124c0e740c1a5aa101c33c81510d021974ae9940b2862162c36088950b9202e603f845c8157104c8c2821308aa124433240a7833a08dc9dd81e1263d028618180a703f50276100820d15b102562ef8009000e0b5a045c9e713c613b44f04063863205b2012d3df00c50056012801501b1013e56c89b917c62bc201ac10b03ae29f2016c6e50b05003e1258e548017013c2ca800f00de002c15482af006a0acc016805f801215a417a402d800a0e2c8bc845d005a01f4035404f80fe000c007809507be022c037800b055e00d4082825b1d863ea4a6f804f03563aec22e805e812b022c03f8003001e01bc0058fa72df2576cb538e0d1c61022e007806f0012164a042c3e11f45002e007806f055202149de8fc70016034c007806f006a52547cf803501a65254001859500160a1c7d482af0552022a042c00b050e3ea415782a901a6003c0378035010a1654a4a80031052022e1d8802c810b00d406780d3055e0a1c0058f79001e01bc3a0805f1f520ec4002405f82922e2c66481e68017034c0078035000a096c1c582a9055e0a1c02f96a700164294894802d087a448a005c00f056600d402f96a702360abc15480050716096c12b80d3019e02bc03780a5129234ac00592350a82063c34d8085219a161c85e908d23e2385a042c3dd25ba12ec0168bf9124205441f3840680bf0014037946b2bc1003e0078004804f3b0c7d484431f49005e6d18f94801f005c007838b006a539c88b82a9023210bc013846b118a017c8eb829d28f9003e00b8027071600d4082811929ce445c15482af118a4bb44368d1b2d4e507c2a1800f16f25cc43f8876f010a3c2446c8e3104fe29fa042d7310fe21dbc0828ee50b4a02f2040c79d1f45005e00b8e39014a3a74a368e98802f02041c58017237231ec71c40178102388c71c8567020a0a0c72e8e75012a005c05c4081850e38e474f8ea10482010c92b8230806b01fc0408035010a38e201ac035018a033403f82a9022a046c1408007013a04dc3aa800701a2000c01b8081079a0fdc1ff866907461ca41db83bb014a04ec050824d0116360471840a180063ea47bc8fab01820afa04ec0d100fe000c154808107ee0ffc33483a3014a02847d48fa11f463de47a38fab024a0944786809d1ed1028606883cd049a022c8018fe7201a1b9428b409f9ef23ea47ab8fab0dca077204ec07f000600dc01a80cf019a03441e68115023621f417182dd18ca39bc7d48f790ed61b94919408ba1f64ef48054085871e000a01ac0d1079a01fc00180351cde1da201ac08501a201fc01a86150006)) (q (ReplayFast.packedGroup 6 0x8a42384139827202fa141c5cf223d09fe2e78a76823f047cbb7409182be024202fc35904fe0254006805e84ff09fc2b7809500120d6400682f484ff002435d427b92621a4a012d13f004909ae1198de683671a640d940ad814a02b2053c1790351014e1af80e500a5019e54380770231002e00580668117002c045404f8016013a003c007014d09a6005854e81e7002c0794135800e04d2133c00b0871099600593b68443001c1104251800e183a127c00710e5092e005846683ef002c0fb4153800e054a124c00b1561090e0058cfc847f002c633423d8016493a11cc00b127908c600584c0845f002c4c1422b8016251210fc00b11e1086e0058ac28433002c163421380161b52104c00b1a29080e0038d0683ff001c68c41fd80163b720fdc00b215107e6005864a83eb002c39341ef801647220f6c00b1f7907960038d2e83c7001c49441dd800e23820eac007118d07460059778839f001ca8c41c9800e227a0e2c00b0521070e00386d28383002ca3841b7800e1eda0d9c0072a3906b600593e68353002c15a41a5801622b20d1c00b1151067e005821e8333002c4d741978016228a0c7c00b1141061600588b68307002c459417f8016275a0bbc00b13cd05b600589d882c3002c4ea415b8016278a0acc00b1339055600589e882a3002c4f541478016268209fc00b138904f600589c28277002c4e941378016272a096c00b138d04ae00589ce824b002c4d44123801627d208ec00b1361046e00589f08233002c50341178016269208ac00b1401044e00589c8820b002c5014103801627f207dc00b13c903e600589cc81ef002c4cd40eb8016277206ec00b1365036600589ac81af002c4cf40d3801626da068c00b1331033600589d0818b002c4d140c3801627da060c00b13f502fe00589f28157002c4ff40a380162782050c00b1355027e00589f8813b5b1413a4091873e419a047c6b9011b029435e400f9c5e02940468e71001e390a046cfe1045502261e681a281030dec93a82cc80cf0a6c18282b5063e0dd41bb82a32be60282032c0df03b237fa01fc20f013a4b54602401b81022bc401f8beb0036315c1a7806680372e5400d82af140a020457885f12c5e30f414380b700ad00fe5ca801b064a006c1538b4d172a248c5e7808918ae19fc1af803f189e0204578964d18a6006c10c8a05150a03940b480651df10226342898a80cf2a1401f964d0102587400d8067055e2812040c01b0102065c5ca40818102073c0578a85007e313cb268c53011230f42758c570e6249548a58a0481130e0c040c15d1729019e95180771cf1006e044808100360224037800b140a59346298c070e72084401f8af12c3a019c2838c3c8103301cb268c53007e313c62b84ed011a2bc46d98043015e020461e408d81122e542e395aa8113301cb268c53007e313c0338c3d09d632c49938089047a2e540ae8e4d15090226b26800b00ce314c01f8c4f187a13ac5028c6915e202dc77f82971729019e01f8067011202bc06d8db28113019c04095ab17290206b268c53007e313c62b84ed180e0844578823d081e4ccc200970c80cf17c45ca4065ac9a314c25f8c4909d22e52021c203221e103c1a8843b266500fe032808900ca4b545428081187a010c5788067016e00fc603408180ca0204044d37118ad02060218067180e1ccc032939b1882039c4868a8480cf47ec032c06518a606ec62b8081008630f4204806715e101966298065180e02040dd8c5701125d74578408989f642fa040c065180e020462b817f172902060328c070086314c0338af1279e0d3c4248beb23c20a9ca1b8b4d04c203949ab93d918824b2c61e406780ca301c0e5952480cb010c62983690e7201940dd8c57047a0d345f58b95291e1b6cad59531169a02bca76846e80cb314c8d8806500ce315c6348af12f5630f42098d750906312425f8a8480cf01940218c53041e1ce41b887e110a24f3c47f8af101ae30f2032c04318a6083c39c83710fc21de442891b118824dcc057806518ae4f3c47f8af1015630f2032cc6918a62bc4bd5808f0659010e0058a04807f2bc410487330dbe0da411e83710fc2002c5028515187a4bfc01f80e7188100fe10487330dbe0da411e83710fc21e345788db32736314c27d81bd25962faa01bc1690d1a00bc32282f8805b18fc321802e804f083c9be920a801b002c0464003810200141c58095006e18740018615019a031401f4003801a3e94044809f000a010c0338281004e0ac4032800305661874051844f012240ac016807b0b623972048c0050716024472240a3801a42fc002804300ca0acc30e86e51c62160c21784330b625e0481b409f855600141c580950145019e14082ab000a0e2c04a8067013e028e0688e6e813f001414080672bf20e2c04480c11c8a39bc048cedb18c1022601b800d224d019e01b80052bf2009c0018095056618747d58fa91ef238e404f86e5089e58ea013c0050716025401b91f70c3a009c7298e4500ce0a040448fab1c723d5c37285b10ba621943f794451f4502260338281004e391404a8e53006e001430e8043011249142d8802c80cf009c72295dd012a394c0018037000a015c14480cd0122028c7d5876b00631b943334027806200dc001858705560254121876325d63b6c002838b23ee0194159861d28e2) (q (ReplayFast.packedGroup 6 0x21c3a38a8712a61a6416a831505af05e435e42d5801a39a4543801b0232021c1918bd11f1a139a046c08d11f5021e5f68c09150e003403380871cd10b46289828e83631c2413e87c10c49021e043817100361cd408c820700120c5465891ad17c64fc401387dd015e07640728c430f0e2d3c0c3814103622bcc9ae964f046e1a841e08c5109d630fc16884a108b610540e442d18c320e7c101408780361cd418a8c4b00ce5d8a001c003010d002e001800a8037000c00d404f8006013a054c00301510b3e00183488113000c044423d800608f211cc00304710b360018a4e8597000c20d42c980062eba163c0032bd5085e0018216858b000c58b41998006066215fc003158d0ae60018b46856b000c59542b3800628f2158c00318390abe0018b548557000c5ac41038006040a07dc00301f50aa60018ae28547000c529429f80062f2a14ec00317710a6e0018c2e852f000c61540cd80060332142c003177909fe0018b5a84f3000c55a426580062cd2131c00312d908c60018a76845b000c612422180062d42109c003174108060018c32837b000c5da40a78006029a0d4c0031776173c5dc4191800609fc53c417d9c723eac7ab83b11f4a1b8cbbf417ba20a1aea099ce510dca03f67a880fd026505b603e80c482d713e4283414381c6044209cc94f04c5032e73a825b218102fe52a807702ed02c60cf83f4810f06a414d80db05110206001948f035101b634d8747045a1af201cd64d007101661d184368073016409c80bf1822083c01c8c0b24161ddc427806d2552020460992a50afe00141d185950e39020605f8699041e51ccb2d82210d02305419393fd275a303a036c0bf1822083c02f89790842305201cc0bf18220f3409c806b041e256c0018c130e6a00e41d183b3181a4aa40b597630962541c18a91ab109e08c43bb885d182a02040864039982202fc03580031826014c59f83cd0272083c02f895b12be021ca83827b109a213c0ec80e301c21e1c3bb818d0312043418a91ab00da00e40548c5a807300e47528e85059a157c3f382e102861d32043d131017e000c60981392552593c34c96032d9e05d423a93ed181e35bc17b8de7182a59bcb164059827201ac05f8c11041e2ff42618095182a1cc40658d8d109e302c3bb811101ca2cfc1558bfd1822304c45793de80a70a2c147401dac9a017c043801d08422e2200bc2850802005c977401d80b259340438397170a014c55d801d00be05b40018b8709f60a142008452810f2e140b68053157608040018b87003a18040738b7b012a2e2427d959f188e0f6445f405982da014c55d8201003a000c5c38b7d016e02540588b8880a7017c0018b87012a2e2496a8b8500a62df42e784f72249014e96a8b85012a05b4522801d00be000c5c3805300b2001c5c092b3097e2dec20f8079880200d2029d2d5170a05b400e805f00062e1c142840101b6116201ac0db25dd00765bf964d051e084c5c2801d00062e1c30c8101006a2aec52280532cbe4f7c1bc96b522b62e041d18417082a05ac25f9507109a20ac25684751c6e072424d405396fa014c1098b8509ee000c5c385cf005619740b692a70aae1654467884f0eee21344158787116a17fc2fe870b148a1cd400e8927125601dc8a5937b016602d40ec80e300f22e0435d9603064d01e625f8189247a12ba01ac003010e4f7a00ecb7b00062e1c2ce816d16f6291403c8003170e02545c4872f02f6200c42e91c1163a59345c284c3003a4c6c13d862307d600d407085cd0b9e06ac39e417b82da2dec0018b87012a2e24397884f29e259345c24145815e144a085c5cf09e2111a058c0e71a3d021e0b68b8702160e8c5c287350426017c0588b7f01ce1804a3b84fb09de021a058c0b116f63f8c5c28b8701622dec1d98b810e6a249c5c493cf109e21740408145097e29120a2c0b116f60ecc5c083a3170a2e1c10984b102d62912040c70b0d1e1a2c31286270aaa172c040800482172e145c3816d012a2e2427d8145229102c65c28b8707462c345224053812a2e2201ac2ab157607dc5c380350216075c0ed80b100a5042e02f8735279e5ca4043cb89065a2e0a01ac095170e1cd40b6851b148a07dc5c484fb267e042c04381af006a2dba0a2ca4500ee05b2058c16d01ce2dfc0ec884f0eee2e1c39a8a4501625d8c9918b812caa2dea058cb8702da146c8af810d16fa06bc0588127862a198a043c84f0eee21241ad819102da2914043817b0221014e5c3873502da291458e80e502fa06040bd852500a6215201ac16d171213ec5c3921f10961e2c398812700ee00d2093c16d171213ec5c3921f1092204c5fc80b716fa05145c1812727e505160b692cb0c524c1c5bf4127970e2e240b684fb243e21244198143028a2fe45c192db02da487c4278777124e01dc9bd920b04f102c65fc8b85148a05b44958927171205140a180b116de13ec90f884b0f16017c5e08297163a2e0c1378e05188902c627d921f1096216c3c588490f962154398835b2eaa50040c881bd0d8e1f3405886ef0c7a049c0298265010d0a5e0b6948f17822c72132c0e3053d02567f1809481ab01dc07540958cf21c04004809507a5010e279804280a303540284047808e0992110c5a904410a461ac841c841b0d647d7403f841a00fa147c00303510a1e02f92168453) (ReplayFast.packedGroup 6 0x11e9e7884b10b61e2c42487cb09f61b1c1a794010dd6488c15b8006806f009c06892f3018900d601a81bb023900d601a964d01b100d601380d125e60a9c062402d8c0603da013c007210600860108a2102390086b32806b25aa036427b81990b9e0314010884b10b60dac0a3815d0d020bb4161828d01ad00860cc80d9045e233a00ec06f00b1001eb268035004200dc06e80fb008e31a40138177027a180c45a80eb005a022cbae8007003a07bc8d886e919ed00b601680358042011c1058158805b011c07d9213109220cc01a8021006e0374013813d0c0631a40bb88b5017a1d9c80b85cb0b9a03aca4e835f034a068c39a8597051e14dc056975d005a05fca8f80a2806f00d401080fb008e081401b801d054e04f4301809502ee13ec9e788b5202e527c42485cd0b2a16748f0970102c208d41498055000900de010804725e602540bb4035808e008401a80dd040a06940d180fb0e6a02540bb84fb279e0bfc4268849109e1f248f0885d02b202fc00e82a7027a05e41af86032382405c2aa85970b965c040b08267006e08d48df8799052603a43d9818a817f4bcc02340358042009c0238159041600d414780ad81f60084013813d0c0631a40bb8047042a4f1c45a80ea806b011c0108159041603ec013813d0c0631a40bb817f006a007410a87472a4a4d6c28781cb02c222d4045823501d6036c7694035804231a40bb8047069a4c9c47f91b1011603ac00381ee804f008463482a7003a056401a802702fd00d60108047291e022c18e8cb0804f0c740108047054e00741088c6902ee03ec1a686c702ae03ac41c927903de001c045402180420a3c04a802714aa00d407280fb008e02fc7c6850b04f62db42ca8747064606a201ac027004202545964027808e009c0108035154e4f3c42787770e8e083c515807726f6482c0ec8b2301aa545418a831b015a2c6206ac4c3097e2c7c59281192cbd00d60108027008e03ec39a9525145605e418a81cb00ee5d8c1798b2705ee2c9458f84ed08ea5cb448381c702c5009e0138047041e03ec36f8735267a4ff402380fb041e1cd499e921f2a4a4d6c0e58b671f1a50e2013c03501ca03ec3018047041e1cd4b258027157a1eec43a8899237e189c1298ab700db0c8c0434035808e083c07d8735267a4f3a013c0fb008e21443bc8819243e4f3cbb88035029a02bc0134021854e008201acb150f6a1b3c143402780be009c9778abc804f1004209815a804300740108095037a011c27780fb25e62edc0d58b150e6a4b3c5d480e7121a2952010c095003a03ec0de80470e6a008401a84ed004e38749aa87e110a206045d4829d00d900d60de801d01f6011c0138e1d26aa1f840c08ba70c3250ec5ae84bf1722597c5d54027863a50e2010c01d037a008458a8047142a090c18e8027259e2b02010c01d01f606f4023820f0e6a00d40798e1d26aa1f743c380d527e22f8c0ec80af0042295427b806a8043011c25f818702824d7411b8b9b09ee008206ac0bf09ee035403540f3808e00748d584f7063a295201ad48f003a001c0798035063a290a01ac01d000e03cc07d8047041e46c49638a4d0fc23c2440c803481e703ec0238e1d26aa1f845268819006a03cc5238691171d00d607d804700be4b3c01a8401257614620dec04701f60a9c00e9281243e21543f180951c3a0c540de81cd2b625dd42c041cda44a0294b1941bd803a03ecbba8a42828701c40a14127816e106207dc127003a03ec0de80e5054e0ad20dec047012a0a1439882a301f6083c84c937900361ddc427897927fa4f3c16481bd043a0afa093c2a3008e049c1648e06824f0da4023805f02e2049c1968237275a0a140f481e102ea0b1cbc482bf049e0732093c04706d206f4093821309d60ab2093c1bd06d2011c16a82bf25e613bc142812705990b560de8369008e31a414284ed055b0c74166429d836e008200bc0e70e6a005a10ec699000e4f4c2418339043a44e4a9a85c084db0ab413641a98d4a00820c0c0470e6a083c02f88510ef22064292852326e6482c64992bb0e5a02bc1eb840125de2e420adc0dd057e4aec560406d80ca0cc452a404780da3cbc023406d808e0c540368430815b1a6c16b4047853a056c056804700be00140c08073003a06a40ad80ad00be0e2474f41a983522942113cbe3019e38e20d4c73700ee0cdc4868be31cea03840d784410e79060614e815b14a20a9c0d440ad808e0a740ad80ad14a206040d4cb291f1a0c8c5b44181854e02b60348047808e39a41c4815a808f021c056804714a2549411340ad80be4234043800517260f6c056960b21423dc40d48c7a815b02b48468f1f1cd206045284227803a056c78a8077044739a4043800c843b120c11b81e909c506deb2f965d023310ac0db408f876e093a046c14107050046909884b1022405c2fe8011088d021e002838f1ed1019e11182271eb50096543802517da019462a8025062a0872012c087004a0c845cb402580ca31543a28119003602346048e1d0fc21de410380672416310c00687d923c21f743e48bd102d213345a79269004a0f0c13a8e74811b01948fd8c54810f00340338e6880cb019c543801b0e6a046416a8d8d04f6310c0ec9321023203945a78619062a083c00d9507109a20ac0438747011a312c047868900c9023634c808c85ab)))) (q (q (ReplayFast.packedGroup 6 0x167488995ed256e18040328185030602ac05e812d0246023c3b387f3093e10340d0934108ea11dc0aa80c30b1e0f0a032c59d256e17f4300851d109e217413e884d100201ec13d83eb03ae0384a959353100a354201fd64d03560044014821700be046c01f8065075e300c362808d012710bc06d8072811f16642e6862280e7001402b807305c2024c04b952a811b006c02f80c880230234008808f012301ec06a408f80220234068811a80230234014964d00be024405d80c10022040c069822f00e200e427b92130b9e212ca82881104b6111c224840107163ec445c407181b6015a008c28f011a01c403a80770052083c06080bb0122132c10b964d00be09a450d823111a629bc349811f259e212c0708039102213dc2e7844708920044200838b024244c404788b88183030404640bb811a02ec060c0ab00ee29e205dc28f0052024406093db09f606ac04680bb259e00e4204948f043102ee0d5821701765da40eb92bc818306ac0628039051e4b3c060409181220a3a075c217040202ac5a4917b0d250246048808d01d64b3c01c80ed018a034a076c077084503aeb26809117f20a2c04684cb0052085c29288491026030403b8107143629e41188a6f024e4b8c200880d0f9a18a453040c1811a00a408180d303f6048c300949f04b63eb2048c0af2b56001a046c029042e017c04880c1041e363414780eb011a080415892cf0072545c426884f0f0e1ddc088810d03b202bc1188189031a001c0a0831b26ba0a7c2898716811b00a404880c1051e03ac10b8d8d041e1a4c13d884d03b21e1c0768039259e29bc046818881db00a40608693109e1ddc086800500be110488f40eb842e363402f82a915ba2b9496780c9850600e2060c0910156034c0758006812300a40d58091020602ac0fd8f85109e217406280390182046c2ce9113293e04b430092cf024503160558103035600a48ff808103e903061e68029012206ac0fd842f072e3f3a05dd48f17bd024601482172c9a0744292884f0eee043405780d7007200141c5807980be1172014d64d01820a6c03c81d1017630142ce809500f630c4062872f00722614b258c1b168a00a49ef92cf22b60e8c614840107d24b6c41a87fe8053001cb26807903a2030405d8c0505360254618872f130a306cb258b450b3a01ec0628039001a29c40488699005218649ef83c1040502eeb2680c9000e593414d872f00f202ec0608c1b01ce18040e88a7500ee4dec95284270ef20e8c2e788750072189c2ca8681072e05ec1fd40bb8176001a064c0951861009e39785cf09fa009a05dd64d018202ec03b8a748177032405d80868193593403c81ab033e0254618829b00be01a406480390b9e13f475540c98d02017c1cb809101920fdc1db828f1ad204044be40bb8d02593404a8c3100f20a6c060805f062a078c62d8595018a00e41cb8379019207fc2504079ac9a0a6c02f8a7515c231a461880f100f202ec043836f02ba316c01c80a9036902eeb268ae100f203c40768c691862030453a80770536017c0348e7506de1a040ae80390e46173c05d40f390f6075489c407981e2593414d8ae118d230c439780c114ea081c03b805f01e6306c90584270ee2173c409803900f24aea079d64d14ea03c406080771e5e021c193806915c231a4079828e81e3593414d8ae118d230c439780c114ea081c03b8c05001a2614b258c1b168a03c407a832701e739d4139819b01e503d602f8681048103c6b268a7501822b8400680771cd20a5479740edac9a0a6c5708c691862030453a807700be03b4602800d0b3a33a40528ea281db59345708c69018229d403b80ed1e5e021c03483271cea09cc0cd80f1051e03ce8a882fd078503c606082070536306c90592a50eea0e8c3c393bf25d2308a076d64d15c229d4060807718d230c4075c05f0d020a540348ce881d305bc0b9824f26b902de27686c503264dfc05b81b924f6112200ecc471926007490540dd87460dca06cd15b051d035e107816a81ab01dc53540d180f605b2062c5cf061102feb95828e815b180423040a38b4e077407a93128143017c74f40998642001a045c681000d01b6173800680b3057400340438272001a01ac2ed000d00be0bc8c5a805b0bbc00340278a2a21d444992c48003000404a811c8003066401a806b004e036402f80590b9e000470882a7005a00ba013d371023a47ec000c03500d60004050802701a2010c0624035806a031402c802701a2001c2f8811d06a2593499380d880b30004050802701a213bc27a80d926e2047201ac03500da047402c91fb01b101b6368949880b3066415380f70c060d7c0174055872e05e43a3932f122a0944b80820903da0ed432380ed094209dc0e4402f80020284362802703321cd40689729109200bc34481790e8e1af401bc325000d00d601380d123f6086c0a3802701a2025408e819923f6011c06c4001833206ec08e872f006a03dc30184cb004e03440c78197006e03648fd80c503ee0d4497392fd06ba1f843ec85cd0b9e172c40c91e10f9601ac9cd812501e24d5c9ac8261013250dc9d881470d8600043208334806f06640dd811d0e5e00d407b8603004e03440fe93cf1092213c8f0885d006e011c0a381a70db60d1c13080552226470414980d7022e094c0364055833203dc30182350525) (q (ReplayFast.packedGroup 6 0x1965578ad0809b0a3c05f81eb27a900ce052806d006605e414781cd2b620294692804d06b204c402b801500ce0b4c34d806480cf00cc0ae804c80af1c0c2894033800e013402b8131014a34940bc828f0b46169c03f815f032a00cc6aa82a509fe3cfc24b4033809a057c02b80a51a4a07340bc828f0b46169c1ac8271002a0a240198a990792073a032c131052a38dc11282d280af0294036403380fe01041fb828f014a34942d191ed10a6455c15290e906f200cc058404d814a00b2020c0a500fe02a402084a106b23ebc2324041808202940548d2506b201fc68d814f00b605e411c845c808302941774015802a0a3a01eca5f14ba4bcc50b40319c62390c70d80311c8100e61a89262805304cc719402180f601f4000401d89ae399a00bc26f0589004e14a80068023004c0148021041e0254008964d002e101c6138039007a29cc11884ed243e2124427881310661ddc00e8a6f041a03644b98a1a807b0254b268011184e00840148077097e308411684ed243e22fc42481d701ce20cc96c803d009900e604a964d0022005c6138a71002600a4010820f042e00e43b08041021e213c3bb814300ae01dc25f914b022230841168965016a019407285cf0796059c5a04057804200a410780952c9a004400b8c270072043c4278777028621744258811109220cc009876114e2017c53982310322023c953802b00ce165432e86bb00d20b447284017802600a4010820f012a085c008801700721d84291884b109e1e2c408885d0082015c53c8a730462064404795ed14d602dc0798a1a80af117c0148021041e02543b082170a46213c42e8777109220cc42687c90072004403b84c3229604440eb81d901ca01c423a8057185a300c14b8b432c0622d48ad8bc70e1635bc18d826b05f501c60108029041e02543b082170a46213c3bb80770222039400884c30b1e09747988b3c80af4a5c26984d103620802020c20f0ec2085c291884f0eee050c42488130072010400283cd00ae01dc8a5920b016a306460f896100c9015e5398231080629ba020c20f0122482c53784c317fd005e009802900420254008964d002e06dc006809100823a6a00bc01300420254b26805f002e003404880051d360e2c6968082802f59340098021012a00a402f8057041e085c2918849109e20cc3bb801700ee482c088810d1832307c0eb80af11de4b6200bc231002e29ba02bc20d010501061d784c304bd004e0038095002259343408041184e1a0402f801280831a649f694e906720b3c3874021802200a401080c3097e0002010c0290022008404f805702360254055964d0d32040c9f683b3077208bc0918601116a00e41cb94e9136a0722010c0110052008402b811a80430104069820d0082034c04a80ab020600a410b80110072173c01080ad024500860038021097e030c0ae8bf510f50106008802900ae010408d405789860002020c029012a02acb2681d127fa212440986c5042e2304200810326fe11d442884ed002203640918601293e16541478cdf0082030c0b8972d0b1e07c40ba80151ad208e4003815f0c8e3662020c4a3094a118c0ed804080230254008403d88020362008c029007a00444a1911a807f09bc865403d807e06ac0088029042e593402f803d0156027c115851d109220cc02b80db00e21004a90800480e310bc36283cd25b2074c03940578052085cb268011007a08ac28e884f10ba212c40880ab013e01c402f80390b9e189414785fb0c02048c18684011ade042c0a28de6807b01c400880290d262124427881310661ddc01e80eb185a015c01c87610806307c08086192f5e083c10b934117ca56c453c86c126f6075ca954057841a00fa01ec03f002200a401e820d0ec100f603880290d26213c42e808f007e0f340d58011007a01d421780db011a038400282e100ad0236349884f0eee4dec5394075841e085c349933d1686213c42e8039116a22242fd8c1900ea02bc8a58a7280eb017c1868d6f051100f603880290d26213c42e808f041e1ddc0a1884b102221244198217267a00fc1e6801100be023401c88b5111217ec2fe828f00ce01d44b0800500ae00f403240758072173c349884910660f3403a80b3016a0c342008d6f26820f2c136904280eb173c78340678b9e083c45a85ff0bfa02bc140810b05d645242248067080a075c03a8381252d0236014805f01b610bc362820f079a06ac0394071807e0f340d580110052085c02f810304020a5c165820f0d8a024c014810304c601c48a5823080e300e4014820f27fa213c3bb8143079a02d40028065a7fa212441986c5086a11040d092d91fb604a435f403f802200a410b803f00ca00e43b080050a3a212442788330eee2174038810304020a5c107807b011a044421a81d725b101c6af685cf088202340554065807e59340d58011005210bc03282cb04561a4c2ce807b109a213c13d88010eee217407083eb011a31c4af64065885e00fc0d580110052085c28e884d109e20043bb885d00ca0a5c616809f0b3a023c03d808d04f60fac070873c80cb00a410f842f007e06ac0328070811b01ec08640658052085c28e884f0eee213440080650206080403d86c52416044415880df03ae0394070952b0572100430c847307460fa41f1859b0e79019601482170a3a213c42e88491066) (ReplayFast.packedGroup 6 0x1c3c44b8f79002208640fa8be30589007e0038681006e001c03f828f05da0c8402640199ef2005602f80070d02006400a806c8033001c00c801500fe00a4140823d0046009c35886b305da026c003801505da012c6f38019003e07040d689950e3600b41e683c72199009e003801f0d0e022490e4023864a004404a823d06420a0418a8015003e08cc89f803b01360144063802305da06cc3588e0d00aa0fec00d8025069a2efc5318151004e2fa201dc011003e07040fb82472cde47142a180551c1a006c01281e7013a09d41a8862b237a00fc574402d802a007c73780431ebe01147c9891101dd00a603f8007002a0a240058325047a0254137803b00521ac4bcd4029800e007c728891b21e600b422080288077004400f8ce1000e005402386b105da47dc0a0918b002e1e8c3f7803a808f006400f80551ca2246c8798441029100ee00f8e7500863fa4a228e7e805b007c728891b019e43ca00ec1f52936019200cc42f002a00b41e6801900da029471883970039006600c80db050200b41e6842f002a0e5c0038321047a0c9471880470d62169c2d181f300760a8437f964d0386067c29640478642007c8da90f28077005400f80ef008a3d7c0218bf71f25006601683cd085e005400c806d014a00ec718801c803310bc01683cd000e38c400f8289001600ec670804521e6010c00c86b10f421e7c7c98859153900ee1cb802d802a007c01682bd00d900b605c80db050202bc2178015062a001c04a832503ee004403f802d003638c401295cb0fc21e3402386b105da05040248351047e00ea024c01f1cea42bc11f83ab037d011e0088315015e01541a8823f009d00b603f842f003e008473a802d0d6231ec01dc015003e39847458e5b17ee3a3200bc01703ea0cdc4464029803e008473a891b1ca200ec94487a30f3e218401482e30f2e011a014c01f1ca203f40148299232900b600f83bc802b01fc003801500920b742ee4015809200cc00a802d003e0a9c0088049014a2b1404a81cd021256c402e8a57004a39a411f835116250056161802d003e0a9c0088049014a0bbc04a8d250d3608ec02f801500b6095c010821916250056153813100ae005438b405d812a004400f80211cea39a45e68351052a498a02dce75159e39a2024c049000d015600f80ca808f007c02340498092023416f802d009b1c3ca8882a705ba0b7c86c849d02ca517ca4793d5009a12340f491e92c9d0126190808c805b00b4003404780e6096c122402d847a00b2022c01f1d1609347fc4043803e39ca016c02d051e010c89d80a52e01010e14781790d7500b6045802c803b007400fc07f001a0f34737801f1a36001c021828f02f244143394043803e346c00682a700d200cc339401f800e007c88282ee803f010c00f83ef000e00341ac80a5008a19cc2548f1100920b7c49c80a51d9e4a243d18781234101160068359014a3e44021801f000e01bc90d87a30f0201148608f2b21da439477981af008e052c1114047814a0b7c00590552e1e40ca022c007001a007c03782590446002c1254043871e003200fc005001a1e4c030801f014a1c7200fc047001a021c1c3804500d210943c9824906ea017402d806100aa03fc00f8941033a010c390813512fe001c86884df05d90156006842f079a38c400240498bce43b2023c08f001a0f340548005085e38c2017c02f000d010616182bb03d20d0200ac0e9060e00540a9402b801a2a0c0828077063a39a2013c31900c61f1c70e4001812a0004038807d012a000451f831b166e00ac0034001851e029c013806700820acc0008a3500f6011c00680491461011e8fd8a3b00d60acc1068a1300aa011c517407b8082009c03380a700de00849978a3080030a3c0138067008247ec51d807b00d60004159872f014e261430080e7146251dc06e88be80fb088c03ac037051d0106020828f000201dc01b822280830004103802700ce0a3c8fd805f0e8e029c18a831b2a4a001c8e581df005609945548b33008e2cbc9d2868105820e742ba402b851e029c54f4027851e47ec0538001004e0acc51d85cf00d604bc45a88cf09ee1c2c426802b0f9219744c38a2d0082284c5ab93d903b20952020c041051d009e147804101220a3c8fd800100ee01f40418ab3004e01d40038923047a2ccc18d80868123000403b807d0106173c10380a7051e22d446784f716ae452445f870b109a00ac05a80b303b2038c3e4865d130e01044798aa906360be4114862c8107081c14791fb04fe1cc406b810f04f2213442795250f0e1ddc18a937924165d8c0ec82af0556061c43d814117e901f60008077051e47ec0068005014210f42e7844111a209fa000c28f02f2000414791fb025601f404184bf01f213a40034083819a0a3c8fd812b0e6a020c07c9763011f0c54046cc5b000d020e06691fb02561cd43a386a52e020c54a85813e80fb0a3c04a91fb025601ac00080cd00fa019c03885cf116a1c2c46784f7005605e4426884f0cba1f2442e89870c4604fc0b4825480fb0084089828f02f201bc997407b89f613b4509975d147101d659d834f156501ce7878f17049a38aa038c13b00ee28fa035c20f04160002033c06b051e05e4033970116620c6c0038325010d019e09b806b00ee08845a5800d00910106b3280068067010403f803307ed))) (q (ReplayFast.packedGroup 4 0x24005801702f201a4008807f0b2a0c540038019038a000404d9179008e117400d8115000a07e4113915c80030024005817900d2029403f8001050200140238015006d00060038009001602540bc806900a6004403f828922f201e40168141002e00040fc8e748033002400586b30a4d001e004800b00fe02948fb817900d2001c0d580050052021401340078012002c052807f002e026404a817900d2014c0038081005a0a24057804700462a0200bc0190066005a00cc01702f201a400f8059002e1ac4148801100a6007c18a8595008a00d40188281009607cc00c801d058900c600b86b10522014c03f8359079a0a2401685bf03ba18e400c8219237200c401f4035813201fc85b401f809a005c35880350132169c2d1807f06b2127400380492a4607942de8050802f0d64005808c800f007c0034001802e0002028c0a3000101060208006802b00540be404f87e6001a026c28b00e9012e6f38000809316840034047802a3e7a022c2dd000d010e00a8f62807f005471a403b802a3dca01bc0151f5100b613780008053005471c4027802a3e8a011c0151afe38e2005c007220a002a00fcf3d05d9002e003801f00460c940058e3302820a3c137809502ba005c0084023800e0c9400a801f000e0a2404d80af05c60b7418a828f012a) (q (ReplayFast.packedGroup 2 0x5c04a8007004a006c008800d0002017c0158005044600ec02185cf0dca0d440fc800f000608fa002c017012a00940098004800f004404a8017001a000401082231cea001c02792d500722f32003c01100020084111831d062e005c0068e7500a6004c04a888d007a00b4020400580220c749798a1c8003) (ReplayFast.packedGroup 1 0x1005e025400080170022001c0128003000a088c021835125aa08fa002c003002e001c0278a568007)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35794 : (runProg 6 (evenMask 217) (s35794,get4 s35794 0) p35794).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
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
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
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
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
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
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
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
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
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
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3939 := (m.poolC true [37] [16, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3993 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4109 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4377 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4541 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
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
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6693 := (m.poolC false [45, 53] [30] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [18, 20, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [18, 36, 45] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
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
  intro h20 h26 h40 h76 h82 h84 h86 h88 h94 h104 h106 h108 h110 h124
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s35794 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3654,(R Z7373 u110 110),(R u1 Z3 1)⟩,⟨(R u15 Z760 15),Z4859,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1871,Z5711,Z1871,Z1871⟩,⟨(R u63 Z2814 63),Z6663,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z174,Z3848,(R Z7648 u110 110),Z174⟩,⟨(R u88 (R u86 Z1105 86) 88),(R Z5016 u76 76),(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨(R Z2108 u42 42),(R Z5962 u82 82),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u124 (R u106 Z3007 106) 124),Z6839,(R u124 (R u106 Z3007 106) 124),(R u124 (R u106 Z3007 106) 124)⟩⟩,⟨⟨(R u79 Z346 79),Z4166,(R Z7789 u108 108),(R u79 Z346 79)⟩,⟨Z1371,Z5167,Z1371,Z1371⟩,⟨(R Z2370 u42 42),(R Z6186 u82 82),(R Z2370 u42 42),(R Z2370 u42 42)⟩,⟨(R (R Z3228 u94 94) u110 110),(R (R Z7019 u40 40) u104 104),(R (R Z3228 u94 94) u110 110),(R (R Z3228 u94 94) u110 110)⟩⟩,⟨⟨Z580,Z4634,Z580,Z580⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5536 u26 26),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2621 113),(R Z6474 u108 108),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3418,(R (R Z7246 u82 82) u94 94),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3701,(R (R Z7427 u40 40) u104 104),(R u65 Z26 65)⟩,⟨Z811,(R Z4915 u76 76),Z811,Z811⟩,⟨Z1913,Z5738,Z1913,Z1913⟩,⟨(R Z2881 u24 24),Z6721,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u65 Z227 65),(R Z3973 u76 76),Z7685,(R u65 Z227 65)⟩,⟨(R u88 Z1162 88),(R Z5051 u76 76),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R (R (R u106 Z2188 106) u108 108) u110 110),(R (R Z6002 u40 40) u104 104),(R (R (R u106 Z2188 106) u108 108) u110 110),(R (R (R u106 Z2188 106) u108 108) u110 110)⟩,⟨(R u127 Z3061 127),(R (R Z6868 u40 40) u104 104),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z406,Z4366,(R (R (R Z7826 u40 40) u104 104) u108 108),Z406⟩,⟨(R u124 Z1424 124),(R Z5422 u26 26),(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨Z2477,(R Z6223 u82 82),Z2477,Z2477⟩,⟨(R u127 Z3257 127),(R Z7114 u110 110),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4739 u76 76),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1761,(R Z5556 u26 26),Z1761,Z1761⟩,⟨Z2679,(R (R Z6544 u40 40) u104 104),Z2679,Z2679⟩,⟨Z3493,(R (R (R Z7272 u40 40) u82 82) u104 104),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3746,(R (R Z7473 u40 40) u104 104),(R u1 Z44 1)⟩,⟨(R Z964 u84 84),(R (R Z4966 u26 26) u76 76),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1943,Z5765,Z1943,Z1943⟩,⟨(R u49 Z2927 49),(R Z6762 u82 82),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R Z273 u22 22),Z4034,(R (R (R Z7715 u40 40) u94 94) u104 104),(R Z273 u22 22)⟩,⟨(R Z1260 u26 26),(R Z5107 u26 26),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2251,Z6040,Z2251,Z2251⟩,⟨Z3124,(R Z6907 u82 82),Z3124,Z3124⟩⟩,⟨⟨Z459,Z4450,Z459,Z459⟩,⟨(R Z1494 u94 94),Z5458,(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u113 Z2529 113),Z6310,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3294 127),(R Z7176 u82 82),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z697,Z4767,Z697,Z697⟩,⟨Z1809,Z5589,Z1809,Z1809⟩,⟨(R u113 Z2743 113),(R Z6588 u110 110),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3557,Z7299,Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3813,(R (R Z7616 u40 40) u104 104),(R u65 Z118 65)⟩,⟨Z1023,(R Z4991 u76 76),Z1023,Z1023⟩,⟨(R Z2001 u40 40),Z5807,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R (R Z2987 u26 26) u60 60),Z6808,(R (R Z2987 u26 26) u60 60),(R (R Z2987 u26 26) u60 60)⟩⟩,⟨⟨(R u15 Z302 15),(R Z4088 u76 76),(R (R Z7753 u40 40) u104 104),(R u15 Z302 15)⟩,⟨Z1324,Z5144,Z1324,Z1324⟩,⟨(R Z2342 u110 110),Z6118,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3185,(R Z6971 u94 94),Z3185,Z3185⟩⟩,⟨⟨(R Z506 u76 76),Z4521,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5511 u26 26),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2548 49),Z6416,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3341,(R (R (R Z7220 u40 40) u82 82) u104 104),Z3341,Z3341⟩⟩,⟨⟨(R u79 Z743 79),(R Z4821 u26 26),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1838,Z5659,Z1838,Z1838⟩,⟨Z2787,(R (R (R Z6636 u40 40) u104 104) u108 108),Z2787,Z2787⟩,⟨Z3618,Z7342,Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3665,(R (R Z7380 u40 40) u104 104),(R u1 Z7 1)⟩,⟨(R u15 Z764 15),Z4870,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1892,Z5716,Z1892,Z1892⟩,⟨(R u63 Z2826 63),(R Z6678 u108 108),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R Z190 u84 84),Z3866,(R (R Z7660 u40 40) u104 104),(R Z190 u84 84)⟩,⟨(R (R u86 (R Z1127 u82 82) 86) u94 94),(R Z5021 u76 76),(R (R u86 (R Z1127 u82 82) 86) u94 94),(R (R u86 (R Z1127 u82 82) 86) u94 94)⟩,⟨(R u106 Z2115 106),Z5970,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨Z3018,Z6845,Z3018,Z3018⟩⟩,⟨⟨(R Z374 u24 24),Z4186,(R (R Z7800 u40 40) u104 104),(R Z374 u24 24)⟩,⟨Z1387,Z5179,Z1387,Z1387⟩,⟨Z2401,(R Z6198 u82 82),Z2401,Z2401⟩,⟨(R u63 Z3238 63),(R Z7037 u82 82),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z587,Z4678,Z587,Z587⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5541 u26 26),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2632 113),(R (R (R Z6506 u40 40) u94 94) u104 104),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3437,(R (R (R Z7250 u40 40) u82 82) u104 104),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3716,(R (R Z7440 u94 94) u110 110),(R u65 Z31 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4920 u76 76),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1920,Z5743,Z1920,Z1920⟩,⟨(R (R Z2885 u24 24) u40 40),(R (R Z6741 u40 40) u104 104),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z238 65),(R Z3993 u26 26),(R (R Z7692 u94 94) u108 108),(R u65 Z238 65)⟩,⟨(R u88 (R u86 Z1211 86) 88),Z5089,(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨Z2198,Z6008,Z2198,Z2198⟩,⟨(R u124 Z3101 124),(R Z6878 u110 110),(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨(R u1 Z424 1),(R Z4378 u26 26),(R (R Z7830 u40 40) u104 104),(R u1 Z424 1)⟩,⟨Z1447,(R Z5427 u26 26),Z1447,Z1447⟩,⟨(R (R (R Z2502 u104 104) u108 108) u110 110),(R Z6232 u82 82),(R (R (R Z2502 u104 104) u108 108) u110 110),(R (R (R Z2502 u104 104) u108 108) u110 110)⟩,⟨(R u127 Z3261 127),(R (R Z7130 u40 40) u104 104),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z669,(R Z4743 u76 76),Z669,Z669⟩,⟨Z1786,(R Z5565 u26 26),Z1786,Z1786⟩,⟨(R u124 Z2690 124),(R Z6556 u110 110),(R u124 Z2690 124),(R u124 Z2690 124)⟩,⟨Z3510,(R (R (R Z7276 u40 40) u82 82) u104 104),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3758,(R (R Z7571 u40 40) u104 104),(R u65 Z65 65)⟩,⟨Z969,(R (R Z4970 u26 26) u76 76),Z969,Z969⟩,⟨(R Z1950 u40 40),Z5776,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u113 Z2940 113),(R Z6768 u94 94),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u86 Z283 86),(R Z4062 u76 76),(R (R (R Z7723 u94 94) u108 108) u110 110),(R u86 Z283 86)⟩,⟨Z1268,(R Z5114 u26 26),Z1268,Z1268⟩,⟨(R (R Z2266 u42 42) u60 60),Z6064,(R (R Z2266 u42 42) u60 60),(R (R Z2266 u42 42) u60 60)⟩,⟨(R u63 Z3140 63),Z6919,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R Z481 u42 42),Z4470,(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1499,Z5463,Z1499,Z1499⟩,⟨(R u113 Z2533 113),(R (R Z6322 u40 40) u104 104),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3298 127),(R (R Z7183 u82 82) u108 108),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R Z719 u110 110),Z4803,(R Z719 u110 110),(R Z719 u110 110)⟩,⟨Z1815,Z5604,Z1815,Z1815⟩,⟨Z2753,(R (R Z6602 u40 40) u104 104),Z2753,Z2753⟩,⟨Z3575,(R Z7321 u94 94),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3823,(R Z7634 u94 94),(R u65 Z129 65)⟩,⟨(R Z1046 u22 22),(R Z5001 u76 76),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2022,Z5832,Z2022,Z2022⟩,⟨(R (R (R Z2991 u26 26) u42 42) u60 60),(R (R Z6822 u40 40) u104 104),(R (R (R Z2991 u26 26) u42 42) u60 60),(R (R (R Z2991 u26 26) u42 42) u60 60)⟩⟩,⟨⟨(R u15 Z314 15),(R Z4109 u76 76),(R Z7762 u108 108),(R u15 Z314 15)⟩,⟨(R Z1337 u94 94),Z5149,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2347,Z6136,Z2347,Z2347⟩,⟨Z3197,Z6979,Z3197,Z3197⟩⟩,⟨⟨(R u15 Z518 15),Z4534,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1606,(R Z5517 u26 26),Z1606,Z1606⟩,⟨(R u113 Z2568 113),Z6428,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3375,(R (R (R Z7231 u40 40) u82 82) u104 104),Z3375,Z3375⟩⟩,⟨⟨(R u79 Z747 79),Z4838,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1843 u40 40),Z5666,(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨(R u86 Z2792 86),(R (R Z6642 u40 40) u104 104),(R u86 Z2792 86),(R u86 Z2792 86)⟩,⟨Z3633,(R (R Z7348 u94 94) u108 108),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3672,(R Z7392 u110 110),(R u1 Z18 1)⟩,⟨(R u15 Z768 15),Z4900,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1897,Z5721,Z1897,Z1897⟩,⟨(R u127 Z2846 127),(R Z6693 u110 110),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z194,Z3875,(R (R Z7670 u40 40) u104 104),Z194⟩,⟨(R Z1150 u24 24),(R Z5026 u76 76),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R u106 Z2171 106),(R Z5986 u94 94),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u63 Z3036 63),Z6854,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4326,(R (R (R Z7818 u40 40) u104 104) u108 108),(R (R Z378 u24 24) u40 40)⟩,⟨Z1392,Z5186,Z1392,Z1392⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R (R Z6207 u40 40) u82 82) u104 104),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3249 127),Z7058,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4706,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1735,(R Z5546 u26 26),Z1735,Z1735⟩,⟨(R u113 Z2636 113),(R Z6522 u94 94),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3460,(R Z7255 u82 82),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3729,(R (R Z7446 u40 40) u104 104),(R u1 Z36 1)⟩,⟨(R (R Z889 u22 22) u26 26),(R Z4956 u76 76),(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨Z1929,Z5749,Z1929,Z1929⟩,⟨(R u88 Z2898 88),(R Z6752 u82 82),(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨Z249,Z4002,(R Z7696 u94 94),Z249⟩,⟨(R u88 (R u86 Z1223 86) 88),Z5096,(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨Z2214,(R Z6016 u110 110),Z2214,Z2214⟩,⟨(R u124 Z3112 124),(R Z6884 u82 82),(R u124 Z3112 124),(R u124 Z3112 124)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4400 u26 26),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1464,Z5434,Z1464,Z1464⟩,⟨(R u49 Z2511 49),(R (R Z6266 u40 40) u104 104),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3267 63),(R (R (R Z7154 u40 40) u104 104) u110 110),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z689,(R Z4750 u76 76),Z689,Z689⟩,⟨Z1791,(R Z5576 u26 26),Z1791,Z1791⟩,⟨(R u49 Z2707 49),Z6566,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3524,(R (R Z7285 u82 82) u108 108),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3762,(R (R Z7590 u40 40) u104 104),(R Z87 u82 82)⟩,⟨(R u20 Z978 20),(R (R Z4975 u26 26) u76 76),(R u20 Z978 20),(R u20 Z978 20)⟩,⟨Z1969,Z5782,Z1969,Z1969⟩,⟨(R u113 Z2952 113),Z6776,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z288,(R Z4074 u76 76),Z7739,Z288⟩,⟨Z1280,Z5130,Z1280,Z1280⟩,⟨Z2317,(R (R Z6076 u40 40) u104 104),Z2317,Z2317⟩,⟨(R u127 Z3154 127),(R (R Z6925 u40 40) u104 104),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R (R Z485 u26 26) u42 42),Z4494,(R (R Z485 u26 26) u42 42),(R (R Z485 u26 26) u42 42)⟩,⟨Z1516,Z5478,Z1516,Z1516⟩,⟨(R u113 Z2539 113),Z6338,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3320,(R Z7187 u82 82),Z3320,Z3320⟩⟩,⟨⟨(R (R Z723 u94 94) u110 110),Z4810,(R (R Z723 u94 94) u110 110),(R (R Z723 u94 94) u110 110)⟩,⟨Z1821,Z5616,Z1821,Z1821⟩,⟨Z2774,(R Z6616 u110 110),Z2774,Z2774⟩,⟨Z3601,(R Z7328 u110 110),Z3601,Z3601⟩⟩⟩,⟨⟨⟨(R u20 Z147 20),Z3829,(R (R Z7638 u94 94) u108 108),(R u20 Z147 20)⟩,⟨(R u86 Z1052 86),(R Z5006 u76 76),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨(R Z2028 u104 104),Z5857,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u106 Z2997 106),Z6828,(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R u15 Z320 15),Z4130,Z7773,(R u15 Z320 15)⟩,⟨Z1341,Z5154,Z1341,Z1341⟩,⟨Z2356,(R Z6152 u108 108),Z2356,Z2356⟩,⟨Z3201,(R Z6996 u108 108),Z3201,Z3201⟩⟩,⟨⟨(R u79 Z551 79),Z4550,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1630 u24 24),(R Z5522 u26 26),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2573 113),(R Z6436 u110 110),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3392,(R Z7235 u82 82),Z3392,Z3392⟩⟩,⟨⟨(R u79 Z751 79),Z4849,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1854,Z5677,Z1854,Z1854⟩,⟨Z2796,(R (R Z6648 u40 40) u104 104),Z2796,Z2796⟩,⟨Z3641,(R Z7352 u94 94),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3686,Z7396,(R u65 Z22 65)⟩,⟨(R u79 Z792 79),(R Z4909 u76 76),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1905,Z5727,Z1905,Z1905⟩,⟨(R u127 Z2852 127),Z6712,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u1 Z213 1),Z3881,(R Z7679 u108 108),(R u1 Z213 1)⟩,⟨Z1155,(R Z5044 u76 76),Z1155,Z1155⟩,⟨(R (R (R u106 Z2184 106) u108 108) u110 110),Z5992,(R (R (R u106 Z2184 106) u108 108) u110 110),(R (R (R u106 Z2184 106) u108 108) u110 110)⟩,⟨(R u127 (R u124 Z3050 124) 127),(R (R (R Z6864 u40 40) u104 104) u108 108),(R u127 (R u124 Z3050 124) 127),(R u127 (R u124 Z3050 124) 127)⟩⟩,⟨⟨(R u88 Z391 88),Z4346,(R (R Z7822 u40 40) u104 104),(R u88 Z391 88)⟩,⟨Z1400,(R Z5418 u26 26),Z1400,Z1400⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z6214 u82 82) u108 108),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3253 127),(R (R Z7075 u40 40) u104 104),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4733 u76 76),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u106 Z1752 106),(R Z5551 u26 26),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u20 Z2660 20),Z6536,(R u20 Z2660 20),(R u20 Z2660 20)⟩,⟨Z3467,(R Z7262 u82 82),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3739,(R (R (R Z7469 u40 40) u104 104) u108 108),(R u1 Z40 1)⟩,⟨Z935,(R Z4961 u76 76),Z935,Z935⟩,⟨Z1933,Z5756,Z1933,Z1933⟩,⟨Z2912,(R (R (R Z6757 u40 40) u82 82) u104 104),Z2912,Z2912⟩⟩,⟨⟨(R Z268 u22 22),Z4012,(R (R Z7708 u94 94) u110 110),(R Z268 u22 22)⟩,⟨Z1247,(R Z5103 u26 26),Z1247,Z1247⟩,⟨(R Z2238 u108 108),Z6026,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u124 (R Z3120 u108 108) 124),(R (R Z6894 u40 40) u104 104),(R u124 (R Z3120 u108 108) 124),(R u124 (R Z3120 u108 108) 124)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4418 u26 26),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1490,Z5445,Z1490,Z1490⟩,⟨(R u113 Z2525 113),Z6283,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3274 63),(R Z7165 u108 108),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z693,Z4758,Z693,Z693⟩,⟨Z1799,(R Z5581 u26 26),Z1799,Z1799⟩,⟨(R u113 Z2732 113),(R (R Z6575 u40 40) u104 104),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3540,(R Z7291 u82 82),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3773,(R (R Z7612 u40 40) u104 104),(R u1 Z104 1)⟩,⟨(R u20 Z985 20),(R Z4982 u76 76),(R u20 Z985 20),(R u20 Z985 20)⟩,⟨(R (R Z1974 u104 104) u110 110),Z5790,(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,⟨(R u113 Z2958 113),(R Z6782 u94 94),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u86 Z292 86),(R Z4084 u76 76),(R (R (R Z7749 u40 40) u104 104) u108 108),(R u86 Z292 86)⟩,⟨Z1286,Z5138,Z1286,Z1286⟩,⟨Z2338,Z6100,Z2338,Z2338⟩,⟨(R u127 Z3165 127),(R Z6935 u94 94),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z502,Z4514,Z502,Z502⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5496,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2544 49),(R Z6406 u94 94),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3325,(R Z7199 u82 82),Z3325,Z3325⟩⟩,⟨⟨(R u15 Z735 15),(R Z4815 u26 26),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1828,Z5647,Z1828,Z1828⟩,⟨(R Z2778 u22 22),(R (R Z6631 u40 40) u104 104),(R Z2778 u22 22),(R Z2778 u22 22)⟩,⟨Z3614,(R (R Z7336 u40 40) u104 104),Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z159,Z3842,Z7643,Z159⟩,⟨(R u86 Z1059 86),(R Z5011 u76 76),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z2102,(R Z5934 u108 108),Z2102,Z2102⟩,⟨(R u124 (R u106 Z3003 106) 124),(R (R Z6835 u94 94) u110 110),(R u124 (R u106 Z3003 106) 124),(R u124 (R u106 Z3003 106) 124)⟩⟩,⟨⟨(R u79 Z340 79),Z4142,(R (R Z7779 u40 40) u104 104),(R u79 Z340 79)⟩,⟨Z1364,Z5160,Z1364,Z1364⟩,⟨Z2363,(R Z6172 u82 82),Z2363,Z2363⟩,⟨(R Z3224 u110 110),(R Z7011 u108 108),(R Z3224 u110 110),(R Z3224 u110 110)⟩⟩,⟨⟨(R Z562 u76 76),Z4606,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R Z1655 u94 94),(R Z5531 u26 26),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u49 Z2597 49),Z6454,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3397,(R (R (R (R Z7241 u40 40) u82 82) u94 94) u104 104),Z3397,Z3397⟩⟩,⟨⟨(R u79 Z755 79),Z4854,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z1867 u104 104),Z5704,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2800,(R Z6655 u108 108),Z2800,Z2800⟩,⟨Z3647,Z7360,Z3647,Z3647⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3656,(R (R Z7377 u40 40) u104 104),(R u1 Z4 1)⟩,⟨(R u15 Z761 15),Z4864,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1873,Z5712,Z1873,Z1873⟩,⟨(R u63 Z2815 63),Z6667,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z180,Z3849,Z7649,Z180⟩,⟨(R u88 (R u86 Z1106 86) 88),(R Z5017 u76 76),(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨(R u106 Z2110 106),(R Z5963 u82 82),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨Z3009,(R (R Z6841 u40 40) u104 104),Z3009,Z3009⟩⟩,⟨⟨Z349,Z4170,(R (R Z7797 u40 40) u104 104),Z349⟩,⟨Z1375,Z5168,Z1375,Z1375⟩,⟨(R Z2371 u42 42),(R (R Z6190 u82 82) u94 94),(R Z2371 u42 42),(R Z2371 u42 42)⟩,⟨(R (R Z3229 u94 94) u110 110),(R (R Z7020 u40 40) u104 104),(R (R Z3229 u94 94) u110 110),(R (R Z3229 u94 94) u110 110)⟩⟩,⟨⟨Z581,Z4638,Z581,Z581⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5537 u26 26),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2622 113),(R Z6476 u108 108),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3420,(R (R Z7247 u82 82) u94 94),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3703,(R Z7430 u110 110),(R u65 Z27 65)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4916 u76 76),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1917,Z5739,Z1917,Z1917⟩,⟨(R (R Z2882 u24 24) u40 40),(R (R Z6724 u40 40) u104 104),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z232 65),(R Z3975 u76 76),Z7687,(R u65 Z232 65)⟩,⟨Z1167,(R Z5053 u76 76),Z1167,Z1167⟩,⟨Z2191,(R (R Z6003 u40 40) u104 104),Z2191,Z2191⟩,⟨(R u127 Z3062 127),(R Z6875 u108 108),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4370 u26 26),(R (R (R Z7827 u40 40) u104 104) u110 110),(R u1 Z414 1)⟩,⟨(R u124 Z1427 124),(R Z5423 u26 26),(R u124 Z1427 124),(R u124 Z1427 124)⟩,⟨(R Z2478 u40 40),(R Z6227 u82 82),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u127 Z3258 127),Z7115,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4740 u76 76),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1765,(R Z5558 u26 26),Z1765,Z1765⟩,⟨(R u124 Z2681 124),Z6548,(R u124 Z2681 124),(R u124 Z2681 124)⟩,⟨Z3495,(R (R (R (R Z7273 u40 40) u82 82) u104 104) u108 108),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3747,(R Z7481 u108 108),(R u1 Z45 1)⟩,⟨(R Z965 u84 84),(R (R Z4967 u26 26) u76 76),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z1944,Z5767,Z1944,Z1944⟩,⟨(R u49 Z2929 49),(R Z6763 u82 82),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨Z275,Z4038,(R (R (R Z7716 u40 40) u94 94) u104 104),Z275⟩,⟨Z1262,(R Z5110 u26 26),Z1262,Z1262⟩,⟨Z2260,Z6052,Z2260,Z2260⟩,⟨(R u63 Z3125 63),(R (R (R Z6910 u40 40) u82 82) u104 104),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z460,Z4454,Z460,Z460⟩,⟨(R Z1495 u94 94),Z5459,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u113 Z2530 113),Z6312,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 (R u124 Z3295 124) 127),(R (R Z7177 u82 82) u94 94),(R u127 (R u124 Z3295 124) 127),(R u127 (R u124 Z3295 124) 127)⟩⟩,⟨⟨Z702,(R Z4799 u26 26),Z702,Z702⟩,⟨Z1812,Z5598,Z1812,Z1812⟩,⟨(R u113 Z2744 113),Z6590,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3559,(R (R Z7300 u40 40) u104 104),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3814,(R (R Z7617 u40 40) u104 104),(R u65 Z126 65)⟩,⟨Z1037,(R Z4992 u76 76),Z1037,Z1037⟩,⟨(R Z2002 u40 40),Z5810,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R (R (R Z2988 u26 26) u42 42) u60 60),(R (R Z6811 u40 40) u104 104),(R (R (R Z2988 u26 26) u42 42) u60 60),(R (R (R Z2988 u26 26) u42 42) u60 60)⟩⟩,⟨⟨(R u15 Z305 15),(R Z4090 u76 76),(R (R Z7759 u108 108) u110 110),(R u15 Z305 15)⟩,⟨Z1330,Z5145,Z1330,Z1330⟩,⟨(R Z2343 u110 110),Z6120,(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨Z3194,Z6973,Z3194,Z3194⟩⟩,⟨⟨Z512,Z4522,Z512,Z512⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5512 u26 26),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2549 49),(R (R Z6422 u40 40) u104 104),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3352,(R (R Z7227 u82 82) u94 94),Z3352,Z3352⟩⟩,⟨⟨(R u79 Z744 79),(R Z4822 u26 26),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1840 u40 40),Z5660,(R Z1840 u40 40),(R Z1840 u40 40)⟩,⟨(R u86 Z2788 86),(R (R (R Z6638 u40 40) u104 104) u110 110),(R u86 Z2788 86),(R u86 Z2788 86)⟩,⟨Z3619,(R Z7343 u94 94),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3666,(R (R Z7381 u40 40) u104 104),(R u1 Z8 1)⟩,⟨(R u15 Z765 15),Z4872,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1893,Z5717,Z1893,Z1893⟩,⟨(R u127 Z2834 127),(R Z6679 u108 108),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3868,(R (R Z7667 u40 40) u104 104),(R (R Z191 u76 76) u84 84)⟩,⟨Z1129,(R Z5023 u76 76),Z1129,Z1129⟩,⟨(R u106 Z2116 106),Z5978,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u63 Z3030 63),Z6846,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R Z375 u40 40),(R Z4314 u26 26),(R (R Z7801 u40 40) u104 104),(R Z375 u40 40)⟩,⟨Z1388,Z5180,Z1388,Z1388⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6200 u82 82),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3241 63),(R Z7043 u82 82),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z588,Z4690,Z588,Z588⟩,⟨Z1712,(R Z5542 u26 26),Z1712,Z1712⟩,⟨(R u113 Z2633 113),(R (R (R Z6507 u40 40) u94 94) u104 104),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3452,(R (R Z7252 u82 82) u108 108),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3719,(R Z7441 u94 94),(R u65 Z32 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z4952 u26 26) u76 76),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1922,Z5744,Z1922,Z1922⟩,⟨Z2886,Z6745,Z2886,Z2886⟩⟩,⟨⟨(R u65 Z239 65),(R Z3994 u26 26),(R (R Z7693 u94 94) u110 110),(R u65 Z239 65)⟩,⟨(R u88 (R u86 Z1212 86) 88),Z5092,(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨Z2204,(R Z6011 u108 108),Z2204,Z2204⟩,⟨(R u124 Z3106 124),(R Z6879 u110 110),(R u124 Z3106 124),(R u124 Z3106 124)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4379 u26 26),(R (R Z7831 u40 40) u104 104),(R u1 Z426 1)⟩,⟨Z1452,(R Z5428 u26 26),Z1452,Z1452⟩,⟨(R (R Z2505 u104 104) u108 108),Z6244,(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,⟨(R u127 Z3263 127),Z7134,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z671,(R Z4746 u76 76),Z671,Z671⟩,⟨Z1787,(R Z5572 u26 26),Z1787,Z1787⟩,⟨(R Z2696 u84 84),Z6558,(R Z2696 u84 84),(R Z2696 u84 84)⟩,⟨Z3517,(R (R (R Z7277 u40 40) u82 82) u104 104),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3759,(R Z7574 u110 110),(R u65 Z66 65)⟩,⟨(R u20 Z972 20),(R (R Z4971 u26 26) u76 76),(R u20 Z972 20),(R u20 Z972 20)⟩,⟨Z1956,Z5778,Z1956,Z1956⟩,⟨(R u113 Z2943 113),(R (R Z6772 u40 40) u104 104),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z284,(R (R Z4066 u26 26) u76 76),(R (R Z7727 u94 94) u110 110),Z284⟩,⟨Z1271,Z5118,Z1271,Z1271⟩,⟨Z2295,Z6068,Z2295,Z2295⟩,⟨(R u127 Z3151 127),Z6920,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R (R Z482 u26 26) u42 42),Z4474,(R (R Z482 u26 26) u42 42),(R (R Z482 u26 26) u42 42)⟩,⟨Z1503,Z5464,Z1503,Z1503⟩,⟨(R u113 Z2534 113),(R (R Z6323 u40 40) u104 104),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3300 127),(R (R Z7184 u82 82) u110 110),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R (R Z720 u94 94) u110 110),Z4804,(R (R Z720 u94 94) u110 110),(R (R Z720 u94 94) u110 110)⟩,⟨Z1817,Z5605,Z1817,Z1817⟩,⟨Z2755,(R (R Z6603 u40 40) u104 104),Z2755,Z2755⟩,⟨Z3589,Z7322,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3826,(R Z7635 u94 94),(R u65 Z130 65)⟩,⟨(R Z1048 u22 22),(R Z5002 u76 76),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R Z2024 u104 104),Z5834,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u124 Z2992 124),(R Z6824 u108 108),(R u124 Z2992 124),(R u124 Z2992 124)⟩⟩,⟨⟨(R u15 Z315 15),(R Z4110 u76 76),(R Z7764 u110 110),(R u15 Z315 15)⟩,⟨(R Z1338 u82 82),Z5151,(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨Z2350,(R (R Z6143 u40 40) u104 104),Z2350,Z2350⟩,⟨Z3198,(R (R (R Z6985 u40 40) u94 94) u104 104),Z3198,Z3198⟩⟩,⟨⟨(R u15 Z519 15),Z4538,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R Z1627 u24 24),(R Z5518 u26 26),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2569 113),(R Z6430 u108 108),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3376,(R Z7232 u82 82),Z3376,Z3376⟩⟩,⟨⟨(R u79 Z748 79),Z4839,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1844 u40 40),Z5669,(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨Z2793,(R (R Z6643 u40 40) u104 104),Z2793,Z2793⟩,⟨Z3635,(R (R Z7349 u94 94) u110 110),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3680,(R Z7393 u110 110),(R u65 Z19 65)⟩,⟨(R u79 Z786 79),(R Z4906 u76 76),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1899,Z5722,Z1899,Z1899⟩,⟨(R u127 Z2847 127),(R Z6696 u110 110),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u1 Z199 1),Z3878,(R (R Z7671 u40 40) u104 104),(R u1 Z199 1)⟩,⟨(R Z1151 u24 24),(R Z5028 u76 76),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R u106 Z2172 106),(R Z5988 u94 94),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u63 Z3037 63),(R (R Z6856 u40 40) u104 104),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4330,(R (R (R Z7819 u40 40) u104 104) u110 110),(R (R Z379 u24 24) u40 40)⟩,⟨Z1393,Z5187,Z1393,Z1393⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R (R Z6208 u40 40) u82 82) u104 104),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3250 127),(R (R Z7061 u40 40) u104 104),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4710,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1736 u42 42),(R Z5547 u26 26),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2645,(R Z6528 u94 94),Z2645,Z2645⟩,⟨Z3462,(R Z7256 u82 82),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3733,Z7450,(R u1 Z37 1)⟩,⟨Z917,(R Z4957 u76 76),Z917,Z917⟩,⟨Z1930,Z5751,Z1930,Z1930⟩,⟨(R u88 Z2900 88),(R (R Z6753 u82 82) u94 94),(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨Z251,Z4005,(R (R (R Z7698 u40 40) u94 94) u104 104),Z251⟩,⟨(R u88 (R u86 Z1224 86) 88),Z5098,(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨Z2230,Z6018,Z2230,Z2230⟩,⟨(R u124 Z3115 124),Z6885,(R u124 Z3115 124),(R u124 Z3115 124)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4406 u26 26),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1465,Z5439,Z1465,Z1465⟩,⟨(R u49 Z2515 49),(R (R Z6268 u40 40) u104 104),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3268 63),(R (R Z7155 u40 40) u104 104),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z690,(R Z4754 u26 26),Z690,Z690⟩,⟨Z1796,(R Z5577 u26 26),Z1796,Z1796⟩,⟨(R u49 Z2719 49),Z6568,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3525,(R (R Z7287 u82 82) u110 110),Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z88,Z3763,(R Z7592 u108 108),Z88⟩,⟨(R u20 Z979 20),(R (R Z4976 u26 26) u76 76),(R u20 Z979 20),(R u20 Z979 20)⟩,⟨(R (R Z1971 u104 104) u110 110),Z5783,(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,⟨(R u113 Z2953 113),Z6777,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u86 Z289 86),(R Z4077 u76 76),(R (R Z7741 u40 40) u104 104),(R u86 Z289 86)⟩,⟨Z1282,Z5134,Z1282,Z1282⟩,⟨Z2318,Z6080,Z2318,Z2318⟩,⟨(R u127 Z3162 127),(R Z6928 u110 110),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z491,Z4498,Z491,Z491⟩,⟨(R (R Z1522 u22 22) u26 26),Z5482,(R (R Z1522 u22 22) u26 26),(R (R Z1522 u22 22) u26 26)⟩,⟨(R u113 Z2540 113),Z6346,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3321,(R (R Z7191 u82 82) u94 94),Z3321,Z3321⟩⟩,⟨⟨(R u15 Z726 15),Z4812,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1822,Z5617,Z1822,Z1822⟩,⟨(R Z2775 u22 22),Z6618,(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3602,Z7330,Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u20 Z149 20),Z3830,(R (R Z7639 u94 94) u110 110),(R u20 Z149 20)⟩,⟨(R u86 Z1053 86),(R Z5007 u76 76),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2029,Z5859,Z2029,Z2029⟩,⟨Z2998,(R Z6829 u94 94),Z2998,Z2998⟩⟩,⟨⟨(R u79 Z328 79),Z4131,(R (R Z7776 u40 40) u104 104),(R u79 Z328 79)⟩,⟨Z1343,Z5156,Z1343,Z1343⟩,⟨Z2357,Z6158,Z2357,Z2357⟩,⟨Z3203,Z6998,Z3203,Z3203⟩⟩,⟨⟨(R u79 Z555 79),Z4554,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R Z1631 u24 24),(R Z5523 u26 26),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2575 113),Z6438,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3393,(R Z7236 u82 82),Z3393,Z3393⟩⟩,⟨⟨(R u79 Z752 79),Z4850,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1860,Z5679,Z1860,Z1860⟩,⟨(R u86 Z2797 86),(R (R Z6650 u40 40) u104 104),(R u86 Z2797 86),(R u86 Z2797 86)⟩,⟨Z3642,(R (R Z7355 u40 40) u104 104),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3688,(R Z7412 u94 94),(R u65 Z23 65)⟩,⟨(R u79 Z793 79),(R Z4910 u76 76),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1906,Z5728,Z1906,Z1906⟩,⟨Z2855,(R Z6714 u82 82),Z2855,Z2855⟩⟩,⟨⟨(R u65 Z221 65),Z3885,(R Z7682 u110 110),(R u65 Z221 65)⟩,⟨(R u88 Z1156 88),(R Z5046 u76 76),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R (R (R u106 Z2185 106) u108 108) u110 110),Z5994,(R (R (R u106 Z2185 106) u108 108) u110 110),(R (R (R u106 Z2185 106) u108 108) u110 110)⟩,⟨(R u127 (R u124 Z3051 124) 127),(R (R (R Z6865 u40 40) u104 104) u110 110),(R u127 (R u124 Z3051 124) 127),(R u127 (R u124 Z3051 124) 127)⟩⟩,⟨⟨(R u88 Z393 88),Z4350,(R (R (R (R Z7823 u40 40) u104 104) u108 108) u110 110),(R u88 Z393 88)⟩,⟨(R u20 Z1402 20),(R Z5419 u26 26),(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨Z2454,(R (R Z6216 u82 82) u108 108),Z2454,Z2454⟩,⟨(R u127 Z3254 127),(R (R Z7100 u40 40) u104 104),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4736 u76 76),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u106 Z1753 106),(R Z5553 u26 26),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u20 Z2663 20),Z6540,(R u20 Z2663 20),(R u20 Z2663 20)⟩,⟨Z3488,(R (R (R Z7265 u40 40) u82 82) u104 104),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3741,(R (R (R Z7470 u40 40) u104 104) u110 110),(R u1 Z41 1)⟩,⟨Z960,(R Z4962 u76 76),Z960,Z960⟩,⟨Z1934,Z5757,Z1934,Z1934⟩,⟨(R u49 Z2920 49),(R (R Z6759 u82 82) u108 108),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R Z270 u22 22),Z4014,(R (R (R Z7712 u40 40) u94 94) u104 104),(R Z270 u22 22)⟩,⟨Z1248,(R Z5104 u26 26),Z1248,Z1248⟩,⟨(R Z2240 u108 108),Z6028,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u124 (R Z3121 u108 108) 124),(R Z6901 u82 82),(R u124 (R Z3121 u108 108) 124),(R u124 (R Z3121 u108 108) 124)⟩⟩,⟨⟨(R u65 Z450 65),Z4422,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1491,Z5450,Z1491,Z1491⟩,⟨(R u113 Z2526 113),Z6288,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 (R u124 Z3291 124) 127),(R Z7168 u110 110),(R u127 (R u124 Z3291 124) 127),(R u127 (R u124 Z3291 124) 127)⟩⟩,⟨⟨Z694,Z4759,Z694,Z694⟩,⟨Z1800,(R Z5583 u26 26),Z1800,Z1800⟩,⟨(R u113 Z2733 113),(R (R Z6576 u40 40) u104 104),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3542,(R Z7292 u82 82),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3774,(R (R (R Z7613 u40 40) u104 104) u108 108),(R u65 Z115 65)⟩,⟨(R u20 Z986 20),(R Z4985 u76 76),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R Z1975 u110 110),Z5802,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z2961,Z6783,Z2961,Z2961⟩⟩,⟨⟨(R u86 Z293 86),(R Z4085 u76 76),(R (R (R Z7750 u40 40) u104 104) u110 110),(R u86 Z293 86)⟩,⟨Z1287,Z5139,Z1287,Z1287⟩,⟨Z2339,(R Z6102 u82 82),Z2339,Z2339⟩,⟨(R u127 Z3166 127),(R (R Z6939 u40 40) u104 104),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u106 Z503 106),Z4517,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5503,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2545 49),(R Z6408 u94 94),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3326,(R Z7200 u82 82),Z3326,Z3326⟩⟩,⟨⟨(R u15 Z738 15),(R Z4816 u26 26),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨Z1832,Z5653,Z1832,Z1832⟩,⟨(R Z2779 u22 22),(R (R Z6632 u40 40) u104 104),(R Z2779 u22 22),(R Z2779 u22 22)⟩,⟨Z3615,(R Z7338 u108 108),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3843,(R (R Z7645 u40 40) u104 104),(R u20 Z160 20)⟩,⟨Z1063,(R Z5012 u76 76),Z1063,Z1063⟩,⟨(R Z2104 u42 42),Z5956,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u124 Z3004 124),(R Z6836 u94 94),(R u124 Z3004 124),(R u124 Z3004 124)⟩⟩,⟨⟨(R u79 Z341 79),Z4146,(R (R Z7780 u40 40) u104 104),(R u79 Z341 79)⟩,⟨Z1366,Z5161,Z1366,Z1366⟩,⟨Z2364,(R Z6176 u82 82),Z2364,Z2364⟩,⟨(R Z3225 u94 94),(R (R Z7016 u40 40) u104 104),(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨Z567,Z4610,Z567,Z567⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5532 u26 26),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2598 49),(R (R Z6466 u40 40) u104 104),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3399,(R (R (R Z7243 u82 82) u94 94) u108 108),Z3399,Z3399⟩⟩,⟨⟨(R u79 Z757 79),Z4855,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1868 u108 108),Z5706,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2806,(R Z6656 u108 108),Z2806,Z2806⟩,⟨Z3649,Z7361,Z3649,Z3649⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3661,(R (R (R Z7378 u40 40) u104 104) u108 108),(R u1 Z5 1)⟩,⟨(R u15 Z762 15),Z4865,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1880,Z5713,Z1880,Z1880⟩,⟨(R u63 Z2821 63),Z6668,(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z3854,(R (R Z7653 u40 40) u104 104),(R (R Z188 u76 76) u84 84)⟩,⟨(R u86 Z1112 86),(R Z5018 u76 76),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨(R u106 Z2112 106),(R Z5964 u82 82),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u106 Z3010 106),(R Z6843 u108 108),(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨Z353,Z4174,(R (R (R Z7798 u40 40) u104 104) u108 108),Z353⟩,⟨Z1376,Z5171,Z1376,Z1376⟩,⟨(R Z2373 u42 42),(R Z6194 u82 82),(R Z2373 u42 42),(R Z2373 u42 42)⟩,⟨(R u63 Z3232 63),(R (R Z7021 u40 40) u104 104),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z585,Z4646,Z585,Z585⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5538 u26 26),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2623 113),(R Z6494 u94 94),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3432,(R Z7248 u82 82),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3704,(R Z7434 u94 94),(R u65 Z28 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4917 u76 76),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1918,Z5740,Z1918,Z1918⟩,⟨(R (R Z2883 u24 24) u40 40),Z6728,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z233 65),Z3978,(R Z7689 u94 94),(R u65 Z233 65)⟩,⟨Z1181,(R Z5055 u76 76),Z1181,Z1181⟩,⟨Z2192,(R (R Z6004 u40 40) u104 104),Z2192,Z2192⟩,⟨(R u127 Z3063 127),(R Z6876 u108 108),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4374 u26 26),(R (R (R Z7828 u40 40) u104 104) u110 110),(R u1 Z415 1)⟩,⟨(R u124 Z1433 124),(R Z5425 u26 26),(R u124 Z1433 124),(R u124 Z1433 124)⟩,⟨(R Z2479 u40 40),(R Z6228 u82 82),(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨(R u127 Z3259 127),(R (R (R Z7121 u40 40) u94 94) u104 104),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4741 u76 76),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1770,(R Z5560 u26 26),Z1770,Z1770⟩,⟨(R u124 Z2684 124),(R Z6551 u108 108),(R u124 Z2684 124),(R u124 Z2684 124)⟩,⟨Z3496,(R (R (R (R Z7274 u40 40) u82 82) u104 104) u110 110),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3749,(R Z7567 u94 94),(R u65 Z62 65)⟩,⟨(R Z966 u84 84),(R (R Z4968 u26 26) u76 76),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z1945 u40 40),Z5774,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u49 Z2930 49),Z6764,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u86 Z276 86),Z4046,(R (R (R Z7717 u40 40) u94 94) u104 104),(R u86 Z276 86)⟩,⟨Z1265,(R Z5111 u26 26),Z1265,Z1265⟩,⟨(R (R Z2263 u42 42) u60 60),(R Z6058 u94 94),(R (R Z2263 u42 42) u60 60),(R (R Z2263 u42 42) u60 60)⟩,⟨(R u63 Z3127 63),(R Z6914 u82 82),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z470,Z4458,Z470,Z470⟩,⟨(R Z1496 u94 94),Z5460,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u113 Z2531 113),Z6316,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 (R u124 Z3296 124) 127),(R Z7178 u82 82),(R u127 (R u124 Z3296 124) 127),(R u127 (R u124 Z3296 124) 127)⟩⟩,⟨⟨Z708,Z4800,Z708,Z708⟩,⟨Z1813,Z5599,Z1813,Z1813⟩,⟨(R u113 Z2745 113),Z6596,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3560,(R Z7303 u110 110),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3816,(R Z7619 u110 110),(R u65 Z127 65)⟩,⟨Z1038,(R Z4993 u76 76),Z1038,Z1038⟩,⟨Z2015,Z5813,Z2015,Z2015⟩,⟨(R (R (R Z2989 u26 26) u42 42) u60 60),(R Z6818 u94 94),(R (R (R Z2989 u26 26) u42 42) u60 60),(R (R (R Z2989 u26 26) u42 42) u60 60)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4102 u76 76),(R Z7760 u108 108),(R u15 Z308 15)⟩,⟨(R (R Z1335 u82 82) u94 94),Z5147,(R (R Z1335 u82 82) u94 94),(R (R Z1335 u82 82) u94 94)⟩,⟨(R Z2344 u110 110),Z6130,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3195,(R (R Z6975 u40 40) u104 104),Z3195,Z3195⟩⟩,⟨⟨(R u15 Z513 15),Z4529,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5515 u26 26),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2550 49),(R (R Z6423 u40 40) u104 104),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3359,(R Z7228 u82 82),Z3359,Z3359⟩⟩,⟨⟨(R u79 Z745 79),(R Z4823 u26 26),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1841 u40 40),Z5662,(R Z1841 u40 40),(R Z1841 u40 40)⟩,⟨(R u86 Z2789 86),(R (R (R Z6639 u40 40) u104 104) u110 110),(R u86 Z2789 86),(R u86 Z2789 86)⟩,⟨Z3620,(R Z7345 u94 94),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3668,(R (R Z7382 u40 40) u104 104),(R u1 Z9 1)⟩,⟨(R u15 Z766 15),Z4894,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1894,Z5719,Z1894,Z1894⟩,⟨(R u127 Z2837 127),(R Z6684 u108 108),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z3873,(R (R (R Z7668 u40 40) u104 104) u108 108),(R (R Z192 u76 76) u84 84)⟩,⟨Z1141,(R Z5024 u76 76),Z1141,Z1141⟩,⟨Z2135,Z5980,Z2135,Z2135⟩,⟨(R u63 Z3031 63),Z6847,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z4318,(R (R Z7802 u40 40) u104 104),(R (R Z376 u24 24) u40 40)⟩,⟨Z1389,Z5182,Z1389,Z1389⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6204 u82 82),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3247 63),(R (R (R Z7046 u40 40) u82 82) u104 104),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z590,Z4694,Z590,Z590⟩,⟨(R Z1733 u42 42),(R Z5543 u26 26),(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u113 Z2634 113),(R Z6512 u94 94),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3456,(R (R Z7253 u82 82) u110 110),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3725,(R Z7442 u94 94),(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4953 u76 76),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1923,Z5746,Z1923,Z1923⟩,⟨(R u88 Z2889 88),Z6746,(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨Z244,(R Z3995 u26 26),(R Z7694 u94 94),Z244⟩,⟨(R u88 Z1218 88),Z5093,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2211,(R Z6012 u108 108),Z2211,Z2211⟩,⟨(R u124 Z3108 124),Z6881,(R u124 Z3108 124),(R u124 Z3108 124)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4384 u26 26),(R (R Z7832 u40 40) u104 104),(R u65 Z434 65)⟩,⟨Z1453,(R Z5430 u26 26),Z1453,Z1453⟩,⟨(R u49 Z2509 49),Z6256,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3264,(R (R Z7145 u40 40) u104 104),Z3264,Z3264⟩⟩,⟨⟨Z683,(R Z4747 u76 76),Z683,Z683⟩,⟨Z1788,(R Z5573 u26 26),Z1788,Z1788⟩,⟨Z2700,Z6562,Z2700,Z2700⟩,⟨Z3521,(R (R (R Z7283 u82 82) u108 108) u110 110),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3760,(R (R (R Z7581 u40 40) u94 94) u104 104),(R u65 Z68 65)⟩,⟨(R u20 Z973 20),(R (R Z4973 u26 26) u76 76),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1957,Z5779,Z1957,Z1957⟩,⟨(R u113 Z2946 113),(R Z6774 u108 108),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u86 Z285 86),(R (R Z4068 u26 26) u76 76),(R (R Z7734 u40 40) u104 104),(R u86 Z285 86)⟩,⟨Z1273,Z5128,Z1273,Z1273⟩,⟨Z2300,(R (R Z6074 u40 40) u104 104),Z2300,Z2300⟩,⟨(R u127 Z3152 127),(R Z6921 u94 94),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R (R Z483 u26 26) u42 42),Z4478,(R (R Z483 u26 26) u42 42),(R (R Z483 u26 26) u42 42)⟩,⟨Z1504,Z5470,Z1504,Z1504⟩,⟨(R u113 Z2536 113),Z6328,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3317,(R Z7185 u82 82),Z3317,Z3317⟩⟩,⟨⟨(R (R Z721 u94 94) u110 110),Z4807,(R (R Z721 u94 94) u110 110),(R (R Z721 u94 94) u110 110)⟩,⟨Z1818,Z5607,Z1818,Z1818⟩,⟨Z2764,(R (R Z6604 u40 40) u104 104),Z2764,Z2764⟩,⟨Z3596,Z7324,Z3596,Z3596⟩⟩⟩,⟨⟨⟨Z139,Z3827,(R (R (R Z7636 u40 40) u94 94) u104 104),Z139⟩,⟨Z1049,(R Z5003 u76 76),Z1049,Z1049⟩,⟨(R Z2025 u104 104),Z5853,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u124 (R u106 Z2994 106) 124),(R Z6825 u110 110),(R u124 (R u106 Z2994 106) 124),(R u124 (R u106 Z2994 106) 124)⟩⟩,⟨⟨(R u15 Z317 15),(R Z4111 u76 76),Z7766,(R u15 Z317 15)⟩,⟨(R (R Z1339 u82 82) u94 94),Z5152,(R (R Z1339 u82 82) u94 94),(R (R Z1339 u82 82) u94 94)⟩,⟨Z2351,(R (R Z6144 u40 40) u104 104),Z2351,Z2351⟩,⟨Z3199,(R (R Z6987 u94 94) u108 108),Z3199,Z3199⟩⟩,⟨⟨(R u15 Z531 15),Z4541,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R Z1628 u24 24),(R Z5520 u26 26),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2570 113),(R Z6432 u108 108),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3378,(R (R Z7233 u82 82) u108 108),Z3378,Z3378⟩⟩,⟨⟨(R u79 Z749 79),Z4840,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1847,Z5671,Z1847,Z1847⟩,⟨(R u86 Z2794 86),(R (R Z6644 u40 40) u104 104),(R u86 Z2794 86),(R u86 Z2794 86)⟩,⟨Z3637,(R Z7350 u94 94),Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3682,(R Z7394 u110 110),(R u65 Z20 65)⟩,⟨(R u79 Z787 79),(R (R Z4907 u26 26) u76 76),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1900,Z5724,Z1900,Z1900⟩,⟨(R u127 Z2849 127),(R Z6700 u110 110),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u1 Z200 1),Z3879,(R (R Z7672 u40 40) u104 104),(R u1 Z200 1)⟩,⟨(R Z1153 u24 24),(R Z5030 u76 76),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u106 Z2182 106),Z5990,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u127 (R u124 Z3045 124) 127),Z6860,(R u127 (R u124 Z3045 124) 127),(R u127 (R u124 Z3045 124) 127)⟩⟩,⟨⟨(R u88 Z382 88),Z4334,(R (R Z7820 u40 40) u104 104),(R u88 Z382 88)⟩,⟨Z1394,Z5189,Z1394,Z1394⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6210 u82 82),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3251 127),(R Z7064 u110 110),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4718,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1737 u42 42),(R Z5548 u26 26),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨Z2647,(R Z6530 u94 94),Z2647,Z2647⟩,⟨Z3464,(R (R (R Z7258 u40 40) u82 82) u104 104),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3735,(R (R Z7454 u40 40) u104 104),(R u1 Z38 1)⟩,⟨(R u20 Z922 20),(R Z4958 u76 76),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1931,Z5753,Z1931,Z1931⟩,⟨(R u88 Z2903 88),(R Z6754 u82 82),(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨Z260,Z4006,(R (R (R Z7705 u40 40) u94 94) u104 104),Z260⟩,⟨(R u88 (R Z1233 u84 84) 88),Z5099,(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨(R Z2236 u108 108),Z6019,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u124 (R Z3118 u108 108) 124),Z6889,(R u124 (R Z3118 u108 108) 124),(R u124 (R Z3118 u108 108) 124)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4408 u26 26),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1470,Z5440,Z1470,Z1470⟩,⟨(R u49 Z2518 49),Z6272,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3272 63),(R (R Z7156 u40 40) u104 104),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z691,Z4756,Z691,Z691⟩,⟨Z1797,(R Z5578 u26 26),Z1797,Z1797⟩,⟨(R u113 Z2727 113),Z6572,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3536,(R (R Z7288 u82 82) u110 110),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3764,Z7594,(R u1 Z91 1)⟩,⟨(R u20 Z980 20),(R (R Z4978 u26 26) u76 76),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R (R Z1972 u104 104) u110 110),Z5785,(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,⟨(R u113 Z2955 113),Z6778,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u86 Z290 86),(R Z4078 u76 76),(R Z7743 u108 108),(R u86 Z290 86)⟩,⟨Z1283,Z5135,Z1283,Z1283⟩,⟨Z2319,(R Z6084 u108 108),Z2319,Z2319⟩,⟨(R u127 Z3163 127),Z6929,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u106 Z492 106),Z4502,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R (R Z1525 u22 22) u26 26),Z5485,(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨(R u49 Z2542 49),Z6348,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3323,(R Z7194 u82 82),Z3323,Z3323⟩⟩,⟨⟨(R u15 Z728 15),(R Z4813 u26 26),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1826,Z5621,Z1826,Z1826⟩,⟨(R Z2776 u22 22),Z6624,(R Z2776 u22 22),(R Z2776 u22 22)⟩,⟨Z3603,(R Z7332 u94 94),Z3603,Z3603⟩⟩⟩,⟨⟨⟨(R u20 Z153 20),Z3831,(R Z7641 u94 94),(R u20 Z153 20)⟩,⟨(R u86 Z1057 86),(R Z5008 u76 76),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2083,Z5865,Z2083,Z2083⟩,⟨(R u106 Z3001 106),(R (R (R Z6832 u40 40) u94 94) u104 104),(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4134 u26 26),(R (R (R Z7777 u40 40) u104 104) u108 108),(R u79 Z331 79)⟩,⟨Z1362,Z5157,Z1362,Z1362⟩,⟨Z2358,Z6159,Z2358,Z2358⟩,⟨Z3208,(R (R Z7002 u40 40) u104 104),Z3208,Z3208⟩⟩,⟨⟨(R u79 Z556 79),Z4586,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u88 Z1649 88),(R Z5528 u26 26),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R Z2593 u82 82),Z6446,(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3394,(R Z7237 u82 82),Z3394,Z3394⟩⟩,⟨⟨(R u79 Z753 79),Z4851,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R (R Z1865 u104 104) u108 108),Z5686,(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨(R u86 Z2798 86),(R (R Z6651 u40 40) u104 104),(R u86 Z2798 86),(R u86 Z2798 86)⟩,⟨Z3644,(R Z7358 u110 110),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3697,(R (R Z7416 u40 40) u104 104),(R u65 Z24 65)⟩,⟨(R u79 Z794 79),(R Z4911 u76 76),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1907,Z5729,Z1907,Z1907⟩,⟨Z2859,Z6715,Z2859,Z2859⟩⟩,⟨⟨(R u65 Z225 65),Z3939,(R Z7683 u110 110),(R u65 Z225 65)⟩,⟨(R u88 Z1159 88),(R Z5047 u76 76),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R (R u106 Z2186 106) u108 108),Z5996,(R (R u106 Z2186 106) u108 108),(R (R u106 Z2186 106) u108 108)⟩,⟨(R u127 Z3056 127),(R (R Z6866 u40 40) u104 104),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u88 Z396 88),Z4354,(R (R (R Z7824 u40 40) u104 104) u108 108),(R u88 Z396 88)⟩,⟨(R u20 Z1411 20),(R Z5420 u26 26),(R u20 Z1411 20),(R u20 Z1411 20)⟩,⟨(R Z2475 u40 40),(R (R Z6220 u82 82) u110 110),(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨(R u127 Z3255 127),(R Z7107 u94 94),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4737 u26 26) u76 76),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u106 Z1755 106),(R Z5554 u26 26),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u20 Z2666 20),(R (R Z6542 u40 40) u104 104),(R u20 Z2666 20),(R u20 Z2666 20)⟩,⟨Z3489,(R (R Z7268 u82 82) u110 110),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3742,(R (R Z7471 u40 40) u104 104),(R u1 Z42 1)⟩,⟨Z961,(R Z4963 u76 76),Z961,Z961⟩,⟨Z1941,Z5758,Z1941,Z1941⟩,⟨(R u49 Z2921 49),(R (R Z6760 u82 82) u110 110),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R Z271 u22 22),Z4018,(R (R (R (R Z7713 u40 40) u94 94) u104 104) u108 108),(R Z271 u22 22)⟩,⟨(R Z1256 u26 26),(R Z5105 u26 26),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2247,Z6032,Z2247,Z2247⟩,⟨(R u124 (R Z3122 u108 108) 124),(R Z6905 u82 82),(R u124 (R Z3122 u108 108) 124),(R u124 (R Z3122 u108 108) 124)⟩⟩,⟨⟨(R u65 Z452 65),Z4426,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1492,Z5454,Z1492,Z1492⟩,⟨(R u113 Z2527 113),Z6292,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3292 127),(R Z7173 u82 82),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z695,Z4763,Z695,Z695⟩,⟨Z1801,(R Z5585 u26 26),Z1801,Z1801⟩,⟨(R u113 Z2738 113),Z6580,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3543,(R Z7296 u94 94),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3792,(R (R (R Z7614 u40 40) u104 104) u110 110),(R u65 Z116 65)⟩,⟨(R u20 Z990 20),(R Z4987 u76 76),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R (R Z1976 u104 104) u110 110),Z5803,(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,⟨Z2965,(R (R Z6786 u40 40) u104 104),Z2965,Z2965⟩⟩,⟨⟨Z295,(R Z4086 u76 76),(R (R Z7751 u40 40) u104 104),Z295⟩,⟨Z1317,Z5140,Z1317,Z1317⟩,⟨Z2340,(R Z6104 u82 82),Z2340,Z2340⟩,⟨Z3175,(R Z6960 u94 94),Z3175,Z3175⟩⟩,⟨⟨(R u106 Z504 106),Z4518,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5509 u26 26),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2546 49),Z6410,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3327,(R (R Z7216 u82 82) u94 94),Z3327,Z3327⟩⟩,⟨⟨(R u15 Z741 15),(R Z4817 u26 26),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1833,Z5654,Z1833,Z1833⟩,⟨Z2782,(R (R (R Z6634 u40 40) u104 104) u108 108),Z2782,Z2782⟩,⟨Z3616,(R Z7339 u110 110),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),Z3845,Z7646,(R u20 Z161 20)⟩,⟨Z1064,(R Z5013 u76 76),Z1064,Z1064⟩,⟨(R Z2105 u42 42),Z5959,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u124 (R u106 Z3005 106) 124),(R Z6837 u94 94),(R u124 (R u106 Z3005 106) 124),(R u124 (R u106 Z3005 106) 124)⟩⟩,⟨⟨(R u79 Z343 79),Z4154,(R (R Z7781 u40 40) u104 104),(R u79 Z343 79)⟩,⟨Z1369,Z5162,Z1369,Z1369⟩,⟨Z2368,(R Z6182 u82 82),Z2368,Z2368⟩,⟨(R (R Z3226 u94 94) u110 110),(R (R (R Z7017 u40 40) u104 104) u108 108),(R (R Z3226 u94 94) u110 110),(R (R Z3226 u94 94) u110 110)⟩⟩,⟨⟨Z569,Z4618,Z569,Z569⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5533 u26 26),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2610 49),(R (R Z6467 u40 40) u104 104),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3412,(R (R (R Z7244 u82 82) u94 94) u110 110),Z3412,Z3412⟩⟩,⟨⟨Z758,Z4856,Z758,Z758⟩,⟨(R (R Z1869 u104 104) u108 108),Z5708,(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨(R u63 Z2808 63),(R Z6660 u110 110),(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3652,(R (R Z7363 u40 40) u104 104),Z3652,Z3652⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3663,(R (R (R Z7379 u40 40) u104 104) u110 110),(R u1 Z6 1)⟩,⟨(R u15 Z763 15),Z4867,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1886,Z5714,Z1886,Z1886⟩,⟨(R u63 Z2824 63),(R (R Z6676 u108 108) u110 110),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R Z189 u76 76),Z3861,Z7654,(R Z189 u76 76)⟩,⟨(R u88 (R u86 Z1118 86) 88),(R Z5020 u76 76),(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨(R u106 Z2113 106),Z5968,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u106 Z3011 106),(R Z6844 u110 110),(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨Z354,Z4178,(R (R (R Z7799 u40 40) u104 104) u110 110),Z354⟩,⟨Z1381,Z5178,Z1381,Z1381⟩,⟨(R Z2374 u42 42),(R Z6196 u82 82),(R Z2374 u42 42),(R Z2374 u42 42)⟩,⟨(R u63 Z3234 63),(R Z7029 u108 108),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z586,Z4674,Z586,Z586⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5539 u26 26),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2624 113),(R Z6496 u94 94),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3434,(R Z7249 u82 82),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3706,(R (R (R Z7437 u40 40) u94 94) u104 104),(R u65 Z29 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4918 u76 76),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1919,Z5742,Z1919,Z1919⟩,⟨(R (R Z2884 u24 24) u40 40),Z6732,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z237 65),Z3990,(R (R (R Z7690 u40 40) u94 94) u104 104),(R u65 Z237 65)⟩,⟨(R u88 (R u86 Z1210 86) 88),(R Z5088 u26 26),(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨Z2197,Z6007,Z2197,Z2197⟩,⟨(R u124 Z3099 124),(R Z6877 u108 108),(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨(R u1 Z420 1),(R Z4377 u26 26),(R (R (R Z7829 u40 40) u104 104) u110 110),(R u1 Z420 1)⟩,⟨(R (R Z1441 u76 76) u84 84),(R Z5426 u26 26),(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨(R (R (R Z2501 u104 104) u108 108) u110 110),(R Z6230 u82 82),(R (R (R Z2501 u104 104) u108 108) u110 110),(R (R (R Z2501 u104 104) u108 108) u110 110)⟩,⟨(R u127 Z3260 127),(R (R Z7123 u94 94) u108 108),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4742 u76 76),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1783,(R Z5561 u26 26),Z1783,Z1783⟩,⟨(R u124 Z2687 124),(R Z6552 u108 108),(R u124 Z2687 124),(R u124 Z2687 124)⟩,⟨Z3508,(R (R (R Z7275 u40 40) u82 82) u104 104),Z3508,Z3508⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3756,Z7568,(R u65 Z63 65)⟩,⟨(R Z967 u84 84),(R (R Z4969 u26 26) u76 76),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z1948 u40 40),Z5775,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u49 Z2932 49),Z6767,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u86 Z281 86),(R Z4050 u76 76),(R (R Z7718 u94 94) u108 108),(R u86 Z281 86)⟩,⟨Z1267,(R Z5112 u26 26),Z1267,Z1267⟩,⟨(R Z2264 u42 42),Z6062,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R u63 Z3128 63),Z6917,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R Z480 u26 26),Z4466,(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R Z1497 u94 94),Z5461,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u113 Z2532 113),Z6320,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 (R u124 Z3297 124) 127),(R (R (R Z7181 u40 40) u82 82) u104 104),(R u127 (R u124 Z3297 124) 127),(R u127 (R u124 Z3297 124) 127)⟩⟩,⟨⟨(R Z718 u94 94),Z4802,(R Z718 u94 94),(R Z718 u94 94)⟩,⟨Z1814,Z5603,Z1814,Z1814⟩,⟨Z2750,Z6600,Z2750,Z2750⟩,⟨Z3572,Z7304,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3817,(R Z7633 u94 94),(R u65 Z128 65)⟩,⟨(R Z1045 u22 22),(R Z4999 u76 76),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2019,Z5815,Z2019,Z2019⟩,⟨(R (R Z2990 u26 26) u42 42),Z6819,(R (R Z2990 u26 26) u42 42),(R (R Z2990 u26 26) u42 42)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4106 u76 76),(R Z7761 u108 108),(R u15 Z309 15)⟩,⟨(R (R Z1336 u82 82) u94 94),Z5148,(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,⟨(R Z2345 u110 110),Z6132,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3196,(R Z6978 u110 110),Z3196,Z3196⟩⟩,⟨⟨(R u15 Z517 15),Z4530,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5516 u26 26),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2551 49),(R (R Z6424 u40 40) u104 104),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3372,(R Z7229 u82 82),Z3372,Z3372⟩⟩,⟨⟨(R u79 Z746 79),(R Z4825 u26 26),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1842,Z5663,Z1842,Z1842⟩,⟨Z2791,(R (R (R Z6640 u40 40) u104 104) u110 110),Z2791,Z2791⟩,⟨Z3632,(R (R (R Z7346 u40 40) u94 94) u104 104),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3670,(R Z7389 u108 108),(R u1 Z12 1)⟩,⟨(R u15 Z767 15),Z4897,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1896,Z5720,Z1896,Z1896⟩,⟨(R u127 Z2840 127),(R Z6688 u108 108),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z3874,(R (R (R Z7669 u40 40) u104 104) u110 110),(R (R Z193 u76 76) u84 84)⟩,⟨Z1142,(R Z5025 u76 76),Z1142,Z1142⟩,⟨(R u106 Z2170 106),Z5982,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u63 Z3035 63),(R (R Z6849 u40 40) u104 104),(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4322,(R Z7810 u108 108),(R (R Z377 u24 24) u40 40)⟩,⟨Z1390,Z5183,Z1390,Z1390⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R (R Z6206 u40 40) u82 82) u104 104),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3248 127),(R Z7050 u82 82),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z618,Z4698,Z618,Z618⟩,⟨(R Z1734 u42 42),(R Z5545 u26 26),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u113 Z2635 113),(R (R Z6516 u94 94) u108 108),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3458,(R Z7254 u82 82),Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z35,Z3726,(R Z7443 u94 94),Z35⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4954 u76 76),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1924,Z5747,Z1924,Z1924⟩,⟨(R u88 Z2892 88),(R Z6748 u82 82),(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨Z247,Z3998,(R Z7695 u94 94),Z247⟩,⟨(R u88 (R u86 Z1222 86) 88),Z5094,(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨Z2212,(R Z6014 u110 110),Z2212,Z2212⟩,⟨(R u124 Z3110 124),Z6882,(R u124 Z3110 124),(R u124 Z3110 124)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4386 u26 26),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1455,Z5431,Z1455,Z1455⟩,⟨(R u49 Z2510 49),Z6260,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3266 63),(R (R (R Z7153 u40 40) u104 104) u108 108),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z688,(R Z4748 u76 76),Z688,Z688⟩,⟨Z1789,(R Z5574 u26 26),Z1789,Z1789⟩,⟨(R u49 Z2706 49),Z6564,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3522,(R (R Z7284 u82 82) u108 108),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3761,(R Z7582 u94 94),(R u65 Z70 65)⟩,⟨(R u20 Z974 20),(R (R Z4974 u26 26) u76 76),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z1960,Z5780,Z1960,Z1960⟩,⟨(R u113 Z2947 113),(R Z6775 u110 110),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u86 Z287 86),(R Z4070 u76 76),(R Z7736 u108 108),(R u86 Z287 86)⟩,⟨Z1274,Z5129,Z1274,Z1274⟩,⟨Z2316,(R (R Z6075 u40 40) u104 104),Z2316,Z2316⟩,⟨(R u127 Z3153 127),Z6922,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R (R Z484 u26 26) u42 42),Z4482,(R (R Z484 u26 26) u42 42),(R (R Z484 u26 26) u42 42)⟩,⟨Z1510,Z5472,Z1510,Z1510⟩,⟨(R u113 Z2538 113),(R Z6336 u110 110),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3318,(R Z7186 u82 82),Z3318,Z3318⟩⟩,⟨⟨(R (R Z722 u94 94) u110 110),Z4809,(R (R Z722 u94 94) u110 110),(R (R Z722 u94 94) u110 110)⟩,⟨Z1820,Z5614,Z1820,Z1820⟩,⟨Z2767,(R Z6612 u108 108),Z2767,Z2767⟩,⟨Z3598,(R (R Z7325 u40 40) u104 104),Z3598,Z3598⟩⟩⟩,⟨⟨⟨Z141,Z3828,(R Z7637 u94 94),Z141⟩,⟨(R u86 Z1051 86),(R Z5004 u76 76),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R Z2027 u104 104),Z5856,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u124 Z2995 124),Z6826,(R u124 Z2995 124),(R u124 Z2995 124)⟩⟩,⟨⟨(R u15 Z318 15),(R Z4118 u76 76),(R (R Z7769 u40 40) u104 104),(R u15 Z318 15)⟩,⟨(R (R Z1340 u82 82) u94 94),Z5153,(R (R Z1340 u82 82) u94 94),(R (R Z1340 u82 82) u94 94)⟩,⟨Z2352,(R Z6151 u108 108),Z2352,Z2352⟩,⟨Z3200,(R (R Z6994 u40 40) u104 104),Z3200,Z3200⟩⟩,⟨⟨(R u79 Z550 79),Z4542,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1629,(R Z5521 u26 26),Z1629,Z1629⟩,⟨(R u113 Z2572 113),(R Z6434 u110 110),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3380,(R (R Z7234 u82 82) u110 110),Z3380,Z3380⟩⟩,⟨⟨(R u79 Z750 79),Z4848,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1848,Z5676,Z1848,Z1848⟩,⟨(R u86 Z2795 86),(R (R Z6647 u40 40) u104 104),(R u86 Z2795 86),(R u86 Z2795 86)⟩,⟨Z3639,(R Z7351 u94 94),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3684,Z7395,(R u65 Z21 65)⟩,⟨(R u79 Z788 79),(R Z4908 u76 76),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1901,Z5726,Z1901,Z1901⟩,⟨(R u127 Z2850 127),Z6710,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u1 Z201 1),Z3880,(R (R Z7678 u108 108) u110 110),(R u1 Z201 1)⟩,⟨(R Z1154 u24 24),(R Z5033 u76 76),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R (R (R u106 Z2183 106) u108 108) u110 110),Z5991,(R (R (R u106 Z2183 106) u108 108) u110 110),(R (R (R u106 Z2183 106) u108 108) u110 110)⟩,⟨(R u127 (R u124 Z3049 124) 127),(R (R Z6863 u40 40) u104 104),(R u127 (R u124 Z3049 124) 127),(R u127 (R u124 Z3049 124) 127)⟩⟩,⟨⟨(R u88 Z385 88),Z4338,(R (R Z7821 u40 40) u104 104),(R u88 Z385 88)⟩,⟨(R u20 Z1399 20),Z5191,(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6212 u82 82),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3252 127),Z7065,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4726,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u106 Z1749 106),(R Z5550 u26 26),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u20 Z2654 20),(R Z6532 u94 94),(R u20 Z2654 20),(R u20 Z2654 20)⟩,⟨Z3465,(R (R Z7260 u82 82) u108 108),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3738,(R (R Z7461 u40 40) u104 104),(R u1 Z39 1)⟩,⟨Z934,(R Z4960 u76 76),Z934,Z934⟩,⟨Z1932,Z5755,Z1932,Z1932⟩,⟨(R Z2906 u104 104),(R Z6755 u82 82),(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨Z262,Z4007,(R (R Z7707 u94 94) u108 108),Z262⟩,⟨Z1235,(R Z5102 u26 26),Z1235,Z1235⟩,⟨(R Z2237 u108 108),Z6022,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u124 Z3119 124),Z6891,(R u124 Z3119 124),(R u124 Z3119 124)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4410 u26 26),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1471,Z5442,Z1471,Z1471⟩,⟨(R u49 Z2524 49),(R Z6276 u108 108),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3273 63),(R (R Z7157 u40 40) u104 104),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z692,Z4757,Z692,Z692⟩,⟨Z1798,(R Z5580 u26 26),Z1798,Z1798⟩,⟨(R u113 Z2731 113),(R (R Z6574 u40 40) u104 104),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3539,(R Z7290 u82 82),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3765,(R (R Z7598 u40 40) u104 104),(R u1 Z92 1)⟩,⟨(R u20 Z984 20),(R Z4981 u76 76),(R u20 Z984 20),(R u20 Z984 20)⟩,⟨(R Z1973 u104 104),Z5787,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u113 Z2956 113),Z6780,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z291,(R Z4081 u76 76),(R (R Z7748 u40 40) u104 104),Z291⟩,⟨Z1285,Z5137,Z1285,Z1285⟩,⟨Z2321,Z6092,Z2321,Z2321⟩,⟨(R u127 Z3164 127),Z6931,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u106 Z495 106),Z4510,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨(R (R Z1526 u22 22) u26 26),Z5487,(R (R Z1526 u22 22) u26 26),(R (R Z1526 u22 22) u26 26)⟩,⟨(R u49 Z2543 49),Z6402,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3324,(R (R (R Z7195 u40 40) u82 82) u104 104),Z3324,Z3324⟩⟩,⟨⟨(R u15 Z732 15),(R Z4814 u26 26),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1827,Z5622,Z1827,Z1827⟩,⟨(R Z2777 u22 22),Z6628,(R Z2777 u22 22),(R Z2777 u22 22)⟩,⟨Z3613,Z7333,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3832,(R Z7642 u94 94),(R u20 Z158 20)⟩,⟨(R u86 Z1058 86),(R Z5009 u76 76),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2095,Z5930,Z2095,Z2095⟩,⟨(R u124 Z3002 124),(R (R Z6834 u94 94) u108 108),(R u124 Z3002 124),(R u124 Z3002 124)⟩⟩,⟨⟨(R u79 Z335 79),Z4138,(R (R (R Z7778 u40 40) u104 104) u110 110),(R u79 Z335 79)⟩,⟨Z1363,Z5159,Z1363,Z1363⟩,⟨Z2362,Z6166,Z2362,Z2362⟩,⟨Z3214,(R (R Z7009 u40 40) u104 104),Z3214,Z3214⟩⟩,⟨⟨(R u79 Z557 79),Z4590,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u88 Z1650 88),(R Z5529 u26 26),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨Z2594,Z6448,Z2594,Z2594⟩,⟨Z3395,(R (R Z7238 u82 82) u94 94),Z3395,Z3395⟩⟩,⟨⟨(R u79 Z754 79),Z4853,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R (R Z1866 u104 104) u108 108),Z5701,(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨(R u86 Z2799 86),(R (R Z6652 u40 40) u104 104),(R u86 Z2799 86),(R u86 Z2799 86)⟩,⟨Z3645,Z7359,Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3699,(R Z7423 u94 94),(R u65 Z25 65)⟩,⟨(R Z810 u76 76),(R Z4912 u76 76),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1911,Z5731,Z1911,Z1911⟩,⟨(R Z2880 u40 40),(R Z6720 u94 94),(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u65 Z226 65),Z3959,(R Z7684 u110 110),(R u65 Z226 65)⟩,⟨(R u88 Z1161 88),(R Z5050 u76 76),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R (R u106 Z2187 106) u110 110),Z5998,(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,⟨(R u127 Z3057 127),(R (R Z6867 u40 40) u104 104),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R Z401 u104 104),Z4358,(R (R (R Z7825 u40 40) u104 104) u108 108),(R Z401 u104 104)⟩,⟨Z1421,(R Z5421 u26 26),Z1421,Z1421⟩,⟨(R Z2476 u40 40),(R Z6222 u82 82),(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨(R u127 Z3256 127),(R (R Z7111 u40 40) u104 104),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4738 u76 76),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u106 Z1756 106),(R Z5555 u26 26),(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u124 Z2678 124),(R (R Z6543 u40 40) u104 104),(R u124 Z2678 124),(R u124 Z2678 124)⟩,⟨Z3491,(R Z7270 u82 82),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3745,(R (R Z7472 u40 40) u104 104),(R u1 Z43 1)⟩,⟨Z962,(R Z4965 u76 76),Z962,Z962⟩,⟨Z1942,Z5760,Z1942,Z1942⟩,⟨(R u49 Z2926 49),(R Z6761 u82 82),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R Z272 u22 22),Z4030,(R (R (R (R Z7714 u40 40) u94 94) u104 104) u110 110),(R Z272 u22 22)⟩,⟨(R Z1259 u26 26),(R Z5106 u26 26),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2249,(R Z6036 u82 82),Z2249,Z2249⟩,⟨(R u124 (R Z3123 u108 108) 124),(R (R Z6906 u82 82) u94 94),(R u124 (R Z3123 u108 108) 124),(R u124 (R Z3123 u108 108) 124)⟩⟩,⟨⟨Z455,Z4434,Z455,Z455⟩,⟨Z1493,Z5455,Z1493,Z1493⟩,⟨(R u113 Z2528 113),Z6300,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3293 127),(R Z7175 u82 82),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z696,Z4764,Z696,Z696⟩,⟨Z1808,Z5588,Z1808,Z1808⟩,⟨(R u113 Z2739 113),(R Z6584 u108 108),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3553,Z7297,Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3810,(R (R Z7615 u40 40) u104 104),(R u65 Z117 65)⟩,⟨(R (R u20 Z995 20) u24 24),(R Z4990 u76 76),(R (R u20 Z995 20) u24 24),(R (R u20 Z995 20) u24 24)⟩,⟨Z1977,Z5806,Z1977,Z1977⟩,⟨(R (R Z2986 u42 42) u60 60),Z6790,(R (R Z2986 u42 42) u60 60),(R (R Z2986 u42 42) u60 60)⟩⟩,⟨⟨Z300,(R Z4087 u76 76),(R (R Z7752 u40 40) u104 104),Z300⟩,⟨Z1318,Z5143,Z1318,Z1318⟩,⟨Z2341,Z6108,Z2341,Z2341⟩,⟨Z3177,(R (R Z6964 u40 40) u104 104),Z3177,Z3177⟩⟩,⟨⟨(R u106 Z505 106),Z4519,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5510 u26 26),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2547 49),Z6412,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3335,(R Z7217 u82 82),Z3335,Z3335⟩⟩,⟨⟨(R u79 Z742 79),(R Z4820 u26 26),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1834,Z5655,Z1834,Z1834⟩,⟨(R u86 Z2783 86),(R (R (R Z6635 u40 40) u104 104) u108 108),(R u86 Z2783 86),(R u86 Z2783 86)⟩,⟨Z3617,Z7340,Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z163,Z3847,(R Z7647 u108 108),Z163⟩,⟨Z1075,(R Z5015 u76 76),Z1075,Z1075⟩,⟨(R Z2107 u42 42),Z5960,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u124 Z3006 124),(R Z6838 u94 94),(R u124 Z3006 124),(R u124 Z3006 124)⟩⟩,⟨⟨(R u79 Z344 79),Z4158,(R Z7788 u108 108),(R u79 Z344 79)⟩,⟨Z1370,Z5164,Z1370,Z1370⟩,⟨(R Z2369 u42 42),(R Z6184 u82 82),(R Z2369 u42 42),(R Z2369 u42 42)⟩,⟨(R (R Z3227 u94 94) u110 110),(R (R (R Z7018 u40 40) u104 104) u110 110),(R (R Z3227 u94 94) u110 110),(R (R Z3227 u94 94) u110 110)⟩⟩,⟨⟨Z579,Z4630,Z579,Z579⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5534 u26 26),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2619,(R (R Z6468 u40 40) u104 104),Z2619,Z2619⟩,⟨Z3417,(R (R Z7245 u82 82) u94 94),Z3417,Z3417⟩⟩,⟨⟨(R u15 Z759 15),Z4858,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R (R Z1870 u104 104) u108 108),Z5709,(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨(R u63 Z2811 63),Z6662,(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3653,(R (R Z7370 u40 40) u104 104),Z3653,Z3653⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35794 ok35794)
