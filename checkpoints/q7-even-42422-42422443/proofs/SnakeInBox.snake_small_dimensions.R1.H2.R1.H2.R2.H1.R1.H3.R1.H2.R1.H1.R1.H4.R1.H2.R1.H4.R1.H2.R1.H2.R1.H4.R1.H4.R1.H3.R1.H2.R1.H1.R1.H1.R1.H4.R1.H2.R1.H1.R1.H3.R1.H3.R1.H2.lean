import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1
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
private def s33714 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178857) (lf 990899677141106756) (lf 57349)) (node (lf 31338833174565) (lf 6346436651858344083484) (lf 31338833174565) (lf 31338833174565)) (node (lf 5436432453) (lf 9298167939321234718810) (lf 5436432453) (lf 5436432453)) (node (lf 62129454243913) (lf 120956211920916) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 13624270987) (lf 963877533110681628) (lf 13624270987) (lf 13624270987)) (node (lf 131403384971407) (lf 7600842277067709333544) (lf 131403384971407) (lf 131403384971407)) (node (lf 132506252353737) (lf 14966816828) (lf 132506252353737) (lf 132506252353737)) (node (lf 16712130791) (lf 945846088949710884) (lf 16712130791) (lf 16712130791))) (node (node (lf 12282159251) (lf 1008919579315667022) (lf 12282159251) (lf 12282159251)) (node (lf 9076653868811560468630) (lf 7822320301741961707564) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 48934106603593) (lf 7231862344203410636812) (lf 48934106603593) (lf 48934106603593)) (node (lf 2056439) (lf 93465736970282) (lf 2056439) (lf 2056439))) (node (node (lf 778267) (lf 837765192095219728) (lf 778267) (lf 778267)) (node (lf 1564847) (lf 9150422830154240180278) (lf 1564847) (lf 1564847)) (node (lf 9298167940976811344028) (lf 945832894810177548) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 3522869) (lf 120958627840056) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1335435) (lf 3506553) (lf 13288439878) (lf 1335435)) (node (lf 90068884532266470469812234) (lf 7822194192156302082076) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 7315628101) (lf 1004410478975811604) (lf 7315628101) (lf 7315628101)) (node (lf 16846250187) (lf 7674611236765148987428) (lf 16846250187) (lf 16846250187))) (node (node (lf 94568470126724) (lf 878297596391964716) (lf 94568470126724) (lf 94568470126724)) (node (lf 925737) (lf 8264979106917989695528) (lf 925737) (lf 925737)) (node (lf 133604958691475) (lf 1004423676739420234) (lf 133604958691475) (lf 133604958691475)) (node (lf 13872528070709319761976) (lf 7453313359374526644262) (lf 13872528070709319761976) (lf 13872528070709319761976))) (node (node (lf 6107389979) (lf 1135024766928781398) (lf 6107389979) (lf 6107389979)) (node (lf 1531963) (lf 9150566939844758159404) (lf 1531963) (lf 1531963)) (node (lf 67626072629275) (lf 7674611223571009454092) (lf 67626072629275) (lf 67626072629275)) (node (lf 8658034785) (lf 114361155321906) (lf 8658034785) (lf 8658034785))) (node (node (lf 1826959) (lf 1008906378532012048) (lf 1826959) (lf 1826959)) (node (lf 1026937276696404162) (lf 9150566947541339553850) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 106390194929471084095471648) (lf 738671708655091732) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3522881) (lf 891816087560699964) (lf 3522881) (lf 3522881)))) (node (node (node (lf 10000375941) (lf 107212852920336) (lf 13556875338) (lf 10000375941)) (node (lf 7315234859) (lf 9150422815860589019164) (lf 7315234859) (lf 7315234859)) (node (lf 131405666967695) (lf 105014367158308) (lf 131405666967695) (lf 131405666967695)) (node (lf 16040911055) (lf 828752498637864996) (lf 16040911055) (lf 16040911055))) (node (node (lf 3422724115) (lf 954870335063883822) (lf 3422724115) (lf 3422724115)) (node (lf 3825623077) (lf 9150539916047970631720) (lf 3825623077) (lf 3825623077)) (node (lf 46734814781461) (lf 1564760) (lf 46734814781461) (lf 46734814781461)) (node (lf 16980598971) (lf 909818391442309158) (lf 16980598971) (lf 16980598971))) (node (node (lf 85835946946058649289785356) (lf 900805692213133328) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 7010609527555859234970) (lf 8855274920576303972398) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 53332555817045) (lf 7674692288364302270476) (lf 53332555817045) (lf 53332555817045)) (node (lf 3375377) (lf 7674728341350577111096) (lf 3375377) (lf 3375377))) (node (node (lf 1351843) (lf 1008916274136809488) (lf 1351843) (lf 1351843)) (node (lf 7896134315035445444742) (lf 9150566955237920948296) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1990885) (lf 7231970434992514236436) (lf 1990885) (lf 1990885)) (node (lf 3457359) (lf 103361341489212) (lf 3457359) (lf 3457359)))) (node (node (node (lf 13356032135) (lf 119857706909712) (lf 14764703832) (lf 13356032135)) (node (lf 59927477723149) (lf 9298239962830412316700) (lf 59927477723149) (lf 59927477723149)) (node (lf 62128917192783) (lf 14966669354) (lf 62128917192783) (lf 62128917192783)) (node (lf 140753663541456) (lf 107763145932836) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 5704425477) (lf 1008913531397734458) (lf 5704425477) (lf 5704425477)) (node (lf 30239992635415) (lf 6715398563727063498796) (lf 30239992635415) (lf 30239992635415)) (node (lf 990909030104334484) (lf 6051198665889813790732) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 140754468946108) (lf 101166478721066) (lf 140754468946108) (lf 140754468946108))) (node (node (lf 121508719763613) (lf 1008898681950502928) (lf 121508719763613) (lf 121508719763613)) (node (lf 4094009373) (lf 8265096203806836424750) (lf 4094009373) (lf 4094009373)) (node (lf 8389369941) (lf 891789697939456012) (lf 8389369941) (lf 8389369941)) (node (lf 3178789) (lf 909828287046959160) (lf 3178789) (lf 3178789))) (node (node (lf 88859811084653856798556166) (lf 1135023662652096528) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12101532535098593321030) (lf 9150548947436481200212) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 7047258149) (lf 7748542319452104507412) (lf 7047258149) (lf 7047258149)) (node (lf 3293529) (lf 8117477227315245695044) (lf 3293529) (lf 3293529))))) (node (node (node (node (lf 90119) (lf 3342697) (lf 13154189380) (lf 90119)) (node (lf 57728185999399) (lf 7379454319987958022172) (lf 57728185999399) (lf 57728185999399)) (node (lf 6241738821) (lf 9298240000213807661152) (lf 6241738821) (lf 6241738821)) (node (lf 66527500509225) (lf 6789149506826970382372) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 7453250302387237781643) (lf 1080971123422527516) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1071961176664260750) (lf 8264925063722461151272) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1080987069898670280) (lf 122608700686404) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 16577880247) (lf 11006574628) (lf 16577880247) (lf 16577880247))) (node (node (lf 14429905047) (lf 963886881576763476) (lf 14429905047) (lf 14429905047)) (node (lf 8120639543) (lf 8855337969871575646252) (lf 8120639543) (lf 8120639543)) (node (lf 66526426882121) (lf 7748371178268217606156) (lf 66526426882121) (lf 66526426882121)) (node (lf 2023663) (lf 7674674294856513683506) (lf 2023663) (lf 2023663))) (node (node (lf 1319067) (lf 963865983540641808) (lf 1319067) (lf 1319067)) (node (lf 581699) (lf 9150485880549023481910) (lf 581699) (lf 581699)) (node (lf 794719) (lf 76973062422540) (lf 794719) (lf 794719)) (node (lf 3506487) (lf 7305793462074738245692) (lf 3506487) (lf 3506487)))) (node (node (node (lf 7158066364012550996100) (lf 3375485) (lf 936859780415881290) (lf 7158066364012550996100)) (node (lf 102815948431499) (lf 8855211860285916020764) (lf 102815948431499) (lf 102815948431499)) (node (lf 12249052440094292082700) (lf 105013293416468) (lf 12249052440094292082700) (lf 12249052440094292082700)) (node (lf 8389533805) (lf 7305712384087305895972) (lf 8389533805) (lf 8389533805))) (node (node (lf 5301985295) (lf 954870334929666092) (lf 5301985295) (lf 5301985295)) (node (lf 1466419) (lf 7896107275837910876200) (lf 1466419) (lf 1466419)) (node (lf 133605361344659) (lf 13556768842) (lf 133605361344659) (lf 133605361344659)) (node (lf 16712122552) (lf 7674692302657953431590) (lf 16712122552) (lf 16712122552))) (node (node (lf 14698127515) (lf 1117012567442522202) (lf 14698127515) (lf 14698127515)) (node (lf 11585104750433446281258) (lf 9150666019036560490540) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 121510733439179) (lf 6936804511016068513804) (lf 121510733439179) (lf 121510733439179)) (node (lf 1056865) (lf 120958225186866) (lf 1056865) (lf 1056865))) (node (node (lf 270365) (lf 900822184887795728) (lf 270365) (lf 270365)) (node (lf 1026937276495052932) (lf 8855365006862502707272) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1153045214564942032) (lf 6789149498030877360148) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3260741) (lf 909830484728037436) (lf 3260741) (lf 3260741)))) (node (node (node (lf 13221666949) (lf 95668450738192) (lf 990906274479308880) (lf 13221666949)) (node (lf 33538124898317) (lf 8855337961075482624028) (lf 33538124898317) (lf 33538124898317)) (node (lf 8191291231262545068174) (lf 11006631972) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1974385) (lf 846766895805202468) (lf 1974385) (lf 1974385))) (node (node (lf 10403094675) (lf 1008913530592428078) (lf 10403094675) (lf 10403094675)) (node (lf 3422855189) (lf 9150548923247225389096) (lf 3422855189) (lf 3422855189)) (node (lf 51132995510293) (lf 122610311299164) (lf 51132995510293) (lf 51132995510293)) (node (lf 16846119099) (lf 114360350015526) (lf 16846119099) (lf 16846119099))) (node (node (lf 85837127663780156267462668) (lf 1080949679992307728) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 9224227823600260169882) (lf 7896107279136445759534) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 6241869909) (lf 846753702739410956) (lf 6241869909) (lf 6241869909)) (node (lf 3293461) (lf 882806689014251576) (lf 3293461) (lf 3293461))) (node (node (lf 1351717) (lf 954876376337989648) (lf 1351717) (lf 1351717)) (node (lf 1646665) (lf 9150666034429723279432) (lf 1646665) (lf 1646665)) (node (lf 1990887) (lf 7305793440084505690132) (lf 1990887) (lf 1990887)) (node (lf 3277139) (lf 103361341620284) (lf 3277139) (lf 3277139)))) (node (node (node (lf 1646725) (lf 131952334995472) (lf 120953527664732) (lf 1646725)) (node (lf 103915460010125) (lf 6862963506918730334248) (lf 103915460010125) (lf 103915460010125)) (node (lf 7583965257) (lf 105015306715186) (lf 7583965257) (lf 7583965257)) (node (lf 16577880275) (lf 891802893421166628) (lf 16577880275) (lf 16577880275))) (node (node (lf 117108525670547) (lf 954873085252239432) (lf 117108525670547) (lf 117108525670547)) (node (lf 11437512781245968695318) (lf 7822203208151649861676) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 48934106587159) (lf 7305577262904345001996) (lf 48934106587159) (lf 48934106587159)) (node (lf 140754468700348) (lf 7453367404769078444074) (lf 140754468700348) (lf 140754468700348))) (node (node (lf 121508719730829) (lf 783720896249823248) (lf 121508719730829) (lf 121508719730829)) (node (lf 103916399599773) (lf 8265105211006091182126) (lf 103916399599773) (lf 103916399599773)) (node (lf 123709890978005) (lf 7674755338759085572108) (lf 123709890978005) (lf 123709890978005)) (node (lf 3309861) (lf 936849884542795832) (lf 3309861) (lf 3309861))) (node (node (lf 127005338443943) (lf 1117010363385823248) (lf 127005338443943) (lf 127005338443943)) (node (lf 14027399367) (lf 9150593983432754987092) (lf 14027399367) (lf 14027399367)) (node (lf 15369543845) (lf 111060607123476) (lf 15369543845) (lf 15369543845)) (node (lf 3539291) (lf 936856480538820676) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 1204357) (lf 3482023) (lf 111063962566726) (lf 1204357)) (node (lf 7046897705) (lf 8855193845887406506012) (lf 7046897705) (lf 7046897705)) (node (lf 6241738765) (lf 1004410478438940684) (lf 6241738765) (lf 6241738765)) (node (lf 108807751456828358694338600) (lf 7674593222366639472676) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 3020136461) (lf 783718705078321192) (lf 3020136461) (lf 3020136461)) (node (lf 385065) (lf 7379517376979811090472) (lf 385065) (lf 385065)) (node (lf 102157552558725185994768402) (lf 14966882372) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 9150697582724241866934) (lf 90167202086948) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1319061) (lf 1117009268907638868) (lf 1319061) (lf 1319061)) (node (lf 991289) (lf 8855364991469339918380) (lf 991289) (lf 991289)) (node (lf 66526963769417) (lf 90169349013516) (lf 66526963769417) (lf 66526963769417)) (node (lf 1958079) (lf 846774592386596914) (lf 1958079) (lf 1958079))) (node (node (lf 1826977) (lf 1116988373152940048) (lf 1826977) (lf 1826977)) (node (lf 1630403) (lf 9150593966940080570422) (lf 1630403) (lf 1630403)) (node (lf 1843423) (lf 120955675049996) (lf 1843423) (lf 1843423)) (node (lf 3440955) (lf 882808886963765308) (lf 3440955) (lf 3440955)))) (node (node (node (lf 4630618117) (lf 3359103) (lf 115462277578826) (lf 4630618117)) (node (lf 8633913991695816810658) (lf 6862972507520915324956) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 100948774286038799349235726) (lf 14966489108) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 7584211023) (lf 6936804524210208047140) (lf 7584211023) (lf 7584211023))) (node (node (lf 13892706439) (lf 1080971124496269356) (lf 13892706439) (lf 13892706439)) (node (lf 133602945163411) (lf 9298059825442386935848) (lf 133602945163411) (lf 133602945163411)) (node (lf 8929206032956583854226) (lf 13959422032) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 8389615731) (lf 7453367402570055188518) (lf 8389615731) (lf 8389615731))) (node (node (lf 14698111115) (lf 1117015865977405536) (lf 14698111115) (lf 14698111115)) (node (lf 103916399648923) (lf 7896026214343152943150) (lf 103916399648923) (lf 103916399648923)) (node (lf 121510733373595) (lf 828739303156154380) (lf 121510733373595) (lf 121510733373595)) (node (lf 17249018097) (lf 7231970454783723536440) (lf 17249018097) (lf 17249018097))) (node (node (lf 794657) (lf 1008908577555300368) (lf 794657) (lf 794657)) (node (lf 43435608825863) (lf 9150539933640156676168) (lf 43435608825863) (lf 43435608825863)) (node (lf 1153045214564843680) (lf 765693307761541140) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3260743) (lf 111063291478076) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1171591) (lf 109962102112272) (lf 13959528528) (lf 1171591)) (node (lf 3020201997) (lf 8855392004271011168284) (lf 3020201997) (lf 3020201997)) (node (lf 1712209) (lf 11140849702) (lf 1712209) (lf 1712209)) (node (lf 7584194665) (lf 7305793448880598712356) (lf 7584194665) (lf 7584194665))) (node (node (lf 14161207443) (lf 900827140072210486) (lf 14161207443) (lf 14161207443)) (node (lf 4093943829) (lf 9150566937645734903848) (lf 4093943829) (lf 4093943829)) (node (lf 121510330785989) (lf 14967079004) (lf 121510330785989) (lf 121510330785989)) (node (lf 14020102025499227553852) (lf 990883184466690086) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 121506572230805) (lf 783718697226534928) (lf 121506572230805) (lf 121506572230805)) (node (lf 4094124061) (lf 9150485876150976970798) (lf 4094124061) (lf 4094124061)) (node (lf 6241869853) (lf 7453367388276404027404) (lf 6241869853) (lf 6241869853)) (node (lf 3473693) (lf 7674737348549831868472) (lf 3473693) (lf 3473693))) (node (node (lf 125905692598437) (lf 1080977167783411728) (lf 125905692598437) (lf 125905692598437)) (node (lf 48933703852103) (lf 8855392031758801862734) (lf 48933703852103) (lf 48933703852103)) (node (lf 1925315) (lf 8117450179329202356244) (lf 1925315) (lf 1925315)) (node (lf 3359063) (lf 7674737355146901635140) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1138699) (lf 138551552344080) (lf 1138699) (lf 1138699)) (node (lf 103365704237196) (lf 7895981175048344272936) (lf 103365704237196) (lf 103365704237196)) (node (lf 7583965201) (lf 882810542673657912) (lf 7583965201) (lf 7583965201)) (node (lf 16309182643) (lf 909817291930681380) (lf 16309182643) (lf 16309182643))) (node (node (lf 954848892909928580) (lf 1008916280780783688) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 135802102669491) (lf 9150368781461153497132) (lf 135802102669491) (lf 135802102669491)) (node (lf 135804116164807) (lf 666609716570521612) (lf 135804116164807) (lf 135804116164807)) (node (lf 1007735) (lf 107763548586026) (lf 1007735) (lf 1007735))) (node (node (lf 8117414157133615939724) (lf 954857684640038928) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 103916332482716) (lf 8265123225404600696878) (lf 103916332482716) (lf 103916332482716)) (node (lf 121510733455517) (lf 909804097522712588) (lf 121510733455517) (lf 121510733455517)) (node (lf 3309863) (lf 8117513249515194957880) (lf 3309863) (lf 3309863))) (node (node (lf 127005875364007) (lf 1117012562409111568) (lf 127005875364007) (lf 127005875364007)) (node (lf 6107553867) (lf 9298276022413756923988) (lf 6107553867) (lf 6107553867)) (node (lf 7047274535) (lf 8117513229723985657876) (lf 7047274535) (lf 7047274535)) (node (lf 3440993) (lf 114362363281476) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 1204359) (lf 3408249) (lf 114362497499206) (lf 1204359)) (node (lf 12416524453) (lf 6715389547731715719196) (lf 12416524453) (lf 12416524453)) (node (lf 5436383245) (lf 12818939916) (lf 5436383245) (lf 5436383245)) (node (lf 7315742763) (lf 91270471270436) (lf 7315742763) (lf 7315742763))) (node (node (lf 85771370446980) (lf 1008913530189774888) (lf 85771370446980) (lf 85771370446980)) (node (lf 368681) (lf 8855256902879259574312) (lf 368681) (lf 368681)) (node (lf 133605092925651) (lf 13288333382) (lf 133605092925651) (lf 133605092925651)) (node (lf 13872528070710259417144) (lf 97867675353126) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 101165808402580) (lf 1008923977362178134) (lf 101165808402580) (lf 101165808402580)) (node (lf 136901614297257) (lf 8265105209906579554348) (lf 136901614297257) (lf 136901614297257)) (node (lf 1794139) (lf 747674511205515276) (lf 1794139) (lf 1794139)) (node (lf 8658067577) (lf 8117459203021131530290) (lf 8658067577) (lf 8658067577))) (node (node (lf 1826971) (lf 927841584031383568) (lf 1826971) (lf 1826971)) (node (lf 5704851525) (lf 9298059835337991585850) (lf 5704851525) (lf 5704851525)) (node (lf 1843297) (lf 7231862348601457147924) (lf 1843297) (lf 1843297)) (node (lf 3375425) (lf 7453376421863937851452) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1155205) (lf 3473791) (lf 990902975944425546) (lf 1155205)) (node (lf 1417261) (lf 7896026204447548293148) (lf 1417261) (lf 1417261)) (node (lf 131405666967755) (lf 882810541331480612) (lf 131405666967755) (lf 131405666967755)) (node (lf 16175194319) (lf 7674674287159932289060) (lf 16175194319) (lf 16175194319))) (node (node (lf 5435957261) (lf 819750800632234030) (lf 5435957261) (lf 5435957261)) (node (lf 1089971177395601554) (lf 9150512894450206359592) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 48933972369477) (lf 14093639762) (lf 48933972369477) (lf 48933972369477)) (node (lf 8255135803) (lf 107763280150566) (lf 8255135803) (lf 8255135803))) (node (node (lf 33537050976269) (lf 774704900767711248) (lf 33537050976269) (lf 33537050976269)) (node (lf 102816351084699) (lf 9297978763947629002798) (lf 102816351084699) (lf 102816351084699)) (node (lf 9224371956933029675162) (lf 101164465455116) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3187075) (lf 846777892263657528) (lf 3187075) (lf 3187075))) (node (node (lf 303139) (lf 927851479636181008) (lf 303139) (lf 303139)) (node (lf 118211393167559) (lf 9150548940839411433544) (lf 118211393167559) (lf 118211393167559)) (node (lf 942183) (lf 801722103438393364) (lf 942183) (lf 942183)) (node (lf 3375437) (lf 114361826410556) (lf 3375437) (lf 3375437)))) (node (node (node (lf 11208351879) (lf 116559171977232) (lf 115455969525842) (lf 11208351879)) (node (lf 7315234829) (lf 9298140883638609985564) (lf 7315234829) (lf 7315234829)) (node (lf 5436465169) (lf 122606955724842) (lf 5436465169) (lf 5436465169)) (node (lf 140753663541456) (lf 882795692824231972) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 7748434236364146507923) (lf 1080963977066709046) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1387139474911428628) (lf 9298167911833444024360) (lf 1387139474911428628) (lf 1387139474911428628)) (node (lf 120960574963908) (lf 852063) (lf 120960574963908) (lf 120960574963908)) (node (lf 14020102025498287898684) (lf 11140956198) (lf 14020102025498287898684) (lf 14020102025498287898684))) (node (node (lf 88521223348365) (lf 927833887449874448) (lf 88521223348365) (lf 88521223348365)) (node (lf 68723570860061) (lf 8265069182209072152622) (lf 68723570860061) (lf 68723570860061)) (node (lf 53332555767837) (lf 882782499758440460) (lf 53332555767837) (lf 53332555767837)) (node (lf 3408159) (lf 108863999754296) (lf 3408159) (lf 3408159))) (node (node (lf 1026913085091496068) (lf 981901273039798288) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 57729796874309) (lf 9150593980134220103758) (lf 57729796874309) (lf 57729796874309)) (node (lf 8929278100447367282850) (lf 891794095985967124) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3490135) (lf 108864805060676) (lf 3490135) (lf 3490135)))) (node (node (node (lf 10403029131) (lf 900827138327379996) (lf 10403029131) (lf 10403029131)) (node (lf 3154468903) (lf 9150359772062875484200) (lf 3154468903) (lf 3154468903)) (node (lf 62128917192721) (lf 990896933999181884) (lf 62128917192721) (lf 62128917192721)) (node (lf 8121147479) (lf 936838889694953508) (lf 8121147479) (lf 8121147479))) (node (node (lf 1237139) (lf 1135017070347386952) (lf 1237139) (lf 1237139)) (node (lf 7010591510958326464662) (lf 9150404810258172526636) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1108007568553951382) (lf 6125057699778824273932) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2105591) (lf 936842188229836842) (lf 2105591) (lf 2105591))) (node (node (lf 270359) (lf 1080958476085461008) (lf 270359) (lf 270359)) (node (lf 1135011022429847708) (lf 9298167915131978907694) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 139103322218653) (lf 8117504218126684389388) (lf 139103322218653) (lf 139103322218653)) (node (lf 3244337) (lf 101162318233656) (lf 3244337) (lf 3244337))) (node (node (lf 8486322021408760414342) (lf 1135030259721961488) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 981897982089117834) (lf 8855446079352376918102) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16577781959) (lf 81370840498196) (lf 16577781959) (lf 16577781959)) (node (lf 3539297) (lf 990899676335767620) (lf 3539297) (lf 3539297)))))) (node (node (node (node (node (lf 90117) (lf 3211625) (lf 990899677409542212) (lf 90117)) (node (lf 57727112241189) (lf 6420223628153316507676) (lf 57727112241189) (lf 57727112241189)) (node (lf 6241787979) (lf 9298239996915272777818) (lf 6241787979) (lf 6241787979)) (node (lf 66528037642313) (lf 81371109064724) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 11476885643) (lf 981874339434151964) (lf 11476885643) (lf 11476885643)) (node (lf 131403384938639) (lf 7822203205952626606120) (lf 131403384938639) (lf 131403384938639)) (node (lf 123159329751240) (lf 1004413780731969604) (lf 123159329751240) (lf 123159329751240)) (node (lf 16712130775) (lf 115459727441956) (lf 16712130775) (lf 16712130775))) (node (node (lf 14429642899) (lf 1080977171206242382) (lf 14429642899) (lf 14429642899)) (node (lf 1515577) (lf 7896107278036934131756) (lf 1515577) (lf 1515577)) (node (lf 66526426882133) (lf 7305649320498383061004) (lf 66526426882133) (lf 66526426882133)) (node (lf 2056431) (lf 11409391658) (lf 2056431) (lf 2056431))) (node (node (lf 188431) (lf 900815587817930768) (lf 188431) (lf 188431)) (node (lf 499769) (lf 7822320307239519846454) (lf 499769) (lf 499769)) (node (lf 1135030266232520860) (lf 115458116829196) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 3359031) (lf 101162318364728) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1597579) (lf 3539321) (lf 936859779073704010) (lf 1597579)) (node (lf 102816082665643) (lf 7895981168451274506268) (lf 102816082665643) (lf 102816082665643)) (node (lf 6241689613) (lf 1004413777510744084) (lf 6241689613) (lf 6241689613)) (node (lf 16846250155) (lf 765702102512386084) (lf 16846250155) (lf 16846250155))) (node (node (lf 1171471) (lf 900814494413422636) (lf 1171471) (lf 1171471)) (node (lf 7583637521) (lf 8855274917277769089064) (lf 7583637521) (lf 7583637521)) (node (lf 133605361377491) (lf 111063493050442) (lf 133605361377491) (lf 133605361377491)) (node (lf 17181909238) (lf 8117396146029278461990) (lf 17181909238) (lf 17181909238))) (node (node (lf 10537361555) (lf 1008926176385433690) (lf 10537361555) (lf 10537361555)) (node (lf 32439015923739) (lf 8855446056262632734764) (lf 32439015923739) (lf 32439015923739)) (node (lf 104575551798932480008470554) (lf 765688909715030028) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 1056889) (lf 8117513246216660074546) (lf 1056889) (lf 1056889))) (node (node (lf 8191210140627507527822) (lf 1080963973643681808) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 954873085387358340) (lf 9298140900131284402234) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 106390194929471083827036192) (lf 738671709728833556) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 3547567) (lf 108864268189756) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11074117765) (lf 92369915805712) (lf 114356189331536) (lf 11074117765)) (node (lf 33538124898341) (lf 9297996768450533867548) (lf 33538124898341) (lf 33538124898341)) (node (lf 113813078204559) (lf 105014367191076) (lf 113813078204559) (lf 113813078204559)) (node (lf 16040911023) (lf 101166076067876) (lf 16040911023) (lf 16040911023))) (node (node (lf 5570207763) (lf 963877534318641198) (lf 5570207763) (lf 5570207763)) (node (lf 3825623061) (lf 9298113868637915480104) (lf 3825623061) (lf 3825623061)) (node (lf 51133264076869) (lf 778328) (lf 51133264076869) (lf 51133264076869)) (node (lf 16846315739) (lf 936839987864404006) (lf 16846315739) (lf 16846315739))) (node (node (lf 85837127537679366701088780) (lf 927827290380009488) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 9224227824150620029098) (lf 9150422825756193669166) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 6510321755) (lf 7748479264659274694668) (lf 6510321755) (lf 6510321755)) (node (lf 3457297) (lf 7748515317645549535288) (lf 3457297) (lf 3457297))) (node (node (lf 1368227) (lf 1080973869248479248) (lf 1368227) (lf 1368227)) (node (lf 8486430125394151096454) (lf 8855446071655795523656) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1876163) (lf 7748479269057321205780) (lf 1876163) (lf 1876163)) (node (lf 3490127) (lf 12617187388) (lf 3490127) (lf 3490127)))) (node (node (node (lf 1384583) (lf 119859854393360) (lf 7248609368) (lf 1384583)) (node (lf 103915460059301) (lf 9298275991627431346204) (lf 103915460059301) (lf 103915460059301)) (node (lf 53331750412305) (lf 860290894866645042) (lf 53331750412305) (lf 53331750412305)) (node (lf 17181843664) (lf 891802892078989348) (lf 17181843664) (lf 17181843664))) (node (node (lf 10182981046450943836164) (lf 1080966176089964602) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 65424633258023) (lf 6862972516317008347180) (lf 65424633258023) (lf 65424633258023)) (node (lf 120960574849172) (lf 6124985642184786214924) (lf 120960574849172) (lf 120960574849172)) (node (lf 1153060609606779068) (lf 7674692304856976687146) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 103914386137229) (lf 1080956277062172688) (lf 103914386137229) (lf 103914386137229)) (node (lf 8389107757) (lf 8855392014166615818286) (lf 8389107757) (lf 8389107757)) (node (lf 6241820701) (lf 891789699013197836) (lf 6241820701) (lf 6241820701)) (node (lf 3195173) (lf 111063023042616) (lf 3195173) (lf 3195173))) (node (node (lf 88859811120682653817520134) (lf 981902372551442448) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12101532535098593321028) (lf 9298122900026426048596) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 7315693637) (lf 909808494495481876) (lf 7315693637) (lf 7315693637)) (node (lf 3359067) (lf 909834883848290372) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244397) (lf 13154222148) (lf 77978150488493595035746308)) (node (lf 3825541157) (lf 7822176177757792567324) (lf 3825541157) (lf 3825541157)) (node (lf 7315480645) (lf 9298276029010826690656) (lf 7315480645) (lf 7315480645)) (node (lf 108807751488355205487820872) (lf 6936723459416915230756) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 1155085) (lf 1116982328255512604) (lf 1155085) (lf 1155085)) (node (lf 1071961176664227982) (lf 8855220874082240544808) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 131956429430984) (lf 122608700719172) (lf 131956429430984) (lf 131956429430984)) (node (lf 16577781975) (lf 990882084955062308) (lf 16577781975) (lf 16577781975))) (node (node (lf 1237141) (lf 981901280086278228) (lf 1237141) (lf 1237141)) (node (lf 3825655849) (lf 9150485875051465343020) (lf 3825655849) (lf 3825655849)) (node (lf 53332287332425) (lf 738667310608580620) (lf 53332287332425) (lf 53332287332425)) (node (lf 2023647) (lf 828760193877082162) (lf 2023647) (lf 2023647))) (node (node (lf 1319063) (lf 981880382318559248) (lf 1319063) (lf 1319063)) (node (lf 614467) (lf 8855392018564662329398) (lf 614467) (lf 614467)) (node (lf 778331) (lf 9395961868) (lf 778331) (lf 778331)) (node (lf 3522871) (lf 7453367414664683094076) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1089541) (lf 3391869) (lf 114362765934666) (lf 1089541)) (node (lf 102816082649227) (lf 9150359765465805717532) (lf 102816082649227) (lf 102816082649227)) (node (lf 1695823) (lf 122605479493652) (lf 1695823) (lf 1695823)) (node (lf 8389500973) (lf 7748434241857140441124) (lf 8389500973) (lf 8389500973))) (node (node (lf 11745222795) (lf 1008900885470511148) (lf 11745222795) (lf 11745222795)) (node (lf 3959873587) (lf 8265042157312772997160) (lf 3959873587) (lf 3959873587)) (node (lf 8929206034056162730178) (lf 14966931530) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 140754200477880) (lf 846767996390572070) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 12550627475) (lf 1135026965952036954) (lf 12550627475) (lf 12550627475)) (node (lf 11585104750433446281242) (lf 9298239971626505338924) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 138003542139091) (lf 7231952416195958210572) (lf 138003542139091) (lf 138003542139091)) (node (lf 17249050873) (lf 97863783481394) (lf 17249050873) (lf 17249050873))) (node (node (lf 6509830173) (lf 927843783054671888) (lf 6509830173) (lf 6509830173)) (node (lf 1630279) (lf 7896161336625625464904) (lf 1630279) (lf 1630279)) (node (lf 1013431976714698912) (lf 7231871355800711905300) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3293509) (lf 8117477222917199183932) (lf 3293509) (lf 3293509)))) (node (node (node (lf 13221798021) (lf 107214061027344) (lf 120960238452816) (lf 13221798021)) (node (lf 59927477723179) (lf 9150485866255372320796) (lf 59927477723179) (lf 59927477723179)) (node (lf 8781650092566125297806) (lf 14966620196) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 62129856946281) (lf 846766896878944292) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 12013707411) (lf 1080959579020197934) (lf 12013707411) (lf 12013707411)) (node (lf 4094107685) (lf 9298122875837170237480) (lf 4094107685) (lf 4094107685)) (node (lf 12544200349672429731860) (lf 122610311331932) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 9298289549712696230074) (lf 91266445148198) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 85837127663781805736230924) (lf 1116978477548142608) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1548349) (lf 8043681231726390607918) (lf 1548349) (lf 1548349)) (node (lf 68725718605909) (lf 846753703007846412) (lf 68725718605909) (lf 68725718605909)) (node (lf 3375389) (lf 882806689282687032) (lf 3375389) (lf 3375389))) (node (node (lf 3020234789) (lf 963883575726948368) (lf 3020234789) (lf 3020234789)) (node (lf 44535120453701) (lf 9298239987019668127816) (lf 44535120453701) (lf 44535120453701)) (node (lf 1892547) (lf 7453367392674450538516) (lf 1892547) (lf 1892547)) (node (lf 3293523) (lf 12617318460) (lf 3293523) (lf 3293523)))) (node (node (node (lf 13490266245) (lf 131954482479120) (lf 14764802140) (lf 13490266245)) (node (lf 846771849111306380) (lf 7379472340983537303592) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 5436416017) (lf 12819251250) (lf 5436416017) (lf 5436416017)) (node (lf 16577880243) (lf 108862657576996) (lf 16577880243) (lf 16577880243))) (node (node (lf 10537312389) (lf 963880284506996808) (lf 10537312389) (lf 10537312389)) (node (lf 11437512781245968597014) (lf 7895990184446622285868) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 48934106488855) (lf 7453151215494289850380) (lf 48934106488855) (lf 48934106488855)) (node (lf 1056891) (lf 7674728333653995716650) (lf 1056891) (lf 1056891))) (node (node (lf 6936696433977169445004) (lf 819749693805658128) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 139100906021037) (lf 8855401021365870575662) (lf 139100906021037) (lf 139100906021037)) (node (lf 139103322218715) (lf 7748542315054057996300) (lf 139103322218715) (lf 139103322218715)) (node (lf 3326245) (lf 936849884811231288) (lf 3326245) (lf 3326245))) (node (node (lf 100616656707719) (lf 1135024762163740688) (lf 100616656707719) (lf 100616656707719)) (node (lf 14027399365) (lf 9298167936022699835476) (lf 14027399365) (lf 14027399365)) (node (lf 15369535652) (lf 936830093333495828) (lf 15369535652) (lf 15369535652)) (node (lf 3318163) (lf 8117504248913009967172) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1335429) (lf 3506545) (lf 936857580050448454) (lf 1335429)) (node (lf 101716168335525) (lf 9150341751067296202780) (lf 101716168335525) (lf 101716168335525)) (node (lf 7315480589) (lf 105012756545548) (lf 7315480589) (lf 7315480589)) (node (lf 108807751488355205487591464) (lf 8117315080136474017828) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 95118293049483) (lf 900827139132686376) (lf 95118293049483) (lf 95118293049483)) (node (lf 385041) (lf 7822239234749645635624) (lf 385041) (lf 385041)) (node (lf 102158438002440724053245970) (lf 108864469663814) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 2039929) (lf 11006705700) (lf 2039929) (lf 2039929))) (node (node (lf 12416458901) (lf 1135023667417153620) (lf 12416458901) (lf 12416458901)) (node (lf 8120639529) (lf 8265096202707324796972) (lf 8120639529) (lf 8120639529)) (node (lf 103972048137830297584173128) (lf 6789149493632830849036) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 1827007) (lf 103366038880306) (lf 1827007) (lf 1827007))) (node (node (lf 1269911) (lf 1135002771930857488) (lf 1269911) (lf 1269911)) (node (lf 1663171) (lf 7822320309438543102010) (lf 1663171) (lf 1663171)) (node (lf 1827035) (lf 76973062553612) (lf 1827035) (lf 1827035)) (node (lf 3506491) (lf 882808888037507132) (lf 3506491) (lf 3506491)))) (node (node (node (lf 2483200005) (lf 3383707) (lf 990902974870650954) (lf 2483200005)) (node (lf 8633859947400709554314) (lf 7895990175650529263644) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 100949364644900102929465358) (lf 860280998322323492) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7449731119) (lf 7231952429390097743908) (lf 7449731119) (lf 7449731119))) (node (node (lf 13892968591) (lf 1116987276527599660) (lf 13892968591) (lf 13892968591)) (node (lf 133603213598867) (lf 8043708250025619996712) (lf 133603213598867) (lf 133603213598867)) (node (lf 8929206034056095482002) (lf 14966980688) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8389615723) (lf 7674728331454972461094) (lf 8389615723) (lf 8389615723))) (node (node (lf 14698373275) (lf 1135030264486920288) (lf 14698373275) (lf 14698373275)) (node (lf 138001394393267) (lf 8264961095818015064110) (lf 138001394393267) (lf 138001394393267)) (node (lf 120410684874907) (lf 8117396131735627300876) (lf 120410684874907) (lf 120410684874907)) (node (lf 17249018081) (lf 7453331383668640809016) (lf 17249018081) (lf 17249018081))) (node (node (lf 1319069) (lf 1080966172666970128) (lf 1319069) (lf 1319069)) (node (lf 98531217821735768226848834) (lf 9298113886230101524552) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 843877) (lf 93468420816916) (lf 843877) (lf 843877)) (node (lf 3293511) (lf 8117504244514963456060) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1237127) (lf 109964249595920) (lf 115455969394770) (lf 1237127)) (node (lf 7315234853) (lf 8043744272225569259548) (lf 7315234853) (lf 7315234853)) (node (lf 5436465225) (lf 14966636582) (lf 5436465225) (lf 5436465225)) (node (lf 7584194641) (lf 7453367401470543560740) (lf 7584194641) (lf 7584194641))) (node (node (lf 12013756563) (lf 954870335600754742) (lf 12013756563) (lf 12013756563)) (node (lf 11363464596172407341076) (lf 9298140890235679752232) (lf 11363464596172407341076) (lf 11363464596172407341076)) (node (lf 121510330785941) (lf 12818677864) (lf 121510330785941) (lf 121510330785941)) (node (lf 14020102025499227422780) (lf 990883184735125542) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 103914386186381) (lf 819747494782369808) (lf 103914386186381) (lf 103914386186381)) (node (lf 8389107771) (lf 9298059828740921819182) (lf 8389107771) (lf 8389107771)) (node (lf 68725718605853) (lf 7674728317161321299980) (lf 68725718605853) (lf 68725718605853)) (node (lf 3490077) (lf 891813887195267128) (lf 3490077) (lf 3490077))) (node (node (lf 125905692565637) (lf 1117005965339246608) (lf 125905692565637) (lf 125905692565637)) (node (lf 57729796874311) (lf 8265105228598277226574) (lf 57729796874311) (lf 57729796874311)) (node (lf 1925283) (lf 882786897804951572) (lf 1925283) (lf 1925283)) (node (lf 3408215) (lf 891820484265033796) (lf 3408215) (lf 3408215)))) (node (node (node (lf 2885787659) (lf 837759151358033948) (lf 2885787659) (lf 2885787659)) (node (lf 846771849111306380) (lf 8043555127638289121320) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 62128917192777) (lf 105015709368376) (lf 62128917192777) (lf 62128917192777)) (node (lf 1126035163082014898) (lf 111061680865316) (lf 1126035163082014898) (lf 1126035163082014898))) (node (node (lf 1237015) (lf 1080973874818842696) (lf 1237015) (lf 1237015)) (node (lf 101717107859607) (lf 9297942734051098345516) (lf 101717107859607) (lf 101717107859607)) (node (lf 135804116066455) (lf 666609717644263436) (lf 135804116066455) (lf 135804116066455)) (node (lf 1007727) (lf 7674737340853250474026) (lf 1007727) (lf 1007727))) (node (node (lf 8117414155484147122316) (lf 963864884028997648) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 138551150198956) (lf 8855419035764380090414) (lf 138551150198956) (lf 138551150198956)) (node (lf 139103053766813) (lf 909804097791148044) (lf 139103053766813) (lf 139103053766813)) (node (lf 3162411) (lf 945857084065988664) (lf 3162411) (lf 3162411))) (node (node (lf 6715398561535624495238) (lf 1135026961187029008) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 129207314800843) (lf 8265123247394833252438) (lf 129207314800843) (lf 129207314800843)) (node (lf 6912794663) (lf 945837292856688660) (lf 6912794663) (lf 6912794663)) (node (lf 3473761) (lf 8117513256112264724548) (lf 3473761) (lf 3473761))))) (node (node (node (node (lf 1335431) (lf 3424633) (lf 108858631192646) (lf 1335431)) (node (lf 101166412513444) (lf 6862963500321660567580) (lf 101166412513444) (lf 101166412513444)) (node (lf 7315628113) (lf 9396019212) (lf 7315628113) (lf 7315628113)) (node (lf 7181262891) (lf 6789167521225479897124) (lf 7181262891) (lf 7181262891))) (node (node (lf 94567463469188) (lf 1080956280485314600) (lf 94567463469188) (lf 94567463469188)) (node (lf 368657) (lf 9150404808059149271080) (lf 368657) (lf 368657)) (node (lf 118211795902611) (lf 14966898758) (lf 118211795902611) (lf 118211795902611)) (node (lf 13872528070710259286072) (lf 6936804525309719674918) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 1269787) (lf 1080981569252753494) (lf 1269787) (lf 1269787)) (node (lf 16711622839) (lf 8855401020266358947884) (lf 16711622839) (lf 16711622839)) (node (lf 51133398278219) (lf 91268860657676) (lf 51133398278219) (lf 51133398278219)) (node (lf 8658067553) (lf 108863597101106) (lf 8658067553) (lf 8658067553))) (node (node (lf 1237135) (lf 954863182198259728) (lf 1237135) (lf 1237135)) (node (lf 97926681115941660810297348) (lf 8855392020763685584954) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 106390194929471084095537232) (lf 7305649324896429572116) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 3408193) (lf 7748524327043827548220) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1220741) (lf 3506559) (lf 120959835799626) (lf 1220741)) (node (lf 3020251173) (lf 9150404801462079504412) (lf 3020251173) (lf 3020251173)) (node (lf 114912858300559) (lf 909832139095752740) (lf 114912858300559) (lf 114912858300559)) (node (lf 16175194287) (lf 828752497295687716) (lf 16175194287) (lf 16175194287))) (node (node (lf 5436088337) (lf 837765199141748782) (lf 5436088337) (lf 5436088337)) (node (lf 1089973376418857106) (lf 7896161319033439420456) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 48933972369429) (lf 14966997074) (lf 48933972369429) (lf 48933972369429)) (node (lf 16980599027) (lf 7674737338654227218470) (lf 16980599027) (lf 16980599027))) (node (node (lf 51129237020685) (lf 783712100156669968) (lf 51129237020685) (lf 51129237020685)) (node (lf 138001260109995) (lf 7379535394676855488558) (lf 138001260109995) (lf 138001260109995)) (node (lf 9224371956933029609626) (lf 7231970430594467725324) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3195139) (lf 103366441533496) (lf 3195139) (lf 3195139))) (node (node (lf 319523) (lf 954873077803057168) (lf 319523) (lf 319523)) (node (lf 127008023060679) (lf 9298122893429356281928) (lf 127008023060679) (lf 127008023060679)) (node (lf 106994141370981130044981282) (lf 97866467393556) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3359055) (lf 115461338054716) (lf 3359055) (lf 3359055)))) (node (node (node (lf 13355835527) (lf 116561319460880) (lf 14093713490) (lf 13355835527)) (node (lf 33538124849165) (lf 9150593952646429409308) (lf 33538124849165) (lf 33538124849165)) (node (lf 53331750412361) (lf 105014769811498) (lf 53331750412361) (lf 53331750412361)) (node (lf 17181843694) (lf 8117450188125295378468) (lf 17181843694) (lf 17181843694))) (node (node (lf 1220629) (lf 900827140340645946) (lf 1220629) (lf 1220629)) (node (lf 1387141674337337364) (lf 9150666016837537234984) (lf 1387141674337337364) (lf 1387141674337337364)) (node (lf 990909030104334484) (lf 1564780) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 139105067049149) (lf 97867943788586) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 121506840682645) (lf 954855485616750608) (lf 121506840682645) (lf 121506840682645)) (node (lf 499757) (lf 9150512897748741242926) (lf 499757) (lf 499757)) (node (lf 8389402717) (lf 882782500026875916) (lf 8389402717) (lf 8389402717)) (node (lf 3440927) (lf 7674755362948341383224) (lf 3440927) (lf 3440927))) (node (node (lf 1026915284114751620) (lf 1008922871206674448) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 57730333745221) (lf 9150666037728258162766) (lf 57730333745221) (lf 57730333745221)) (node (lf 1876069) (lf 8117459186528457113620) (lf 1876069) (lf 1876069)) (node (lf 3539287) (lf 7674755369545411149892) (lf 3539287) (lf 3539287)))) (node (node (node (lf 11476770955) (lf 927831143905607708) (lf 11476770955) (lf 11476770955)) (node (lf 7449468967) (lf 9297933724652820332584) (lf 7449468967) (lf 7449468967)) (node (lf 123709085573321) (lf 105015977771068) (lf 123709085573321) (lf 123709085573321)) (node (lf 8121147447) (lf 114360215797796) (lf 8121147447) (lf 8121147447))) (node (node (lf 1237127) (lf 954876383787122766) (lf 1237127) (lf 1237127)) (node (lf 9076653869361651925158) (lf 8855274919476792344620) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1108007568553853078) (lf 6272631652368769122316) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2105583) (lf 114360618450986) (lf 2105583) (lf 2105583))) (node (node (lf 270351) (lf 1116987273641295888) (lf 270351) (lf 270351)) (node (lf 138551150084252) (lf 9150666020136072118318) (lf 138551150084252) (lf 138551150084252)) (node (lf 139103053717661) (lf 936825695286984716) (lf 139103053717661) (lf 139103053717661)) (node (lf 3375413) (lf 12348751928) (lf 3375413) (lf 3375413))) (node (node (lf 8486322024707295297670) (lf 1117024657037197328) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1053955576127045770) (lf 9150593984532266614870) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16577781927) (lf 81371108933652) (lf 16577781927) (lf 16577781927)) (node (lf 3162467) (lf 107759119564868) (lf 3162467) (lf 3162467)))))) (node (node (node (node (node (lf 286725) (lf 3260777) (lf 120959433146436) (lf 286725)) (node (lf 3825541159) (lf 6715371533333206204444) (lf 3825541159) (lf 3825541159)) (node (lf 7315529803) (lf 9298276025712291807322) (lf 7315529803) (lf 7315529803)) (node (lf 66528037642281) (lf 9932963860) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 13624369291) (lf 981891931620196380) (lf 13624369291) (lf 13624369291)) (node (lf 855780147877691534) (lf 7895990182247599030312) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 131955422773448) (lf 122608700555332) (lf 131955422773448) (lf 131955422773448)) (node (lf 16712130743) (lf 90166933520420) (lf 16712130743) (lf 16712130743))) (node (node (lf 12282159239) (lf 1080977173353726030) (lf 12282159239) (lf 12282159239)) (node (lf 466999) (lf 8043681230626878980140) (lf 466999) (lf 466999)) (node (lf 53332287348809) (lf 7453223273088327909388) (lf 53332287348809) (lf 53332287348809)) (node (lf 2056415) (lf 6936804531906789441586) (lf 2056415) (lf 2056415))) (node (node (lf 778263) (lf 927837185984806928) (lf 778263) (lf 778263)) (node (lf 1441222253529727008) (lf 8265042165009354391606) (lf 1441222253529727008) (lf 1441222253529727008)) (node (lf 1135028616763703452) (lf 990868890010189836) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 3408183) (lf 12348883000) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1335443) (lf 3187075) (lf 8117504252211544850506) (lf 1335443)) (node (lf 96218878664843) (lf 8043555121041219354652) (lf 96218878664843) (lf 96218878664843)) (node (lf 7315431437) (lf 1004417076045676564) (lf 7315431437) (lf 7315431437)) (node (lf 15772246187) (lf 765702103586127908) (lf 15772246187) (lf 15772246187))) (node (node (lf 3154255887) (lf 900827139401121836) (lf 3154255887) (lf 3154255887)) (node (lf 925713) (lf 9150422822457658785832) (lf 925713) (lf 925713)) (node (lf 120410953375891) (lf 122609103339594) (lf 120410953375891) (lf 120410953375891)) (node (lf 140754200477880) (lf 828753597881057318) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 10537361547) (lf 1080983768276009050) (lf 10537361547) (lf 10537361547)) (node (lf 67623924949035) (lf 9150593961442522431532) (lf 67623924949035) (lf 67623924949035)) (node (lf 104576584825608357357961242) (lf 801717706734059532) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8657969249) (lf 115460666966066) (lf 8657969249) (lf 8657969249))) (node (node (lf 1318945) (lf 1116992771199516688) (lf 1318945) (lf 1318945)) (node (lf 1026930679425286276) (lf 9298167921729048674362) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 141302345474257) (lf 738671709997269012) (lf 141302345474257) (lf 141302345474257)) (node (lf 3178821) (lf 7674755365147364638780) (lf 3178821) (lf 3178821)))) (node (node (node (lf 13221601413) (lf 94568939094032) (lf 114356457766992) (lf 13221601413)) (node (lf 24741897609229) (lf 7896107269240841109532) (lf 24741897609229) (lf 24741897609229)) (node (lf 131405532717199) (lf 122606553235492) (lf 131405532717199) (lf 131405532717199)) (node (lf 16040714415) (lf 7453331372673524531236) (lf 16040714415) (lf 16040714415))) (node (node (lf 5570453523) (lf 981880387217866798) (lf 5570453523) (lf 5570453523)) (node (lf 4094058533) (lf 8265105207707556298792) (lf 4094058533) (lf 4094058533)) (node (lf 51133264076821) (lf 1826904) (lf 51133264076821) (lf 51133264076821)) (node (lf 16846315707) (lf 936839988938145830) (lf 16846315707) (lf 16846315707))) (node (node (lf 85837127663781805736280084) (lf 963856087935844368) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 9224227824150620029082) (lf 7600959373956556062766) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 68725987057755) (lf 846753701665669132) (lf 68725987057755) (lf 68725987057755)) (node (lf 3490065) (lf 882806687940509752) (lf 3490065) (lf 3490065))) (node (node (lf 1400995) (lf 1117002666804314128) (lf 1400995) (lf 1400995)) (node (lf 8486466154191170060422) (lf 9150593976835685220424) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1876131) (lf 846758099712180244) (lf 1876131) (lf 1876131)) (node (lf 3539279) (lf 990895279363031100) (lf 3539279) (lf 3539279)))) (node (node (node (lf 1646727) (lf 123156241842192) (lf 852056) (lf 1646727)) (node (lf 95119232770189) (lf 6420241649148895789096) (lf 95119232770189) (lf 95119232770189)) (node (lf 62127843434513) (lf 846774592856358962) (lf 62127843434513) (lf 62127843434513)) (node (lf 1990771) (lf 8117459195324550135844) (lf 1990771) (lf 1990771))) (node (node (lf 10537312403) (lf 927851485340483656) (lf 10537312403) (lf 10537312403)) (node (lf 11437233557518980268054) (lf 7379481350381815316524) (lf 11437233557518980268054) (lf 11437233557518980268054)) (node (lf 1761367) (lf 6567707499954620760076) (lf 1761367) (lf 1761367)) (node (lf 1153060609606779068) (lf 846770195682263082) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 121506572181645) (lf 1116985074618007568) (lf 121506572181645) (lf 121506572181645)) (node (lf 8389107741) (lf 9150539919346505515054) (lf 8389107741) (lf 8389107741)) (node (lf 68725718556701) (lf 891789699281633292) (lf 68725718556701) (lf 68725718556701)) (node (lf 3227941) (lf 7748569360841078079544) (lf 3227941) (lf 3227941))) (node (node (lf 100617059377319) (lf 1008923970718318608) (lf 100617059377319) (lf 100617059377319)) (node (lf 114912455614661) (lf 8855419056655101018196) (lf 114912455614661) (lf 114912455614661)) (node (lf 7315693605) (lf 8117477200926966628372) (lf 7315693605) (lf 7315693605)) (node (lf 3391835) (lf 909834884116725828) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1106053) (lf 3285391) (lf 909835982286176326) (lf 1106053)) (node (lf 7046766629) (lf 8043537106642709839900) (lf 7046766629) (lf 7046766629)) (node (lf 5033730061) (lf 1004384090159480844) (lf 5033730061) (lf 5033730061)) (node (lf 108807751488355205487820840) (lf 7231871364596804927524) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 1946296333) (lf 1134996726765027356) (lf 1946296333) (lf 1946296333)) (node (lf 8781505959233624260750) (lf 9150368779262130241576) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1728595) (lf 13154902084) (lf 1728595) (lf 1728595)) (node (lf 16577781943) (lf 990882085223497764) (lf 16577781943) (lf 16577781943))) (node (node (lf 12416376981) (lf 1008922877850550356) (lf 12416376981) (lf 12416376981)) (node (lf 8120639543) (lf 9298059827641410191404) (lf 8120639543) (lf 8120639543)) (node (lf 66526963769429) (lf 738667311682322444) (lf 66526963769429) (lf 66526963769429)) (node (lf 2023615) (lf 101167015591986) (lf 2023615) (lf 2023615))) (node (node (lf 1319055) (lf 1008901980485435408) (lf 1319055) (lf 1319055)) (node (lf 680003) (lf 9150539923744552026166) (lf 680003) (lf 680003)) (node (lf 778327) (lf 990868890815528972) (lf 778327) (lf 778327)) (node (lf 3359035) (lf 7674728343549600366652) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1409392645) (lf 3416479) (lf 945866979402203210) (lf 1409392645)) (node (lf 129204361715851) (lf 9297933718055750565916) (lf 129204361715851) (lf 129204361715851)) (node (lf 44535523139655) (lf 12819005460) (lf 44535523139655) (lf 44535523139655)) (node (lf 110016824881924623630630956) (lf 801730899531415588) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 13892706443) (lf 1008913530458210348) (lf 13892706443) (lf 13892706443)) (node (lf 102816619585683) (lf 8855337967672552390696) (lf 102816619585683) (lf 102816619585683)) (node (lf 8043744303020015894674) (lf 122609505992784) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 17181909176) (lf 103365233573926) (lf 17181909176) (lf 17181909176))) (node (node (lf 14698111123) (lf 1080987066810892384) (lf 14698111123) (lf 14698111123)) (node (lf 11585104750433446215706) (lf 9298276000423524368428) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 121510733439131) (lf 7453313345080875483148) (lf 121510733439131) (lf 121510733439131)) (node (lf 17249050865) (lf 11946229810) (lf 17249050865) (lf 17249050865))) (node (node (lf 270353) (lf 954865381221548048) (lf 270353) (lf 270353)) (node (lf 47834058006599) (lf 8265096218100487585864) (lf 47834058006599) (lf 47834058006599)) (node (lf 1153045214564941984) (lf 747678908983590932) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3342661) (lf 909830485801779260) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1105927) (lf 100066497314832) (lf 114356457898064) (lf 1105927)) (node (lf 59926403964941) (lf 9298059818845317169180) (lf 59926403964941) (lf 59926403964941)) (node (lf 8781650092566125265038) (lf 1004417077253636134) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 70926084186217) (lf 846766897147379748) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 14161191059) (lf 1080971124630487086) (lf 14161191059) (lf 14161191059)) (node (lf 4094107669) (lf 8265123222106065813544) (lf 4094107669) (lf 4094107669)) (node (lf 12544200348022960848916) (lf 14765514844) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 2072701) (lf 91266713583654) (lf 2072701) (lf 2072701))) (node (node (lf 86322065875085) (lf 1134992876326060048) (lf 86322065875085) (lf 86322065875085)) (node (lf 499771) (lf 8265042160611307880494) (lf 499771) (lf 499771)) (node (lf 51133398294557) (lf 103363488743436) (lf 51133398294557) (lf 51133398294557)) (node (lf 3391773) (lf 107764488110136) (lf 3391773) (lf 3391773))) (node (node (lf 88255274378863047984037892) (lf 981897974504865808) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 48933166964805) (lf 9298276015816687157320) (lf 48933166964805) (lf 48933166964805)) (node (lf 1892515) (lf 7748515297854340235284) (lf 1892515) (lf 1892515)) (node (lf 3391829) (lf 12617351228) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1646761) (lf 136350381572112) (lf 14764834908) (lf 1646761)) (node (lf 103365704237220) (lf 7600833269868454576168) (lf 103365704237220) (lf 103365704237220)) (node (lf 7584096337) (lf 11946156082) (lf 7584096337) (lf 7584096337)) (node (lf 16846315731) (lf 909817290588504100) (lf 16846315731) (lf 16846315731))) (node (node (lf 14295474325) (lf 981894680869027912) (lf 14295474325) (lf 14295474325)) (node (lf 101717107957927) (lf 8264925065921484406828) (lf 101717107957927) (lf 101717107957927)) (node (lf 103367511432038939215151126) (lf 7674512144379207122956) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1056887) (lf 882798992432857130) (lf 1056887) (lf 1056887))) (node (node (lf 8117288054694580748428) (lf 900814488306286608) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 139100906021021) (lf 9150548926545760272430) (lf 139100906021021) (lf 139100906021021)) (node (lf 123709890977949) (lf 909804096448970764) (lf 123709890977949) (lf 123709890977949)) (node (lf 3162407) (lf 114361557975096) (lf 3162407) (lf 3162407))) (node (node (lf 127005875314855) (lf 1008926169741606928) (lf 127005875314855) (lf 127005875314855)) (node (lf 114362699792580) (lf 9150666041026793046100) (lf 114362699792580) (lf 114362699792580)) (node (lf 1892455) (lf 936830093601931284) (lf 1892455) (lf 1892455)) (node (lf 3375457) (lf 936856481612562500) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1597573) (lf 3252619) (lf 936857581124190278) (lf 1597573)) (node (lf 11342766245) (lf 9297915703657241051164) (lf 11342766245) (lf 11342766245)) (node (lf 6241787973) (lf 122604942589964) (lf 6241787973) (lf 6241787973)) (node (lf 108807751488355205353373736) (lf 747687705076613156) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 95118293049477) (lf 954870334661230632) (lf 95118293049477) (lf 95118293049477)) (node (lf 925743) (lf 7896026211044618059816) (lf 925743) (lf 925743)) (node (lf 102158438020455122562727954) (lf 122608834904134) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 66528440295513) (lf 11006738468) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 1515669) (lf 981902377450422358) (lf 1515669) (lf 1515669)) (node (lf 8120639529) (lf 8855392013067104190508) (lf 8120639529) (lf 8120639529)) (node (lf 12691792317210438565960) (lf 7231871351402665394188) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 9445859000902036996286) (lf 107764085456946) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1269903) (lf 837769590141796368) (lf 1269903) (lf 1269903)) (node (lf 1728707) (lf 8265042167208377647162) (lf 1728707) (lf 1728707)) (node (lf 1827031) (lf 9396092940) (lf 1827031) (lf 1827031)) (node (lf 3522875) (lf 882808888305942588) (lf 3522875) (lf 3522875)))) (node (node (node (lf 4630683653) (lf 3408255) (lf 111057654448202) (lf 4630683653)) (node (lf 8633913990596238000266) (lf 8855220867485170778140) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 100949364644900102929432590) (lf 860285396368900132) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16175194347) (lf 7305739405685070168100) (lf 16175194347) (lf 16175194347))) (node (node (lf 927837190347636870) (lf 1135001675037114412) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 837769598262853778) (lf 8265069178910537269288) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1744981) (lf 122609640210514) (lf 1744981) (lf 1744981)) (node (lf 8389615707) (lf 882796793409601574) (lf 8389615707) (lf 8389615707))) (node (node (lf 8043618171440365453450) (lf 1135043458626453624) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 103916399583387) (lf 8855256906177794457646) (lf 103916399583387) (lf 103916399583387)) (node (lf 9224371956933029675210) (lf 828739304229896204) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 17248952545) (lf 846777890921480248) (lf 17248952545) (lf 17248952545))) (node (node (lf 15100813469) (lf 1116994970222805008) (lf 15100813469) (lf 15100813469)) (node (lf 98531217785703672605851654) (lf 8265105225299742343240) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 876645) (lf 7231925398996240449556) (lf 876645) (lf 876645)) (node (lf 3457353) (lf 936852083566051388) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1368199) (lf 113260637044752) (lf 14093582418) (lf 1368199)) (node (lf 4094009357) (lf 8265105201110486532124) (lf 4094009357) (lf 4094009357)) (node (lf 6510223439) (lf 860285396771553322) (lf 6510223439) (lf 6510223439)) (node (lf 7584161873) (lf 7674728330355460833316) (lf 7584161873) (lf 7584161873))) (node (node (lf 14161240211) (lf 963877534855512118) (lf 14161240211) (lf 14161240211)) (node (lf 1387141674337452068) (lf 8855446054063609479208) (lf 1387141674337452068) (lf 1387141674337452068)) (node (lf 117112149942421) (lf 14966161512) (lf 117112149942421) (lf 117112149942421)) (node (lf 114852675792889672121417788) (lf 91266713714726) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 121506572230797) (lf 837761893560287248) (lf 121506572230797) (lf 121506572230797)) (node (lf 4094124061) (lf 7822347324439237607470) (lf 4094124061) (lf 4094124061)) (node (lf 6510321749) (lf 882782498684698636) (lf 6510321749) (lf 6510321749)) (node (lf 3522845) (lf 891813888269008952) (lf 3522845) (lf 3522845))) (node (node (lf 774711505958748292) (lf 1135020364117164048) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 57730333745223) (lf 8855401038958056620110) (lf 57730333745223) (lf 57730333745223)) (node (lf 1990851) (lf 882786898073387028) (lf 1990851) (lf 1990851)) (node (lf 3424599) (lf 8117459212916736180292) (lf 3424599) (lf 3424599)))) (node (node (node (lf 5033517067) (lf 878304192388087836) (lf 5033517067) (lf 5033517067)) (node (lf 103365704188044) (lf 8264916056523206393896) (lf 103365704188044) (lf 103365704188044)) (node (lf 53331750363153) (lf 12819300408) (lf 53331750363153) (lf 53331750363153)) (node (lf 2023543) (lf 936838888352776228) (lf 2023543) (lf 2023543))) (node (node (lf 3691175943) (lf 1117002671837872200) (lf 3691175943) (lf 3691175943)) (node (lf 135802102669479) (lf 7379517379178834346028) (lf 135802102669479) (lf 135802102669479)) (node (lf 1108007568553951430) (lf 666609717912698892) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 14093889000144529899614) (lf 909820590465564714) (lf 14093889000144529899614) (lf 14093889000144529899614))) (node (node (lf 8117414157133615890572) (lf 981879282806915088) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 138551150198940) (lf 8855446057362144362542) (lf 138551150198940) (lf 138551150198940)) (node (lf 139103322218709) (lf 111060070252556) (lf 139103322218709) (lf 139103322218709)) (node (lf 3195179) (lf 115461069619256) (lf 3195179) (lf 3195179))) (node (node (lf 8486322024707362447522) (lf 1080987063388209168) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 120410416439435) (lf 8855419057754612645974) (lf 120410416439435) (lf 120410416439435)) (node (lf 16040911047) (lf 115458653700116) (lf 16040911047) (lf 16040911047)) (node (lf 3490145) (lf 945863681135755332) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 1597575) (lf 3449251) (lf 13288276038) (lf 1597575)) (node (lf 1400875) (lf 7379472334386467536924) (lf 1400875) (lf 1400875)) (node (lf 6241787917) (lf 14966423564) (lf 6241787917) (lf 6241787917)) (node (lf 16040943819) (lf 6936741473815424745508) (lf 16040943819) (lf 16040943819))) (node (node (lf 94568470126730) (lf 1116985077504344104) (lf 94568470126730) (lf 94568470126730)) (node (lf 925741) (lf 7379535391378320605224) (lf 925741) (lf 925741)) (node (lf 133605361361107) (lf 1004417079669555274) (lf 133605361361107) (lf 133605361361107)) (node (lf 13872496543862660726840) (lf 7231952430489609371686) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 3959660571) (lf 1080981571400237142) (lf 3959660571) (lf 3959660571)) (node (lf 16711622825) (lf 9150548925446248644652) (lf 16711622825) (lf 16711622825)) (node (lf 67626206978123) (lf 6936741460621285212172) (lf 67626206978123) (lf 67626206978123)) (node (lf 1056893) (lf 8117477217419641045042) (lf 1056893) (lf 1056893))) (node (node (lf 1564823) (lf 963870381587218448) (lf 1564823) (lf 1564823)) (node (lf 125908377215173) (lf 8043744288718243676218) (lf 125908377215173) (lf 125908377215173)) (node (lf 106389051217826615441096736) (lf 7674584206371291693076) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 3440961) (lf 891816086218522684) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1351813) (lf 3539327) (lf 111057923014730) (lf 1351813)) (node (lf 4094009387) (lf 7896044218846057807900) (lf 4094009387) (lf 4094009387)) (node (lf 131405666967751) (lf 1004413778584485924) (lf 131405666967751) (lf 131405666967751)) (node (lf 16040943823) (lf 8117396144929766834212) (lf 16040943823) (lf 16040943823))) (node (node (lf 10035389081661512728588) (lf 900815587817930787) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 8929061901273685835922) (lf 8265096200508301541416) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 51132995625029) (lf 14966128728) (lf 51132995625029) (lf 51132995625029)) (node (lf 16980599019) (lf 891803992664358950) (lf 16980599019) (lf 16980599019))) (node (node (lf 51131384569877) (lf 819740897712504848) (lf 51131384569877) (lf 51131384569877)) (node (lf 138001260109979) (lf 7896044228741662457902) (lf 138001260109979) (lf 138001260109979)) (node (lf 9224371956382669815962) (lf 7305757406889440149516) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3219847) (lf 7305793459875714990136) (lf 3219847) (lf 3219847))) (node (node (lf 352291) (lf 963880277192015888) (lf 352291) (lf 352291)) (node (lf 127008023109831) (lf 8265123239698251857992) (lf 127008023109831) (lf 127008023109831)) (node (lf 1892581) (lf 828743702276407316) (lf 1892581) (lf 1892581)) (node (lf 3408207) (lf 990895278289256508) (lf 3408207) (lf 3408207)))) (node (node (node (lf 11208417415) (lf 117658683621392) (lf 14093746258) (lf 11208417415)) (node (lf 59927477723173) (lf 9298167905236374257692) (lf 59927477723173) (lf 59927477723173)) (node (lf 62127843434569) (lf 12819185706) (lf 62127843434569) (lf 62127843434569)) (node (lf 16175186128) (lf 882795693897973796) (lf 16175186128) (lf 16175186128))) (node (node (lf 1946329093) (lf 954870335869190202) (lf 1946329093) (lf 1946329093)) (node (lf 1499191) (lf 9298239969427482083368) (lf 1499191) (lf 1499191)) (node (lf 120960574963860) (lf 884831) (lf 120960574963860) (lf 120960574963860)) (node (lf 141304224522429) (lf 7231952432688632627242) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 103914654638221) (lf 963862685005709328) (lf 103914654638221) (lf 103914654638221)) (node (lf 499741) (lf 9298086850338686091310) (lf 499741) (lf 499741)) (node (lf 6510321693) (lf 107761535320076) (lf 6510321693) (lf 6510321693)) (node (lf 3490079) (lf 8117477220718175928376) (lf 3490079) (lf 3490079))) (node (node (lf 1368103) (lf 1080980466318344208) (lf 1368103) (lf 1368103)) (node (lf 57730333810761) (lf 8265105231896812109908) (lf 57730333810761) (lf 57730333810761)) (node (lf 7315726437) (lf 891794097059708948) (lf 7315726437) (lf 7315726437)) (node (lf 3178841) (lf 7748542345840383574084) (lf 3178841) (lf 3178841)))) (node (node (node (lf 13624254603) (lf 927848736091652124) (lf 13624254603) (lf 13624254603)) (node (lf 96218744414351) (lf 6862972514117985091624) (lf 96218744414351) (lf 96218744414351)) (node (lf 132505178595529) (lf 12819333180) (lf 132505178595529) (lf 132505178595529)) (node (lf 7986667575) (lf 945846087607533604) (lf 7986667575) (lf 7986667575))) (node (node (lf 1499287) (lf 963883583041880142) (lf 1499287) (lf 1499287)) (node (lf 9076653869361651925142) (lf 9297996777246626889772) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9076798001593970114710) (lf 6789140486433576091660) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2105567) (lf 93465736839210) (lf 2105567) (lf 2105567))) (node (node (lf 221207) (lf 1135001672419213328) (lf 221207) (lf 221207)) (node (lf 1564859) (lf 9298239972726016966702) (lf 1564859) (lf 1564859)) (node (lf 1135030266232520916) (lf 936825695555420172) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 3424565) (lf 990893080071340088) (lf 3424565) (lf 3424565))) (node (node (lf 1384489) (lf 1135039055815114768) (lf 1384489) (lf 1384489)) (node (lf 1053962173196812426) (lf 9298167937122211463254) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 15503777959) (lf 9932832788) (lf 15503777959) (lf 15503777959)) (node (lf 3195235) (lf 107759388000324) (lf 3195235) (lf 3195235)))))) (node (node (node (node (node (lf 548869) (lf 3309929) (lf 107759388131396) (lf 548869)) (node (lf 7046766631) (lf 6862945485923151052828) (lf 7046766631) (lf 7046766631)) (node (lf 5436432397) (lf 9150666047623862812768) (lf 5436432397) (lf 5436432397)) (node (lf 62129453998121) (lf 9932996628) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 13624500363) (lf 1008913529384468508) (lf 13624500363) (lf 13624500363)) (node (lf 1071961176664260774) (lf 8043564134837543878696) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 131956429430990) (lf 107764958167108) (lf 131956429430990) (lf 131956429430990)) (node (lf 16577880279) (lf 90167201955876) (lf 16577880279) (lf 16577880279))) (node (node (lf 14429642887) (lf 1135020368882270286) (lf 14429642887) (lf 14429642887)) (node (lf 3825655849) (lf 8265042159511796252716) (lf 3825655849) (lf 3825655849)) (node (lf 66526963769431) (lf 7674584201973245181964) (lf 66526963769431) (lf 66526963769431)) (node (lf 2056383) (lf 7305739413381651562546) (lf 2056383) (lf 2056383))) (node (node (lf 10551960966120767406094) (lf 954858784151683088) (lf 10551960966120767406094) (lf 10551960966120767406094)) (node (lf 565315) (lf 8855337975369133785142) (lf 565315) (lf 565315)) (node (lf 1135030266232471708) (lf 76972793987084) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 3424567) (lf 12348915768) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1597587) (lf 3219847) (lf 936859780147445834) (lf 1597587)) (node (lf 129204361732267) (lf 8264916049926136627228) (lf 129204361732267) (lf 129204361732267)) (node (lf 7315628045) (lf 1004423673115541524) (lf 7315628045) (lf 7315628045)) (node (lf 1126030764498567338) (lf 765702103854563364) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 5301739535) (lf 954857689941966892) (lf 5301739535) (lf 5301739535)) (node (lf 11216124825265393434640) (lf 7822320299542938452008) (lf 11216124825265393434640) (lf 11216124825265393434640)) (node (lf 133605092909203) (lf 122609103372362) (lf 133605092909203) (lf 133605092909203)) (node (lf 140754200477880) (lf 828753598149492774) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 12550643867) (lf 1080983770423492698) (lf 12550643867) (lf 12550643867)) (node (lf 11584825526706189451290) (lf 9298167914032467279916) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 104576584825608357357895706) (lf 97865930522636) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1056881) (lf 11946098738) (lf 1056881) (lf 1056881))) (node (node (lf 2214830097) (lf 1135007169977434128) (lf 2214830097) (lf 2214830097)) (node (lf 8412670170696942895236) (lf 8265069196502723313736) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 123709890896033) (lf 90169885884436) (lf 123709890896033) (lf 123709890896033)) (node (lf 3195205) (lf 7748542341442337062972) (lf 3195205) (lf 3195205)))) (node (node (node (lf 11074183301) (lf 107213926793232) (lf 13959364688) (lf 11074183301)) (node (lf 59926403964965) (lf 8265042150715703230492) (lf 59926403964965) (lf 59926403964965)) (node (lf 8781650092566125297862) (lf 12819136548) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 8855513644349823500462) (lf 7674692301558441803812) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10134659219) (lf 1008901984982138926) (lf 10134659219) (lf 10134659219)) (node (lf 4094058517) (lf 8855401018067335692328) (lf 4094058517) (lf 4094058517)) (node (lf 48933972254741) (lf 120959097700444) (lf 48933972254741) (lf 48933972254741)) (node (lf 16846250171) (lf 936839989206581286) (lf 16846250171) (lf 16846250171))) (node (node (lf 85837127663781805736280076) (lf 1008892084880637968) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 9224227824150619963546) (lf 7822320302841473335342) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 53332555816989) (lf 8117414146134136815628) (lf 53332555816989) (lf 53332555816989)) (node (lf 3277077) (lf 8117450199120411656248) (lf 3277077) (lf 3277077))) (node (node (lf 1466531) (lf 1135017065582231568) (lf 1466531) (lf 1466531)) (node (lf 8486466157489704943750) (lf 9298167929425630068808) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1925351) (lf 103364025614356) (lf 1925351) (lf 1925351)) (node (lf 3162451) (lf 120958896275516) (lf 3162451) (lf 3162451)))) (node (node (node (lf 1384581) (lf 123158389325840) (lf 884824) (lf 1384581)) (node (lf 103915460059277) (lf 6715389554328785485864) (lf 103915460059277) (lf 103915460059277)) (node (lf 6510223433) (lf 105015306682418) (lf 6510223433) (lf 6510223433)) (node (lf 7718199347) (lf 891802893152731172) (lf 7718199347) (lf 7718199347))) (node (node (lf 14295408787) (lf 927851487487967304) (lf 14295408787) (lf 14295408787)) (node (lf 11437512781245968695334) (lf 7600842279266732589100) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 48934106587207) (lf 7231790286609372577804) (lf 48934106587207) (lf 48934106587207)) (node (lf 139104999932092) (lf 103365502009386) (lf 139104999932092) (lf 139104999932092))) (node (node (lf 121508719730837) (lf 1134999473395925008) (lf 121508719730837) (lf 121508719730837)) (node (lf 8389107741) (lf 9298113871936450363438) (lf 8389107741) (lf 8389107741)) (node (lf 8389369885) (lf 108861046964236) (lf 8389369885) (lf 8389369885)) (node (lf 3260709) (lf 936849883469054008) (lf 3260709) (lf 3260709))) (node (node (lf 96218610196615) (lf 1080981565829988368) (lf 96218610196615) (lf 96218610196615)) (node (lf 13490512069) (lf 8855446078252865290324) (lf 13490512069) (lf 13490512069)) (node (lf 6778560549) (lf 909808495837659156) (lf 6778560549) (lf 6778560549)) (node (lf 3490139) (lf 111063828348996) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 1138821) (lf 3441009) (lf 909835983628353606) (lf 1138821)) (node (lf 57728185999397) (lf 8264898035527627112476) (lf 57728185999397) (lf 57728185999397)) (node (lf 7315628107) (lf 860277698176778252) (lf 7315628107) (lf 7315628107)) (node (lf 108807456308923179341512744) (lf 7305658340891777351716) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 3020038157) (lf 1135014318951071772) (lf 3020038157) (lf 3020038157)) (node (lf 385069) (lf 9297942731852075089960) (lf 385069) (lf 385069)) (node (lf 50033618231379) (lf 13154115652) (lf 50033618231379) (lf 50033618231379)) (node (lf 16577650871) (lf 120957285662756) (lf 16577650871) (lf 16577650871))) (node (node (lf 1515671) (lf 1080980471888609364) (lf 1515671) (lf 1515671)) (node (lf 466985) (lf 8265069181109560524844) (lf 466985) (lf 466985)) (node (lf 66526426865737) (lf 738667311950757900) (lf 66526426865737) (lf 66526426865737)) (node (lf 1958111) (lf 7674692309255023198258) (lf 1958111) (lf 1958111))) (node (node (lf 1564833) (lf 1080959575597105168) (lf 1564833) (lf 1564833)) (node (lf 1614019) (lf 9150548930943806783542) (lf 1614019) (lf 1614019)) (node (lf 778319) (lf 990868891083964428) (lf 778319) (lf 778319)) (node (lf 3391803) (lf 7748515319844572790844) (lf 3391803) (lf 3391803)))) (node (node (node (lf 2483134469) (lf 3539325) (lf 945866979670638666) (lf 2483134469)) (node (lf 6862972516324592599178) (lf 6715398554930970476572) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 100949364644900102929465414) (lf 9932890132) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1957999) (lf 97867541135396) (lf 1957999) (lf 1957999))) (node (node (lf 11745222791) (lf 1080958479508570156) (lf 11745222791) (lf 11745222791)) (node (lf 133603213631667) (lf 9150485872852442087464) (lf 133603213631667) (lf 133603213631667)) (node (lf 8929188018558074372242) (lf 122609506025552) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 2056315) (lf 7305793449980110340134) (lf 2056315) (lf 2056315))) (node (node (lf 12550627467) (lf 1080987068958376032) (lf 12550627467) (lf 12550627467)) (node (lf 103916399648939) (lf 6863008546213539004462) (lf 103916399648939) (lf 103916399648939)) (node (lf 138003542139083) (lf 7674674273965792755724) (lf 138003542139083) (lf 138003542139083)) (node (lf 17249050849) (lf 11946262578) (lf 17249050849) (lf 17249050849))) (node (node (lf 6509830161) (lf 963872580610506768) (lf 6509830161) (lf 6509830161)) (node (lf 56630151028807) (lf 8855392028460266979400) (lf 56630151028807) (lf 56630151028807)) (node (lf 9445746397716005126304) (lf 91269397528596) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3162439) (lf 909830486070214716) (lf 3162439) (lf 3162439)))) (node (node (node (lf 4765048839) (lf 102265520603152) (lf 13959495760) (lf 4765048839)) (node (lf 4094009381) (lf 7896134290838605381660) (lf 4094009381) (lf 4094009381)) (node (lf 8781650092016033906830) (lf 12819152934) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 62129722695761) (lf 103365099356196) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 12013723795) (lf 1135002774548742190) (lf 12013723795) (lf 12013723795)) (node (lf 3825508373) (lf 8855419032465845207080) (lf 3825508373) (lf 3825508373)) (node (lf 12544200349672429617172) (lf 14764728412) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 68726792364093) (lf 11140792358) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 103914386186389) (lf 774711497837576208) (lf 103914386186389) (lf 103914386186389)) (node (lf 4094124077) (lf 8855337970971087274030) (lf 4094124077) (lf 4094124077)) (node (lf 8389369947) (lf 7305793435686459179020) (lf 8389369947) (lf 8389369947)) (node (lf 3440925) (lf 7453376419664914595896) (lf 3440925) (lf 3440925))) (node (node (lf 95119098552453) (lf 1008919572671741968) (lf 95119098552453) (lf 95119098552453)) (node (lf 57729259987013) (lf 8265096221399022469198) (lf 57729259987013) (lf 57729259987013)) (node (lf 1990891) (lf 882786896731209748) (lf 1990891) (lf 1990891)) (node (lf 3424597) (lf 7453376426261984362564) (lf 3424597) (lf 3424597)))) (node (node (node (lf 109962438164612) (lf 138549404860432) (lf 884840) (lf 109962438164612)) (node (lf 95119165653132) (lf 7822194198753371848744) (lf 95119165653132) (lf 95119165653132)) (node (lf 6510223377) (lf 14966734898) (lf 6510223377) (lf 6510223377)) (node (lf 16846315699) (lf 8117477209723059650596) (lf 16846315699) (lf 16846315699))) (node (node (lf 14295408773) (lf 981894683016511560) (lf 14295408773) (lf 14295408773)) (node (lf 101717107957911) (lf 8855220876281263800364) (lf 101717107957911) (lf 101717107957911)) (node (lf 103367511432038939215052822) (lf 7748299120674179547148) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1056879) (lf 882798992701292586) (lf 1056879) (lf 1056879))) (node (node (lf 8117414157133615939732) (lf 927836086473162768) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 139100905906333) (lf 9298122879135705120814) (lf 139100905906333) (lf 139100905906333)) (node (lf 139103053766869) (lf 8117477196528920117260) (lf 139103053766869) (lf 139103053766869)) (node (lf 3211559) (lf 945857082723811384) (lf 3211559) (lf 3211559))) (node (node (lf 100617059360903) (lf 1080983764853276688) (lf 100617059360903) (lf 100617059360903)) (node (lf 1663051) (lf 9298239993616737894484) (lf 1663051) (lf 1663051)) (node (lf 7047274567) (lf 114359142055956) (lf 7047274567) (lf 7047274567)) (node (lf 3408225) (lf 936856481880997956) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1138823) (lf 3375481) (lf 936857581392625734) (lf 1138823)) (node (lf 12416524455) (lf 6420241642551826022428) (lf 12416524455) (lf 12416524455)) (node (lf 7315529797) (lf 122604942622732) (lf 7315529797) (lf 7315529797)) (node (lf 7315742795) (lf 747687705345048612) (lf 7315742795) (lf 7315742795))) (node (node (lf 774704907278172292) (lf 963877533915988008) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 7583686673) (lf 8264961092519480180776) (lf 7583686673) (lf 7583686673)) (node (lf 120410953392339) (lf 13289119814) (lf 120410953392339) (lf 120410953392339)) (node (lf 66527500640313) (lf 765703203366191142) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1515681) (lf 981902379597906006) (lf 1515681) (lf 1515681)) (node (lf 12416639145) (lf 9150539918246993887276) (lf 12416639145) (lf 12416639145)) (node (lf 12691900403601495457864) (lf 747674510937079820) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 2105473) (lf 7674737345251296985138) (lf 2105473) (lf 2105473))) (node (node (lf 1564827) (lf 900819985864507408) (lf 1564827) (lf 1564827)) (node (lf 1613893) (lf 8855337977568157040698) (lf 1613893) (lf 1613893)) (node (lf 1827023) (lf 9396125708) (lf 1827023) (lf 1827023)) (node (lf 3350935) (lf 107764756545596) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630814725) (lf 3441023) (lf 111057922883658) (lf 4630814725)) (node (lf 8633913991695749628042) (lf 9297942725255005323292) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 114912858300615) (lf 860288694903832612) (lf 114912858300615) (lf 114912858300615)) (node (lf 16175194343) (lf 7453313358275015016484) (lf 16175194343) (lf 16175194343))) (node (node (lf 1140973581) (lf 1135014320024813612) (lf 1140973581) (lf 1140973581)) (node (lf 1089973376620322978) (lf 8855364989270316662824) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 51133264076883) (lf 14094426194) (lf 51133264076883) (lf 51133264076883)) (node (lf 8389615675) (lf 882796793678037030) (lf 8389615675) (lf 8389615675))) (node (node (lf 1286173) (lf 756690501989793808) (lf 1286173) (lf 1286173)) (node (lf 138001394393259) (lf 9150404811357684154414) (lf 138001394393259) (lf 138001394393259)) (node (lf 8191345281055680184474) (lf 828739304498331660) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1157563659344281824) (lf 846777891995222072) (lf 1157563659344281824) (lf 1157563659344281824))) (node (node (lf 1843361) (lf 1135009369000722448) (lf 1843361) (lf 1843361)) (node (lf 98531217821732469624815622) (lf 8855401035659521736776) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 876647) (lf 7748434233061047418900) (lf 876647) (lf 876647)) (node (lf 3490121) (lf 936852083834486844) (lf 3490121) (lf 3490121)))) (node (node (node (lf 1630343) (lf 113262784528400) (lf 120960372670546) (lf 1630343)) (node (lf 7315365933) (lf 8265123215508996046876) (lf 7315365933) (lf 7315365933)) (node (lf 7583965263) (lf 1004400584847409194) (lf 7583965263) (lf 7583965263)) (node (lf 111225898279995991999184976) (lf 7748515306650433257508) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 14161436819) (lf 1008913531129298998) (lf 14161436819) (lf 14161436819)) (node (lf 1387141674337452052) (lf 9150593959243499175976) (lf 1387141674337452052) (lf 1387141674337452052)) (node (lf 121510330671253) (lf 1564776) (lf 121510330671253) (lf 121510330671253)) (node (lf 14020088513050138345532) (lf 11140923430) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 121508719730843) (lf 900812289282998288) (lf 121508719730843) (lf 121508719730843)) (node (lf 8389107771) (lf 7896134300734210031662) (lf 8389107771) (lf 8389107771)) (node (lf 68725987057749) (lf 8117450174931155845132) (lf 68725987057749) (lf 68725987057749)) (node (lf 3359007) (lf 891813888537444408) (lf 3359007) (lf 3359007))) (node (node (lf 1026915284316102818) (lf 963886874261880848) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 48933703852101) (lf 8855446074954330406990) (lf 48933703852101) (lf 48933703852101)) (node (lf 1990819) (lf 107762072190996) (lf 1990819) (lf 1990819)) (node (lf 3473751) (lf 891820485338775620) (lf 3473751) (lf 3473751)))) (node (node (node (lf 9597722763) (lf 900809546141335580) (lf 9597722763) (lf 9597722763)) (node (lf 1433647) (lf 8855211866882985787432) (lf 1433647) (lf 1433647)) (node (lf 62127843385361) (lf 14966784056) (lf 62127843385361) (lf 62127843385361)) (node (lf 8121147507) (lf 936838889426518052) (lf 8121147507) (lf 8121147507))) (node (node (lf 5838921751) (lf 1135017068199903304) (lf 5838921751) (lf 5838921751)) (node (lf 100617327796375) (lf 8855256905078282829868) (lf 100617327796375) (lf 100617327796375)) (node (lf 999917328870719638) (lf 81373255860236) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 2105595) (lf 936842187961401386) (lf 2105595) (lf 2105595))) (node (node (lf 270363) (lf 1008900880973791248) (lf 270363) (lf 270363)) (node (lf 1135011022429847708) (lf 9150593962542034059310) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 123709890928797) (lf 936825694213242892) (lf 123709890928797) (lf 123709890928797)) (node (lf 3211569) (lf 101162049798200) (lf 3211569) (lf 3211569))) (node (node (lf 8486285992611741450374) (lf 1117015860944044048) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1053962173398212802) (lf 9150566962934502342742) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16040911015) (lf 990873288056700948) (lf 16040911015) (lf 16040911015)) (node (lf 3514795) (lf 115461874925636) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1204363) (lf 3473785) (lf 13288407110) (lf 1204363)) (node (lf 90068884478223274941366282) (lf 7600833263271384809500) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7315529741) (lf 860277698713649172) (lf 7315529741) (lf 7315529741)) (node (lf 16040943787) (lf 7231889378995314442276) (lf 16040943787) (lf 16040943787))) (node (node (lf 774704907278172292) (lf 783720904101576748) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 335889) (lf 7896044225443127574568) (lf 335889) (lf 335889)) (node (lf 120410819158163) (lf 122609103208522) (lf 120410819158163) (lf 120410819158163)) (node (lf 113643749955258445145505848) (lf 7305739406784581795878) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 6107144219) (lf 1117010368419266646) (lf 6107144219) (lf 6107144219)) (node (lf 136351858475176) (lf 8855419034664868462636) (lf 136351858475176) (lf 136351858475176)) (node (lf 51133398212635) (lf 7231889365801174908940) (lf 51133398212635) (lf 51133398212635)) (node (lf 8658034801) (lf 111062620389426) (lf 8658034801) (lf 8658034801))) (node (node (lf 1826967) (lf 981884780365135888) (lf 1826967) (lf 1826967)) (node (lf 125908377182341) (lf 8855419042361449857082) (lf 125908377182341) (lf 125908377182341)) (node (lf 106390194929471084095537184) (lf 7748371182666264117268) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3506497) (lf 891816087292264508) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1613957) (lf 89620666875920) (lf 13556842570) (lf 1613957)) (node (lf 3020251149) (lf 8855274910680699322396) (lf 3020251149) (lf 3020251149)) (node (lf 114912858267791) (lf 945860936114782244) (lf 114912858267791) (lf 114912858267791)) (node (lf 16040943791) (lf 828752498369429540) (lf 16040943791) (lf 16040943791))) (node (node (lf 1204243) (lf 900827139535339566) (lf 1204243) (lf 1204243)) (node (lf 4094107699) (lf 8855392010868080934952) (lf 4094107699) (lf 4094107699)) (node (lf 51132995624981) (lf 14966161496) (lf 51132995624981) (lf 51132995624981)) (node (lf 16980599003) (lf 909818391173873702) (lf 16980599003) (lf 16980599003))) (node (node (lf 51131384569869) (lf 837755296490422288) (lf 51131384569869) (lf 51131384569869)) (node (lf 138001260044443) (lf 8264979110216524578862) (lf 138001260044443) (lf 138001260044443)) (node (lf 1810525) (lf 7453331359479384997900) (lf 1810525) (lf 1810525)) (node (lf 3285391) (lf 7453367412465659838520) (lf 3285391) (lf 3285391))) (node (node (lf 417827) (lf 981894675969933328) (lf 417827) (lf 417827)) (node (lf 8486466157489772093634) (lf 8855419050058031251528) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1925349) (lf 101165002326036) (lf 1925349) (lf 1925349)) (node (lf 3440975) (lf 103361073053756) (lf 3440975) (lf 3440975)))) (node (node (node (lf 13355901063) (lf 117660831105040) (lf 120953527566424) (lf 13355901063)) (node (lf 59926403915789) (lf 9150666010240467468316) (lf 59926403915789) (lf 59926403915789)) (node (lf 44535523123217) (lf 11409285162) (lf 44535523123217) (lf 44535523123217)) (node (lf 140753663541456) (lf 882795694166409252) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 5704491029) (lf 963877535123947578) (lf 5704491029) (lf 5704491029)) (node (lf 31339772796967) (lf 9298275998224501112872) (lf 31339772796967) (lf 31339772796967)) (node (lf 117112082825364) (lf 1826924) (lf 117112082825364) (lf 117112082825364)) (node (lf 140754468946140) (lf 7674674290458467172394) (lf 140754468946140) (lf 140754468946140))) (node (node (lf 121506840682637) (lf 981877083783626768) (lf 121506840682637) (lf 121506840682637)) (node (lf 1024061) (lf 7896161322331974303790) (lf 1024061) (lf 1024061)) (node (lf 68725987057693) (lf 7674737324360576057356) (lf 68725987057693) (lf 68725987057693)) (node (lf 3522847) (lf 909828286778523704) (lf 3522847) (lf 3522847))) (node (node (lf 88859811120685952419553314) (lf 1117009263874179088) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 12101532535098123534404) (lf 8855401042256591503444) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 7047258181) (lf 108861583835156) (lf 7047258181) (lf 7047258181)) (node (lf 3277145) (lf 909834882774548548) (lf 3277145) (lf 3277145)))) (node (node (node (lf 11476787339) (lf 954870333855924252) (lf 11476787339) (lf 11476787339)) (node (lf 131403384971431) (lf 7379481348182792060968) (lf 131403384971431) (lf 131403384971431)) (node (lf 132506252353743) (lf 12617244732) (lf 132506252353743) (lf 132506252353743)) (node (lf 16712130803) (lf 8117513238520078680100) (lf 16712130803) (lf 16712130803))) (node (node (lf 1761431) (lf 1008919577168183374) (lf 1761431) (lf 1761431)) (node (lf 9076653869361651826838) (lf 7600959372857044434988) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332287348821) (lf 6936714439023520940044) (lf 53332287348821) (lf 53332287348821)) (node (lf 2105535) (lf 990885383758381098) (lf 2105535) (lf 2105535))) (node (node (lf 221199) (lf 819750793317302288) (lf 221199) (lf 221199)) (node (lf 1564855) (lf 9298276001523035996206) (lf 1564855) (lf 1564855)) (node (lf 1008927827197329564) (lf 114358605185036) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3506485) (lf 990893080339775544) (lf 3506485) (lf 3506485))) (node (node (lf 2751782949) (lf 1135043453861691408) (lf 2751782949) (lf 2751782949)) (node (lf 8634058124478159274122) (lf 9298276023513268551766) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1108016365720617126) (lf 990873289130475540) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3309923) (lf 13154058308) (lf 3309923) (lf 3309923)))))))
set_option maxRecDepth 524288 in
private def p33714 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x165427c42f986fe0be217ec37f05f94276055909c857b071c15e42b7838e0ada15dc1c7057508de0e28236878f0e441e343c387220f0a1dfc391077d0f061c883c087f70e4c1fd43fd87260ff2258c395096113d62ca84f489ef165427b45ad8b2216b229ec5930a7914e62c985388a6f164c29b453b8b2614ea84ac393212916ae2c885aa8b5316442d445af8b2216ba8c4c3912311461618d9184a2970e548a5513b838a44ea0ecc1c103b143462ca90d082eb071c0ba50db86fe436a144c1f303f217dc1445191819a03c23acc759030d441606680c7225244128b0c0ff22c11f663fb87d88f0f20743c3518f8c76196a8c6c12702d5462e02c918703ed462603085fd078d461e05780ab00510e6e1c3839aa30b0dfc34280fd05f9460e2c487290b3d46062ba85ac895f0e54257517f83520d4408e8144a2df1c84286855922de45f60d587f9028a1d563d18754a2f7048435c848f0a49168e2c485a2a2f314342818ac4a2ef18dc31a85d8a2eb0dfc07e82f8a2e7048c01451718fe2206e40e881aa2df16240d585590b3d35d620584251ae945b66eb8fff09763fda8b5ce01200a130482b51698df21c0436f44af8ce212ba8b3c395071e137a8b2c125012605aa8b1c72d0dc145862ca90a1229a1a2c27d515f986232ec2608c90a2bb06dc08c44af81ae12ba8adc591036e1cbc2d6434586fa0d128acc4b10956040c27d5157836e16b28aac04b0751454e0d9819302dd454606684b0a29f45248a6c05503f1452e2c98595095545262fd85f70e29451e1118342a28b0e5406684aea2871b041a250fb8e5a43ea8a0c395095d44fe07e82fe868f0df41a3513d86fa1b041a34171824e05c289dc625010e08d289cc579091544de38c86d285170e0414551358bbe1842899c2872263190c31f85d8a25f139c28b4221837a01cc11045b189021cd42d84d6f9ade44bc6ab840b1b1d44be6b7912f0812356a897c40f1adf35cc6b784211aa144b65a88293138944ae38086f70d5544a607f84f8a24f10442069002a24b070413481da8f571fac3d541d98bd2012c0ec47498fd61d22891c04303a9076e02181da8d97171c2e486caa14317f4850512181be051288fc50d0b3d447638e838482b3024c0ac80590051446e3b98760a2330e442cb8595078d01d603a821ea22f089411383fca22b035c25951058722016c05983c6989b0e442cb91051899444e17690a0856300a485282b105f9444603e83f8a21f04a409283f8a21b16242d081430e9b1fbc35dc82d0e99028635e86bb0bb1027604e800f014107de0e181f6a21301f41fd50a1838642826b4cd691fde44247ed4d699ad210342058d7c9ad340a42128d68a217047c29351098826102c6a9444b8b2e02cc225510780fa0ff2882c061078d1276361849d0a71440e2b9836f0dcd44068808fef084635f2880c421084e354a6bccd79209210947f550ff8f3e1fd63fb87f4a1fb1ae4090832aa1f718d438a50f98b2215dc2d650f780920e920bac67101ae0ae20b9c173031205d287ac5f3009e0eda879c63b0cbd43c601c80988d5b1b0438a46a98d5a1be435450ef8e5a1b7a876c20d04760732875c5c30b7a0fa41e14e3b841a38ea3a3c1b302311cfe3d4873f0e8e038a405c815101543a60a98096a1cf057404b50e58ca2183a871c20d039943860b290df8082026286ec111018d436e347810905f943661ec8f76a1af01e403b90d58222042c0d150d38baa17041d450d18d1e042427c50cf901a1d1a866c0450749432e31c865ea19306340c5828b0e120bfa863c63b0515431635f8538a18701ec04b50c18b2216c285ec393217942fe0898663821a068a32ec65d0df6198a85ec625010e0fea063c0c9018e068a001c2410005112e322844aa1770e04322828aa0ff0e0414446e98b2e19142274159829a056404981a3018e41fa373c6e70dee1ba283fc1c3013200a40a6815920fd42e62cb844a8f67428c0d147af8fd61eca39cc7390f5d42de0e081d8800b001400085f103c11dce4128772800700140018619043d42d607f81a2a167186430b8ee88f931cfc3e44007800e0004401c5ef07691cf639e8802a15b0e3c2f490aca16317a4855476f904e1dba857c5e9200d0a161c08284a15b0f941d247758ede209c3ba476d904a1db2855c1c103b542a63f9874390221d0a853c103020e00a2852c105020200a2851c0fb01f200a2850c06103f1427e06582b8a13b1bfc37d822505112a6e1888305061e2a6a84dc25304a208ec6915099838609f41174f6f9d0e09646854f4393be276c28389d6896f3dbc25b84c31e853dbe7a284bd1edd425e32a86531f054256092812907f9423e8478f61084a3cfa847c413081a3d2a846c6ff0dfa05440ad81a2857f3ee47b682bf1e4100760e1801d0b9607ea841c3dd1f2507360dc81cc919b23348478e4f05823c4a466d08d057e0b2c717486ba1062334149886aa1270e4c1c790919f2e3ec42048fc6a11f3cec846ce43058a3c32845c295054a2602843c6530caa3f22795c6530caa3caa842d085210e42265e1846f1385421e233846b08a6273a842c46908da115c5d35083852a0a9442550818dfe1bf402c907f80ba068a83ec29520f70a944c85079808a0ea283bc04101e141d625c84c31be141ce8398d890846417a839c42508423612838c1b10709) (ReplayFast.packedGroup 6 0x458436952798b1a19f415582e90f1620d293bc0a7014a2d6a8bdc71b22f549d68c3828aa4e70e541c98536a4e302cc145526f893e0362936c67d05d149ae225913b2335456603180672146456401451e9a3d21efa3adc75b0f8949a609681a2a4cf1be437d925ca4cb471c0a352638ea61e4a36ac11d0d6e1b540a35261844a41fa2ddc73d0b75497e0f28287050a1c2492d525d83ca0a2c92dc19b05fd496624b90d0a4af088c8cdc0b32335495639e87a6a4a71cd432f5251824603940b7524f8076453c014524da2c2167a925c03f0745492631290b8a48f1edc08f86b5030e13a4292522f845248ba922c7e50fdd490e2df9106a483051c91fc7530f3d48f603d923b8072026a91cc735218148de0d9816aa46b1cb487952338e064732918c1ef245f0ab4014522d80aa00a28d7c72f235d48ae111913ca3eb04748fa522982460494014522781fe13ea8fac35923e948963f287bca447049c89e5221824603a40b7521f8df21c04372521d8e5a196a90dc6870e2948661f892178c6610ca335c66b0e2948560d9816ea4271844908c73d0ec5483e84a844ea41b1e7c3fa85a2a3f7049c8fd520b8c4608da904c6c7068d481e24b85390e0213e2902c735231d480e11191cd032a44f28e8c1a723fe0d648e852018e5a463a8ffc55f0e36124a8fec2230dee1bec1a38195239947ee11191cd23f31c0c1a351f7823a47d635b832ca3e714f40ba8344a16b165485a51f1901a1e6a8f7c7b50fe547b607580e5005147ae03390a2a3d31f5427751e7892e44a28f2c0450745478e142828b0c7e08d28f0c76b0f59477e2b585aca3bb1ae41f88526a3b7429417f51d9815210d28ebc6c90a79475629e853b092e161a8e5d1cb09f9474e28283ad0cfa03dc27751d1823a157c0d587ef0d7602340a351cf81fa0bf2362c6c502560acc1a451cd844641fa8e5c175069147263f1874a8dab1b548e3c755105d348612f8d20a38b028c0d151c3846e09ba8e0c05503ed45ee8bd8492a37f06d486051bd825214ea8ddc17f0c6210ca8dcc5fd078946de0d980ed02d946d609986c90a7546ce196821d20fd46c63a2879ea35f15e48d251ada1fe124a8d5c0fd023146a603e809ea34f051c3a68492a34b06d42d651a3a29e01ba8d0c11f0d6a123c292519f8f761d028cec63b20fd466e322907ea33300fc8cbc05700dd462e13491228ea31d0c3a851818d6a14928bdc6d522c320343f7515981ce04628a7c05100a6068a8a3c1870ffd44fe1dc84faa2671ad44015127807a075288fc71b0abe167a88bc63b050d44363ca87f8a2171e34195510581ae19c415d50fb807a42da876c00d003203c2873c80d0db143261c0910482b301040ac4d79872a4562158c37f05610a260e18288989b070c8b0483d86fe44fa41dc381226520e60e1914e906f06ac88648338386462a416c721223d20ae8808d78904f16448c048258b1645ea40ec413224d1af635e90fa87530e4c1d448158702451a30dc595189901d630d807490230e4c88b48038b16442a3fbc18f21911fae1c488028fcf00e487347a38e561b8a2d0c5e121d9087e0de821e892716242d043b387120eca1dbc389076d078e0dd81e283bf06ec0ef41e1837607821c6c38d09250ed61c483b489230e3424845238b16148a293c58b0a4d10ce2c784328eb71e8c3ad47a18f461e823cac7a30f291e2e3d1878a8f031e8c3c041878fee061a3a9c7f70ea51f0e3fb87c28f6f1fdc3f347458fee1d123cbc7f70f6d1dae3cb876a8fc31fac3f047cb8fd61f2a3e0c8110f811ed640887b48f9f20743e7477d903a1df23eac81d0fa92036416882a8fcb20b43f247cd905a1f323c7c82d0f1d1fee41987fa8e7720cc39d47e390661f8a3e8c8330fa11eee41987ba8f1b20cc3c6478390661e0a3efc80d0fbd1de640a87788eef209c3bb475f904a1d7a3e3c8250f8d1bd641c86f4906b20f437a4831906a1bd23ffc83b0de91ff641b86f48ff720c437a45bb8ffa16ea3afc7fb0b751d763ff85ba830f1d740c3475b8ebe061a3abc75b030d1cee3ab818680171cec00545258b161492276c58d09d913be2c684ee8863163c218442f8b1e10ba21ac58f086912561c684948b3f16242cf459b8b12166a2cec5890b3941d62639074a30706c48c150c58b2643122d8c5910b61455e2c89156a29b070c8a65079871e41e28aac38f22a944a62ca9128a2870df48a15151872a4542889c5fd2225076e0e081daa2470704891510f8726443a888c393222144563389114a20f0e4c88350f9836a43e2875c05721d544261c99108a1eb0e2487a50d3808a434a87bc38f21ed43361c790cc893b164c24e50c78702431a8cac5e920110a1e1c08286851b0e0414641d5838207520ebc1c103ad113e2cb844e845f07141174233838a08ca118c1c504610e9e1c783a6874b0e3c1d245358b2614d21d1c38f0745464e1c783a887430e3c1d043ff87260ffa1fcc39307f10fde1c983f6a13f071c84f44498b2e1122223c597088d11362cb844c85f70dfc17d42ff86fe0bfa180c37f060112ae1ca84aa86930df41a4434386fa0d0a1a0c37d068107e60e181f883eb070c0fa41fb838607ea11ac1c50469426603f9098856b071c15a42b9838e0ae2259c395096512b61ca84ac83e7070c0f943c587220f1227ec59509f913ee2ca84fa89f3)) (q (ReplayFast.packedGroup 6 0x135c08c4bd397a632b29abc70f0dfa196a5e9c5910b2a165c5e989e508aa272a5e9c46f0b2216542cb845917a52fe62c885950b2e2fe45ea8455090e32b29aac36f0dc94b1e35c92c724fd4d4e0d887290d6a15141af92f126a347c4369534f84f207829a6c5950b264d2e06684aca22b0e5488a534980ae0f029a3c71b0db14d163648133068d4d0e0e181c1043546e603091b8a68311f4226533f8b12155c416933da2e21a6a99dc7310d551ab639686aca6730c5c17f533787b6177c99ac69704121842999c04f03c11e3e3c7832aa6631c2432c532f8d7e14d2996c5c903f14cae2e381f6a61b18941fe4c878bba321c97ed21103994bee2be81290b0d4aee094853c84431864126822099b70bb40fc476f8d821b82005c76f001531d663a83b28fd71fac63ac7b10921317617682b8988703fc27b4c41810a021c1a34c3f8d1e4aea61dc5bf0b7a10dc1e1801707f530e60ff81cc8ebb311c24a875c98671c8c1c28c1f8cca1a6a3aec75d18d5306600f809a981f1cec3cc47cb84ce08ba3aec2c9185919963d08822892b317466d8c19181e4c3461f8c3906fa0dfc1c082b524fa0adc05f801f183e19942e782371866310c30c8495070e00740dd875d0be2310224ac4c10f96125428c840b220e30ea60cc37d06fe4bec15b92fd0b8230b460c912518fa0b3410c8c74a64f1db40f04cdb991a178c66d4c5d98ba179c6464c5d98ba335a992c01701354c8600f82b4a5f70df41bf927c998f173c15b4c978022007c04c4c5d991a00dc00e85f106fa0dfc1c082b5056e007c33285cf046e31742d08387003a06ec3b0875f0c32336a649c25f0399321e2f7864f07a6183a634c6550c1d313e2f7860e986b173c11b4a6582ca026200ecc4f003a085497a401da642007453285e10bbe30e2532cc870bce310200ed321003a313a2f6c29314c908c61bf92fa803b007466b85ed26360df41bf8381192e32346498c3518d200dc66385c700aa07cc0fe9325039a08e41238230a64b07f42f79326998f0dfc1c0932499270df41bf8381056e0ad42e4801903f517b6646931b1925007615485ed003a321a639c07b046d31c60b4826c803b334c1bf8381003a070c0ce819700aa07ec2e38421084a102c6638c13194600e403e910700520264294816501b117b662385ed25ea085c1608c708bdb17b497a8217058231ca2f6c5ed03fa4bd22f6c0370bda4c6c12981cd0ec61cf4328860f19270f3c1ed8c928bdb0dfc1c085ed26494ca63128087046d4c9e3b1873d21c94c86627837f07024c842de932580aa07ea991d2110c1d4c869848c4f06fe0e04990806d03e54c8602a8c4ea63f01b41d2531d8022464a62ac4d10b591f262e383fa8f631f243d842318462315298dc37f07024c662fe806103f54c5e00b8098a62b10dc85e53138bde0eca988c529220d4c3e02b83c4a61b0df41bf930b81ae19c415e5309807e0e92117c37d070208ba983c31d0d554c160b2930380fa0262980c5dd0ca2185289ac16520ed08be03d822e8ccf0f3c2f79134818b199c062838ca5ff04dc1ba52fd86fa0dfc15b82b50b82004485b52fba5ee0c7a97cc03f23254bde37f870d0d454bd61bf838125e701540f9523988fe48e2978c35f22394bbe35b87faa5db0d4c07b867d05560c14174911d25d71e0c3cc51e1a3c20732973c5c907864b9a974c1c503860a1a973c4a709f94b96398865a8cd719bc33552e38cf60aac18482e6a4c300a48c39260a5c302340d38146a5bf06dc07f85ad0df213ea90bc0a9242d4b7689487d78df21c2432d46ef814e1f5c3e887c10fda10d437792caa5b704cc3648538a5b31cac35351618e36458296bc7330d4d4b562bb92d38e664692968c11d259f1adc195513d86d644f2966c7292595420637d908105154b2e0d784750b454b2633e80f705d51e463c387908dab159c36a52c78f1e20c236ac3590da94b16108820b1d214b0e85384faa58309641298d0ca57f09641298cfca57b34dc1288e4097ff3a441288d92865b41bc34b8f86827f04741ac86b7065904f609e813f19e12fde33c92b910421fd43ec85a302f213b2512c5450abe28925e0cbf717fe141c5e0854517992ffe522855f17752fde288850517ee15145ff4f6f9ede094c1288d88a577042427e52b98cf21a6a95bc12302d540e66b7881d1fc2109481c52b581aa03440d152b3893e160a8fbcaa315ba47dc50852b1a06e36242068ffc94b3156c2ae854314b141ce8398ff8a55f0fac9254b9f8d6e1ad45cf52ad836a15dc2d54bd997b227dc22a89d297b311bc22c8bd8a5570df409381a2a553049c1a35249846618f492452a78c8a02cc226526d81ee49b2952c78f0f35488e1b69222865b1e341964c07980e27dc23689faa287049c8a14c0788de11c460352a3860a2692950c11f0a9a4482915c12724554a7e322919b01660a2c40881e703d20f14227418781ee19f40c3878905d14a7605781ef05154a6e07380ef00514a6601c8096a52f125c27c5289a51204b415a529580fa48ea949c48524e319149385291850a4a3e0cd8300a51305d494482b6a51b03b40b7528ba4c6051252dc55b0ace296a944c66f0a714a1e142822b21494a161569186a5071f043f9528185f21a2415d40e9824603a40b6527f855643f293cc0f724f149f606582b4a4f7042427d51618b3e) (q (ReplayFast.packedGroup 6 0x1db440093b10ccd48b637d87030dc22bf414a835f249120e638486fb0d4a1c0c3708fcd107248b491e8a7907064ec61968f78a6e70cb4833524986ba2bcc516827f25512bf61af834d15f948f610382111d4d48b638185c326e60d1c097812b007a48b241cd3b1054229ec1a98a68813f20e49ea809f04ae090492493c1247a3872924c2191071027e3288219013d34166828e5308263402682c42508163412620c417083e3402222ce55084a341a04fd2490b7e1c0c2f5809f27a639cc2098d11008a4f3a04fc7031cf6101420f8e731a2231040229109088a027a924c7030df61b849d88e4e888b19142229248a7ab20e410c8e94a7a3402c820840d1b2d4f3e04f93bb80f6026a99fc0cf0571027e1a392a9025e027a41cd127277619449e782071072095c1208e0b26e6387241cc5bf1c9e1c0c38786fb0dc24ec470c8839267d4f3e38186fb0dc24f3a9ddd12727a2393438186fb040e385c9b98e27047a4eea9e8d1271c9a4f449e0823d247a389a9e8c7030df61b849e853d38e0610e462083faa7a3449c9e48e4ca79f29dc3158adca79b0f3c69e53cb887244229e4c35f14f54f1e02b83c2a7771b849dd53c58e061bec37093c386be2caa9e0d3c104ae095468753c199fe096472653bf887a43aa9b9c5bf0b7a4dca9dec04703a94eee2df85bd00aa336c99f82a127632cac1a98afaa6e709fc0fb801704654cfe3818343068a09fc041823290730bb441c52f58b8216f41768cdb00320af2930c12301b105660e18158a4634ba493041878b1a061a5fbc50717ed452e0e392309af3452c6bc42b18baa0ac20efc20703bd4b0638c933e8ddf117c3774bffa5822ffa41cd2f510714cde2a39372992700bc64946ad86fa1ab290cc5f1266d42060579080a3f702a490c51dd86d247ea090c12123b946862a691a0905b162441641eb849a4ec2082c10503d54ce607e9338a68318e49a052d186b24b42915c36b245547fe0d591fe837b1cbc4134075837a01d2838c72920e10b7e06d82dea7733bdc13c8ec49d7717bc2f88ebaa76f116405393b5835a44748d880bca7670dcc1bd812706914ec60398619043d4ebe29483fca75b011c9d5c16701e14ea606380f0a4f71a3c93d533f8a1a4cfa9cfc571273d4e9e33d82e8a74b0da49d1c22326894e8603d807720fd4a0e249928308694e7e24b939aa73b007c008815f01314e6e0948538a73306d42d5539780be0f029cac193031605b2973c01902064b9a9c8d391272a117c23b8bd6a72b4e444e7845d13e94e4e30e83fea72311d4239845b13a14e3e2fa83c2a71b016c0d1538b88ce11ac23489f483d707ac17f4e2d9c5a36e41628da09c5b0b441638e2ca71317c40f053879bde0b2479053859e360b246ef53839e5a0b2470253818cd60aea9b7c50726dd4dfe15582d6a6fb1894043857307f94dee042853107f94de603d8234a6ef1bec38186dea6eb1cac35152698b2649a28d9c11b032a46ca9b9c11f0356051a9b8c29d054a25da9b7c72125712aee55d850715794db65e88be708c627729b5c21500dd4da62a98a54a6cf0bb418f536580aa085c144c2ed19b61724144535d844644f29a6c45715694c8e1b686e2a63b032c0784289856e0cbc144514d807201ec04c4c6982c6099c94c4c2b8be217bc6524c058ace3012613c19f0322036c08c4c23842e4532606c07b046530262ca859726911c1617682b68d9f17841068c6885bf0b7c36781650e0a1bf42c885930b061b84134809c9807200430546cf9842307216fc7050dfa1b7c36741df8be209e416f81de8d9f30346108c03183a337c66886cf190209a40b1837a98071c3c37e865b17a6300c3288cde980733442c885931806150c6044c0d984e30ac6108c0d0b26165c888840f184545562a18c0499430a4c5a04c21984230c2641c1fd03b1308666f8c2119063282871c42519bd32862128c9099074d6c26b842719a130f600f80f0984b4c8c0e64c2197a632846108c3d0bc200bc6658c2519061c1437e86e126b9320e2c88593263930963b487ab096a135c6128c830826322a66ac76b199700bc2f0825121c530961cd83db184931162f49154987b32846108c3d194e3114023840d1916135c9a64c3d984233542098c3d008e332c9a6c5e923254c760b3857e99ab328461084d70826332e2128c82999316442cb8486993f17840e64c8589a64d32612cc85081a327a610cc23184a10346104c25984a0fac2c88597090530962038c24994332842088caa8eb7331434b8c768a3f1d6c219451d8a3e14748a34ca58b2a165c62991891935328665084131995322606582ba982b086487d45b9807a42aa1c6c7390f8e0e3424885b907e20eca5e9cc15194a33545e9840b191132f610a9338996b015c88c4bd3997a2f4c65a4cbd99aa30546528cbd09a2103c6644cbd8b261654256914b192b170498e4bd3997a2f4c2738c950b2a165c02b83e707814d8e1f59308982b305465a93618b2a164c2cb83f907ee007c9acc5cf096530562c9859726b2444460a535f86920dd29aec5910b2615f29acccd517a632f42738c9526b20f9c2128c88a15b012c856535b8b26165c1fc83f7001e16fc8c946d1a3e21b429acc5950b26165c1df83c10b8e005c1ff4bf9865e0dc25e9cbd30e1e1bf49ac865b17f14d662c885970c92121a656c19f0322) (ReplayFast.packedGroup 6 0x4f1c3f391ef22e609dc0fe87b3072e0f8c10b84851afa41347639017199618041d886a5a64e1d821f1d3d70c8a1f9c8f786fb0c5e1c2435293dd0e3e180c196865707c61e5c40947b38b7a4f5c32293c70fce47bc24287b2875f0ec41d781e08f671ecc82683cf202d446e2428d7b1dee324c88d81eaa2e70a944b74aff88ea1c84a2047e788ba2bfc232896c8e83386c03687408f673fbc32a90068e831d04a0a8645090a170c04f8e1b0e821f9ca0a824f04a608ec03191730c8a505ca0d87b28fcf0a743a047b380721c443878fb71df201ec14087e70f651d06045862f0e1250bc4bc8b09052606b457786451622029c22f80bd0e821eec21a83ab075a489c58d542f9c361c249eb8645285e4f54242943ca2e700e403c9173253151060d785110b4642a685480bca66717cc999543d8df61c2484b86ab281150be9eb8645090a47bc9eb864508ba1c2418e8063021e4f749c784fb0c06501c2849042a85b1f0c21a447782d24dda22ec47708ba25baa11c2a512d54fb681e8d93081a401a943c0d3250d4ec60d4836522394a163f2879aa4934ad42584149829205dc0a5516f80660732734c4512181389606f916e9c37504c92493ec8fef134c89a4745878602bc1424101a84e0184322938e813f1d1470d809f1cd250bc08093f127625052080c215007a50548f181011c4a50ea080c5c30b821c243fb82ff250a040417d4e25853a50f270dc7451cd250bca1194150df61c2410d827f1c4a386c3558e230d2e0a74a164e1b9c82090470d5423842a505401c9422a87f0c3454c4e158422081470a543d85360c144d1543b9a7209647c35415853a505284bd0971ed619447b45439956e115456a543580ba07e2a12c3051531508608781a2a7e35084a1253bf809e4e22734d42f013e1d149f8806d277e4f64a1a8e6917fe505ca1bc3d51edd505e14e9416a86b1c443878039022e043c242844121d2068a9f8d42f013e1d1403693f0a86701f404d542d853627eaa0ed10506014fc610b85bd27b24feca0a94170c8a4fc45ff942d07a64f1c73453f1a3c619149ec87110e1e1bec01c93f1021e068c8608281210a5072a18ce5f1a1e10347384e699a060964734542f8e8a504e14e9412a85b39e412c8d06a857126c014542982660d2272dce5b1ce2397c2048e8c9c4b3894748542780c207da179c05d05e5388e74382411c455096713823f1a1d38961208e24a847026c9fac0ab27e9508612c824119f5507e4e8845513e9507673c82411c41506e14d845313a11a7e1c286650d3d4f8e38186fb27c5506699e85a2a3c706548f182848f031e0441a528786620aea942d28503364a1a942c7110e1e1c240d192850601505e14d89c28e9f1df43a7541585360a3c4c7541385360a644b154118d6e49e2a05d04f27ff194482853e98ca23fba6f6c0df023e45ba6f5cded1bd54f7e8218651208937b632a86531c0537ae6f686511bd51d1604f93df27fe502c9f6806d16120d2c9f6940d16521c8c317821b12f20a4c0d68aef0c8a07945888af708be0c3472083850f3e1d143e193e8a81b1bec38486aaa8174ffc04f940b2819503e38c869aa8170d2c18e8b2900da1c8c181862f0e122c24087806312f20a4c0d68aef070a19143cf8b11271e1f0c053845f09f6502c21a540da7fe4fb2a05c3ad1635040608082baa8130c441828af88f5f1f0c41047758eea07823b8c7710f5e43d2a03c2a512e50bce17981f8a7f7501c32993faa80f3a4432a8e78a7ff4f7c9ff540583624832874c07921d14ffe924806d27ae19149ff91ef1d22195473c93bf1cd20f547435403890a50060db90c0a7ff194c32884851ced4fee3288e76a3df0a944b6481fa3de168a175c81710461e0c3d082eb02f20e123dac7b5103d478e19a808323c54fe619a8234a7bf4fec9ef86fb0e124f6435293f916514fee9ec93df27f54ff63d08384a7f71c2437d86a527ba4fe61888f84a7ef3d242128d34a7eb01ec14253f382d2138a9f8c18d02ba430c14253ef875a13ba9efd3df0bd21bec384865127b21a9459493ed0ca20c444bc829315de19147a6806d00c62c249c783cf1eb14fb653b829f12f14fae0d8851124194fa605380bd082610ca9f3cc0d1de14f961528970a7bf4f7c9ec87090df61a949b98b28a1ff460c87f9070a41b1ca49069070a7c715d436f53dfa7b24f7a9f0c645090d4f7e38486fb0d4a4dcc9eec2a512f54f6e2bb8486a7b3086489353d7852a0a944b453d382d202727d6d2b5096520e637d87090d45027e04f88391f5a095c7e54fad813e20e47d693d2a7ab079499c53d38df61c0c38486e10d4a4f4c594922d07063e129e9c62927913eb67d68e929cdf19ec34f4e5b9cde396c2078e529cdf102c2108e6ea79f1b849e4c2a512f94f162318b10a4930a94150894e9f5b1c0c37d86e104323eb291ed1710b453eb67d6825904ae448c6a44fad8bd216fc7d693c905424f0a7d6cf93247a29dc20582911f5a2bbc3229109084a352291ec2a10c5229ea41cc09f20dd203e40d880e813f20e404f924924794ec613f821aa4931c2437d86a50ca2492414d831113f5492612b8f3aa47b194437d87090d4a2ca49e2922d86223cea41cc83906b63f3241cc09f107239341c18e40907317a441c81fd1f9a4f1432a9051245a4efc14a83831d4e3d2c7ab804f2712)))) (q (q (ReplayFast.packedGroup 6 0x128e31d917312f251a458a937112d2128a290d42d0f3d128e322863b22e62c44053809f115e22c489894690e061bec317870916524f540db8af721820c340d687230cf611442518b1b0a0603dc57885210f3a4bc459544a3836e4304228858f2252489c25183ab163e10d43e287c10f421bd41c286b506961b8459547bf94520d94595475788be47a2290c6790b1e1c0c3178af10f7e1d5c3fe8433023614841f78ef3163d4dc68b9809f28d225a431d8979164606bc322943d162a2c4405388af116244c4317870916521c8428685a30fe21fb43dd843507564f549138af716360c345784df39be612e46ea5173a2e61bec0db90c10c8a18ec9b88484a79f03dc9f7537180da51a28b9d37128d225a49e794690c7e190c322809f0e124f748b9948927aa508ca468507280d523623082a503620c344b9901727cb2bc43f853cfa79e18fc321809f0e124f74a44850d09324f92a45d4870bb14f3ea34863f0c86027c38493dd29124f5424c942327ca19ec18681b10c8a45cc23087030df65014960834b279d52261528846a90f0e541c884f4915b071c1ca86710bb122ae45588ad0bb151a631d8e1aa8bb1c24a3c4af18cfa03dc38187090faa1e1c5784e3b9c763dda58ecb19164a141458e4b198a22142458c53e788be029c8f4500d83ba4b22578c4ed24da1234154867295cf517483246a18a0e168c3f8878710364b241038e6e89331264894469d8d421bb434e4847908e21142ec496f85360a3ca2c947f0bdb06dc2d8409f92de0a3c14d85ed013e18e431d85bd0df61c24a259459130a06dc2d8948728fe264457393c706b64f9c913898713124f8c87c8509075a0dec7ce4ae7813e18ec2f69459036e1c24a259487132216c4a3f86390b7e16f49e39469244e14244c4496f813e18ec384944b0bda2bb4a438975036e16c432e86390b7e16f437d93c7244e25ba4bac97b05262bc24b7c1b70b5a2b94a4490f90ad202741fb8ae712de25cc4ba8509075a0fc48064ae785262b9c5758a170a120eb40468d60a9132b94957948b12de25cca448970a9170a4c5738ae915d652262878399075a3f4a572cae5052625b2576caed12ed4f9e2f485bf07324fc412c824127ce3572a43c31d267551260468d54a35b06c4394855b235a4c1e18792f08b371c6c2cd49698df61c2498345ed813e18eca2481fd0bda25a2a42c06d28a5520e05a81a2a8ef1c84a3b533d8e42155499e54818b3218e4a29546f8b3251baa24c599013e18e4a249452a8ff0a6c4c1547d8a220d8aa24c09f0c7601b4a24547b8cba01b431c85990905423e0d8835d211d132e06f84ca8b37156c2cd547981fe4f1c27d5477a8e6166aa3ac96f08b625b2a39c7f10fde206c406869b28e31bc489b546f88de5152a36c4271aa937e627d8df909e951ae03f8232a8d3388c6068f6ea027410c7f483cf202548960908efda44a47ea711cefd1c45519e22980a923d303dc8f454658d6a047ca31c6d3238e0512a30c3f11f490d8e1b19404a8bf1adc19451e9875a19f48f44efd8476094c77e545b86be43fa99ed33d0b353b16a2d8e7703fe3b12a2ec20d1d11516e10682071c214fc62f4900aa137426c9f85459851e2632a2bc57323792bce1498af295db0a4c576481990321a6aa2ac96f08aa25daa29c4830cb951468548492a89f023450e519fa33e02f2172c78305c9513600f801901690b963c682e504f20ca2a25c5ed289225a614c829112d151262f6894f051e25422f6c29f053617b29a3c109060149369269346a88f413c1068e7aa88b121c407517da2fa124aa1bc479286d510e0f2821aa87b4f144bc543788c225baa17c72115b54e1e9c18e92901f4e1c73d46578cae203c350541b80ae11223b8c77126654f5e38d85570b3d4efe0c48538a70b1beca0151e9a3d210d2993c55f06ca43fa8f7c57b0dc5446ea0a93d69bf3040c2584dd99b9e37641e78df8a11f157484750e78e52423e8d690709033203440c50178e4a168a77bc6b924f139ae9c28e6a9de715ac29d4183830610d276fd41527ae180204fc5c5013d35962888d5f88b65012577c3390345204e06981a28fcf439c3cd47b3a11e34dc695840b1a591e5e1ae90fe8e8309e403a43b1826604ac258409f9c3601b404f43af88b22c4204fc09f1c361d041d88645282a19141d7860192f20a4c57743b1813e386c3a083af039216fc2de86470762094c84d825104fe34642df85bd0c8e09dc0fe85db17fe4f1c6b293bf0eda2004a1b8c4e87c7042417f43b1890a027c70d874107c60ebc4bc8b091622117c2de81fd0392176c37d8709278e180410d879719261d843b187730eda1cf41d88ebb0c1a045c08790c109f62c8c58d8511075a404a3cbcd5f1af60f546bb46018b7a4f1c2df864704ee07f42ed827f03ca085c57b8d7f19261d843b187730eda1cf40f583b11dbe180477943e3875e25e45848b1108be12141f14601861a17bc30643e38b7a41349e3901707aa41121d8c5bf0b7a191c9e38277202a07ac77b827f26663b121d7c3af282a1914036825104a607242de9417278e3594a1b8bfe875f01b41d886510b7a4f5c32293c70fce47bc8b9827703fa176c30083e319261d843b684851d8a0ebc80a43e38ca24f5c32287e707c5180632893d70c8a1f9c13b81fd04fe446a1f1c4851af50ec62de93d70c8a) (ReplayFast.packedGroup 6 0x504451954d3869a26caa68c993052a27f2a67c47b28012d3e1528b4ea99b1bec3848509298a06dca65d227087a430277bc295211625fc4c48ef71315532621e92272981531e1b2869ea97b52f44e154c3a98a5306a618988a96f5304a5b54c585265312a60c2a5298153161528b6aa96f52dc4fa54c3852a279a5bbc29316ed52fe83e94bf054a53042888b4ea9830a4c5ba54bfa97e27d428889c2a97f52dc28894bd852a260a83ed4bd20fa0a4c5bd54bda0fa27eaa5dd407129151fea5c829328fd52e61ae8946a96f0a544c6549f82ea527a7f4cfe9208a102c81154a78026008404c42b18e120ac417e94a722ed2d365a6829313814c5e0069316969f0a4c5a749019202115423388e6a96b0f3c62754b39b4200bc6784f539ea63ddc1e78f4490271c4438780cf10254d5638186fb0af24d52a57c22901114fde9fb8f828e4f1c9c1c2481f810652621f0c81f07c145568aa94aea9631c8c1c254af94b6302a8aaca5b22a952b679082c51cf5195e301871f0cad52ae6a28fa9081a3e42a54c62920d9529e01382baa94b17d41e34fb59f6e19447da54a3881a3752a50d4a10a79525e314917aa45f48bca4b94988d3f1c8c34f54a18a76127c2c3549f8e06099c1a29498a93b3de43288f76a93701743e853dfa7be19543299062a933187c11b5497803e0aeaa4ac5f5077d518e1638f0ca5871c0c37d86e082f719ec0bd42b1820a0ac291fd4872585442e33c812094870d341ae835f1485294e0e281c104dd293e5298a4f2216141c4754a5394a624c2885c511149d2e861888b88973b1c8c3938bc8970306a43a7414ba47e052a529c91f0a0a23d2527c9190a1223c251ec1a9147a051c92081870e961bac8858b80947b047c08e8ba094731c8c5ce8a39147a293ca318a52973b490408f811d17392406480845311e1524e1af922ca92306a41ae9407247e0502920c1a906ba4904a03548f83524bb2520c35d069a2902a46c35d069a28c251fc35d069a28faa44ca61052a51fe1ae835f146d29861ae835f14c11f4638887030e1e1bec3e854758c524f42a39c61d07f551be1ae8878a8d3157c3cb54638cf6048231bc4a30c6e518c31d9412a8c718dca25545d8e221c3ca2dc07900ee068aa15c46f08aa25629fec0d306620ad2277c05b0785060e33c83ad030613ba9f2c2ab24d94f3e56b8505159118de036863709460a7414d89fb0e1250549ea89a30c8a505c33d830d0e4627443178d5f06b6279c284845302f51f6e284817ba3d24f3c0bd93fd0fb5357e384922712df17d49e347d1a29207ea31bc4a30c7218ec31b8d5f0b3206dc2d88af312de50f41df87d1062e0a6c147898513120eb41888f588fa350f431d859912de18e414d828f27ca1c8c4bf8985131219ec28493cf0fa2205c95c4d5f8c7618e42518af3051e50ac036947f0a220a6c4c2835b0622357a99ec50d267950ae14d898ca7cb0a6c186897ea57f0aec18052bd8a22303a948c38f09b122b645684dea38f0e54a154b19832a0d22579c28f053626423c8c791064d2bae35a8553023e471a50bc29b13e91d3e08e80df26fe1d3c0a048b784a6094467a48b58086430a423d26900511f061208e1c8deb4afc95e4643838a070c0e392908c031c240848601187e0e4489881c3038e0c02300c63f0c861c241ca88ad2262070c18044a3894625a4a2d44a3894625d425186f5036e1f0445a86fb104e18042d88ae5013e22dc575850921f2285c579837b06ce3f0a37ac8b5013e1c249f286350c6e516c4238b19116e18e42518aed15ca517437a831706223dea37ac4a30dea2baaa2ec47528e922de31b86390e12126407f948709f645dc00d83c2908f01b4a2d46f5908e1bd445b4aeb92e60a4c5754b19a8ba144458c84991155517658388a51146141c2ec8499160522d62518975116a06dc25193e50b625174574850f15c9517625193e5116a06dc2d88ae515d2027c98483991ffd50f60db85b10c6e18e4a2e540783520d741c253e58f82128c30048b5894625d4251943d116a143457648b589462bb4188945b280e50f4a1688b503621c8431c84a3116e19ec34d88210fea51bc2d148b795c20a4c4b548b5a80e18dc31a809f0e1203f418b82fd116a06c431c87030df651bc9f2920c916b22d415788b6a8b7128ca25543d89462ba2a03c7c116462ca458a850d0e061bec188942d280e2caaa16c55728b5508e28685590f2f0c443cb48a183520d9488e88318cca503a35cc45323f5191e2e485cf0c8d04862c781210d7220c2423c6370c6a128c04f884711420a4c44f4a17942e24e2450c6370c6a128c04f884722ee0a4c4504ae995d20a4c4b84af395e625f28e3c145238e44da458c6b725de22c2a03cb150aaa43fc9f2c34b0dc14dc61ae834d143522de1b98afd1e7522d645a88b70bb1285e1498a16a5a31594a314c0f8e32303a862c1932189303e0d58c0ea51704741aa9120a2e7070c0e382fa981f0d9c607511ba20a4342607c55f28e6167a458c8290da520c63f288308ffb4b441ac811d25151f0632484a322351bd60d886f48947191431d91731622163c04f88af116244c4a3486fb0e1225e405384a327aa2bdc0d68499163603dc4b48b29061a1f0459181b70b5a209c87c8569165628a458f8365223a047c60747c192f206b4a1e86f58e520c3428393e50b45)) (q (ReplayFast.packedGroup 6 0x28dc4d141a58c6e1c3c38486570c72069404a8093036618d418b80fd2686041440980b50b864aac1584635834a18dc32b863504d222c43e846358cae19742288639034a06cc3f885b1287a1c0c31a8637221251ec9aa80930c5e1fcc13292a9128e072449e82190f020a4ca4987da8f032d743c047db96a628c42848b6e8f031c8c4db87810fb5251e15a801929bd1f6e4ca8999133e442c4ce478186be1c8c33d87db05561adc632878105a91f6e3ed89aa927b24f44f88b5d134a27fc4da89e90d6a1c7493c47f383661f4413687f3024e5262458c1b30126054c3f941a5834a03f43f881b71ded1fc632b84738c7252120d2c637297e18dc3f881b70cae11cc5bb8189034a18d432e93cb0c7222c4599867b0612527c39187030c5e0a4ca3f838516b22de43cc858f0ff61adc35a8b3f23e62dc2458c6370fe206dc32b847316ee0694a5c89a116ba52c4391867b29021e623f8c637297e1bec3f886570cba51c42d6853f0c6e008c03c807b192e529c31c85ed287a18d49e5845101161c0c136834703a20ad48bb88b10e061bec3708946945f14242818b468eaf1d5c5a88b6d0a022d924a3c2930c5e24f43918311145e4904a03811d0f3a2cbc59d8b3d0a122bc249ec293035a538c59b8b4325da2db2458c6fb0b5a14fc381862f16ba22c44138ef3128e1c8ca648a390cf224fc49e858f0e461f6c15592c71e2226fc28789d8927f0d741a6893e928f252c4e98991134a29044da89e901520aac51e48b196ba25344a38723134e5324458893d927a523c4ca48b18b1e1c8c33d88b10fb719ec39189af0fb626a2a64c9431356523e08e9240934f1c8c4d389d513d6271c33d87da928f252c4ff89a5136a523c4f447f18c6e52fc32b8637293e11cc31b8657128e2ddc59983090cf618e439187f103920994381862f035a0a4ca3f94b116b22de43ce87990b1e4bbc3be82d5167e0aa41a149478c6e195c2398b77128e26845ae87230cf6501c3cc9481297f09a43f854818c5e18e44e7858f0ff618d432e93cb290227e4a4fd4e50fe31fc43e854818e0618bc97786b5136227b49a281330a7a01eca4f547b8ada46f28e2c2930e464ae4a6b869a9e633cc479c840b1e6526de39189a713aa26dc4f9867b0b1e0d34963510b8a9e442a599c29316652dde5bb89f695d70d9c575465788e61bec32b8451280252da77bd45d28e12f5e22c8bd697031954329906e8caf11cca5b8657235e11cc37d94b7036e195c413907d0e2251c4033807900ee517485a80fd29862e0451b8309054a3bdc28191c49def06dc37d90c100da2d3c1d18485087a043c7a94b81836e517407e863700f201ec89e86fb104e022c77b8b5d1346252451f89dd170226caa38c06701313bde83e8723036e18dc38887030c5e01f403d807900ee5174779913d216a03f45ae8ef68caf18dc37d8473296e41f432b809528e201b45a7947b29022d3aa4ec719035a0c4497886652571520637d91bf21f2121421e83a3203a41941e78ffea8f7533424291bea8e3195c37d8473296e41f4a68947106be46940b48fc28caf11cca5b81b70cae41f43888067013201e403b945d216a03f4a618a37061251ec284806d169d51ee3f88f7a82971c8ca6889492912277418881a9280e037c2b2814a8caf41f423994b70cae51c603694418df606dc8608709297a121428494c88caf41f439194d10cae2524a448567062252ec3ce879b10362034a38940e8caf41f4a68862f29d218a41888656a83305a48d2533d85a237ba906c2a5238947be1498b7ca38b0a4c5b1502793ba0a544c347f38c721c443878063021e520a3f8c039022e043ca2e80988e8706c42d14473a8f65204390808b0c6e1c44387886b0fe24d0c2398743012a024c0d990a308de01b40318b4f0052510409191c48e8711cc2379481062211cc8f79027035e520439085a30fe61d0c3fc87a1011602f40529407146947be2cc94bea04f01b4239859929022d3c301848b208511ce3f8934310d618dc2398095012606cc851806323da0462239c599297e11cc1889480a02f102c8134473a902405c2398e6f129111ce23994e8a02f06c4a4087210b461fe43d094bb293a1fc6a40859906060c5c3f88a37297e19ec0d7872108de50623f8c7f10b324e2ca744e6f8aba1e5a3f8d4810b321fc4a5f86fb062e268c33d83030e0639bc0d8920d267a0d2c1af89dd23de27f2737c7211cde20843fa81b1202d39be18b89a3060639ba3f8d4810b321fc4a5fc06d297d1fc60d8831713460c0c39085a30ff21fc43d094ba8fe31fc440d8e6f9cde180ca74c06d29791f4610d80550fa128de1528a3690271c2408291cf016a204c01454e58e065392a73c21b00c607eaa40c06d290153961349162a11f1ca48475481a90241f2a71c29316fd1d463a880bca9c3141c28694c523ce2d8aa6fc0b51025537614a893aa9b70ee493d549b938a114c4e950a981ae12c22ced0a90b394f9e14992a3860a2cda5aec31125452ce607e949a94632ce45ae8b5327ce2dba34fc3650cf60c3434f49a39462268a4f1c71b25051ae64de898913961ae44f15467938a26444d289d328ce27a24a6c35f06ba2532a6cc01500460262a6bc67b16611d5e1499277166e2d445ad875716d922fe14988bea9ab0a544344a3785262cd2518c29512fd28be5178a31146e) (q (ReplayFast.packedGroup 6 0xd140e481a301b60aa405182d90efe1dec3e18783086a1ae41d6926d132d1e1631786390e461bec4a689a702f616b43c28945137a501c287879f13ae1f0c2b486b88f0b14fc2c787230a0614244dd8941130615a40d49407015226fc923879e82f71c8c0bd8785133a251433d8c1f280d1e163918785257225043ca882282f71c8c4bf898902f6260a3abc72313aa272c4cc89b90b1a19e407b85092572208440b88230fb21fec3d084ed0d6a501c24689cd128615b496d452181d2052c2f6943d036e18e437d862f0f5e1e3c93b8459052614845bf88270ead148614981ad27ce2db45a892f1075a14823c7c0e9029617b4a1e81b70c721bec31789c513d21e3c41389df0a02519a3c7c0e90c721ebc4c880a9029650f44f485ed138a26945ae878f0e3a526c1d686fb0c5e10d48f487c50a021e844ef940721f2252a3a7c08d0e9d0bae33d8723102e0bac3c1878d04f24e9c0be83268f2b1e84a0344998932522a3c0c2af14a61e020c0c35f03010b963cc878d165e0b923c5c55b09251e0651c89f122ed11ce3908507247a4dba0c0c6b70f15052e23980e881e709d40e780fd01f2064c5298271068a08a415c85d5214503a637d80e90c6e052c9aa81b7104e03cc0d281810f2a09bc0e78781036e1c4438786fb2182046403693a9088212123c0c63701d206dc0d2818101e61e5410c826e81e718dc074814b036e21ac0d28a53128e003c07983550df643042d6856b030903ce31b80e902961e04079907d01fa0ac418481a503024d5499482a5147e098c10c8d291e721f462098f328f0303f408787d08303268c0a5c6fb01e603a40db886b0c6e06945298657029626dc0c0879504e209bc0db91a502ce086408c41818df641f431780ff01fa530c158893d0b1a1c64152835f173e1e2c650414ba0fa03a40db81a50c6e52240a5837504ea09c43ca80fd05620c243c0414ba91241f443581a50c6e1fcc15883090302052c13781d1043234e47c3806d074210947a6414ba0fa0ac418480e90c6e06945298229128e052c131878184323cea0a5c229036e1bec388870f04ea0cd40d1814b0f01267e05c8d38928f21ac8f541818df603a40db886b0c6e069452990c10b5a15a40c0826f039e06141aa82190e221c3c8ac8119025e01b486a80ad09090d560c9819b0112428a0c2c61d08720fda0c0c0e9036e21ac31b81a514a608a48ac82190df621ac07481b70c6e0694529822922b24304388870f04ea0cd408781a308821e02079c0e9036e069431b862f0e1203cc4a3835526aa53441ab86b7106a41f43918b5d05620aac3c58185030218d631a93a686ab1bec079894701d206dc0d286370e12267c4d08827204e158c41a80df20fa0d5408e8b5d056219ec9bf82ab0efe1dec3a98783224205e417449a1928e41f439186370c5e53441ba86b704e21e5407f80fd29862d7493c82b081e721ac31b81a50fe62bc407947f38e120c5c51e40f3a0fa18dc0d28a5310d626dc4cf872301d22d7407994068f03018c05a414b88824302079d07d056219ec5ae94d1129a1c8c0db86fb0f3a1e7c3cd881b0f8620344d08699218216b4228853f0da61b6435a865113de263c2b4814b2882104c23d921713a103a637d907d0c6e1c0c0748a370f0203cc1b786e081e741f40748a370f0252dc3848293054a0c4451f8b41146a41c408e879d0f3238943c3878d16c603cc1588317239e0aa487e87f316e527c60e8826e81e70aac93693a724fe5314079929716e51e06a5b87090cae1e044f8483581fa27fc3cac7110e1e187c11b881f00fe068a3c5c67b06120aac41a878b0f2a4e9c597c17d06551e060d787030e120a4c152835f06224d4c5a08b730d6e53844ca878116c528de4358637034a294c4db8a3715e30dac9614a418e061b824dbc7030e1e1c240d9812706d24aa40b58345045203ac07291ed214626dc9554a3d81fa473c08289ff14730abc529832f245e073c13a49f193e252da51bc70920fa52dc07489f18cae0a4c152831126a628d460794e116e5195e15291ee81d31beca5b81a50c6e1c44381870f13e203a4a68865703660dbc372827504e215ec9be861f046e207c622807f22ca068c07e810d16ba1eca32bc637034a41f44a38657133d28c62b786de8caf0d5408e8e25204e1c843848311280e1e743cc87870f1a195c158831701fa473c1548327043a27fe65e826e8caf19ec155927f25c60ba4936832701e6530413c9297131503a6a5b907d034a1c2432b81b3128e1adc1ab87210b1218bc384831103624bc44ca879d0f321e6c813881b25de20349b7867b226e5304158853f09320c5c8e780e9057527c64358637034a294c38887030e1e1c244d194d10cae06cc0938369255205ac1a2822901d6039485191ed034626de02c80b12672191c15c4657a0fa52dc4cf855f06224d4c3cb85070a1a530481380ff252e195c4f749a38df618dc381836b0dc1268683e8b5d0d3619ec158499fa9ba2522409c1af10252656286855722c1251e84589b2903b35bc81c881d084e108c7f2493d8ada4692458c4510cb9204e046855d234d1fce2b793768fcf159c3f346658cca1a723c2c3ad0a121e1495c47f1811a11646a047af93a60a4c5ad478fa9c627fa3c2c7af23b1078e02781e28f030a4ca4e8b73273e531232bc295131518d63c787848563) (ReplayFast.packedGroup 6 0x163498953058b1616340618490a5df033401452e787ba3362963c683225149e6963927919514b1e2028cdca4f34a9493c8c1aa54b107c66e527980fa49e40b2927f999e106c66e5279a4f2323c0248098a4f349e420c8c1aa4f300ec20a8401199e4c146545277882e3372931c52d096212b434392269873179c61c50b1809642c2929c73322ad491e3928492a47b43ec917c5bd2381439e0d890e6a41b00f402a936aa3e70dfc3428714a3df021c98651c580c247128f5c1b70b5530660088c18a3d3004c010809a9ac335546b083cf1b0d4766047944ea38b17f41e151b1a70e0f5473551a78d1613ea854c63b218e42a414351618cd60ada8a1c11d23ea498c9704dff9bfe37542048de6a23742f488583fa85d70bac515510d823e4b82334c66d0cd21c5235ec6bd0469442e055907ea15302ac11a50578c7640e69d0923aa04f05a487849eb8d820d22194d2a5065126be4f58353135d1a06340867f0bb1405631d92e49fcb0bfc8ba868919112dbe3478b6e9fa30c6c41e4f7d8d061a8a79cc3b9227e066c2264f33863a086a788c68527a93be623f863924a53bde380937487eb0fd42274ef38e561b7a765c3b9254d3ab607f9227023200ec751c3e9232d39a634184fa895312a429e4e3d852a2a2c14989629c4b41f42878e1da41a409a5c4cb89154d384e1df94951ae717e438a4d6f843207626b4c30905612e661af8b98969f2d3ca5e43a78bd20e9a14ac2a5052a2542697d1b905161914a4a4d2181d603941c09187034604948f64d1da5d200a48c38055051533fe4b282a515b533ee0ff820b1d4932860e1828c9927004c00d806e80b7016c1e04b99869a2e622a5c54b091e415a602cc0518cb0a9414d8b14983f505c4b682a51611303e4fd829b165130164ee829d12e12ee61ad835f16192eb62808910975719e428493ee817b06b405e91b1070913be2e484ee973f01bc028805708992e265608603157d18d602483a282f318841fb417782f205dc31a4b2f8f3a1e643c3878d165e0ba25bfc57b0dcd2dc688d90da96df042493d90d1133250725afc6f70e021a8a5adc7030dee196a5acc0fd06012d5e0db873321812d463988660968b00fc037427f84fe205a5a1cf4107b63da241ac5e71069209e0db8826967f18cc8ec4b3d8d0e4b9a59dc5e51925268635f945687c71a3c1f149998bfa509a3e2c36d228514762c5851c8a3f163c28f478f93321f145e284ff177117de4d08315167504062fb81008f0b1e143c74b3b86162e2221ec43d271d2cde6b48a37946e105c20f84051aa12cce5998b37082e107c6954b379a5e10947a04b339ed63d2c20c8d36946719141c98a3328e52cc6390859e9553101479f4a91840a08447654a3d8412083c70949ab9d463df41018e3c8e9f092c3a747c5933214343e24999975a2ec42838baa849b09344d58d7d048a39e2125c24b133128e630e83f6946f28dc20384191fc928de6ad84011ae528ce010913084970984125825d19f526664cc8cff048e34724ccc25f133128be556846d155527fe4ff8fd107aa3fb24ffc3db079a40524f8cfbf07b23e424f7c3cd07b60f5c80a49d7a2da131c25c8df4902f015440b49d5832614e24e6cfcb1d5a080c72749b7a87211b49a649ab849a3be24d3c50f0a122f7a4d1c30b062a2e424d0caaf061a2a42126c24d048e3482126cd07049a38824ceca79061a299a4ccc24d04c238724c2c4c71b4d251e20f84051ad9251654b830d15ad250e304860717d924fe25d84c520ad22f62f0906e906b178c2ef8e90904717842f285e7200d205e2fb81f68fe73d342608f748fcf142428789088fb72a8c1a88a108f8b140c5da47afa87e2b6a3c7caaf1556141c5544785a79e14242888ac48f072abc553850d15551e068059067097241723bfc67121511dee84d84a28eaf2f241868b868e9f352c77282451c991ae6388870f0d674ad4256469b8cf60b9a0a0c753028119ce06b84de8b77088c0938369068d1486111836b04d90bae2a88c04834b03343394181a3fe44348fa417ba52e160a0b8c12d2941052e0db86fb0e12532a082c35f0fce501a079c1a50c6e1c240a581b701e620d431b80e901e6052c2f6943d03fa148408281b70c72192437d8293035a0c440b89355104e5234a58879d103605ec5988b3d14661d3c5af417b852628bc8e2410596ba06dc31c86370df618bc0829355104e24fc0c082eb137a275c287845302f50bae35988b102f5060639189ab130a272c4cc89b9055619e428482eb0d35041639186390c5e04142c785bb13d626bc0c0899c8b7706dc37d8e690c5e18e43918105036e1bec3c290f90b761ace2848503137516ee33c858f0e461a6c41088170fb21f0c3fd8183138e1adc4d4410593aa26ac4e59411133103ce0a581b701d218e40d286370e221c3c38480f3062e03f48e781050f02008c05a81a306720cc413840f3934603a40a585ed287a06dc31c864903fa14840b880f285b31ad436941718df618bc14981ad06221c8c3ed92f106be1e743cf879b10361f0c40691c5218216b4228853f0da61b6437886b10d661a642ee8171014e10cc21a838b0bde0f5462788bd0b7505c65ab8509168903ce29089a3029603a40d2863716ba06dc37d8e690bda50f40db86390e221c0c387862f0eae1e141b48171024e15b413a80f302d6))))) (q (q (q (ReplayFast.packedGroup 6 0x3bb4329919b10d23a4622c89029467071432e904d050e0a1437d818d218228cc7f690070ca621a4237892c9467175c2e28a331d2141362eb8eed1d22413420b904ea09b12d483184b909864164a7590689ddb071432e8fed1d6a401c776865304f2232a80bc07d1d223fb47bed511200d3a467489511080240f2748d01720991f1e04f90aa852b015c1c88e91038200f40148295230e0a2c85d82850df652941128f7d0c6d0a563e3950d00da0a52a5fd18705160a1411284a2a773503431b4d7ba97e35ec6c947c78722015c0e0803d00520fa432e950d07ce1f1c03693b91af752fca8b8d7aa77301ec9fa807d15164ee4a88c4172a211f1e32e904d00da3b544b180b91b2601ec9fa87c71e01545ea5f84171ab13a461f483e71cba39dc20b8e90aa1b0fa41f3950d1d8a53fc20b9512aa2b07140438028a18705a48615513aa26081c1068e16aa273a440ff8ed4aa1b0fa4a8982071d92544c1038ed9082e5432a89c3e9209e543420b906eaa1b07f487d83e72a1954462028fe2aa1f107c68a550da32a081c75c550b9c0a131c83243bb87220a1c8cd82851e2e1c24a5283bb230d5426148829f130d541e2c385832a0b14a426f52b3a566161aa81c1710b05540600f80b4a9ff53fc70682071cb953fe10681ff1d693c5e2e78f16a9fb081c68654fb85420a4414f898ea9f34e8404d4f7988b22ad2253c4171ef10eee1c883bb020613e425385d89c1333ec70482071c7d33ee1068cfaa9ef18ec0795043861a254a761d04320a63b0aa7ac30d152d53ce13a807b04d94cc637c9330a9e308441058e84a9df0fa432e54ed8356151c249549f870206dc85a85ab0a620214308548f81fa50d29a3c4a30cb54cd63479346a6570fac03751d9a93e398278ec5290efd3c5e113883a99ab17c499a4121884a048478a4c3ba91e46223f5d1d912d91f1e13c8a8a8d2b068c08b82fc8c9b0ff4308932a8c9710dc8e24611a3de466c1fc452f810210ec1fc44918a5e05e2090c4910242109c6dd863509ae3ca2248c41f07d63c821cec4d70c69088661d8437074a003400787c90785048611083eb0442107c09083e71e2d0886209841f073a003c09080db23920e9478f8e6b1876203a090d4ed0fd613441ce84b5083e104c2138f211e3e3c9c79280870186139c76d93631e5a176c2f485ef07aa38bc63a820d1676313c30887610c9a192c34a87730e721f1c11083b30242124263accd510111fae2138f28873b107c790839d073f16fc9b1439d873a107c9b18f20873b53b425a838f083e104c21385c5073e0e7463a8029009a3c7c7908f2d29de0ff41fd8c3b1e4a14642158f1b1e4e030c1ea84e70fd531d6a76839d0b7a12d420984271e3a3c7c00c80bf01b60ff41fd85190b6e10ac08183c51e4a3c9c7968f1b07aa17bc2738c749e3b134424f83fd1e3953be78f93af1e5153b606d8c45083e4abc40754eb8a5212c2a74d4e905920b4478954e99b8e0b146dd4fd18d0a3f420a3c11d06b2051a8e1c00f007200f48e154e58542538e1528966a9c310242078ffc83d709e40f554df86fa0dd2a6bc279043d53361558f04a437165490d4327823a0c9a977c4e3275e137a409c03b25dd1f363e687ee86571bc4195435788de204a0bbc35702ed492605986692491532e34286aaa99314ac25547f38fe636faa60d4c11b2e357420b8d7ea98b107420d8d5aa983530420c842520a15306805841f1fe152fea5f8419084a4132a5fd007083e3fb2121cd0f0486348aa5ec4171b1d52e618f8118a943059c13a549f9e2a0b246eb549b8bc6177c8374df9a496464c1f385c11bf1408e25c8d829aef4134203903c928f526c4a39023082635daa4dd0451b12101c81b54998b7a0f12650c1c51941523e86890a0a91b49ec4cc83e2a9170e0439a863b0e294d36188835f05ad493639883190d55491e914816a83c345dc32d400b80160782570c37f07020aac57050538be2183a6c7c3971056106420a8d8e9feb00ec9d4815121a937ce6f98dfb1ffa13048294df39be6131c25d8ff4a393012c9a64b2f8bd24d8a3bac46d248d1a9638d924c8b6b01cc2da45b7825a03622dac5b70b6a16cc3ba821e8b6f073418487610b6e1dcc10f43098d4a07320bbc309055619ec35b8b2f223a0c241558176904b266405991c48fa704a40da856d02dd1bb62a692a123922092292c68309e913b637686eb091e13b429287e50fa516a639785a8a90300ec078547f807228da9f7c13127dd30be01c8c2ea8e311441f6546781020feaa2bc129036605b2932d2650da5513e36991f12961510637c91288b5315ac2d448a1861a2282a1fc6bf0dc950e62c392daa84f04cc3648344a27f1a0c89f541d92c211c456a541788e2272279cc6fb0df23ce2a08c6fb088d4fbe0968028a7cf1cbca0053cf8d7e14f28ebc13323ad4f2e29493af0b9e12aa1d4c4d1007e0ea29bfc04526054dae02190b6a6ab1ccc2d453058e623df2973c7331ef920163ef880498071ce460152a58ada4e6293fc16524ed49e62699150a4ef00e49814c2f80fa00a23eec07b0051145628a92e71985145628a9277191d145693c8c2f24fe32e4661858d0b1212ec28a93050f8e1f7293fd27f0b7e337420f841b080a306c6679311195149fe9528c1b008a464c268927ea69b17a41d2531380ee01f485c530d8b1e) (ReplayFast.packedGroup 6 0x267e0e18025000520d64cc950d1c79208e41188351cc1194e01b8652894f129c32a93e88ca747841cd44a79fda194c80342db9ece129c7a2423f80da08fc87d86a900ae16f488c912703820fa432e83911022298416d950d000638f44b180f91466267a530d3df212e1a5c1968653209d0b6e1c88057038243ec2de91191332523c51986a91022449c0e483e905b6267e5308311133d0b6e2de948f2142266416d89629023204467f4a61869628fc8fe876f14c128ce0d98d210231267e79d8f6d2316267a16dc0570b7a44641c8872306263dec51980db022234844a494bb06ba1e743be82da94670c4c391811922ba06cc4fa89492976141c1ae879d13ce1df486d82a905a92046150829f13f51eb60c68118852b303c14e93dc847f08648938057007a08640878117022a1eb41c081c107d219741f3839110220994134919b052a17f4889918918764464a2d90fb0052126c06a8341047e4f7c6f582a1146508fe6918d15047e0a7ca694d2393ba0a7c55f4d159f86371c2638f96946728cc68a82a512b534562639194877728fc56d8a11159e2afc6f68ad4852b20441328057007a08643d681c107760a1c2de82949023015c01e8219021e045c3d681c107d20f9c1c88d15044a00a44088b371a3f49c485e4d19851642ec3849129294920461c085fd04fa446495a92691876204422546ed947e2b1c4b18a1115462b3c55f81ad0dd9345602b87ad2336086487d85bd078e44642df803d021e045c0e083e907ce345414382958df60a5268ad19b072230ec59b8c75005212941ff4c75870202ac04281a29883421c7da4a338caa4ffa3d6c219133254341f4865d1c79111656e8aa315b605dc54c44158a1a13fc56442958006009400f801107d21974a868057072238f4851828723361c241e386a309f20c7c06b9334847f086487d85bf224e0fa432e8025003e00441f3805707220d745089229047e0d7c56e423fa2060ff41a68b371546099489e421f84c64f62038ce07098e419a002d0231b15000e001823f082e0a5411f8655043e01c400185df2a1a0f2402b8391088a385c2f8860f1002201c3b687ab0832343c0f58e2704f200142008415073639c474684b9185e01f474085d3275d111614a823f0caa087c00185df2a1a0fa41e48037088a10641cd8415096a131c76c85f10d9e20243b581cd0b42093c3d688b71a96363c01d93aa8f5b07ac77f91351b6111163d687a70ed61cf466585a10c1e17c468c81eb1d2d08fe0388295000608fc1f49050847f177ca8683e907ce0f24328823f1c2217c430788010ee61db40048e2103d6111211fc6510bbe094c01b81cd0ec61cf430785f11d91087e03882950006177ca8683e907924f7c10f90451cea3b0c129803725f9087e1f493df00e20a5400185df2a1a0f2420b8e871d9a00dc2f8860f0fba20246c4876b03d6388c0e6407180e2000c20b83e91d920a5403886510722015c0e0803d0052000c2ef83e92a1a0f242f8860f10021dcc3b680091df60fa41f381eb1aa10026120800880e30fa4038905083bf086435440718722015c0e0800300e2106468c8c2f08023b02038c2950caa0e4402b81c1007a00a400183e90cba54341f3841903be30bc03d93f50caa100477a827900e1077e2ef83c90be2183c40387ab10021db46c48b371b1e021c0408d23050a09e4545800504320e6c69b84b50972077c6c08f1d1a49000e14a83e907ce0f2402b839100063adc7f785f1047e3bbc0e281eb1ab61f7410f8e5e8fbb31d4367423f852a0f9c0018eb70be20fa47f7950d079209e411f8e5f10461b3c11d880110121db43b58005039908fe1f380031d6e09e414a83e91fde195432e950d00ae0e440e0803d00521f746ad80b9047e52fc4c747dd8722015c0e0803d00520fa432e93f500e301b4545400387ce000c038825904823bc41f483e700ae0e440e281eb1a02087e01e8d51005107ae0e28057072200e43ee407180060fa41f3821f038a01c472a81eb0c331014729421faa1a0a543288003146617741e485f10c1e20043b9876d00120f9c0388e1e801309e430c93890012087a0f5c3e707d2395402b8391185e3102038c2952a1a19442ee83c9000628cc2f8860f10021dcc1f483e700ae0e440e0803d005201c40f58c2f00f642cc68f840529ae345268fcfdb0e823baa0f5c6510bba0f242f8860f10021dcc68f8d5303d635447754d1f80e20f2468f8d51810e2cda68fc6510bba17c430788010ee6354420f94d71a3d354630c841f1a3d28ce1f483e700ae0e447598e0d038210147588c2f2a1d000e14a86510bba54341f383c904a6000c0e687630e7a183c2f88eb880070e4402b83c907ce0fa4a868295146600e432885dd0cba36ac75985f11aa2183c014880100f61dcc7758279000536ae019839100ae0f241f383e92a1a0a5451980390ca2323432e8ee918a636ac6a890d700513ba632883e90cba0f9c1e485f10d9e20043b68005080a09e468a8d5180da226a68ac03900ae0e44617802900f63ba2519c2530bba28cc66581cd1a2a354c01585f10d9e20043b68005080a09e46a895151a3d28ce32885dd0ec61cf430785f12a1e3aca14ac3e907ce35ec1f38295104654341f483c900ae0e4401c9017005207145198eed006e0e6c3d6876b039a08ec1298f009ddb071432e8fed200e)) (q (ReplayFast.packedGroup 6 0xfc36a94ff090a356a4a9c0031332015c0378d5112a5356e20c8ec49aa300f401f94ff00721b54212951292a7000c4a98e3d0e62186c32d495392a6334e546829312c9254e4a9944a94fb19a4258495380ae000c037803d0072254c6698d5114fa09d41a5836b0c32356c6c0c957126e1444a344d5b83621c84237855b09261fe43d08311070929fe1498a7e94fb015c001806f007a00fc01c8a7d04de354e994881c94fb015c001806f19a6254c6a98e3c92ab29f44aa4d538c36470c32d85c70df21cb4987858323ce161a6a8cd5312c1334e0018e3d19260e440db87351a3207862de85c903c1254e71e8057000601bc01e803b007206cc577827506960dbc30c895302da04a46698cfb8e6a4692669ccd312c2257c2a28cfa99a7334c6a949539c7a015c001806f0022266429f8cfb12a635446a9c293151135460d9861b0aee15b439a8d190b9212c4330847f269217e48944d19a4724f1a4a9c61b00ae01bc0088c0912c2255439a817712a60dfc07e868f27020c0267dccd312ae144418890fe99a70a4c53f8c3b88ea30962888311280929f61498a7c8c3318644b34aef86d24632573c2ff0d1f17e4347930e95b73a4c0ff8ed694c343540b649fd825e52ba1f0c7250c0614441f0499f8356151c8be498599a6109460948918a2218241f048478bf21a0c987483599820f6c64647af99f6385470446d58daa07fca7e46d59a2e083467c46538ab61554561461b8c7225ba30cc293151d129e421829311211296a2d9482878f179c32943b988e2115c4ac42f7a4e20f8ca5283c7051617e492d427f841a2614573423f853e27f2074c965053225ea05dc2f715dd01ae34292d880071ebc1dc80e9047e0fa41f383c904fe02ec32a861b03fa01ac10b8619094e000c6bd801f0949186e1f383e9017608fc9fd827f0f5e03a41e48115094e37aca86911305923caa30cc21724e211b42388457139d02ee074811501750ebe1d78978894b02640b2939885e725e49e28b22817702ec0fe83e90cba386c02b80bb2a1a17f488c80e903fa0bcc889827f07720e044cf823f07d20f9c1c884a508962cdca3f8c3b022e516c0148099256a09f413681691cb608349c144a5aa1a07f44cf823f00ae0e4430c9189187642f41378c2f094a444230cd50d0bfa03a40fe82f307720e044cf8057072202cc8cd822523de01a408b8846817709fc3d783b901d20fa432e8619042e258c53b80bb017211bc22c861b283a2adc20d86450166112c8cd91cd23de087455185a9254a2b7450887db2285186e4b1846f08b2507455b86450166112c8cd91cd23de2a8c2d492a515ba284438e86d48c3309fc3d783b907ce08fc41183e90792000c00f861b0dda186472f84011ce1186620b86188c37007c3768b37192e20d430d8417080a106c6e58fe102d20b447c5461b8c3610043299037098e379a30dceb70c36375241ac8351ef91bb693894730dd920d620b865320c6131c701427f80da09fa30dc5f10066309213fc7af01d208fc1f483e70792045413f950d094e2b6a13fc0e914c2043c08b801f106a0ee41c0823f07d219740ee85fd0c36386c137822704fa09fc93492b518760ff485c4adb95b6346441a87af077203a4181823f07d219741f383ab2a1a49c44b18a77156e09d4053834b035a52c43cf87c308620fbc59b4d1987d219744084adb81d2045441a87af060608fc1f4865d07ce0f2418d8b571c36428413a950d0696129c56a910121cd298641a83b9133e08fc1f4865d00ae0e4403480291c3608941374835877203a44cf8057072200e408b810f106a00a4a2e93a0906b08fc0748115183220d488983e9101d20d6074811501161ebc1dc8303047e0fa432e83e70792543493884a712c62adc0538a61154620d418d8811069a1c8c05e4a61844614841368add06964ed241ac3e90cba2adc053808b06062a8c18f8b5715aa0d3439480bc894f208c9fd93df094e37ac26386528f5f01b41f4865d28250ee607483b92a1a0fa432e806d1c7918064a482931469111699a83bb81ae43421dcc217133103a603680e885b7102c7ad40e987d208fc07483b905b630ec85090db01ae19c44cc865d07ce015c1c891051c36088c1378039246217ac30042db81d21aa41f4865d07ce015ca86800307c6040c4088e3d07763464894818d0df2046486080e7088a1ebc6918ad50a1a0b6a222ca9b212d0eee1c88057133e0fa432e950d047e1aa407480031c7a16540818a331c36007c409849b094a04648ae818d050a088c6a883ba81d31aa41f4865d00ae1114a52864501d220d2222c44515b608fc10d950d07d2197471e92710ddb42f4143444595b6000c00f8011047e086ca8686a9133e0fa432e80570722354c1e385f923b6428c70d88111c7a0a2c1438195031a068411181191466204c0738a61088a4f3c3764d53a4e238f256dc3e923122b6c225806d13312b6e354823f07d219741f3806d1aa64f7c16d94f106222b6a6a9d18900da26648cd80870886354c6ad83e9047e0f9c6c0820d1e923da420b8f829b03390471984171c71356e35483e90cba0c4c4084d5380ae17f488c931b0d52267c11f83e90cba0e446a993fb212e01a401482cf21ba37aa6a9cadb158e523c283850315aa2afc94d915c9aa34fec84b82cf1bd533fe39991be981f396473e84c11b41) (q (ReplayFast.packedGroup 6 0x37ea759ce871d1a05a41c783931f223ea42058fc09d631ba44354e9785a237f2746c023002a0264743c38f072639c69588e711fbe104c6aa4e81871e0e542bb84d89cfb009c00a93aa9cdb0e4c736838f1cb2102c7434a65804600545324e71881639c246dc38f07063e422dac02f0b6922fe45f946f06be0d3447c922b11b539c62128d6c9cbf1a149264e53860a0c444688fd111e939262f381cc83c717cc0f14e2d9bfa130482a4e218e021b8270fc1af28a1188e1c883930c45385e07691668b3f157c0d5871b09fe4684922859e9c2b0e441c9863908fe111a704c895121e181448842f585ea07e26c0c1370b05359674782c91e513416205902498130e4c1ca932e95ff2bfc2b2855f12192bfe43f8557110d051e046814694d3037c9684a01844609aa4a9c08b28a1209604694508f6b15b41ef46e98c8a1ba2377c3ad23a6141437746e987220e4c059844e8d7b0e441ca8c428d5b0e54285850f0a0224c496389188c4718e422343df825249ca1bbc5610a9224aa19dc38f07262072194c2a5121d0bf605986e882031b9c489835f212502ee18d91aa8007254c080901507be000c4a982fd0c46040430d833b07c237b41c08c0900ae01bc01c803d0176063408b81b70366431c850832921b61c5439686ad0d7a0ddc9e046bd865e4f02356c21d14d629e44a78a75140229ec288847506ca0604724832f14d10bf62fc868f278e0bde85092708177015c001806f001e188c4a981010c360cec1f0838118122bfc05d86ad0d7902ee4a78c090c36015c037803b007237b453d80bb240a29d205dca7914d60cec28892cd0176065441280b314da1ed418182f7133902ee3fc87a10fda1e3407f8381218e42d48508d0514d202ec95582fd14020c0c9d84d0586a61adc8d94aff8202000c30d8953070230241f08aff24e20ca438a872d1bda02cc91c86230676015c037800f1a0a00f401f803901fe0f7c14d896112ce359431286949acb08d49558d8095ff188c0018c0912a6040430d83e100ae34141e191c50b8e42a4356920515fe0a6c4ac895712c2259c22d947c95ff015c001806f0076254c6f680ff116f0c0c08c43df8c46000c4a981010c360f84604805707be49c424c83c3014606540c6806f0b8e17e401c803b21521ab490288b706060bdc2fb899d04a23414a7a8aff208522de45b8a6b14f629e453687b514e922de1278d05116e0a6c4b04d058536259245bc29b12b235944ab47b58a223594993834b02d628021efc0031a0a0f7c45b802b232d0f7e682800318120404850868f12a60f84194948b1c2a072431183ab0bc2179c5ff8a6b14ea29e4288869d0f6a0f7a682c3e10c463414692c31114f1341600189531bda428418181010c360e04604868f07c20ca438a872d06764ba40848e1500ae0e44127825104a634146a58a3306ed341618190db065e352a45bc1010006254c60490a10d1e0f84194948b1c2a188c32482771a0a04548898e0904a6094445b82c91a49382608a81c914d629d453c81cd0a221d943bc82a708ea38b49f54d058202000c70a865d0c9646643d946238006254c080861b07c20e0460483ab1c12428470a868f06521c54a4587170e6234140e4820d0c4522460d992aa8c470a7c32e8bff01d211444b6889112ed0ca6850868f0c360cec31183289a0b000c0808e091c2a015c32e806f241a192c01f86959a0a50c219fc29f12d90ca630d833b1bda0e0460483288677445c412907e865320948508109065208d419d833f0d29385601c91969b570a7c4ed43e187c2000c4a98e09104a040430d8329239a471402b806f241a00e401d803f04ea2074326843728ae48d41ba4891836222421f0c9530202000c704882521421a3c8e2861b239a37b41c0805700de483401c82751b56197c85c92350e6a385485a853107c1385608481b302f536ae906805700de00e413a88251bda4284084868f0c3647348e28381181211fc8c7872d1b56055c0bd47838f06385456b850f15793856288850b158138461a989949c1b3db473d82cb1f713826080800312a649c4701d18f0e6a514a6f6d1b924e24d22194c00f232d09fe35b83288203000c4a98d510702302402b810124e212649a483c3271e06540c6819b0b9217e414391a3002200ec70d822305764cd413f86a3297109fea5c87330912421440741018006354413f81009b57042434a910509f10f86008800f02ae04d2080c057000601bc01f803b0072004400791b9214204243478953238a04044128d51070230241d583e1036e42d408c84f92226386c8e68ded089636ac09a881d0b4a15dc53e4dab825214b42d6872f1b5537b621b949e87c3386c8e68a2f07c24b1c8829184945f4e2c51743e19c3647341f08deb95aa36c6152896087c320446d882a512ae06c41f04db1955a2a8c188834d27d536ae8ec8a4306ea353420684231f55363ea748da7058e38ba6a8c03d232d1266938938f051505ee0bd858684ff09fc15080031aa246e4850868f12a647148cd85fd0386015c0378e1b1a4600fc11385eb093109fe0018d5123724284084868f09f2254c8e2919b020220940e183811812015c1c88d8f03464ad40418d1d102600fc08c9113270e09fc8ec4d8f822e386c8e782232209356e1fe881c9aa3254c1c080031812015c938938f051606540c691a30072) (ReplayFast.packedGroup 6 0x3e5c2068fb0880f051444085750b96246216cc145110202a429f82d9124215d42b78919122e147c2c542d985520b648c288d485b31c741b28393072a0aac18288df2762475c3cd8917101a0b620a2c0a90a7e1cec2bb85711242246448b839306be13ac47e845507e2439c1608e448153051435e80a9080e220470b873b0dd20d7c49047598ffa2472374c9090eb2215c3da891707e223f437488628eb30e3c1c983950eb1215e484873b124214fc2ea802707260e5448c857d036213ac8eb92bb11fa1abc22a917b05760484291473b871e0e4c1ca857b1342242448b873b09d623f41f887599f4e12e47c5473b8baa46bc48c850d123e1cac013834d11be38ac3e245d1926613fc4894407828a02a439d8393072a101c3ac85d1096a13fc2be893323ae0d4c47045d18eb2051420385d106be244a2e8c14501521cec2038e170ba11d660a280a90e76101c2e8857b0eb21ab427f88f1108301b4433829f11311d66486850511d210be036885b053e225214bc1b1121e1dd423687ed0f761f8c14b875911f646ec21747598dd2387214bc3f111f61ba4460829710b5174644384ff10fe0d7c447856f110a0d342e8887507e21b0443e91631d611cee3ac873b235e21fc28081b710f216c442082a511111cee3ac838f07260e5439d888f12261ed42808503125623e449a848f0e66533c48383f11fba35ac21287f090970e3c1ca85010ffa23ca41bc90b0a0223ba3fec6290f011fc61c88393072a1fc23acc5770aea1d623f8d02f09ce403a3acc88f0e770d7c20345cb90be15bc48b811f0a7e0e3c1c98357011a11bc41b857f85a21a521b0c85f06c20a9448e436186ce023470a88fd071e0e443f88d3d1a7612041e688ea81531af40a283930152172c1b089090aea15a4490891706ce13a447e83f11a7e023442f44e98dd23854461885f052e24721b0c13706ba12d4013838f002a0d8427480f11b81148e1c7839520463572274c027002a0e5425a875881531af40a280a90e7615fc203c523080e13a23acc361097203c46e1457f826e0e4c1ca875906a215fc46e4759826e0e4c1ca84ff06a215fc470473b826e14fc1c983951212246435688eb0e760d4446f857fa3ae15fa39dc729071e0e4427588fd06c21cec48b811f28e2267a39dc1ab07260e548eb88df023a11548be4361871e0e5425d84c71f1d02a635e853f07260e5405485cb1232245c0d591d70ade237c49083610ff9172e0a28391072a172c6c184e71acd172e1ae85ca8c673f742738fce8ba30e4c1ca85d109ce40c22e8c391072640422e5c523080f10341c78391072a3e3c2738f8881531af40a280a912320d74274808d10cd02a605486bd080e162e47e84eb90be1ba414988c2880f0514054840706ba13a4275808d10ad13ae374808d1095101e149835d080e028c39481ab023e14fc1c8839306c245f4228844910ad13a61c883951a7a139c6a1440789d2148c39481ab023e162c3ac873b0d761fb499b840729d913a61c8839509d213ac7cd451986ca1ca40d5811f22fa0d8606d91668153146409b86bd028a14fc2c1851f12320fc4291811f0baa170c2e885cb03520d841a888ab11c21b048b1892f08ae02a450088c88a470e441c983951f32139c7d3451f88aa047c39481ab071e0e5426f80db06ba45f2217c5270a461bcc273842e81530fc48fd863301521ef428f87e509d2148a45fc3f12265051635e88bf0baa009c0a28e7d1212378c4888e871c520ae418d88da9d0f1b7445f81451bc6244448485d5004e38a4715c2b91c130c6ca654de3917e051448486930fce141c474890d0bda0e540368e091c56139c82d4145a2ce378c1c7839302ce051444085070a12221c43c8575036e16c44479475111105166f1816701b60d2c29f83110e4606a41c2879d0f3e1df43a9934d028a3a342838e871cda24aa6f1cde3022a459a746c393072a45fc0a288df23ae245a743c34b0a7e1b74413856f110e248c0a2c1a9023e0512740c6b50e3a1b4a736c393072a475c2b883749bc717540138393072a35546f182b90576475c729891f00d61a1496b85829ca70e3c1c983951c56139c8188d83081a3fda715c38f07220e4c8088d67081a3f62714c391072a3c942738f1a9bc70e3c1c98f1f1a4e103478a4d5582ce459a698c391072a38ac2738e2891b70e441c98395187e03f44848119031206dc0d9890d0b02141c29e912b122122fe25a8027071e00541ca93ab13ad06660cc871485f71a1417d48a586ee08e42e1801521550dde1c9837701160e3c738486b824e0d021bbc3770b86005485b837700460e3c00a821910d635547a2809b04d2236a435c86b00da0ddc10a8219114a214c69888bf1bc534c610a82190b8644947298d309bc7394c79a486b86ee08641c783911ac23d4c1c1886b10e33e741e78fbe90d70ddc2e191248797404c1e583d920351d460a481a70ea1218e70a886a8aab53847ef4377871e0e4c7468e871bc60ddc2a4cff92066102c82f437787be0e3c1ca83770a8615546fd890a86ef0f7c1bb886710c646bc2a7887086ef0f7c2a483771cda469437c87331d02521c4888913293a2422736c9330a9e248a2a4c0150046026c1ef838f072a46bc1b789230a9204046fdc0ed09b5167623781af0b39378e7438e8d02ca39b41c783931d660b446e78de30816)))) (q (q (ReplayFast.packedGroup 6 0xae418d86852676216c151890e867702a41c883950676139c6f882c91cfd0cee6ed82c91cc90c1e0548391072a3c8c2738f1885b306ac0e584ff0b3202a41c78393072a136448591d7181214d446e85d122560c6c97688d2839702a41c78395039613644844297872a02a494841cb820222040548393072a072c48c81b70b5a1c5c37b872f035214d4490891706ca159449f9464839712d40808881004e00542ac814581e202a41c78395052d0406054838f072a0f7c16c814525a6040448b8909123215040e58297a0ea374425d8ff28397051416c80a925a604041b0806d12320f7c48b89090a82072c46a8897060e0454054838f072a3dc425c8f46839701b444b831b0d0a4cec150891c820302a496982d907be040420380a9071e0e5427f8501124623c4247806d1132072c18d830f096e3dc20e5c89901520e5446b8307039604547b841cb871e0e5408a84b6820302a496981b307be0e3c1ca80bb020213fc83a8923091e37342628ff2820302a496982d90baa009c2e18015121a0404469850511d201b444a829706da0dbc46e82bb216e22a415581cb1a610a5e16c80a925a6243428288e907be242c2e882970e361514054838f07220fb442d845108fa06bc47d80a712a60cea14bc2d901520f7c48592d3121a17442a28296828b0b640a285b10ffa10bc2188329921a216c2f6832888630e3c1ca89d6885f0b643fe80a907be0e542038503126224a48ad854b1269101e080816306750b66054838f072a37ea0a2c91f01520e3c1ca87e912121f9c48c88eb22b617b43ac89208153051416c80a9080e23c4356890d08b613aa203c42f028a1af416c8a4f080e13fc28288e90a3210c422886231201146641b830f1cbe224a218c53f0e5206c424987f90f42439c978946f0af623e2217c6bd05b2101c217850511e60a94429442f828a24bc21782a1113110be0a282d9125e122c0a286bd05b2293c18e88f1080e02a4011801508d210bc04c88750a4510be1c883951ea2139c7b242d9804602a400a809908b610bc0a286bd080e13fc420414585b217b405482d91c2a1af42038023002a299404c81370f6a162c21881450a32239a218c6bd080e140416c87351c2a02a40458023002a026409b85770f6a46fc2c586e910b611441f880a7075a06b48cf843085b3008c054801501320b6429e86bd080e02a41c7839502ca15dc2c089d711d10b662e586bd080e02a4011838f002a0e441c98395013204dc0b28577235e275c48789130c521fc41f882d90dd1172e29e86bd080e02a40118015013215dc3da89290a06242a2d8c58111ea140c47445818a122eb229ec0a90046005429e8577013114f60548023002a026435e84070a7a02a409b81650f6a162c2c085010a3216c22c0c90f054a216a29ec6bd080e02a40118015013205943da91af19fe11ec29e890f00da0a8444a453d871e0e546f9873b0a3224ac31489268a330e4c1ca848f07e218cc2638de089d7536405444078152022c29f886712321ca420387e9123e0c4422d88810a7a49042e5892088b705948b3440790ce2464054853f0baa009c22d84eb05722354203834d06ba237c3e2888089d71cac704445b923214fc2ea802707260e54490835f09d623f420388d5230a0aec8eb891710ea22042c0885f0a32116c475487582ca057c05d440789d623f4203830511d6116c873486781520e3c1ca94d902ca15dc4eb89088a7b0d7c188872307260e540d49241289e046c08f86af0a7a245a42fc06d112e0a7c42f48639e9a12e47ba4857836605ac425c193023120de18288d08edf1cac3b747fd89fe141c48847e99212143448f436192121ab447540a98152170c00a90b70afa02a42e18015216e0d842cc86bd00da293a2e5c11f0ade245a291c30511ad13a61ed83cd1f3d0d8629187e90aee15d472984e90d7a22041b0892089d3394c2ba80a90b86005435e84e9216e247c2bec31d0d51148e3f48e530d7a24242be85cb0a4622022e5c8eb071e0e441c987b50b96245c70a839911fa0fc47e783d51fc515f635e857c8fd3394c35e89188153394c054475587ba3f5a39dc9070c522412319c38f07220e4c1ca86328dd323ec2bb887c8b63051443c88e7235e385442588f88b1722142bb883681531af4054414591d215dc43c40a9871e0e4c0a28909015224642c588810f6a06d448b85cb1c2a16c447e88eb07e20e647f345cba35e24841c783950eb1162e0a289090a47217c04685228afb17b448e82a510bd0b66a67847b282102a60a2890901520aa429f850d0a16247c475918511aa0b64440835d080f13ac47e806d10be225c231830b21cd0b660a289090a1a247c05482a9230a23541c9839505b2475c15588de85b3166416c873b0af90b66484838f072a059c4eb4145828a0d2c16c8407123e13a42c58d551101162e48c89210e320e4c1ca8d8123ae237c08e835710bd13a64908719069614fc2bb85691102245c35a811f10be069c0469264880f051416c8921069614fc20389190aee15a4440891709d2047c47e83f122661fa43aa92e110bd101e054814505b20aa4736891712424d4c8c2830511a90b661a5853f071e0e4c1ca857b0aea15bc26f88811232245c06d81ab023e28dc394917c828b0b6448f8145124215d42038721123105160a28881071e0e4c1b3851f9a9a) (ReplayFast.packedGroup 6 0x12041fd94a7074a20740e081c70b62203c24094a70656006c2c2839314a60de200dc1c70382203c2d3853f003617341e18e6b002617141d291d90bae009426f8569091a12cc0e381c101fe04641819387079e23b447b851310ed16c639a8591004a006c2e6801301e206dc2f694a7078616b429f856909a620fc62182e1014a006c2e683c301b6008413b80b506560d2c331887b0b621d42331c32b06960b8443091fb244a1ef435d87e5101a198c886888c8cc70fc4195834b038e071435a87b50a4e44dc439811b11160df41a48663225521864768883122a02341d68d66907f0b8441f885510de218477e87b4915710d42e18a530e6a50641954435838207148f4909b0869017e02f938c8eeb156c3ba48a990fa05b2452c0870c4a08ca44fc2931509226e15d88cc913302c4014489788da423a44ac1af13290c862b88320900f025404987fc8fc3125c94b856f2189144e08f9181250a4ec21d9c5ef07ba182c40088070e721f841d984550a25185610992f5216d184e2b485ad03164a5a2d9c6150b66184a2fac5f51ae520c6188883125e1224e187908e802b005451941e1802a0782447c01524e9222600a8f16902700544094887802a30ba442c01527dd220600a924690ff005468e487d802a48a2340c0150d0121e600a8d2090eb00548ed4355802a0d52433c0152461217e00a91ec90b7005494d4859802a44c2429c0152295212600a924e908300548ac4833802a20ca41dc01522ed20de00a883a82b300540ac40a1802a0282413c0152149209600a90a28ffb00548534029802a00a22ecc0150bb1123e1b293b123e2123a3f8c47b1e72533a174c79d0f321e1c3c682e88fd342f43088a3922151f9e2ab86d28f8b1be486047c19a26080c69a4199832e066231fc5c10c7d14f61b2853c8f6b153c45f475986d6480a3a1c34b1b1d1cfe01f932a8e771144a5e46eb8d7e28c2374c03718711b6601b8e488daf1ca43a146bd8cda5322356c215247919f62c8948a895304b425443a78cfe4dd2110c3e50441012e02583a68a2b14546584643802a09dc1709186820b1c74082463f8b9222b20c1c509030518ce0a58d5e8ba31c845fb432b85c20a3c19545c385c20a4ca6a82e08b0315ac8ad454b85260b822a3c31705f1147614782e089d70d3418294cc86570cac21ac2e1052621121c8c73528010d3e39a90f8864b071c0e182fb86320bea191c1290ae246da190c12903664a32171c0ff1cd10b8617084eb0b02152c319848685c313ac17182e10b860c8c231863310d10b8617184eb0642071c0e181c525d2445c14287090c5e1c0c43480a3032a066c32183490e4a0b8414e884485c306c4427884d0b120c94170843510de0e4418290e70a8a155c1a7443583620dbc41f83050556047487381870ab2151c42e834f90b24a5c43042e1838e070c0e28f0f1dc60b847544325838207141a5826c86430b8c2e884eb064a0a9419081c1038a0c8c319889b086a0d2c136834e886b029c0d781c3038a4ba414287090c5e1c0c0ca819b0c86236421a8303268510d6394907121ce1e7c29f87c3086a10cc1d583ef09f614ec48d89250cfa03dc28e432589d60a940e381c3038a4ba488b82850e062c6447143238b02070c0e2911712050b8e2a584eb0c6624b4152886485c30c8c19282e105c6451a319c1c3038a445a2e8c4eb0386071488b85d08c4714349eb45d593d60dc22e8c2a1053e21a22e5c11d06ad170e2a584eb0b02172c2e188648b97152c275858108f2119447f45c388c221521a7c8af069e238a2d8c855011a21ea2c5c45708e221522c0c0b30c8a32822a6c3e909f5152e27581c525d2152ca5381c10a99152e37d91a5038207142a5854da136294c251454b8382071463891e889d713ac44f829b1091148e3e08e4c89d713ac28cd4a714a513ae2758523118e146429f8cfa8a47146429f84eb0a46156c2a188cf118a1cb4a1f45238a320dbc2ad88ce8a33146445d832b06960dbc46788490d6e1c740d693510a4514f62a98e808a470d7c0e381c3223a0c0c1829175117114660e381c506d221aa275c8cb054a2122195c1c1038a09b2174c32b05d10e4e099839289c318fc14644d9807e37e225bc1b50aee05b2247c6d90dd61b5a239c96512ba141c4b043e187ce0f848e4821a88b745e455d4431978e291c2a98bbc885f46e4203c68f10790f7e01a873f07350e568b689d71c590e4e0e381c50d920d221c8c84d10de213c976885c871f06ac2ae846f10490c1ea7d8e3c815300540cd80ad0162204c08c40279a460a94150895a80471cc43514015804e008c00a80a90472026c18343778e061b8a1b0c6c106d6458a19dd3d11aea3f9c2098d5c86531adc0d88e10860f22947b742d98c72196a151c72f104d0a5ea7b865a839715ec270414583620c44239410186be0c4483840a986ee009e35e80a9071e0e5426c80150202009c15180a90396494c4868145052e24ca0a2c2a30152072c929890d0202221c01380151812248c2a68144852f2bfc0a241cb852e02a41c7839509b2072c28182a3065216c214bc101004e005414b891101e210c2151c1cb01520e3c1ca84ff0a0e0a8c26c89108547072c27f810101520e3c1ca82a309b221fa151c2d90a8e0a5c0e584ff0a0a23a403688950202175401385c3002a03c485b833b060e)) (q (ReplayFast.packedGroup 6 0x9460af8155034508ee11d88e10a45093e9e0823b849e094c11d8ee504a2210c6a548e9836642d2473d3cd1a752396412877a91c7113c24348e1847a095c71348df842e470246ec117021e1c3a46dc117021e068a46cc06d2895115603f8454851f0a6c147898283f71cc48958e5f0b2207ea46bc70f0135235643e81a291a7032c01448d1823e1ad493248cf80a2506a465c8cb1a1e177468648cb8bc217946c948c9904a1d1a463c2cf1d11231616e81e2918741f4a618509169d23061678e7a917f0a444c648bb84de0cd413a48b9852626f2459c7fd09ed22be00f888e915b021404086609157260c1488956914f197c15c48a38c420ffa448d105236a44521c3c38709b9223628986df29bd222e6fe82c91e4d220e16482cf1e1521ee58e8b0b1606141c58346a78bae00a2095c12f025600a233fc6a70cfe0ae242ac041021604443878855013205342ca487993fe404a43bc37f01fa068a439c31924bd21be18e886d8e66532a434c381036642d4033887c90cb53a47274861845604bc8fc907e90bb0cbc882485580261c3c020885f0131214639791de909f144c02f843c909b06dc424c0ff0231017602e8059034518f60ca910f212a18f4226467181ae19c462e4845847242c2421c03904724eea41fc3db1f8120161829070897b38046fa84bd1bad1f9605993408323020c0d1405f8322017a2fac1910be911560c884548fbf06448b047bd832231d2252c19109491ec60c88a608f53064453e477b8322224200ac19100291d6e0c88ff48d670644359471583224e02389c19110f11c3e0c8945a8cd30644334470b8322384a37ec191234519ae0c891f28cc706449d446618322435232fc1910cd5179e0c892aa8baf064495a4597832221222cac191229d164e0c890c88b2306448a441598322056228ec19121ad145e0c890be818f0644063451383221c520d1c1910345067e0cf8ac0882b047435b9264880706cc9ca8118870f06443348fac85bf0d9487342898a0a2f820dfc7630e7a313a0d0c265224506460df8289070e064438781a10432087c60a8c5320fe48ba0dfc2df08060b7c0ee81a10e1e0a2c144838703221bf42c885950e16086410f8bd30d4606fc32d820704f22a2c5468a89150a19442838cbe85bf06446b78288837f064414482df037e1bf42ca870b0b26316462b91150432137c5e986a3040e175a201c28905be06fc2ca859318de44548af42898322045461882890e1e1bf420184510cc201b42c885972109100e2c8859700da4d5c2448cb28513144c37e870b0d46145c0d0870f05160a2466280db080616442ca84150f0a137c1f58661060d145e1c381910e2606849b242898a260e1c0c88713034207f432f8c5300aa0a221c3c3871896320416885168807100c668848d190a1dea1c3c387032208640ec90e319210e1e0c885970432076487d8c1d0b7e337c88486628323064463b41bf837e0b1c1628c3105be312a0dfcc810a2e309c28b80db055206fc28e40c587aa03120dfc51717a630ac06081bf0e1e068410c821f03b243ec8c5907f18c232442de8c1d0d5a01cc1c38035196a314c64d8279040e013c00545179862064408a8c76882b16442ca85d708b6067e20a8ad683230c0c0cf851705be064228bcc4b0fca1ec4065840319a232143de8303059632ec6528c8102ce33142739481096a135c64885e7006e0f341cd87a90fbe145c3ad8bd28f631ec463747bd8f7a0c0c0cf8191832204623f2cc4b059e30c23deccc506061c2c0cf81dd05fe1ec42018cd1190a036c5e98c210d2e307465d8c6f02ca032c83b82b9096a32b42e48c91196a0f6c90c8c9b100a44ba3d8c2c11895031627387b90f6203123dcc4e721e91dee2c985950a3a445465d47518a22141c5dd46639922102c655465f840e2f4a21ac435179d175e2c8859508b62b022e9c50917b9170e0d885070cf220c22d8c50717e1162e4ec855713e5152e01c932500dd149e00b806e8a3b30c4289cc6f0592312a201c51326ae33242014519801a4c92201c4030836103c64e4403994e100c65745138b26165c9b091110a264d6c28c84271839146629f8c171842036c26e45138a26322c2138c108a2710842118c168853047c1f884290f721eec3f184330de6149a253c6450b2e0e0492444558106045ca10443588c611945f34105862218a408243798ab6439a192c293053e2a22172c99924f5093605680b110b5051e0ba91d68027004c1708277094d004e2e18013028e01b4170824d052621b2126c32b0696152c428824d10ca119c612424d80263be42e141478c722d4423e8378812f06cc8db80ed109500861fe844e8027025c01080131d22025c0098147012e004c22c846b0bda23920a3c45908de23fa0a2c1a70ace051a04bc855004221a4009845508a621942f688508043162c009401b892e13da009c4350a32004c17082930a3a0cac17081c703862194422829106d20dbc421884f10de1adc00d884d266a0c9442e814510d9006e195834b05c20c1415582e520e1004e2e188ab003607042e280210ba607140098519012e093424083fb074a426c3bd92e5114622cc40e8e710aea143c453424d8e6a07040e2824d0946197a253c291094d006e455801a87270f346b143798382070c7998c928037071c0e085c50042174c00985b1101e) (q (ReplayFast.packedGroup 6 0x36fa16dc4c3082e0b6a261cf6108023daa12cc4c304b113167ff84c51bad28c60d9916511910d8e0098362942f01fc0418660941f542450746378c6e3db2507c95b05262a0a455c29f1155149e0078526940b24241ba4a0184de27cc11b49ff9912170485b4429897e10a47fb49f384de0cbc13a49ef8b0e160c29684de93d71c64a274875a2e621d24f0c30517412766131935e93af08a41a449c986d608da4d6c40b1eb9267e06981a28b6f14a42db499b840a00722e9c5d317d124a6494801c932b2a5c56c8ad702ee2a824c1c56714a925a615a8b3d056d1b4638e86d12239254e8d8888a8d331c6434c445b88b62f1a49aca450a0e292a41dc7fd09f10d8e41d836292671cb441c865a9263020c11b42898a161444144492f86222c2a496cb0b061a2bd2495c68325b11eb63d683e2871f0e3c28941e18e620782332c5110cca0402372c72d0dc924a60ff8c36924f49ec18f4925810a0fe21c3c387124a2c1c2878b24924b142c2868b0a92471c8c38e8b2c92430d7c1ae8a2c923324647188e0b0412392a48cc919041e0804755491f90ee4a1c8ba45d58baa0dea48ec31506162be248dcd39084e3e022c8c01d0b210e1e5808b170a222c4a02fc5f500bd0dfe1bf838705cb0b9499a49199d36080c79b4917910a14da413c1930112209a48ac5430aba2832352c55b0d49244e257839490f30ae49d94755959a154450746a58ace283a1e8c55f0d490f2e43c83d107963f4c1e98ffa87a327bc1e88754922300d4670481787ae43623e0c7c119f91d3e31d88168cb30df40d1425b8e5a290432c424994260c3450240c7818e175c26f42438e9e090c124825b1c4d243e6be8e7904b63eda12ecd0704ba3502486c085110a0ffa485c169235123ae4128029018e0462460c3fb166d075e0eb81d50b7e003c1fd47ada38a49ea218ca59086118de4608dee8c4f066c3d64541807201ba29dc08327f113c60598d2f09164a9a1ddc4f10a250d8e31385d8853b2a8435b8ad884b31314700423b80fa113a0fdc409206d077e1dd90da813f077c04f82392895077e04f82391216077c01c823b2776388c0fd82588477027c485823904760d8c0ef88f70072086447686370cb61cd42a082150df220f437b8259002623ac32e806308a243a404e93d31832026c42a91c902ba4fcc4438077216a14ec359829b05391a0634086a283bf242c0ef8259051f25a4972425992160d8c04f82390c6e196c39a828f15e614442a041fb863a086c02a81fa83bf027c7b7821903be096457941fb84364cec38681fa84b34dcc12c8d8a9217027ca0a48a7819e229a484c6c928510d8e04f823911b10a761b1829d22d5241e86d91b8920719a48a045418536516222dcb950a822e1202fc05f0789067e22d819e91e701740f948a18cf62282129c6db11e5027e1298903233a02ac04f82392476449c84d48fb87020a1c83f805911f5210e02c81f88a8b005c2a242539206210c8c787350e621be404f8239224e000c91382531edd2416a028aaa9207027ca0949018e5619aa47fc0fd04fa0c0247ec00307d923ee2c881f891c306ac0d389608853132425e42418aa210a20f4c0d90051027e04f9201013e090488b81e503d2467402c819b04ee0b8411d8239184600541bd4241813e48041204545801a23821c7d21b0d1617620bfc17f071d0d8e4f089db0a8a0d8a120c23904760dcc1bd8067048249c40368e03013d22d69c391d907b6222e4458e8887270e4c6a783d51ab11f1e72a83dd1cb90e4e1ed83928b17162c72883d51cb9162e1ed83cd1ccd15e60d788950de24b022a2c9df061a266a2a0c177178911864f089df133605dc4d6429d8b1615042a289e0813f08e414e809f007a08543e38286846b272423089da813f0a742bc8235042a027a11ac2350af208e414e827705c208ec1b9822b007a018c4128014846b08d414e48af80864eea2bcc29d046a08e445a86a9052a0c44a1d4235843e08ea04fc23904760db489d90b124e2027c021881d166e15e4243409f84ee0b8485585bf013e22bc11a48f38dba144a473d4a31bcd23966738cf5081633aa422cf8109923d32262c4c7098a4012346c5f507851a2634686890bb10a7614e86a9063a0a7241fc46d108912de3108512853b08e414a883f17fe0a7437a86971edd0a7641f8239052a08ec10b91e300da307c7b785110a1e0a746028115054612dc1bd484588de507a41fc2390c6e40e214ec29d142d1ec60ba8c4284ab06cc3d8424184ee0b8413e822b11c908f67428e59079e398a11dc23d047608e4893423d848208f412a883e848308ec47982410cba463c39a821504af49c42414241848208f411c823b21622114479803d042a42ac93885bd278e23ec60f83cf11ce09647e4424184aa08f611d823903b616fc47e8c0d047a3f341208ee6847b08f412b8f0291fb08e411d81db013e010ca7c48fb9f42096469e48459f2a096469d483f847623cc1478845107d23e603f80b4907f23e412c8fc9107e3e5247ccd491a760f6c6a248f78dfe1c4432d44e989d23e4c1ea8f8891cf239c6a448f58122023c4a048f3847608e4478c06d224d23be85e8b3691db503497242f58bf60bd2475c72d2772196a12ac25504ae365a127c72b0dc108ee12788430475238600c887e8a47065414cc18d02dd094e14d829908e5) (ReplayFast.packedGroup 6 0x249624583ca90e3249418f44e989d221c47c84d23872a38724e8c46908a611ac4e846a788aa23e43534d2189be009a199c2f10666144a68fc8990899347614383069a330894675443d80ae0fa421e4c01a16a1c3c43e90f08c0b2ebc3028bb092df000c4b7927101e520de27793188e8b0c7418346578cae5342277d19b09dd1b1641b86c519d513be27791c50b7a1d123a1c74313ba11645e8463d8aa230020a3c147056d0a66226863d0531342e68f932899d7190c1424ce1a11211c423689c099bf02345014cdb801e42da668ca13011a2592334d0ed0cc6540407843bb8cd20eea664c7330d010016a5580051f2d32d665a829f0542270a662d19b23de0bf265fc4e5076d32ee0498cb7812a00a265ac957054a2ab2659d1b921a24c62503c34d140d24963448b5889df466c8e2883709de0a1241fc83f124932c60ca818d02d50cf64dd82a5175d06961438837050a1c24381864301960692177c64320fd066617782f1067a06640d14caf86fa290a656c899089d249649289cf08ae507a44cc0ad113132ae6428c8919550dde37d83768eab24543aa4b5996b20c7a5fdc50f0a022fea625d37b1895001600284b9081a40c2254c4a9056932aea568fb882b7056c0a881a299270b446eb452b88d211ac4b143bba4f214ac1dd8c92994f12e465b4ca58be20c22650d27d213e19bc954433d83460cf45d64c9d856e1b2a323c2b50fbe0adc2c584410c8d326e00c8cda992719a48a245638ac6158450a4ba3869a2e8a5d2c35f069a2e92336c78720190ec696390d1063d0d0e9a2877f06860d0433683b08a6f04a429b45d38ba61e3a648c2c51f8d322e3bf93a32209219643287c6858b3a3c1628f2897d73f0c79382c51d110e3e38087090e1a0e3a32cc6590571174e14485d297c7244c36545b197c616c45f54c859f724cf473d4c81881a109481e4c77861e349263ac62122112aae0af815509490b6616c865c83032aac54e8ab1030228225c6c311060a2e3251dc417080a3e2a124ca3b04910b6616c848294770c541858a3a98df35c42058d5898c31a5c6ca4c5988fa432a62bc1b70e6a16b2629cdc705863c4a050c0a10dc12e3e1828b8e97230c141888b9095cb027c57248f58d1220f20c8c07f03211c5606587148fd723d43f54c4b8876068a61cc35f15b130de7c68fa508163eda11dc07704752aee0438aba986b50144b04845908a36fa618c08107f930be235846712c1209e0cd8826984f190c0d14a7f94fe309c21184251efd309e69b84211a6505e6954934502f126b66178c27084226b22ffc7010bfd30be7a58f7f08123d82615c49f2735309e7a3840f1e7d3086387809894ff3d2c7a384271a5522ae4558a7e983b218c7bd4bff8cd212aa4fbcf4317fe279428189f694d318ec5344c17809609ba53fca7f12ad2a361498a8c982318ec4474c0d861e0c445574c0986222b5a5ffc50d09fe27a2554d42b1ef2258216dc2db1e962aa47a0499d873a16b248ec91d13392fde26b83a097e3113c24243bfa38a0efa5f4c58b05712a4e1828a9297c303fc93d91a703f12f76821896497af17ec7a642ff8d120bfa1dfc3e3077e4e5c2fc82fe979f19145e74bd392ae11bc5554bcf81660a324ccc5df0bc63e0a2fdc4c71b7d13d68dc81f5a1a2428427a84f70bf650d2083d48d03e626640fa8107234d2ef60698346975b162c15d4a4d8e124a3a4fcc53309b927c62138d4084b3096426249b186be0d7452645f58bea0f124c1c9f107ae420a432c3db1ced20ae88286ca8e7720ac39d8864924b11c45eb490f93f20d4c4d84865a98a400c20f8d568e87115ca0b426193062ff212ec8851249092e487825d04be098472342438496090a365c74310c917d636585f494a7064c529416182c2055c0d1452d89c614b426f499f82ba054c0d1458b819e267a25ec701273d10a68b58429097908f62c5823c91cf0cc40ab837491cb23944738413084a372a5d0c5e12426073258cc26f163209d25cac09f041a0f1a25bc4b707ed2d4694382bb067209c259ec4df09c64bbc29493588cb3034c0678659056d14b629684b2965b12dc1fe461daa0a138a25bc61d096d2c96a0e846f08da258a58ec5e125f92c6611183748ce7032c3394b1793e60aea589cf5315ff2bfc7a483cd1ea92bfe1ea83db1e792bce01b8af295f3157452647c9886e1f249e346a38e661a8a55dc6ed15751b56a8994ff084a1b5217bc2f7254d04e66c281391bed2bd68a08394857b0ce461a82bc922300c44884af3805e00cc6734abba3de509c9944aa1838a035c9858229005129f6a788e3a94df41941038ece94d34a744334a658d1221d2530c4e309be15a42594913896a244a52ad4b3005a342a529c18b02d5132e2b284ca949f03f495f47e78e361f9a054c18d015116d62f68d18848b09142da488186562202389c1b30e25292e1ad937092430d6c4904a4584ce430a453c19d114d223e974888e93ff027c9a348898b7e22221acc56706b118fe2e7863e906f004c41b42a7813e0a9a4cdc04713fd24a64cd8928915f09944574a418356447a430c0ab10c11ba61f391988d87027c37444a98d8612a251cc52909a216fc1fe801f0b8212c22c8c013005106ee0ee8590801706ec0054a3786ce29a2519c0d524c50d661ac91428947027c251497194de0a7c4b844c385a2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd8c516871f062227fc37c8735144e24843f690e71446479c512471f88a20e4438f47ed8a0e1fb2335c5990e3e24e40d785990fda143427f850b1456288c50e82e301fe44fc1d58a1f014e19ac5168bf313c618c49828a288cd74b1c34184a30e563bdc335851302ea28641be8a1b14960dc41558c628fdb24e40d787ed145a309c3fc87a10e4a28a451687ff020228aa3ffc4a325c91fb6392836314511c9615289388e3f289c2378938846708cc2ea470b8e161c94a17470b95aa1c7c56b46d795e624422cdc26f29e608a41ba447388e641ca2c6cfef1fb6103c7f544e588423412239cb4928da3ff21f7c3ef12ba1f5c001922687df197447b8b5b09ca008c4b283ef0e6a17b423f865b12ae1c2c4ac858d075a14249f1895b0732492c7e943ef80462594272865d08a22584239859b12ce1cb432d918f0c72254436b89590fda1eec90b83ef07e2257c4d08e6f126d166e01189650b8625822c6c6fb0c5e259c32e859b0b1a2cfc49b459b92ca18e44ac862f09ca11443fa87d90f86060c4ab848112c211cc2cd458d92ca19e438c858d0ffe1ad44af85c3127a258259fc9650c76254431c89590622197422893b10f3e1fd43e191ff167e25841d685ed12ad2d2621184211b11184e2b484970c2616b438093be8f1f144c17887de81a345048a280d10231174e2808b8e8513174c3c7828917f5073601781cc8e83007462d874119452a7610b92709413004400c806e9173014405a446991722d22233ca9d1412255c1ac8ab086c306541b04143a1be43848d2413d834e02340a1413b88ce11a209cc13b027a04e209dcdc51a8a04ec7de445d88ba114c5884d59a9320e92234cb0908da2c1a233c46708d22c8a5d6ce7b20a2097c6bf4b89a0c62e246c34389975a0c02005c38904f2013c00549d993b20dea050d2c30141331e42f81189143143c4504c818bd61a02637c72f0dc128ce96f8a3318852e262099034928740b420290588d3b180c34e46059712250c3024bf397e615642ab8a2c97fb3cbc74a82c91c0d2fce5938565144d13f604283fa871f0e3c27e4be99bda33125e0d49b201217748054339867234fa0fdc42103f52ef69628f83041a39024f6c9ed18de32042098fe2851b46e41468bcf2929285e4f78d591b2610846c649ef93de401c211906893df109c212900093db42bc6408d9293a7209442d8118894312844d5468ba6924f1c3459128939f17842ee8e94936b17041d2492793e6331c500490f8e0e1b8215ec1a30b160af246ccbe928d62ef22ffc88b13a6203a250ce8b04023b42218c43122aa2f042848bfd26d22fca1b0c19b01b222620f8c1150cba07c41b083638e5a27fa1b0c4df03e2008c1b08d6318320d8c25985c103b6285a1b1c06d07d2249a1b0c4e309be07c4240857111b20e042ff41f183e2008c26f8361220a1cb43eb865b29ee1d3c5ac41f18046138c29f84df08fa120422884b506060f245ad87d711ee358c04589ef026e15c4049809502aa05a40af91111ae618ec8c785bb2102219c38b9105017e126c25085d7014601b40f88363017a439c4f689cf07e23ec21b1cba51c3e0d3448789b483e30c7c5ac81f111a20d8c2ed8fff07be37f26b9c4e3002620940328aaa93df358c27189ef0c764e8487849ef890227bc036931711ee008c23e831f01fa045c2524d638046138c0098d630ae206cc036806500d20c7c43e88771acb14bc19d4d6389c61204a83833a984f1c6c2d145ff822e043c03489ef2566309a011c7d70045028637085ff0141327608b810f185700e46104c0b80d200a25f5c4210816379257ec01f093620ea3d8d27b0f6125d604f897495d302740af88d694c707949384a5d85e6321252dcbeb213e34f252cc3731939295e04f8ae8908746744218286942f045c045875d1ac526be1068f8482ff05fc1ab49a383360052352c4b91b3d07a643e81e88b3b1a942ce8a148c7b18f452c8a5d0a9e295a487c90f0a0e26ba4c4c2911311251652d8a630aba302a2cec55d15b10296052859c82b303940ac48d3942e216a468c27d11f10b2e7c08fc705963a3a004c207001118f62ae863c82f342f40bc42bd81060af23e4c3e90f9116d60db85b491130d6c57e45cd8ae230aa0f0c5cd03c1199600988888c3f187c6b241c7838e234a2a9c55311a111e61888664886b268c4a24235a6da10d411a4465a7922caa179c2f3286e25dc2328b0e886b11e421a4bbd85722ef415b4d7189460a1c76f4d6b92ee0a945914d65850251aa6b1c10f00d2235a1f1c1e507c5350e42c907e83df4a740f7870910e905660ee801d02b1130e2618d431c9e0b346d344c39e76130c7214d5fa56e355e0348d5580ca00a21c7c6f9071d353e8238f6d0d2e413a1a1c22306853526243883f0c6d350e16782cb1b8d314e6298f3a904f209c17c43bb89a60eea6a0c0fd22b934fe2c582b49a7b3f0c74b8e888c7b159c31e4d3b813201e403b85169a6f3a0c25d8da68c8342e42248641078934ce6b28e009a6301545a248e391c6122a5edc01f01b2127c1fe49d387ba4e1a22bc45708e211645ed445793f6115c4e949cb939611c422c8bd49397279c22b89ca9a0f12ec7dd4ced99da00b40198d0699db36740178cec99c34e2c670423fa9ca08fc56e4cad80260f9465684869a5f079c43348e387ca238a692c0cd1165) (ReplayFast.packedGroup 6 0x1dcc3e583c707b649fc3a046e38dc623dc0ce870d07021fdc66084f925ee1ff6a5b94c30a0e41f23fbc0cd0fed1b8e37181630e0e1c4437f870d11191b8e37187fd032e022c24a8c908dc70e0447b86ff0e0e1b8ca5b855b0cad1ff647b87070dfe0e043e486e3296e195c2ad8ccc8f93022c0cb849504d208ba218c1151251065e47b8381060e01b437f818f133a4bdc02083a31982067438387110dfe065c38684d509ae13e436f853901da32bc446843118f11dde38886ff0702175632d8306845f08bc0cb81630ba91d7e03e87c88bb346d490591bc83db17640f688f48d871ec425746b1850209ba352c1b3002601a4032810f02c222a2340c013033602bc0558a271815197e0d980131abd12e60d9801302de05cc03c8123007235521a2c6a5059e0b046da84b91b6d0ace0d9801306d22bbc8b2809510490786354831d03c2008c70d41e183c2049c1b48b5f068907860d9864b024e0df42ca831d002607842e785c105661a043988e1b06d22bbc8b28cb683c30c740d9864b0176197c1b4832f0946512c70d81e1108519dea2a845908de2c3a32fc1b30c9602ec15c831d024e05ac5af8839183216ec97283068cab150c2a78ad88c97045435445978026165a316c12719420d0230fc4470c3e11220ccc65f0331185e001927a8c1b0a844fa45fda466205224dc19b0072235a1f2c9c5137a141c4e0438b813e2b944ba851115d906e66b4907c8213042441b41219e5a06e47908b4902420a0c717802f1a4e00cc6078dba8243048474c8f2d0be20a0c717820303723c840f5c09f163a1b3a0dcc1211d320a0c71781ff1e5e17940f58f1f03721d8440086c31e2a08847968f1b1e4e09ee32883d5189d06e60f58f1f03720a0c7178f2f02423a640ff87730eda4ccc78d93151db6002479641eb83720b841418e2f1e5e17940908e9903fe027c5f98d2708163c540228f2d0be2194413d87610ec61dcc3b6873d00ea4ccc9c4860f1db63c6c02683c900f645346ac81eb255e1ff424d427b9e5e102c78a840f1e520a0c71785e502423a640ff809f22de36ec1f5839c83733cbc48581211d3209e476d827703723c7c55d8267114906e67978f2d0ca2048474c85f104f60a0c71785e503fe027c0dc8c6d0716185c2058f1507ca1d843b287630ebe202c39e862d0c1e183420786b10e320f2433b8f290ff60e744148dbb05a21b4a1f2c2831c5e3cbc2f281211d3207fc04f8c6b22de30fa090cf2d17d63cbc1418e2f1e5a027c1f28f1b041a31ac0908d2710aa36ec5fd83d51e4d0f9632586551e420f948e2843f00c217f41e281c30006085c86d9319106e21a4090914d1a4d195632a84051e3d195603086550386088479080b91a4e011403e888724ee0f9c6ac87fd2496126e24d8a268c970a0c7178f2d041a178404f8f150db21d8c39e840b296a3c7c78d864b172a109420b84211a4e3c84794843724fe444429483948c973cb41e483d90c963c8232ac2831c5e3cb410685e1013e3cbc32886551e2a1b643b1873d08163c7ca5a8f1b0eee000a32acf2f00aa19541418e2f18d600fc03782171e1a04846938855059e36ea3bbc2171e5a3cbc32880550caa0a0c717820d0bc2027c2fe83c521b64c6441b8277010e0a9c3bb8763199645bc69388cd18d236ea32acb8f050638bc04f8f2d041a195478a86d90ec61cf41e485e100063c6c5f58c4e971f195478a82171e1a31741418e2f013e3cb410686d90ec61cf41f48f271e361a5c3334655971e318c79683eb042e3c847938f0d0d52195434b89fa971f318c1418e2f1e5a08341f58b8f12c5318e1f5865c98bb3c8420b8f2e987f21546dd4c2780aa1502607cc6b10a92fee2f081bf22dd0e0e08a91ce85070a0c1c18f2f04d2242e0908d2687070a0c8588f150706349c0218f2f0842102c794890b1e3d0e0e8588f15084a3cba141c2831e1a0e0c7894bf382423cba5f5c6511e5d2e3e32a8f208d4f14a48f742839e5a08645f580651e4e000c08a8dbb022e043c01e8f2f038231ac3538e990d5a30540ec85bf1e2a0fb4263840b1e3e1ef401482830346031c486847d004d0a0e059828322351a9e0018f1b0bde19442ee8b8f18d6013c1038c4f10021dcc39c876d00120ed43dc93331db610ac79282770d4d2fae10c80031e4e2e3c08b803d1e5e31ac90686fd1d32065479682070ca22ab486388aa971f3c6c1ea8f2c96930f747934b3f8e5a386a549c31f187e441499a47a9965a007c3d44a4ba8c636fa403c4f90656201c5294a3d8d4a303a487c6e702b64234487425b86de2dfc622825b04e928b6961921c84b70dbc5bf92af06de1b9c0b28b7f188a096c8d792c323ca440c50f85bf220e28a4515c83f190928a61f38446944f03949304a25904a094214cc2992211288e37c8e2094430c3c5494a1f812a464a50ece370816390250dcc931f2d286604988c88a774de429d49e39bfe2fac6e8840f1b9526ae01c86fc8a7714ec0b6495b807604624abc00305f912864d58a3d094124e672186971d2506660cc8658922317042de8c9b18b91ffe0b981390cd51a963ff84c70d491ffe72b84bb1b31179e0ba92db25110e262f383888e4b0fa48dc45ab8b5616b439a84848d171a2c621471f89060d3c242466b8e3e28843358a270e4a28a43f6c73513fd1c7e49c871f054a28a238fc7ff1456)) (q (ReplayFast.packedGroup 6 0x3e1408b810f0e1e409c1688fca93930264a79809c936b134495748e3a07e103c83546118c2240fc20590088d1715ec2b9877e8c2340fc3088405209d18465978e928ae30fac2688c430d1610f42b8843f0c22238a272c41709c926760088afc8a3b050c28e497181f2289a36bc3970dad0fd605683f491a304bc4eb405980b22342496c1f90b92070c2de8d4303e5034e0698b50925311c422c8ba89157022c70f4297852e2d344558b4f051e2d3c37188aa88d315a48ab4297969e06c4494912d062224b44b889c706be04042e193530f3e11a44df87f50c4626ec24b829721ce11449989128852f157c4a0939f0dee0a5a4b8c5990f762d3a496c599169e0a4c49687bb16a524b6149831106be170c2bc935308d22d1c5a5849725ba2d3a494c8ab051e2d3a401c305132d0a5e5a7829711551eee39682d8886718e4241413d814e047c1f8813d0e961eec3f184330de6200a485c0ed119123d61ea8bfa91af09d449048cd807e0fac4da8658915326542838a95159605dc54f488d81fe30aa434c04909aa4642405c35f06ba2852404c4f909ee17e41e147f78e4e41c45e147c9836622a23b5c09f12e11d06391872917891b3e01c831d00dd185625a8af4896309d44e4826e885b24fc83041bf922243ea0bcc0371bae381c3e48e05037e37f470380371bae30b40bc8da7172a105c12c8def081637a425a839504f74c4429485cf0a5e12c49ce85d6837f37f401b8dd707b6381201bc037185a38140df8cf704f610b424584850ae2377c30a8c2d037e33dc13d842d006e122c24285711bbe43342df91e51c0e00fc1518dfd0d9e18a42738df509a22022314cbb70c522eea367cc4309a24b7a2b8c013007e015c6ac843f01fe06dc600442d9bde381c21684051bd110b60df8cf704f6381c866924b0b7e441c20d8e010ae249da13dc1bf19ee38140bc8da7079210b41f383eb1bbe37bc70384051bd24dfc13d841b18e23802254d2ad254a490c8c9427b8bde08e485e842b041a1b3c64388010e72001a0dfc1bf10d237ba0dfc1791b4e381c0df8b3b0ec61cf43a08ddf1c0e38140bc8da70bc209ec6fe41bf87d605e46d38e0503fa080c6988dae806f06fc6ef87f718c600da0dfd4ef006f06fc6eb87f7006e377c0fe91970952202a0dfce0502f2369c2f086492612381c3b58cf710d2104c2138def1bd238041108a391bbe37d46fe84e707aa22345a281fd037e2cea446ce050bde05e46d385e1009a01541db8daf0e72080c40090528ed74c242df8e07007e0e8c616876b00a2014c98b82511013235c700476ba61216fc2de8e07007e0e8c70281791b4e17843248c2d168a07f4466930f1bbe17bc46b8e0109a237f46fa83d509ce313c40088090e721dac1db80011119235e0098c2d081e106c6f48def00fa4dfc8849107087620944cf8320919b381c3088e0109ba103c24b91071bd1184626892dc806f38140bc8da70bc20e5c3fb8ddf095233dc01c91970c2200dc67b84a9884a381a01bc1791b4e00dc7028649185a12a4700888d0ec61cf482985b31b5e085c6df86971bf9223601c8c9f04722ba49e9810f09851fde0bc8da71bae381432480370bc2027c1068c9f242252d23eec07d002600e451292768b6f09dc659442d919a07f444688010e7238143fb8dd707ce377c2f783eb1bde0f240bc8da70fba07ac67b8007085a16da466c88d10121dac40087391c0a1fdc6eb83e71bbe0fac6f783c902f2369c04f820d193e253c22c8006911b38143fb8dd707ce377c2f783eb1bde0f240bc86cf1b4d1fde3fb8e0690ab027c53c47f7884a102c67b85b7a52a37a20bcce0502f216dc6eb861187b637f22dbc855116216dc30881d102f20f2470287f707b24c246eb47f79c0a05e41e4920d0b6e08646f787f71b7e37f42be869720f9215630885b703a221523fbc3c924e212244268ded1bbe18561ea8dfc8b6f05e470280030b6d18468938611043236fc3548311052916de6ef83d3079e16da308c1790792449c10c8dbf241a027c3eb86a9267250220bcc179224e01b40bc82191b7e128c04f861116121aa432d8ae524ce24b2308ce050ca2381a0bcc17903fa08546d78e071c0a17c42ee86510c1e20043b9876d001236cc132861082f3381c0bc82690c2333dc43484250b6f37bc5978dd682f3381c0e08c2d105201940bc81d9060e375c32e847d084a102c2108cf71bd2380493b8aab01f2221a0bcc065000607040bc8def254e1fdc20f84051bae33dc6f48c4524ee31d488885cd110d05e6032803d03822cbc6eb84250816108467b8de91c02099493b807d110e466c0bc88c9104a1bb430886150b6d20a641488aa90d3107c7034829807a4834504882890ab4d8c6f74843915620a66088cb4901700e467b47f7882e381a3e4c42519ed1d0611084131bd11c1e160812089531084703414782ea051c8eb84a88dc71cd414b46d98db2159c2ad8a468db32be45e34431989e38d2146c195031a05b202dd1b9179e016c146422f8e064e6c9c9419782862152020c143008234ea0a1c37d0e0e1b8c0a18c470f92065c6378a4318f9065e0c786e30dfe05942d64143832e072437186ff031e16b40b2809d29e6050a0cbc08b032e12541178cc10dc6065c64686ff031e16b421887f7194d10c60c786ff0dc616b411c8197191a072421886d90ec2) (q (ReplayFast.packedGroup 6 0x10fc02b88d495eb03b431a4a83904a068a2e9cb8d0a1e174a4c3c56d0aee004c0d980ff109a0394075875b00a2226440492790b921a1ca3c4097802606cc2bb92ad21f203b442480970df6046401c80fb13a6138c1f585ab1ab208ea2a9c1a70aa52236488852088bf117c4c3845f111a23b45b1495b81fe06cc4ad88d4930f0c74507445f88be283a390c8ad1025117e036898715ea2d545a3845f16ca2be45b08721035e14442d187f90f42387414f8a8329ee48740808b6695f3283c3718e1c946703fc0db8437087628cc0d14af59c3a2be45b08b4716ca2bd461d898695eb1eec57a4af9911a3be45b14af586be2d9a25bc5130d7e12da574c05504352b96251907f1dbd2b8e7218ae182f20b24090488d854a261a3e0c1a90cd510b6216817887a70a5c9c38e6b07a6203a100c7c1111a08041078d16911b34341048cf8803b00744464529803a14a213dc01d04f515c600e857091b7007446d4597803a165a352c01d0d491f7600e87dc91bb007446e48ad803a22b20c8c01d0321126e00e849a935700744d54389803a0e223c7c01d0f1d066600e81988673007419c4adb803a34fa199c01d0665236600e88d8857b007415e48d3803a234a55dc01d18410eee00e83ba82b700740ad4669803a19a2323c01d0c8d2aae00e8c4a953f00745ff4251803a09422fac01d0be9240e00e89029523007459640c7803a031a2c5c01d0b15058600e8160933f00744cf44b7803a12da02fc01d00bd23ae00e88ea84a70074129468d803a1a32479c01d11e523a600e88e880bb007402e484f803a213a22ac01d08a91f7e00e87de894b00742524255803a09523adc01d0eb51ace00e86b28e1f007438746fd803a1bf2331c01d0cc5275600e90b48cc3007433045d7803a175a2cac01d0b29145e00e85168a27007428941a3803a068a24bd297092e2752264c4c902f129be00e8191046d27be0078c3c8d0b0c6c342933b13dd28c601d931c93f300740d9870f0d5527be70d8f111dbd21b618d886c92fb0a7c4be49ed858e05e24ccc01d19392616007801f1101229600788a4929b1784652494986d2088c488826c92730da41a04911842607440e7843290eb079492f822510e906d60da857722ca488465b817291ab00740d988d491ef492c2f548a5803e3462420c1b710812206697888e908703f400a42df8abe0b7a41ac73508d11ff607e831702311f2e10281fd1a611ebe00e803f07d64d8c95785270dfa16fc1fe937b13f11dde60a85c1224e00f45048a2719d61c2441c8223149e0c7a38ac65d107d1c460cb85fc8e1b007401e8013036617f40cb810b10be06441384471947e11c44a646ffa80220fa2fec013146108162fe85d5201208146b785fd15b5175610281150bfa542c2ea46d5898e05e22eac205022a05e42fe906503fa17f400185d5079a407a2eac01d0baa081446e8039072e1bfc0098711007207f43bb45d5872e1b5400e85fd040a045c60a85bf072e043c6bd89ed1b2a17544f746ff8bb63054411420583fa1ebc0ec85fd0dfe3e0c1028ed48dff1bfc2fe870d040a3ad42128d168e1b1bfc2fe93f68dff17f40cb870d040a3d247c189990dfe1c3410287af03fa000c58988288dff36f47a483c908163d7c37f8f768e1b07f42fe80031d4a3ad475e870d079a2a42386c5fd0f5e07f475288291522065c6d68eb51daa178c37f840b1d7d1bfe26387148bfb07f40018211041a081c2fe8a6f0dfe1c343d78d13032e20a47538da90bba076474e84c708163a8438ac07d0e291dde50488428e1b081c106870d1c311c5601c80130e23019401480bf0e211c3610385fd1a3600740fe81d9022a000c108820d040e29bc37f88dd03423ae45e0803d0e1a02fc0bc84c70e230f7c09b90f08e1b004c0148ceb00ca0a5a37fc3d507b6383c74f8d6f1d5d1aae0d988808c3f0a7c15089488bfb081c1068e19040e08442fe8ea71906109474e45fd83fa081c0ec8eb9182a16fc103801d021e045c2128419081a108c7638ec11da617569bd8c4b28ce236a1a3c01d0df21c0438483470e2913961098911216d102627290290812412224ad2a7114a187a004c7730eda0022219c2230d890d061118341032a17f21f0c9391d110e0600e804518410df60318067025508c6a7990f104e906768708178831f18ec9f041438866122a00ec7110dfe0e042ea8143003a0e0418e806d19820a5c47b8e24828700740a186ff031e1c341c08777063a01b4660829711ee41f4461851122523154a5b401d86fa050c3e586ff046200740ee819d0e1a1aac1f084fb09291f2e8588142892b33040a185e90e221bfc0c7838126c6196c86087fc86fb00740ee87110dfe0e0410d85d482871ddc1c0814300da0a5a0a1c835028508c610c8230828732344c2837d0116050c24a8c29058e319a1bec37d18f51d76031806700510df6646837d011626121bec09f003a0df41c084951826319c0a187cb0eba316c134827915c22b8a54ad36b04e126ee1f78962927f141c59844bf954e0a7c4dd442d885a24fc25f905494d7009c6088a0e948f131412c84c920c11ea68159051082635fa294c529030a1ea24fdc0b913f528e618282ab05a50cfe04f833f14d5289e2a2806e944b1ce465f43a994720ea24ebd03f08263654471d03f08164024308c8e30c22335c0cb8037059e) (ReplayFast.packedGroup 6 0x12961ea8cc283f707ec2aa44618fae05ea220c197012a17f21aac06900ca217c464434f9c7233f420f8e40850738cc2128e4084d705e46838fc284ab0ad464a82b6816b197470d40b1a1ce2c9a04bc6b3153e1104242863b0d7251342564005836602d449e81290dee51ec04b8081000a03942cb4005800a17b405a80b1254a46bc2b683eb09c6009c11f80d184b215848304097816a04a42b6893d0dee14e4a3d8005254a11ec39980b1036621dc474831f012e03442e7910904a902d6141800503660d3c07f80b502c216b48f586f90a9902d6002834f0fe209ac05a808107f109ae1a780ff0d0e13ec0588002816b0d3c07f80b1016a0a0c1b480050bda09ac1aa884d00ca1184956802686ab0d3c14181b301da0d52135c34f050606cc25a826b06ab059c8a894410b5909ae002834f01fe02c405a828306d22134032846123d609ac1aa44618a9a0fa417a868315250d560b48b36869f0a0c00285ed06aa15dc0b38169069e129403484d919fe46fc37d854b232616fc6188947145211843d4454b966e0e5404093ca89b34abc6b244a5869e0d542bb80b50506059c0ab80b106d206cc43b8adb0d660e5462284a50d522a6c57144a586aa0014141816702d21a921a7c3550aee0d3a1aac00523d611ec92980b10bda0d548d784a520c208fc18388110fd2140c81d94a917ea0fc45ea44a58ac208fa1aac00523d60d3c07683eb09c50d3e00280b10bda009a141c00500da0a0c0028065069e02d408a870c85070014032834f016a17b400987d3036a311401383951a2a27b43bf8282869f0d3c0cb80b506aa09b2230c4a508ad0d5600280b5069e024c009809500ca17f441284b904a215dc03687d30bda0d54111827d044e49c4230826b21a61cfc67f8d3d1956009c40884a58a06272a230c5eb199221c418f877f21a22f8c0134355800a01b42f68306869f09d405a43478026190c1128a8284d715b42bb800507d6136437c91be816b001405885ed1c3502c6036800480b748dc092865e800b016c3f6805b016a46bc1b9800500b602d408a834f0aee02c48d788891a2a301205ac05b000a043c1a78577016206cc3bd849b27b21fb470d8067042e23dc76f80b30d8a4a4c477405b869e0d5401e81b300b60d141378347000a043c1a7816106aa06cc02d83450ada02c4293800d04d63be439a918f016909ae8f78307016609aa1a3c355007a06cc1a7805b068d0d560d98005022a0d3c02d834515de01bc37e805502ae0d54201cc150b7e1ddc498827086ab0d3c0d9805b0dfa055c1a3c275068b00e40aa86fc80b70014087834f0aee02c418e889100b63be405982971c3a41f41cc850f1ffd0b06638826e80b70d3c002810f1122018c10c856d0162016c0b482c111f209ba160c7e904de0a040f6826b890a2cda02dc005021e2244031801300ce21f41a78577062e086408a80b1036605ac252826d0502088c02d81ed8e6a196a02dc4850d9632144b489130e8500161a781b30026016c0cd80510a96046400a88f902ca059c138800480bf01bc1358013241a32f41a38826800b017c0d9805b03360464009805110be22b41a781670ada261c2bb934b02ca02c48d781ed111200120f6c05b00a206cc0cd811901d601bc1a78167002600542a588f9032a02c4954862d241221ac380866f197a17ac0f6405f869e016c0cd8051002600542bb8a5680b706cc1a784030c0a046407e856d0aee261c35980b1235e017c037805b05820acc691828f072a117c14984608583016c3f68ede80b70d3c201805f0366181408c80f9002600a402d82c100f64e848ce93848583016c1a782c100b60d3c2b687e900be004c0d984030c0a04641aa80b111dd017e1a7805b0ada02c4007803907f2017c59b82c18b4a463c242405f869e100c30281b3023215b401e8067130e03f42bb86b30162512c50782b315b60b0202dc34f0ada261c77c805b00ce2fa4183405b9df206cc1a784030c0a15b42bb89870d6602c402f91bf0c821bec8f7844d00b6348a02fc34f0806017c2be806e866f37241ea8dd285831fcc51e83450582220c6dc405f869e06cc2018605023203e400980291df2017c049807b15c9017e1a785a50366100c30281190326261c2b691af002648dc2ca84370bea017c19b83548b2b02c41a784030c0a15b42bb898703661acc1ca811901fa2e345898cc5052d100e009800d002e03ec0ad88c8869f02c40d980130b5a494c37c834f0806003400b806300aa1654464883d029a2a6c53f4403836616ac1a7854b0b5a1bec37b91af0026256c3028119080603f407c91530072221c014844f012601ec98785c910f1181600980eb021623522a5c1b30026066c02880ad198d0d3e0d985ab23d602c409b8013022a0d3c0ca8051015a10ec0b680391356126c01481fd043208e405f88231cb6278c019916f0ece433c52380e2869f043c08a91eb036616ac9298cfb0162236c0918129069e10dc84a91ef25be16fc2e784e3182a185444886050a96285a448c01300ce018c46a454b8a96267c136434f821e47ac0d985ad0df616ac2278af900ce000a058c1b3249600fc57a8577255a43e404b85ab0df6043c57c834f00c602c43d7844e869f06cc925857715ea137401f92ad0b56025c0878af925be0d3c96a91c90026235421d80b31122230c4454af98026)))) (q (q (ReplayFast.packedGroup 6 0x188c080c7f90f420402074ce1b2896027c074920504a103a607483150d8a02d4286942c816b027c220869f0ed602d42288e1b013e0cfc53c8a7b0c2e1c343354617813e29ec30b871514e10cfe34f809f01d21b1414f833f0c2e25ca19fc09f0e2219e405a8e1b013e1204002833f0cd61f043048509298d1a7e04f8923016a114470d891d0e0a1b6c36f80e90d8a0a7c4b986a104a21204002833f0cd61f0430485090d3d1a860d886a08dbf1b6c382809f123a29e453d8a7101ee1b7c3358715800a1c462e182508dbf02d42288e1b013e0b7c9d882510f3a120423f87d5067e2eac53646db813e24743b580b508a2386c36f866b0db629ec386c2df276209443cf847f106a1edc53687b514e51c1604f8a67053e25aa36fc0ed03660c7c42446db989a0812362c09f12f903a614f80e88d73144496546a58312212a192c325117e2582346c2f703e51a2e00980ff2252046402b852710251a1e2048e8e8d0306b4619465f86422a42320c55b1599111698b80530889150e5d285430ab62e8a316c7310cb650344cc862d012a024c398865b0c72405400986411172019408788d48c831cc400282d88c5b4b94a0688dd2475184e2418527000a43c22facd2b07b634d22d6c051089d16563328a648b1b0a5c2c685050a2227a41498b6c8b1f0dd44f9837a8b1b16342848b768b1b27941498b688b1322ec09a4573832e137a29dca1d1c6513ce14989de889703ec04e444580a2267a214c43b11711026167817886ef10242c6436da3360a5a1b1c2a529b90b8614f8a8c855b0d2c12d8247054228fa12dce1b060e088c136424786ba281a0fbc01f055a08da0ddc1bb03ed08b613b82e110b107e612387fa83b7114438a41cb8a46454c448415f94a632c4448415580aa23520a8c523112103ee07d815102aa0dbc033871102a20dbc373825b04e24df419d415182a20d8c76f415181f605440e5815f03b611dc07280eb1822190c0f3860483b7072c82b815e839706cc0a880fb06de019c1bb92511101057e0a8815501f6004c9bb815f050e41fc0f389a282bf03ec0aa815102be1b9c0d9913b134207e429d84770b7e173c0ed81cb109212cc10d90990bad072e07d815502a2057c37381f908ee06cc29d822d06da072c2148c0486db004c02288c882bf06cc0a88013024e488c1b6822b02be05bc840885e83f3053c07280eb0c8619820afc6c1264505460fc923503f21114225815102be15ec0aa91af107e38346228b37008630644578643258641fa222c57326fa05968cd87e882a315cc07d81b300ce11140b2815101ca165c4408643068e19143f48088888b03ec0aa806702be17f20fcc0fb02be01b4516913882bf03ec8d7815f00da063c12986db0dba15cc8d78483233649c46628be909e607e20afc6dd02d20db41b7857b0ae643cc93587e902be311459b415fa35e059c6a48155a35e04542c4815f06de0db4222858f0b2a49ac0aa86dd0db620fc251878f101d05560aa811508ee03ea2cac58f088a03ec8d78a9d090d163e222815f06de3b7a23bd395036605b40ca8890888b057c1b7836282bf055408a8cb114a6224407d415582aa0db40af836f01f6306418b82b482bf057c0aa836f08ee162408a91af013e3b7c05982f32889057e0aa815311b50556373815511b61b9c0af8a2316fe1624222811501f646bc365868b0936201c03682891a7911de3968a2d08ee196a2c4c21901f5132624388ee888b0c7407d444198ee1a14187830514cd07e613e81610dbd017602e81f881f703ec201ce1b167e27fa128c977053e29d20d0c5190026148c8a9803911a903ee1b78a2d03420c1c07580e50c860dbc961890f01f6219a0d0c44122060dbc51192c316fe1b9c0d99165145a004c8d79375063e100c04a834500ca00a40d08251063e0bb43654251840a11140cf8d3c8343043c12881b3068a06849118d1d21f617042de88df0e0a1a040018d78880706cc8b28aef246e09d432f920d080511061b792c3036645942208a5315de4adc13a827121f600f42df887f14dd131607e88d484b309642628a47099237da2b6c809078115260fd85488aab0664365454d920e20da24bc6130df21bdc24b427b886e015c13d451587b6177c1cd44918922169428944d9a4ee1f74002843b0905130606693ac894b135431a43cf89a2492a13dc48309221694346424799ba09ec28a8247195210dc1e7858f0b1210f41f48cd9174e19440f68ba8848f09ec1238c490a2a102c8568c8e879f33641e78c8f07b6330a1e7c24718922cbc28a427b848e312428a8c9904f633641e78b2f191d09ee2528739100209ec62885f319b2177410290e484f7091c6248515042a015439f8c8f04f6109460d427b832e05e413d87a50e7212969868cd884f700d42f185150736102c21084b5098232a4667827b1971091e1238c1b094a109464744a5848e306c28a8cd909b232a41108c9919961d8439c84a52619136612384131835091e2a68c8f032e00dc1688c7f09b232a4123840f199d091e2a68c8f0072145412392af032e0fac01b82d118fe13649b185bd19b215c48138cc3261e149c64c81fd0ca223d226cc0392866136493b454d881632a403e8421199e409c8708c7f0a970b440bc42478472091c9dd8c5e89b3145466c8221193208e41348163189205e4328820d17f6) (ReplayFast.packedGroup 6 0xb46d243ad9b3e00b4684438d9b4600b4686433f9a0600b46cd40c5806600bca598ce319de339467980c519d10bce5798d01005a3662042c08503450bae31d8639289909ae135809f16162c344b68005160e2ee449785790b864d4c5808b03160a0b2e25e91e684d7027c586866b06ce0dec04e87eb1a99090e05a8243063a0a52121c26b048606d2135c0b506be085c135429988a204ec76582f284d707cc05a809f24e20bcc612806d183d090e04f872303e60c0c07d82510cd61f0460f813b0a22168c3ca87f883e7027c6b540ef802603bc42d80e7071906d604f846480431c6440c86d2802f005c08a80171ade00840f981b507d619746208c85107e4ab4118809f075d06d600b8d6f004207cc0da82430cba3214956809f04621172121c1b503e6005c6b78021090a07b438f8231094506d600b8d6f0042076c2418c84802f1aa40f9801707d606d426b8021245a065c32e84571f6e115c1354017a39207cc0da8021245a135401f832b0486005c02b805515d222cc48c8ab915922abc1d68fa2848707cc0da922d09ae135401f806f0dce0cac07680630496216c469851d122e09cc12182eb059506d60da86f5098506d68e484c2815b1bd48e4402180420fac32e83e700da4a9c183402183e600fc195849523924c242df85c10042039c1268661022a226c097813302560ff42d6402180424c240da86e70b8247242618117021e0a6429380ad03220c5c46d8273025e296214cd3092392130c0da81f309ba16fc24a8299007e0cac19f85ad0052035c365433f822e00fc21d87af07fa236c0318884804306d498485bf239212540f9832b032e130c26e8117021e1c3c1c0841d0a460c8401041b5836a4c248e481f309ae130c14c85bf022e043c55583d2836b47240f984d7007e130c14c89b5092a0cac26c833f0b5a15c417e823b0d9e48ec04c81b50b1a34f224ac645053210e437d81f3007e1254037814322ae15dc98b83d39f9a35342098fb0853300fc1e982990e121bec3818645107213e429a80f300dd14d600b8051119e2a443ee853489f307cc1e98299219a17a432286fb0e1200fc26a84c3092a01bc46e89990cbe233a24ac83901e50a661e9931303e64c242df865d0532125401f832b081e20ec37c91c9032e50046708c84892b111c883832124ed0a6698485bf26260cac26884d5083a111c14c9276883b00fc02b91c7081d0f4e8e4865d07a63ee413a809f02750f4e98481f3007e107426b84c309a217042df85bd036e500408786f90dee1bec27c8b9f261e0c5c953827511b20f4a20ec495083a3f1420f8d46883b106c20e8d4a892b3edc135c9f11f65092e03186de83e709ac0cb924b03e64be4354922d0bd20f9c1f5868d0472090c125849517b20e4422b468da49607cc97c86a9245a17a41f58c410cba09d4594426b988a130c0f9c1151ade07cc4e686c324960fac0bc8c410cba01b455f80df142107ce3618d6f04d60c6c92583eb00aa085c08a81f30d1a2d5c80a832f04ea027c52e46c384d60c6c01f86c300aa045461186ab0b7a41e2361cd6f139a09ac92583eb19fe0f9c620865d00da045456a8abf05c634f427f8ac684d735bc92583e707d60454036874307221b2c361826b004d1d0e925806d022a35bc1f386cb1a7a1ec40cf936713991c5618e86e88e230c7450445ad80ae16b2386c32b10ae00e44644705849a189a37ac06d03b11bae1ed8cd524aa145236fc8ad10b51b6e07e933e8d8b0194034812a811f0234047866a8d4333846a7451b938a0a945e4432d9ef62d0c40b83dd1e910b3616681788387070c02a873f042a030c0cb86f507d6129401f83a30d520e747bd8af50222216c46988ad04de245c196851b09164b7443d451b837a24841bd87d11a510cb61968f611efe3dcc28d8b208d3f07f405a465596ae4212248c47b0921042608491b8845b08b483f465388de2f9a24bc569092d190607f920686b308741ac46178e561baa2e2c2750169168620480c28adb10fc2b6458b883e36520ddc1bb0409117622e8c1e8a6b14d49cd937e8ac319543208ad28aab18e45cf44458aaa130a220c65315b2158455e440fa61216f49874315985e2f4a12fcbdd062a097a197c045139100260e490511afe413ca2386512982109c8258d7f005e07245d6904f193e1d8c39e865d20a21794197839d081e002431b440fa09e2ab482985b31d92085c6a7432f87920f9c6279018801341446bf8b3b0ec2411c1ea90190dd2085c76480091df60cbc08a8178865f0b2409082d11f720cbc68587a8871b064417740d9802203644b8812b06e90c2e01c803d04e9097e4b2830b1349070601e81c1022222b447540c381862cbc26140c39f0e030c7c0803f081e3d8c95793630b7e171448d9109220e01f493b8445110e10ec44288250366162c93740c387d605e48e48e4300663e147c392af007e3dec25a84d11eea030c3e5825f1a72136419f8f631eb20b4427383d51e7629141c68ee10ec2168212fcf7b2392390c12f8b3b0ec21ce430b84130881185e7c283d509ce17bc1db804d0e7e07f43288bfa88833d8c1108f5888070fa413d433fa6c616f495783eb0ebe4c3c2b884dc84a301b405ac4031c3602d4398918f289503a61cc9448816b02d404f80e914f229ec04f894f035a110419f82508883386c902944a867f)) (q (ReplayFast.packedGroup 6 0x67c0b3ca9b1ef5055625e805f133604540aa9175032e076453f86a915350556075805f216e16f40728013291e20cc0aa415b82ce056c138864314dd12f61df8369097a065c13844bd877e049c07281b30452165a25dd28110790efe05a805f822a15f407680e501d600140d9801300da018c085819710be181438981910102226425d83bf24f60a247bd805f062225d202fc01310fa042c02f8167182e207225dc29709623dec25d845f097a144427944bd8526276a25dc50f0a162dda258cb5d05260eca04dc3db1ef501de021809b00ee004c04e8519277603ec04f94330c5a42c45ad84b127b226b40b492a911123cc2258c4c528110d6e1ae835b0cd511663838f7a83df00340f7413d88b204f2255c46b125112a61668a4a89371754a7f440f87ce103a24ac4d3098107160ca81c4804b00944ce432b995a122a050c32b0141011602284a8801717cc005413d8aa204f2232c7071e9907ae10681ea88bb063424d4203840625321acc09f15d90ce614f898885871b546c541c583120ce20d5c1c511a506760bc812105862b8a05ecd390e0e3442048c08f12f602444a540379022067456b8037000a284a01bc965026e027c53c81ab15be0d946688cd30c760d6405580af0336028c38e8965033a2b5c44e85ed155e11ac01b885b22ba0c0c05e4359a39a41fc1ac8aa4835704dc4b2819d15ae33440d5845d1572029c23285750ad62b045688241073217b45574465833a315c56b445d92ca067456b847f246a2a320d5c965033a2b5c22c8ef9157106760d58adf0e360674509836502fe25920d5c811033a284c4b2872908ba06ac42a872912ca067450986c106d61b942b7835d15a20b8608f835683572594396819d14262b042ac81ab06ba439c228846321962ae20d5c8550b3206ac0cf830315362dc4868948d21b60dac64541ab833a284c560855910aa25940d591830fde1aec9458aa505c218ec3ac445d954a0d442e5419d833a2042224c55b292d067622480fb15be22740ce896505c218ec22e837915364a74421445d86be2b7a224c46f12c90f4e38d878a833b25940d780fb15be1c6c237855b09261fe43d0830325e100de56083d314262abc055839919a2067406f8635006d06762b280df200a06746ae43d3800a02bc56b87830a822abc4b280fb15be1c7496587f90f422274057819b032a0054389923706060d2c83843718e6a4abc39f805322ba135c8ab436da82246fa084c37301f60dc203dd27700f643c403c807711b6238c7c1407b86da0f241e985e1077207f40e4809d21e2065c11c807b00ee01e446d817916260cb47bd916f07b61d8479f8edd0ee601d413b843d04361c9498c8109109a1a3c4d6848b243a05ea20ec42b078d0db6878807900ee236c878807700f60f4c1dc82db00da0db48ce829686db0db424243d388ba107422490f100ee01e41e990f100f201dc46d8495013a065c2328178892b0f9c2078999032e2134061865d19c23db222ec1c921e2065c03b807911b6030c7bd83dd0c6d11264cc8f86883b43c403b807911b63d8a1e9c19711b6030a1dcc09d21e249dc4cc823900ee149c1e483b707d61ba422483d30066107422e83b91ec23d3c7ad820d190d0ee63748239039211947b58f57177a0ee45fd44658472083484b840517f63d4222ec6111f050f4e878807700f219840bc43b7813a43c4293807700f219844cc83d3076d10ae2fd8f7a876f08e41db43d3933243c420e852700ee01e433083d2883b43c403b80790cc210221e9c3c9013a08e493b81790006238c106865117f63d3c2058f3c876f10241e481c91e963dec0bc84c7177a0f1a1dac5df0dd50e4e1c98d6087670c4495143af962e173c50043ad89624a4c9f3438d8aae439a19fc92d0509090e1218ede85e750247bd42358696235a119cbd71ef50316038900a810b1c1c7b6402d84de02d2015c7311df20b62003c8990052021485c40018d521b5c17980010d26001c01583c907d60f9c67680c5005a08d40178cef19e633a467a88cb09ce08ca11ac001071a0eb41d7833f09ce1774119c64f0bde300c1db402d818a001c36b82f300560f9c1f58ced0d2600cc016838d075a0ebc19f88cb09ce12ec32783b2818b52cc0198a54805700ac1198023090900ae36b82f3249600ac0098711113208cc00380230dae0bcc18d84b509ba4d8c24585bd0b82169c351857525ce308c32c8847018a0cfc1c683ad075e29541ea84e70c5108ce011802b19da195441c831d173d001e36b82f30e2a001a070c92106f6005a003c2e30dae0bcc41c8b5f0046001c289873301c204b61f5848a81c31ccc36b82f310720c6c0ba8023000200ac3498ced025a004c070842b1a3e1c441e48e6b270e2ff42f783b5139e193c60140e1846a038401b40078dae0bcc41c86f90466240c1e9831b02ea008c349871107921b5c179802b2326176c6768e6b270e2ff42f7864f0c16200439c800708561bfa1e9c3eb0e2108ce36b82f30046134409683eb24a6122a096c6d705e613449aa8ced025a20e418d8175004600ac009883f1a3e113406a849f031a05b431e8bfd083e3642096c6d705e62d7c09684d11de504b618d86d705e620e49ba8683074e1cac0ba80230056240c255924b255e33b42d483e7255e04b400f80fb232620fc2df86cb254e12c411943af9a1e) (q (ReplayFast.packedGroup 6 0x48408b8198805f00cc6cb800b005e414432e8b810172270a017c0311d2a00cc6cb906f19961d8c39e820d001600bc2f885ef1db24084001821726e61aa44e282a50b6500be0188e950066365c8378ccb0ec61cf41068155005e027c0058ba10c1e4dcc3248cb5022e043c60f826f0322085c14b92710cca122400283ad163100ce0188e950016013c6138ed903fe0a640188e950016013c6138ed9007201bc0288053009a000c8108117022a05e4164812102aa00cc0ff85f3013e0c248b7827704f21d84781876d118a0af2027c0130072027c0188e9520ce002c0fe8063009e0454087811702f21c3c8378155006645bc0148769017e1d243d580710a2a038c8058137070101c625a91e50189013e03180311d2a3e1c20480390a3a071c38340318016027c02782191f0e4dcc3548073161600c46cb819704d20b347e640318016483476c9067009e086403a900b0d524dcc03989c500c600c405c840d00e2414482080c5115a1bb421481c080eb002c8e440738016419c83783db2392402a027c00b241a3b64833906f0be2081401e800300de013c08a9021009a00640288c151ade236c0bc80c507aa17049f880350a2a2a9c3d28a250a59013e8378f8704120a62005c1eb1d2a002c0cb8d97009e402c6b783eb26e61aa482888b1170227ea027c1eb1d2a002c08a8f87032e365c018839720de0844039905107d2419c9b982992042199c10a85ef10023b643b683b5009e0cec211934f0f0241b43538f0280e7002c0cb84191b2d01c610c8f87076a41ba005c1eb1d2a01b400581d92015002e005806d20de3e1c1088298801705e401a81eb1d2a4f64837906700e214543d287390eda01d4005812120de3b642f8806500da07ac74a803d079217540019021009e1ee40f1934f20ba0b745508f02801701d476c81eb1d2a4f640bc803500da03044f68fcd04d2087c1028d971e06000c039800b204101d60f58e9520ce05e401a906f00e214543d28773182a16fc9ec8239022e043c01e86ad09ca09dc09089ed1f9a087c8cd8f0300ea41043de83fa83d7083c7c3811502f200cc1e4906f07c6402c1f383eb204207ac82843e3a0de083c7c38115079201c45ca420f860601b4837820f053107ae2f781ea85334dcc115c6a9006d05562f288bc827f0a145268286811f30440128dec801f02d400783171dbe023c594800f016a0f8c58d813f0a12110209fc0b5001e0794251828b03360be414c8b2312f206b492e87010cea497c933808f165220c459591af17f21b82047c299164602d4437800f816a003c18e808f05322c8c5948723235e19ac0d4800f06060d6ca0382a3027e1e7c58a856b0ea64a8458f413f85322c8c8ad808f85322c8c00289790f7e0552007caf7060a0a645918edf12f212a4335800f162a04fc06d808f0e5e08ac2b58b1f013a04f4588919b299e47bc1ce87b284570a6459184a912f23b7c335800f162a04fc8ad808f81b619ac59587bf0aca4ec43cf8753011e052209fc4a90cd60a645918edf001e2c5405a884d00da2c6c58485011ef5003e14c8b23016a128c00988410546003c00f8b2b05de4ec410e822b0f3204fc57d44a985320014591444180da2c2214cc29908820c44594444185321a141828af685330a64220855d0cd5110607d855b16550a662208299163614141288b08888343fc22093c28533166476f829921ce0d6c1af80fb1655110687f80fb06b502160428e7a880312a4629418f831e03ca1dfcc3714763ebc2008f94858b0b1407d829c868f017c90a429d858a0a740028440853b14fc16283470ab60efc2b08961035a004c25e86f10d5e0a748de85cd273e078401b88310f0a0c8c0328886897b0efc1a3855b1bd612f41a383bf0ab615842608c390e3a25840d68037181244743cc81f90cf619e454b92591589130631783bf068e156c61c82c50ac237ac4b081ad0026130460486d10c5629d41498a89274a2d6c4ca85cd253a32ec19144c18ab612f680a8324877f00141624347858a0014162853f0ac2259c56c846f29c62b7456c896700260c8c190834b05262a3c31d8347280a02d418193a1012a242a1a3c0e515960c8c283862d006d0b1625e83470b3a0efc50a854f058a28321dfc4bd068e159c2a883bf15a512f61a385631416159c56143bf868e16741df82c5926e20d416243bf868e16742b38967106a0a9456e4347877e0d1c3aa86bf0a7e43bc6f543bf8a7e456a1a3c53f122a157449b86bf21de0b161528a10846f046403286de834319e434041638026209403288b911a9056e613820480b7017c02d415980be06840b94155811e02741bd8d4c829f028c4558cb081db007c69240eb8a0e4ae48b8893e81cb04a4320405f877e03b40ac815500be039407581b304de09d40a784c30b2d03b60768155077e0536136816304dd03b60aa83bf01ca03ac0d980ed068e05340a7827481db056c25e80ed01d606cc162816309a6464c2df820514de08dc086805f01da00140d9819101fa03fc35484c089a712f46a942c5897a4ca40ad8155077e03b400284d3012631cc2ec80fb0b7e173c50f8c892122150c16244d3877e055413a44c3868e064407e88f282b705541df80e501da44d4a504155897a0efc02f80e501da03ac00281b3216e065c2de85bf022a05540ad80fd291e03fc35482050983) (ReplayFast.packedGroup 6 0x124a184c9dd000a194a175c00517ce017c07d8bef004e072c23b834b13ba11bc149845f06f20c0c632802704ce497c16cc30517150b2e32989dc85930c445f642bd88de2772153c0fb17dd0a6e19981748533017c35542798526117a120c05f10d108465218016841f1b5482341ff8e9e08120afc05f02bd078e18e892a83330dac40a40d9981a298c4f04087a392004c08a810f022e4c2401f924b0cba1f5c5ad85bf0e3e120c33e83810e6a455c0f693e3136a021c03180e10b3609d450080d90051021e8e484a3090606dc00285271412184c01f92af0dfa20d42c4407f80fe021c227416b832a483a0aad0ed0cc603c4066856c8297017c23b4149982a0c6c2de8c22827b161c36f95068237017ca4040c18e620b62038c0710fbd01ae0358abf018228440028ad502362b3c4b1813d15ba1ad40a4803706be22520a4c13d15ba046c56780c11422001456a86a906064d4a09ec0c102a9046e4b180c11422001456a805f036603ec56e812902362c940b5871b00d62afc2ab8013053629dc8b28095104a053c0d1411b80d62afc0608a11000a2b5402f81b301f62b741a580b5060e4e9455186b706521f9c01b882f0f4202ec4028a988183052c56380c1006e19e40358abf0a06258c0d3835d062230ca060c0c100d62afc0a58ac7027a2b5427f813702362b742cf81ff159e1234a1c411b818201ac55f814b158e04f456a84ff0ab2258c0d39183013e0d743f78a770d760c1c890811b26b903060358abf02962b1c09e8ad509fe156455180df018104f609e886d284904f6929873302962b1c0358abf02923dec280813d15590526929853f0e6606dc0a58ac700d62afc4b1831b153203dc09e8aad0a02052456e8851159e023408f84ed2481052606f93b10f3a1f3c1cc84ce827b0d740358abf01be14fc4b194cf156e04f40468acf029215ac35d8add0f364ec20a5c06b157e078c0db814b15ba15941b28199258e1a0c5ab848d1d5a0c0c9d8879d0f3e037c3e78753091e13342128148833300dc188820f12c6052c56e806b157e15941b293b10f3e1d4c0cc420f80d6037c55f414b83c606dc0358abf12c621449f38acf08a202340a5820f006e143c55687f1156e029c09e84c70481083e0f181b710a22b3c397806b157e258c96380df027a2adc25383068297258c0f181b7011a21445678137003a4f9c8ad872f00d62afc10792c70d060b8c2948d6d07e2037c55b8cf102960eea107c1e3036e2144567811f12c602348ad853f006e082639183112481078e4b181a700d62afc56a855903c62b74104820f0f2e00da107c963034e01ac55f8ad50ab2078c56e8209258e01ac55f80df0ab2027c0608a7715460c1c1b5834284132b5407f806b157e258c285850d155a00dc89f8ef70e561a0c1718ab7136e144c1d580a70e5218bc94141e395aa1c6c0358abf0ab203fc4b181a706ce078c01b92c705c612341d581ff0a162ab489f8ab7136e029c94191ff0de61fbc40687e683ff29043e684ca83c701ac55f80df06ce15644b181a7105a1fbc35d8199811a0522035c06b15ba078c1b3819915aa01ac56e81e30e3605fc4b141e39422078c01b806b15ba066456a83110b864d4c56382cb159d02aea0691cd015e189c055885a83c7258c0358add03322b540f18a110e3607ae1b2817e83c7258c0cc8ad5035e01ac56e8b2507a61fe43d0805f0366078405d8aa315320d4c402406b816a066456a872912c601ac1a5836f06d6078c508406b83322b5439481eb00d6258c3d186bf0d8203ec56787db05c228420f5c19915aa01ac2bd8a110ade2b3c08f8a1112c61ca41ab834b0ede1f6a035c0fb1422066456a835d00d607ac29f8b2521cd07ae05a86e703322b5407d8a1106ba1c2c4b1836b03c7172c55141c186ba30920ccc2c5000a0a8c50880b503822b3c2b48add016a07045678199092e04dc18381e302661b2496d8223093a0d2424f8b1903b206dc8ab86db21021bec0778a6083c7258c0468add06ca4bfc6a341c192c62b741b28137023e0c1c970874b0f1a1f8c3da8ab7016619148cd91cd043a47da0ccc137192e125c5638963011a0d9438e81a724a6455c01b86fb293a0a4c284841515162ab4551822300d20bba0aac0fb142101ae1818311060a00dc0358a9881c7473418340c1a2fe1d348c140b986c61802048d08b16820a4c4d94075807601ce02f931c80e30ad41758ada80a7237494c404f801239ea026c8a9006d00ce3288031813e003a017d25f044a1652005d06f0062419c005802f07b60f741ea900b20a2408437480570afa013432486030066085c08a810f062e41f45fe849902ea15b2019c02f20de419c1ea902107ba41441ed900b0442410401880331b2e002c027839d082241b2027c5a11d2901360198d9720de419c01783d520420f7482883db2016088482086e90afa10f402b803f0062002c026804f26e6086c39291c501fe2be4048808d082209bc9258a5f20da06ac8ae921d08c1013e83383d520420f6c80580570dd20f74828801300623a540058115021e045c18b8179059204840ba856d11b60df456d404d8066365c8379067005e0f5481083dd20a20f6c8058221208210f402b86e9007e00c474a8ccb0eca1de4106800b054e104413b83a51ab2492c83690eb09ae134421f8179196644a4164821b0df2))))) (q (q (q (ReplayFast.packedGroup 6 0x32c32188810e1203d493e80dd23ba0d741ab40f5863221d205bccb5052e02dc0f282fa816f270c14b8c1f0282037406c8b87055602dc08e80f482830d2c1a68341172d02de65a831d170e0c1478280b701eb017c52440b79386037406c8b87060a036c0d68cb5026e0dd40f18bb727ca061c3c480b70281033e155811d06ba0c1465a81fd052e09dc28d8b9d0cf652c4a48879d0f320ba43c3878d01ea0b9c1228326809f0aa41528757170e2e7428d8297002605d41ae940701ba1e7406c82b7056a1e1c08e93e50b92173c2e08019019e069c5db83c3071d00be00981e5062e45d4452802f03de0e04027411f85520d4408e92cf0f261d4c0a240dd983e32d415281ad052e088c277820306ae03744398b87023e2efc099834926ba05d41548bcb060a1c741c2879d0f0e49b42928bb6823f080c1ab80dd183e32d415281ad052e004c08f837906820dac5e5871d0d6a28dc19e831d01550de61018357023e0a9465a8c1f052e088c06e8873170e495c5d480a709de06b4154830505ff061c16bc2e3176d080e1528297183e495c5d483690b764e9443086c707fe2efc24284ab28c103765ce851b052e307c11184ef196a0a9418894070f3a1e6c3c3880d01ba497c5c3820317960b56578875884070c4429e8bbf06920aa43d8926d176d03765ce851b0622501c3ce881b0f0e1df409b8c1f196a0a941498297013e22344888bcb1632022c2a98bbf06920aa416b82d501ba0c5c5c3867b274e1a6c34c80f50405073e18b8cb4834f49c48cd81dd043a1e4434d4041863a010206cc2a5172d013e1358c1f052e010418e85212886503439581a6808303ec1358c1f052e036402081cf04264724452866524e2026424288c08083036402780fb04d6307c14b8041090a122c00e8581253d010607d8c9704d6307c14b888d062e0ad407d804127ce0af6670880e809f03641358297057a4f9c02742bd953a1212027cce1009d0366135851b01b20a8c24586a0805f073c0e881e5005d09ee0f2944301fa19940e882fe81b309ac14b924b04f603644f0848524be510c45788ee84f7492c135833d01f6307c14b801306f209ec64b931700ce22040148645090a0af213dcb330f661214245827b0ad633121bcca7f192e41dc8f2884484d70a5c31d8379243a0a5c80a826a86f30a5c80a865d0dc60de4531848286f30a5c80a86e30e822d6c3eb863b243a27841bc89c1170a116c5e3835f035a0e14111849d0f3a0a1c3368bb486f30a5c31d921d202a1f5c5ad865d08a227844c283790b7612744d884a905be24d4a02437993c2004c5cc8461071a129c1bc84a9979a1d44a02438d973227841c68bcd17661434a0244a7804a1d721c6c9e1094e0e345d844a78af22e4c0bb8b82893b47341118195033613bc8e5448f85123dea230c997138a26a40bb89c6888334dc7444433a0ca1b54804442388a2195220cc8651ce9105612c802688230fdc1fc85bf19b510363018607006d040e00c810310110fc64eb93ec8777190c43e81a286873fc41d583bb068604546a743438c9600dc10b83f10792192c01b8049015a0154085811106860794206808524fa071c38789f2881b012425180ef07450d0e32e834287e3045411581150d52413c32e800b0ca201b45e443bb87563fc4056811507750f8e26b807487771aa46a7821b006d0ed658c837a875b145c18d93fc87573fc46419446873319c440743818076071a1bbc285060d0d9e521843329110d8e1ba8a4309d108461ba821086af292415289408693088c48443438d52353c83e43338052064467541bd890a4f9a0b3c1110076045400988ad087623aa00dc115007604440858a0900de015402f948106661aa405a836b003612ec0b3401b837a01bc02a919706d604d400d82050f090cce0888a0900be52040de803b232e045437384d7091633843548d4f0796146a09aca090dfa149c09a423395360c7c119420f841e3fc2184d1d90daa222a16dcf9705b327b409042cb952a09b2164c62509c10a0e1418cfc857b0b6c03e8b3284c3251436c85110a120982153c83f22120dda13cd10516b100760db801c834f1f7c0ce40ed804e00c4076845f05262772076c0ed05923c4416c40ed8afa2fb407681a7134e0c220d3c57d17da0a9c3ce881b0e4603b495c8bde81db03b418e868303c6069c96b8be6834f2fbc13c8a51057a0b7a076c9dd04f229440d38bed0e460a9c3cf87f501da06dc1658be681db2fb4153879f01da2fb439187f517ce277413c8a51034e0b2e165855d09250bae0c8826e81db0bac076830980da2eba076c27900260f2407f8067023603b406681550f8a44a2175cbed054e1e7c3a987f50e4609e452889dd06ba0bac5f3884d00da085c18b863317160c245f7817717360a4c22f8223050d0c2613c8a5113ba456c428853f221a2f92175c9dd00da1ae45d742a78e4609e4a038a5084f3277418480fb17de06b438e800505d62f9c29f84930ff21e84978827901fe017c0d988b684f327740d680fb17de1c740028be706120bac29f84930ff21e8413c930700d509e60028be7054e2ebc5ef89dd06662e2c3778bd109e209e2199c05f03661ff2153c2a713ba00145f381af05d614fc184871b09261fe43d0805f03660ccc5f6806d01762884978433393ba00145f381af05d614fc184871b0202) (ReplayFast.packedGroup 6 0x8ec8788197007203d600988c881830304046c3910e6a02341b8918f0902472432d821b036e315c59c839d0231023639a808d0fae196c99d94f6811b120400280f508fe184c07b87350fae196c99d874f107a00bc046825e821b019c0db806311d503de24087350cb610f405d40f5890206dc23f85b5269217e434540f195362c4a068c00301a1037610981be81b7499c8c740d980be1d1a068c3cb005d033e02f945681772c4c01740b780da00ba046c249011a0e4a057c62712b502ae009809d08ba256a053c38b0ffd01263548115014e0004929848b0d520c7418380a70d520c740ec8049230a0bdc211880e814f1aa418e81d90002029c25c832f0b89029e01f86a9014e019418e81d90002004c05587c90e8a2c648b49375163102ae05382670d520c7446e810f007e0fac03280490002494c0098abb03d2235441c874503b202cc143883f0731029e354800124a6090a02ec013003e00644e940498d52017406580490002494c009831b213e179c15a85cf014e121c44c88390a2e0cac09783fc814f017402480cb00be03c418e81d90636000492983970026029c1d68343049a20fa053c10d00be2aec84f85cf01960ad40538191038a071c28b80af13e651aa053c2730169017600080bb0d520c740ba84dd085a009a000c6a9063a000402e818d0155017600086a9014e0c6c46681170d510006354831d0636029c01180b703c203ec067837304720f8c0ec816900020adc2e481b3056a048c02e866f0b82173c0088adb16ae0e5c3498255074a17341e4883907ce30c4223883f0756413c75d8ba11cf5033e05386a9063602dc0f082b70cde17042e782b503662b6c5ab802307c60c740ec8cb1219a41e42e6883907ce30c42238a2a816f029c354831d03b20c6c05b83a7056e0ae464b89f3016902de5ab85830d520c6c0538023063a07640a3937f046a163c62082750061029e41c92e50d520c740538115016e045c3d740b78d520c740538839025a06dc05583eb0e2a2fc2055c19507d600fc37e40a78d520c740ec8397014e0d0c40740a7814e2d5c41c86a90026192c41f8a2907521c54226803f06c1029e1ce86a9063a2d5c0ec82bc809f249c1378229264100be017826b105200bc14b863b04d602d42a28541243a2c6414b804f005e09ac05a863b0a8a15041378a27007e0c0c80a81ed06160d2c32e845100061f5c91380b7093609f4113921d0156043c2938115014e058406884be816f1e14482404f805e0a5c13580b50026013c8639117033602bc10e8223016e081400a8466816f0a5c900802e815700bc1358ab1053e271a053c1610646356a027c02f04d6029c504804e814f00bc9028296809f0a5c017901504d6029c2fb8f7b009e1e1414f83e4809f428402740a7805e09ac05a865d08a218ec90e9015002629a494e803b007a210c313919d239a000c10e927b03020a7c1f28a7c809f1f5c91340418026210484e9402805f307c65a8297002600bc02080a7009e088c2778873132e200c16a89c706be4bc43ce879f0f0e1d4c0f0831d01560b8c1ab833d137a4a8493689bf05520d22027c041014e270c0178cb5052e26a41a6804f09de21cc4cb88030e4e1e743c393e505c626f2027c0411352087406d89971006013c053c1b1035227040028940809f0aac1a680411386013c39389c70f3203ec3c6832706ad01060178cb5052e06b415280b701ea0364020821d1e220d345c383050556013c5e580fb06ae05e419380df0f1a0cf43cc82a30fed013e1558305069a09fc978404181ea036415281ad005e32d414b84ef233621cc5d48b87014e0c140208a4901f62f2c97682d680832e1c155811d05fd00be60f8cb5052e033c02081e5005e088c06e8285050e0d2c0ca91f8805f0a5c65a804103ca033c15281ad0a360c4406c834d29621e643c6802f1796013c09f9335043a2edc8fa85c3149200145e1404f8a360c4406781ad054a00bc5e580d9069a1adc4f5853f29621e643c68c1f052e32d402081e5114a298c1549105023e43f4a2f8a49177e087429b822f050d00be14b8cb5008200bc60f4041819e0a940d6851b062232d40fe829704ee2e1c07b80d9069a0aac0bb94b117961e743cc80fb00821e1c3c6835725c64f94193804f0ee208742778f0681ef033c07ac2a5183e0a5c06e82d506be2f2a067c51b052e32d460f80cf05aa271c4e180f7129203d207bc51b052e307c06782d5138e270ca49836901eb04141ab40cf8a36036c4cb80cf06222e7465a8297135211841a682ab01f601041ab8179280e047406f82e9034e0cf407b82a3137a122484289691e11036e65a8c1f052e004c0e7827a819f00ec06d8c1f196a0a5c4f080f502820a943578703132e220406581450a3619ec1528b9d183e0a5ca03879d0f321df40fc80cf0c6226a492b89b882832e7428d803b01b6307c14b89e101ea0a944cb81410552032c93e8643044616ec142835703ba501c975869a8283265c4f08c1f052e05040a2c94101f624e42304141973a146c60f82970352501c3ce877d019e26a41a48199137e2bac4e340cf86ba06a40678a3881eb278428d80db183e0a5c4e18b87035a03d40a080dd296203643ce82ab02ee1df45e582d301f6033c1ab40f5938600ec60f8297009e032c93e8a490c86477205bc03b1386307c65a8297016e)) (q (ReplayFast.packedGroup 6 0x4f20a5c013046d051e009824a828b004c64040078026001a0a1c0130e09050600986de827f004c362413180261c82097c013197504b600983548257004c46a41298026210208ec01306f9046e009812a8207004c4e940f78026347a078c013199103be009890c81c7004c12e40db802623aa066c0130d1102a600980a8802b004c00a40c18026204a05dc013247d0286009885a80a3004c412403380663f2a026cdd9066e0f341ed8ddc809702e470e80df02f100a60508028808f005c2744029809a011c0258029241a027c05d8051011a1f5c012883d244e16347bd802d281102ee017804d00c6011c02580290c4e00f49068499050a0a2c25192c30bfa088c108836280a300bc83e922d059a3dec4618511109a52da026c047009600a4313920d040a00f429381d5009a1c344058247145a4b0c071404ba41a00a401e8219182a35bc08b80511aa228242e086fd063e49ec0254047808e02863548051a41a00a401e8219182a35bc08b810f0e2235442e086fd1cd2012e30a852d14d5011e01e920d008e4f6410c8c15043e045c08782691412170467586fd01a60c1c18f87d70601011e0148627241a00bc056804b008e01440c581b7051652dc83e85111ef606e45738924809700bc906800d0fae20f4025405189461c24023818b241a098c028896f09f5014690680290c4e0a14384883d0175011e01486a5007a483400981190dfa209402384a3114a03ca023c03d0052046407c86a50c4e21dc4ea920d111e02ea014c03d241a011c050802900de4ef4028826306ed00a60568028817706e44618f7a8053018c02381150222065c01e80130176030439d8b37092a22b401488eb0886040c1e040c1a41a02ec08a86a912de00bc0858ae700c60284088805f032e00f4009815501de092c35481b920fa3dec2fa8f6308264dca05dc02f079603042be80ba8183028402381150222042c01e920d00260be47f282af00e6247c12684848177011c04f8115162600f490680bb0182098ca0440c1834a0744a0440bb822a2c4c0dc80a1808e04543eb933b241a20f402f802f0097012ca7b921d005a0dea025cd5103b203c2023c04b008e28b400d81d10dce2fdc0098047241a00f402f8115009628b400d806314460444085819704e20644409883b03560744354802f01422b9c0aa832d1bda06e2050ca2d005e0f2c37380a10b4a122a025c047005e044401e920d094642c42dc8a2d144616f476f9271111e164c05d4047805e045402f8047016a1aa48588921245a13a40128294808f045402386a9241a08140738111021600f4009804b009a48b4031802d066641f2025d20d040a045402f803d101607440168366808f011c025802f022a044402f810b007a4834876806f005a07441b3898309d2055415f40bb879606f424440afa372086a055c0cd0235011e0238072814b1cb462c84b68107020c03680a501f64c5c39f865c814b029407d80ab13320edc31683e1006d02ae396918f01f64c5c5ad81ba814b112c1348a2c810703ec98b85410f7624cc371407f861e0c4401b407784d2448c10a8077115e35c203cc16900f50136916822a805b009403f80130cba02340a1921d28a62d6c012806700c600342c3858301ee22141fa88250052216c0b883f317b618748e4858f04610096046861b0182514c016921d004a46e432e92710b1a103c0469453086e03047388f7b03f6022c5c88b5d014a0eca012c08d28a6009421b865c804b019c031800d011a004c01285870b0622148f3870123a900960469453077a00b4060861b00ce027c009804d23920e8c38290b9004a070c10d4025874647243eb94e7004a2204a04404d805a03044d6881d032e0472016c08d28a6030430d809f001a004c07e80db080e10bc3478215243a197421f843703be1d74016804d0cc205ec03c80c3135901e630d8407243a003404694530cba10dc2178b5b042a004c21f81df0eba027c06080db0d1e00b402691d50c7a03f40bd86610d0d013603c808304dd00b607e809d06f600b4098812f0b06290c00b881c805b0274330817b014d0036006806d011a514c016800d00ce018c036805f002618e4060804d0c4e2324262898509610136016800d00da027c0d9805f018246aca04402d8cba0134006806300be004c033802d0f92030c20187b2809b003402f806d018602ea016c00d00be019c0098a19001a01b4060809f00c602347bd80ab10f500360d9800d00be046415980b4801b197409f805f018602bc0268527027e017c009802d001a2322016c54100de1ecc01e8d0b005902be046804d28a60304293813f036601546138d310f662ccc21d864d02520c8c4ea848e809b01343a78065002601a443e81b300be189c1aa811910ee523c97990a10fca19741f585c72742446c19d404d802604fc7bd812d0d5202bc04680fb040a013209fc8ed0366017c8d58a9a825b06cc02f91aa815f017c03280ae823f49c4a29411d89c609645c6407f811a514c31c865d0026018c03f819702ce113c40e8705249501fe3eb922700ce0234a2986390026189c227811f00fe0e8c08e407f811a514c31c8627089e004c033811f24ee1f5c913811d239209bc03f91ef09ba127c3ae411f829608ec464411d811a514c31c921d018249dc50b8473005e0f541ed82611fa903de04694530c72) (q (ReplayFast.packedGroup 6 0x5bc03b816c802b00cc00a80b5004a01b408a806300ce043c04780470d5627e491d4047805e1974251921d1242038402980470806147a047c0b500da00bc00a810f00ce045410b8033004a1f5c251921d063a1b8c04f81510cd6248402980a70272011c04783868067005401284a3243a0dec08481270366017c1a5807702da14fc04f8015060602d418e80250dc6128c90e865d08a202c40368033071625d4a3b8358806701b410b8256804b005405a8243000a0c7414a8edf013e003c0368217005e49c430181bd12420dec7e540158d52009405a809f002a03ec335803300da07cc04f8295005e04ec0e04033802a0a5404f8177016a0a8c602806d005e03ac28781e505e5005604f800f016a005414a8033000a24847e58603016d00ce00a829502ee128c05a81f301fe00cc02f815f27421c32019c1b5013e19ac49087c100660f4207fc0b50a2202da00ac177016a027c0be817b04a203ac43d81e701fe00541bd417d800a0dea0bdc09f001e4f7c128848a82ef3b7c012c0b500da00bc2518025001a48741bd8921008d0536036802882932744017414588b23a22089c8c708123682083c00514620462078cd3918c2362a075c0290435039642982af03a608b203ac075052601d414883ef060d01d602480e513220c1c03a802101e200bc30480eb13260d7c7e540f1860e197407285ed131a114403a8893235a063a072c29f00e9021e1f583f080eb01d45448951060e039423a808681cb039430c895100ea2a240d78049006e04041e940e5860e00845164075860e17b41838951005e0b1477c8a81009200dc391800500ea337c03f940704121e740be80e50faa2eac542408788c600bc0748a80804300841488021053e02d4043802106d2001419280fb0092264c4c089910b8605dc19c8b6f12fd03ae0ff921c810f008414f83070042012404380f113220c4c08989930e32501c0d4879d0f3e1e6c3c3881b0fea203429e898b028a03ac4bf867b0d32081c10292c9020e0ce2075c04913220c4c4c981a90e32501c3ce881b0f3e1fd43cd880d0a7a262c0a280eb291a0ce20a2c0491322264c38c831f01d60ce40729259131a188c5074113804201244c88313060e02d41b58723280e1e7440d811301d62dbc19c411393220c4c39194070f3a1e1c1b5898112fe19ec15582e703ba0812078c291004103ae9b792b9064a14242f6802e81cb50f40f6408780420a4449d40218042012401b834b016a01d407d8369000a18644aa83250d6e021c03f81b10b860ca44f5935301e2283c29f80e512bd021e010807501f6186405a836912aa1adc0248037000a0c941a581af112a283c03f85c313d60a4c9a980f10a7e0394543407594060a4c49b402180420c1c03a83250cba012401b80870a0e03c4a468a9b08a2423a074c47d0cb9021e024807f1ef501d6010808d060d00861838137009200dc181831f010e186438c8021141e037c2b281790076044c03a866905ca3be4078832511c203aa010c049006e021c30c813706ea0c1c18f8303069603a477c87350bda20d48ab802f0a7e05ec0a280f10cf21424a07802110421bcc35a87d90f86060c55941458e6a50f4868829b05c903a602480370e320c7c181832511c2157c95e80eb005e03c4a6d8aa905bd021e0248307063e00dc05a836b010e0c945b780f10a0e48749bb853f0f2d021e0418049006e3be42f68b6f054600bc0788a0f0a120fbc04380e881e3227c4ae404980460c1c01180490d5205140a480b5029a089c2f5805f034e03c407d823f06be06340ab81b904fa236a0dcc077029a49c4264418d9a2a06e4690414d816a053416081a682931aa441c818d02920a1a0c6c0230d52051407d823f06be02d40c681490409051602480b5037e2d7c41c81bb0e56240447d822704c605120ddc83916be06fc0dd86a9016a2c641ba8263239a0a1c0ca80dd13b106fe05a86a9037609c4111802304ea2d7c1278a43029208140c341bb93321aa20dcc25b1055069e271841480931aa40118117009106660cc806a80330ad415b80192659067e56d82810fbd066e14f82a113cd06661528936831f264c07d893a831b098c0c3c06b1f9619447e6415d80ee09b20a9c07b0a7502ee04e80a3846201de4cc80050146061ca29899902a601dc05988da80ef061c316818d08a2028c017834b060601dc4ba93eb06b101de4cc81870c5a0634051807728a61f5c0b4805f06d202540498051133e10ec21f80bb0b1a15248f284dd220a222a051c06d031a061c23e83e90fae1144316899901f6054c0b4805f02ba022c8c580b504ce024c18f8877244e028c1f588b9231e445c38b82ed03e20964445819f13ee16c46d5855b1c3d063632e818683170a7c3064187830e266405a830704ce466c07d918b02d2001441f84872096511c14e4187933203ec0c3831d000a1cda0c3c31d030d0246048865720fa05dc15841879332061c04a836902d205740c5818d0b5e0c5c15b87df0b9e17040798645263e0a9a0c6c999030e0da40c5818d031e0c5c3ef418da83226620c5c999030e09a413380fb02d2017c5fe818b234a121c8cd94b70cae156c699418b901e106c6994187933205a48d2824283032e04a05417b87920c54295845308d63be44ac40138026355a086c013021905c600983ba82c3004c3ae413d8026) (ReplayFast.packedGroup 6 0x84006404d80d2019407188db289a0132006d0bd001a0172026c08100250036006802d982a16fc1fd84fd0101003601684110116020c02c834b005a006c01e808d001a01940718b5b0cba1f5c47683e9244e0134032813d00e214e48e7813109c612ba045c08300360194006808d0fae23b4045813d009b0294900804c8117014453f4083805a076202cc059217a01441384071886a097c124872902fd016601681d6804303a400dc01b00420234a298639005200b4028801500ea487458c402b885600da00dc0e128a600b400d895700e9006e32e802d00b200ec01f80e128a601c48f78625021e045c028843b0036236c23980b50a6600ac86381f509b60a22038c02900bb0144137801480b300b403780551412304403a4051805a00e4028852701320144010c021001901463168051001a00b40cb8627229a467403a405181d20f2401c802d0606237432e845109020fac03b90f1032e48ec09b805100ca004c048805d025602fc8c7871723fa0c7c038820500b20bb416585db05b205e468a83df05b501c6041808b005a19244dd8095156a2e949db8ad8805b00b4067800c805b02dc1e480cf005a01c2067c21900da033c038402d805a0272067c021017501c60368071240a033c10b811e819f00b400a40b5a65204cc8f7409384c62812038c01500da00b4038806d005e024c0a6827504de487432e8021021e045c08a81910b1e08440b0833511b6513421f895280e301b40678093029a09bc13a921d16b619740168021021e045c0c8837502c20cd446d80712a062072049c639019e5212047c15d2475021e4eb80871aee365203ec07d001a00dc1dc9277143901f601b839700fa023c245812d012602d2047c037072e001403ec3b924ee14ea03dcb1900e900de7a68001815a00fc00580c31eda000403e807b006d01f62028f62806f107c0784001818600dc01f800100fa03a42aa407da6624cec0468bd8800301f4047800108ad023e8f5883e80fb1ba4953807480f701f493b40378016030c2028f7b006e023c7af83dd083e00bc696865d0d520f9c03d845706da301a047c00b1ef6023c05b83dd0b15023e93b803f00fb01f40474037880a38dc1a780370cba1aa460340c38016070c10d83eb0d52070c7bd80c3073a065c37484a5000e310c3c28201084e1282064c27700e9006e9bd8aab28ce068a003c0070cc2065c08a81b7003647ac2d5843b028618d440e401b836e001c3308115011a00a40858197073a006c08380c9067610eca6040c9890a0524042401b873a06dc01d80070dfa065c0a3833a800f04540468029032e00ec0db8005000e50048ab84850192006c07a8569026a22ec05a40f580de465c2c285310b5a0bf4a06804c8193001c8ab839d022a06540cb810d115a0cea003c0c9032a04540858197007606dc00286f90df61cbc39980f5000e169407b844f115a059c0b08055107a22b454d8a7f21ee08442df813307f903de0db803b0216032437d811501ea001c2d2872f032e00147518437023a084440e400781ee015c00340f58e5e00a404681b7090a05242d5808511ce3832040c08111b503ce5ab83e905c50386067920500e9033e14786e2812b05a429f805f025e025407c814f025500ce01986a88163288c9ba404980da0122053c189032606543ad811880bb01a40b1401180220172048c05f0971023e02f80f4803b001400e4071810210a2027c049102101360798074808f01c4323404588da112201bc04526fd0096137819f009d008e0118317006603ec1e48021000a017c0128029006e52dc83e80910a220da469e4037879200840198023062e00dc012810f112206540268005036603ec03380630e6e25240598171008e0f3c404404d80be11dc03b8346808f00a40d99309058216f42e08281033e1a444b8851309a21af201bc3c90042008c18b8033000a017c08780291122018c24583cb006e4e449a4880902ea203a01bc3c90166110ca5b907d0a2233847f44023806603ec1e4802280670c74024402380460084002802f102208fc0c5860908f1008e0108303000a01ac5178049006e1c2c07d802f1b625394288835f0d3a30d441087f5259500860029453008e008c0ab88db005200cc0b4802f021e017c0598021062e019c32e804f15f2254a011c023009a023c0029453021e00e457c865c811f013402f81b3246e4adc8c68cb114a60494014816100ae0c7c347882b03660ec427a83c50b920e22026c00528a618e402f804d011e48dc658816b073e1132047c04d23920014a298047036643348f285c1064213441a28c43062e2fa42c68a5a809b017c047831f005e0864274804d05a208f2047c00528a618e4023805f0366023c91b92b7196204940b5844f0c42458c97d927b1679023e18b804703660d12023c047068e017c04780a702e6056404a812314d201d2053c05f008e05cc316831f011f011c029c05f0395011e02f807708ee017c0d9805300ee05b4023808f0e624054014826f103e196a047c05300ee011c02f831f0052023c37c826f014e033c05891ef103902c65048d310742170452740a789c634c4053408f80be0c7c023918f03660a34067808f09c634c4053870905e20dfa053c27909b9023e02f831f008e0014029918f16de00a42938a0905120ebc44540538212011e02f81b3024e)))) (q (q (ReplayFast.packedGroup 6 0xa40298094805302fc0088083000e026405a846f0022020c00380990e520c44a03879f0fea0d7400f845f016a06b424994ed280a14fc0408507243e1f8406b401f8022020c003809900ea007c04a94230afa02fa00fc01101f6020a008c6cd003e024c04c8005012a0d94008809100ea024c04c806d017e02d4025831101ae03940d0401f8022024438e86cd016a21b400f809903d60252008c07500da1b3405a81ad005e004404980bf01320c3433d8045000a117c04a93b10f362034418853d0a12020424b80d6802300bc3668075063a007c04e8733036e2d5c008809705ba0dd402384ea802306dc3998075063a0b74018912b060a3dec0148129002219fc4684029a4a601d418e845f014e00a428080d6813b1b3400f8095016a026423a830505bd007e0f08005003e0262022c6cd0d2622840498095000a026200fc0e9012e011400f80b5012a11bc8e8401f8362007c04b4045812e1adc04e80b503620d4c022409d8126166403a846f063a01b402f800d011618da04bc981054a0292029c57b00a5024e046807d054a020a046c991016a0c4404688971275023603e80fb132501f60d8807d132202d4080877480fb038415286cd00ea11bc03e8c25016d02260898f7a80cf0cc4033407d86be020a033cfe524f9018e14f82a500d5016e2048e9280af1a4c03e405188ca3982010c0211f0d0136036806a80970c5c0db90d10f5a2dc403180a900ce046c43b402996ae06dc39980f305c61a0c427401f86a61adc022401d9ef600dc1cb805715fd001e9f3915b003a001c151856b032e4abc23d91af13de0fe419d401da7ce456c2b5801d08f6012c01a8065003e094c03682f5005201dc15192af067500a629783f70592013200ed3e705464abc0468029003a28cc19d4029a7ce456c006801f0b4e1cbc014811901fa229c0ce4029a7ce456c02582a3003e169c8d78033021e01dc04692af04a60cec55585c70b9e1a4418b805c803f007c006c00d0051007e025809301124f9c8ad80510e12169c15191af087a1a8c9138097067601dc02d801f02a5025e8ad93e70ad6169c151872f235e0e5404b86b3095a00d423d89990d625132049c08927ce456c028804b27a60cea044d3e705464aba025d3e705464abc02593e722b6169c3978089011a02cc3228029088902268d7800d012608c404e80888127456c9f3805114461242044c8e50afe147a025c2a3235e012a03ec609020d016e38790f0807b013c07081e50a8d00d6006803507c201b40274035881200aa016c3c90016194462785b30d2e40741f38ffe80570f2401b802d0056027c4d7841c805700f40fe8037005a05e401a802b0792003472085e307361e9c39e84171c7238fc1f48651086100f601b800d072e00f471c807d050500f601b8451072e23f2016cf870222042c032803b005a040c3878037072e052c3d9402d807601cc0cb8037001a109405e402b806e0e5c7bd84b5005602ac431400d801a23c200fc0fd17190036024806d003e0034056802d007a0c0c0138433018a0e54328848d00ba000c027806b000a0fb493d80f101f211442e8403d815a003400f806d005a03f406c805c805b08cc013401f822a017c032806d001a02b44f786a90182009c03f8c1c801b007c00680650355003600f8263007a02240328401001a11542c8400d803e098c0448401015a137c06a88db005a098c02d806d00ea088c13e8205048e0032044c0ad0c7e19cc00f801304520aea00fc0ad007a007c33980890432037467580748113007c056802d012618fc06980ad0ce601b4313801301ee0224356861d01fd024e00f80ad0ce600b401e806d00ca02840a0899b13fa190c03a401f81be007c04940df81be01b403a40df807a037c10a81d10349037e03280e70142190c17781090e120e0a049c06d0c4e01d4032907f067e1c248e7401f823a04840918693015a045426f84e3182a170410c802d000601d41f6919b01be0c7c049811f24f612cc00f88a30675048e056811509c608642ba856f000601d41f68cc500e1048610c804e823f0dd409f89d8823b00b4138410d805a39ea084c075114a08944964107881a01aa07fd1ef02c90036006818681f300340cd404b801a012a020c00d008103de006837681db0034076406b801a01aa018c00d0061003e006800e81eb003415640b9801a02e2078c00d031503a60068656804f003401340e5801a230a027c00d009d038e00694b681c3003483e40df801a4f6a06bc00d16d5033e00689f4817f00345bd40b5801a263a052c00d168102660068b74812b003451a4091801a2cd2046c00d0909022e006848a810700345be4081801a2dca028c00d087206142b58486808709d400a401993e60bb400c402d829a076403a805104ca010c134802d26d616f42b980d7220a05d4675883310c20392016c26500ea466c1348197024205e416d8401058e3f34205802d1f6101c6006848680a30534028819700bb0034013817901be016602c800d0c3d0166006819880a30014006826500a2121c8cd814d00e901460068c4500a2065c107814d004d01460a68051000a09a403a8059001a11440218c4501324c0c4308471077d0166132804304d203ec9618c9705dd0146006826500ea466c41f402188123a5200dc36f0161003600d800d0cba0fac028833a801b) (ReplayFast.packedGroup 5 0x2434a404380124fea01cd2a7002100de0048e3e806b09f40084031844e0042016c225002100a60048e84804b002472c40238166004200dc009000a01c40ed810c8033015c027400f805e008c05d4009801e065c00481c90085003e004809f0036152c00b8a1b001e0f2468a83c6801f00242a581c9002e286c0178fcb07b634f2004c1c9003200240058397022a1c1c01b400b82160454023400995c2011400c802500ee0f9c1f583c9013e006c0e4818100d6003c10b89f304de342c0438179013e006c5fd800b0012107c6b34025808a01dc022801903924c2400a85bf0b8227cc13782bb056e28240fb82f127a900764f99105022e0c5c0118375004a0adc36e85c109ba0e8200cc029022a006400e8707005500a600e83c90032027c00d80288033006408a801d0032032c018803b00e600b40154031821604443878012805b0724411801b013e0f2425a83c71aba07343b1873d005a402200cc01d0792027c00d8019078e00c403b82c3084a0312018c0350039006600c8077003a00ac1678dd50036374c328804c803300e40258019006100e600e83c9013e006c01582cf1baa339c2f281cd0ec61cf46e980392601007600e81c9022a014445a802e80a3007400a8077003307244f9826f0676342c10b801880974024328800a803b072402580450216044400a802f003e044402f810b00760724383805108b200741eb8103010a05543838b1280970724022810b008f0444023801f0029011e065803b00e60444050859700aa019a022c1c90812008401b84211f0201e42128d38807f026c01b4029839200a201ccdd30d2e373a014c309078e476200fc51d05d5006e014801b041600aa00dc1fd040a015400f806f0076006c0bc82d1009e0344078802f08a2309200dc20500aa07f4037803b0052350410281fd00360014979800703922c6434f4029840a04540fe801b03921a7c1068019270d007e3e581fd00ea08140e4801b007e007c1f58397075607f437492a7005201945f0826f044a09f41138013061e00ac08b88db0bae03bc106901f01f22e2427389428053027c33b8007000a0ed200fc03f0036072400b820500aa0a6413a835a80370814105801b005607f4087806511ba00e40e480750772023c13e812a803707f40ad40118036004400f8007005203a408280b8805300cc83d8010803f038c0088033054a023200dc033000a006c07d809316f1006e002803300fa038a008c0b500620044041800701321ca400f845f0052006c0588617012a0d2c1708080805300c40088083000e026439480b500520d2c1b5836f012e172c04a40298022020c00f845f00ea)) (q (ReplayFast.packedGroup 4 0x7c0e380c101b615342db8034800f000408a800501d500060068007000a003c0004007800a09d40038001002200bc00e85fe80030044002802f0012001c00d8000800f00140088007005d006e02d83dd0111004600d8011000a003a00dc01b000a09d4008802f003a254c5fe80470442104c029401b800a09bc0178017262a0112008c00500360044866808b033a170436d915c8023001413782750036030c0198021033a022402d885d0ca2010407684dd01160044426804a8037001400d802e800f01bc003802907b2009200dc017015e21340454011800a022c2d2884d08d2015c0084017801a0132009c03f006d001e1eb8050800b0124002806d00fd0016006806d0056001c002806500d2043c09580c90086000c01c806b0036081401a826e800b00ac003800500ca01a4087812b0192008c038400780da004c003807701ea005c47e40078026001c18f826f009e01640648063008600b44dd80cf040a508c1768055004e02844078047083e2ff2009c99904de0c7c08a83eb08aa045c00980c9006203242f5805d019a19cc03380c6800f028c003807a8013002473d406f80121062020c00908810046020801080cf23fc008405f80120f8202bcbe90021014e0048e7280a300243e3404d801208f2025c27701c9011e0048d10808b) (q (ReplayFast.packedGroup 2 0x18c027803300fe001c002802f001a000c01b831f002e00a493d87cb0a122572003c001000a00640174001801a001c13a81970001001e00680070012000401d8005005e005c08a810b00aa004c08882410016007c08184f7000a00bc019805f028a00f42e94009801a001c000800500c200ec08a810b0222) (ReplayFast.packedGroup 0 0x150002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33714 : (runProg 6 (evenMask 217) (s33714,get4 s33714 0) p33714).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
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
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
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
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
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
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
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
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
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
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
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
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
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
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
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
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4329 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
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
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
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
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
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
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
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
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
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
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h26 h32 h38 h58 h68 h72 h76 h88 h90 h96 h102 h108 h116 h118 h122
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have good : Claims4 f s33714 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3793,(R Z7763 u116 116),(R u1 Z3 1)⟩,⟨Z972,Z5057,Z972,Z972⟩,⟨(R u38 Z1925 38),Z5865,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨Z2653,(R (R Z7169 u58 58) u122 122),Z2653,Z2653⟩⟩,⟨⟨(R u65 Z233 65),Z4168,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1171,Z5214,Z1171,Z1171⟩,⟨Z2073,(R (R Z6532 u58 58) u122 122),Z2073,Z2073⟩,⟨(R u127 Z3049 127),(R Z7281 u118 118),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4636,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1393,Z5375,Z1393,Z1393⟩,⟨Z2244,Z6907,Z2244,Z2244⟩,⟨(R u127 Z3253 127),(R (R Z7486 u116 116) u118 118),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z734 15),(R Z4801 u72 72),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5596,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2397,(R Z7025 u118 118),Z2397,Z2397⟩,⟨Z3570,(R (R Z7684 u58 58) u122 122),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3863,(R (R (R Z7796 u58 58) u118 118) u122 122),(R u65 Z29 65)⟩,⟨Z1048,Z5081,Z1048,Z1048⟩,⟨(R u38 Z1941 38),Z6132,(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R u113 Z2743 113),Z7195,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R (R Z299 u72 72) u102 102),Z4256,(R (R Z299 u72 72) u102 102),(R (R Z299 u72 72) u102 102)⟩,⟨(R u32 (R u24 Z1200 24) 32),Z5254,(R u32 (R u24 Z1200 24) 32),(R u32 (R u24 Z1200 24) 32)⟩,⟨Z2119,Z6616,Z2119,Z2119⟩,⟨(R Z3097 u58 58),Z7335,(R Z3097 u58 58),(R Z3097 u58 58)⟩⟩,⟨⟨(R u15 Z634 15),Z4692,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1447,Z5410,Z1447,Z1447⟩,⟨Z2315,Z6939,Z2315,Z2315⟩,⟨(R u63 Z3270 63),(R (R Z7617 u58 58) u122 122),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z755 79),(R Z4834 u72 72),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z1759 u102 102),Z5700,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z2478,(R Z7048 u108 108),Z2478,Z2478⟩,⟨Z3619,(R Z7703 u118 118),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3980 u72 72),(R (R (R Z7817 u58 58) u118 118) u122 122),(R u65 Z66 65)⟩,⟨(R u24 Z1080 24),Z5136,(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨Z2013,(R Z6222 u116 116),Z2013,Z2013⟩,⟨(R u127 Z2849 127),(R Z7236 u118 118),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u1 Z414 1),Z4344,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u26 Z1290 26),Z5296,(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨Z2145,(R (R (R Z6686 u58 58) u108 108) u122 122),Z2145,Z2145⟩,⟨(R u127 Z3154 127),(R Z7375 u118 118),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z692,(R Z4758 u72 72),Z692,Z692⟩,⟨Z1494,Z5451,Z1494,Z1494⟩,⟨Z2349,Z6985,Z2349,Z2349⟩,⟨Z3392,Z7645,Z3392,Z3392⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z4864 u72 72),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1813,Z5781,Z1813,Z1813⟩,⟨(R u113 Z2527 113),Z7118,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3684,(R (R Z7725 u108 108) u118 118),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4030 u72 72),(R (R (R Z7845 u58 58) u108 108) u122 122),(R u65 Z130 65)⟩,⟨Z1096,Z5191,Z1096,Z1096⟩,⟨Z2038,(R (R Z6348 u58 58) u122 122),Z2038,Z2038⟩,⟨(R (R Z2910 u88 88) u116 116),(R (R Z7256 u58 58) u122 122),(R (R Z2910 u88 88) u116 116),(R (R Z2910 u88 88) u116 116)⟩⟩,⟨⟨(R u26 Z479 26),Z4500,(R u26 Z479 26),(R u26 Z479 26)⟩,⟨Z1355,Z5314,Z1355,Z1355⟩,⟨(R Z2187 u122 122),Z6884,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R (R Z3225 u118 118) u122 122),(R (R Z7433 u58 58) u122 122),(R (R Z3225 u118 118) u122 122),(R (R Z3225 u118 118) u122 122)⟩⟩,⟨⟨Z713,(R Z4780 u72 72),Z713,Z713⟩,⟨(R u32 Z1514 32),Z5490,(R u32 Z1514 32),(R u32 Z1514 32)⟩,⟨(R u38 Z2365 38),(R Z7004 u108 108),(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨Z3488,(R Z7665 u118 118),Z3488,Z3488⟩⟩,⟨⟨Z940,(R Z4888 u72 72),Z940,Z940⟩,⟨(R Z1843 u4 4),Z5841,(R Z1843 u4 4),(R Z1843 u4 4)⟩,⟨(R u49 Z2545 49),Z7146,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3730,Z7744,Z3730,Z3730⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3800,(R (R (R Z7767 u58 58) u116 116) u122 122),(R u1 Z8 1)⟩,⟨Z979,Z5063,Z979,Z979⟩,⟨(R u38 Z1929 38),Z5870,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨Z2667,Z7176,Z2667,Z2667⟩⟩,⟨⟨Z244,Z4180,Z244,Z244⟩,⟨(R Z1179 u88 88),Z5218,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R Z2081 u72 72),(R Z6560 u116 116),(R Z2081 u72 72),(R Z2081 u72 72)⟩,⟨(R u127 Z3057 127),(R (R (R Z7286 u58 58) u108 108) u122 122),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z557 79),Z4652,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u26 Z1398 26),Z5379,(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨Z2250,Z6911,Z2250,Z2250⟩,⟨(R u127 Z3257 127),Z7571,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4807 u72 72),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5615,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z7029 u108 108) u118 118),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3578,Z7688,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3873,(R Z7801 u118 118),(R u65 Z34 65)⟩,⟨Z1057,Z5085,Z1057,Z1057⟩,⟨(R u38 Z1946 38),(R Z6158 u116 116),(R u38 Z1946 38),(R u38 Z1946 38)⟩,⟨(R u38 Z2767 38),Z7218,(R u38 Z2767 38),(R u38 Z2767 38)⟩⟩,⟨⟨(R u15 Z320 15),Z4288,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1235,Z5271,Z1235,Z1235⟩,⟨Z2128,(R (R Z6627 u58 58) u122 122),Z2128,Z2128⟩,⟨(R (R (R Z3121 u108 108) u116 116) u122 122),Z7346,(R (R (R Z3121 u108 108) u116 116) u122 122),(R (R (R Z3121 u108 108) u116 116) u122 122)⟩⟩,⟨⟨(R u79 Z648 79),Z4704,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1469 u31 31),Z5415,(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨Z2326,Z6971,Z2326,Z2326⟩,⟨(R u63 (R u32 Z3274 32) 63),(R (R Z7629 u58 58) u122 122),(R u63 (R u32 Z3274 32) 63),(R u63 (R u32 Z3274 32) 63)⟩⟩,⟨⟨(R u32 (R u15 Z761 15) 32),(R Z4839 u72 72),(R u32 (R u15 Z761 15) 32),(R u32 (R u15 Z761 15) 32)⟩,⟨(R Z1763 u102 102),Z5765,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R Z2501 u108 108),Z7056,(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3637,(R Z7707 u108 108),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3990 u72 72),(R Z7828 u118 118),(R u65 Z70 65)⟩,⟨Z1084,Z5154,Z1084,Z1084⟩,⟨Z2025,(R (R Z6231 u58 58) u122 122),Z2025,Z2025⟩,⟨Z2859,(R Z7243 u108 108),Z2859,Z2859⟩⟩,⟨⟨(R u65 Z437 65),Z4356,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u26 Z1296 26),Z5301,(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2154,(R Z6692 u116 116),Z2154,Z2154⟩,⟨(R u127 Z3166 127),(R (R Z7382 u58 58) u122 122),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z696,(R Z4765 u72 72),Z696,Z696⟩,⟨Z1499,Z5467,Z1499,Z1499⟩,⟨(R u38 Z2353 38),(R Z6989 u116 116),(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨Z3418,(R Z7649 u116 116),Z3418,Z3418⟩⟩,⟨⟨Z864,(R Z4876 u72 72),Z864,Z864⟩,⟨Z1818,Z5786,Z1818,Z1818⟩,⟨(R u113 Z2531 113),Z7128,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3703,(R (R Z7730 u116 116) u118 118),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z182 68) 76),(R Z4038 u72 72),(R (R Z7849 u116 116) u118 118),(R u76 (R u68 Z182 68) 76)⟩,⟨Z1119,Z5196,Z1119,Z1119⟩,⟨(R u38 Z2042 38),(R Z6442 u118 118),(R u38 Z2042 38),(R u38 Z2042 38)⟩,⟨(R u113 Z2952 113),(R Z7263 u118 118),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z492,Z4564,Z492,Z492⟩,⟨(R Z1364 u31 31),Z5320,(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨Z2193,Z6892,Z2193,Z2193⟩,⟨(R (R Z3229 u118 118) u122 122),Z7445,(R (R Z3229 u118 118) u122 122),(R (R Z3229 u118 118) u122 122)⟩⟩,⟨⟨Z717,(R Z4784 u72 72),Z717,Z717⟩,⟨Z1534,Z5495,Z1534,Z1534⟩,⟨Z2375,Z7009,Z2375,Z2375⟩,⟨Z3495,(R Z7670 u116 116),Z3495,Z3495⟩⟩,⟨⟨Z950,(R Z4892 u72 72),Z950,Z950⟩,⟨(R u68 Z1851 68),Z5848,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u113 Z2577 113),(R (R Z7151 u58 58) u122 122),(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3741,(R Z7749 u108 108),Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3830,(R (R Z7775 u58 58) u122 122),(R u65 Z21 65)⟩,⟨(R u24 Z988 24),Z5070,(R u24 Z988 24),(R u24 Z988 24)⟩,⟨(R u38 Z1933 38),Z6064,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨Z2671,Z7181,Z2671,Z2671⟩⟩,⟨⟨(R u38 Z267 38),Z4194,(R u38 Z267 38),(R u38 Z267 38)⟩,⟨(R u32 (R u24 Z1187 24) 32),Z5237,(R u32 (R u24 Z1187 24) 32),(R u32 (R u24 Z1187 24) 32)⟩,⟨Z2105,(R (R Z6568 u58 58) u122 122),Z2105,Z2105⟩,⟨Z3068,(R (R Z7290 u116 116) u118 118),Z3068,Z3068⟩⟩,⟨⟨(R u76 (R u68 Z602 68) 76),Z4668,(R u76 (R u68 Z602 68) 76),(R u76 (R u68 Z602 68) 76)⟩,⟨(R u32 (R u26 Z1407 26) 32),Z5394,(R u32 (R u26 Z1407 26) 32),(R u32 (R u26 Z1407 26) 32)⟩,⟨Z2259,(R (R Z6916 u58 58) u122 122),Z2259,Z2259⟩,⟨(R u127 Z3261 127),(R Z7583 u108 108),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z746 79),(R Z4811 u72 72),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5648,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z7033 u58 58) u122 122),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3593,(R Z7692 u108 108),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3880,(R (R Z7807 u58 58) u122 122),(R u1 Z42 1)⟩,⟨Z1071,Z5090,Z1071,Z1071⟩,⟨Z1999,(R (R Z6168 u58 58) u122 122),Z1999,Z1999⟩,⟨(R u63 Z2814 63),Z7227,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u79 Z344 79),Z4304,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1277,Z5276,Z1277,Z1277⟩,⟨Z2134,(R (R Z6651 u58 58) u122 122),Z2134,Z2134⟩,⟨(R u63 Z3125 63),Z7354,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u79 Z659 79),Z4716,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1479,Z5437,Z1479,Z1479⟩,⟨Z2330,(R Z6977 u108 108),Z2330,Z2330⟩,⟨(R u127 Z3295 127),Z7633,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u32 (R u15 Z768 15) 32),(R Z4845 u72 72),(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨Z1772,Z5772,Z1772,Z1772⟩,⟨(R Z2505 u108 108),(R Z7080 u118 118),(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨Z3647,(R (R Z7711 u58 58) u122 122),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4010 u72 72),(R (R (R Z7832 u58 58) u118 118) u122 122),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u24 Z1088 24),Z5175,(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨Z2030,(R (R Z6291 u58 58) u122 122),Z2030,Z2030⟩,⟨(R u24 Z2872 24),Z7248,(R u24 Z2872 24),(R u24 Z2872 24)⟩⟩,⟨⟨(R u65 Z447 65),Z4432,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u26 Z1305 26),Z5305,(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨Z2167,(R (R Z6700 u58 58) u122 122),Z2167,Z2167⟩,⟨(R Z3199 u58 58),(R Z7392 u116 116),(R Z3199 u58 58),(R Z3199 u58 58)⟩⟩,⟨⟨Z704,(R Z4769 u72 72),Z704,Z704⟩,⟨(R u32 Z1503 32),Z5471,(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨(R u38 Z2357 38),Z6993,(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨Z3455,Z7653,Z3455,Z3455⟩⟩,⟨⟨Z903,(R Z4880 u72 72),Z903,Z903⟩,⟨Z1823,Z5820,Z1823,Z1823⟩,⟨(R u113 Z2535 113),Z7133,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3716,Z7734,Z3716,Z3716⟩⟩⟩,⟨⟨⟨Z194,(R Z4048 u72 72),Z194,Z194⟩,⟨(R (R Z1126 u88 88) u118 118),Z5202,(R (R Z1126 u88 88) u118 118),(R (R Z1126 u88 88) u118 118)⟩,⟨(R u38 Z2046 38),Z6454,(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨(R u113 Z2958 113),(R Z7270 u118 118),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R Z510 u90 90),Z4576,(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z1371,Z5325,Z1371,Z1371⟩,⟨Z2229,(R Z6896 u108 108),Z2229,Z2229⟩,⟨(R u63 Z3237 63),(R (R Z7452 u58 58) u122 122),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z721,(R Z4792 u72 72),Z721,Z721⟩,⟨(R (R Z1547 u90 90) u96 96),Z5499,(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,⟨Z2381,(R Z7013 u116 116),Z2381,Z2381⟩,⟨Z3505,Z7674,Z3505,Z3505⟩⟩,⟨⟨Z961,(R Z4896 u72 72),Z961,Z961⟩,⟨(R u38 Z1873 38),Z5852,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u49 Z2598 49),Z7159,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3760,(R (R Z7753 u58 58) u122 122),Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3859,(R (R Z7781 u58 58) u122 122),(R u65 Z25 65)⟩,⟨(R u68 Z1010 68),Z5075,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u38 Z1937 38),(R (R Z6098 u58 58) u122 122),(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u49 Z2707 49),(R (R Z7187 u58 58) u122 122),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z4240,(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨(R u32 (R u24 Z1193 24) 32),Z5244,(R u32 (R u24 Z1193 24) 32),(R u32 (R u24 Z1193 24) 32)⟩,⟨Z2112,(R (R Z6599 u58 58) u122 122),Z2112,Z2112⟩,⟨(R Z3093 u58 58),(R (R Z7331 u58 58) u122 122),(R Z3093 u58 58),(R Z3093 u58 58)⟩⟩,⟨⟨(R (R u76 Z614 76) u108 108),Z4680,(R (R u76 Z614 76) u108 108),(R (R u76 Z614 76) u108 108)⟩,⟨Z1429,Z5404,Z1429,Z1429⟩,⟨Z2295,(R Z6930 u118 118),Z2295,Z2295⟩,⟨(R u63 Z3265 63),Z7601,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z750 79),(R Z4830 u72 72),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u38 Z1723 38),Z5671,(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨Z2454,Z7043,Z2454,Z2454⟩,⟨Z3614,Z7697,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3884,(R Z7813 u118 118),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1076,Z5121,Z1076,Z1076⟩,⟨Z2006,Z6194,Z2006,Z2006⟩,⟨(R u127 Z2840 127),Z7231,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u24 Z369 24),Z4318,(R u24 Z369 24),(R u24 Z369 24)⟩,⟨(R Z1285 u90 90),Z5290,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2138,(R (R Z6671 u58 58) u122 122),Z2138,Z2138⟩,⟨(R u63 Z3140 63),(R (R Z7361 u58 58) u122 122),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z688,(R Z4752 u72 72),Z688,Z688⟩,⟨Z1490,Z5442,Z1490,Z1490⟩,⟨Z2344,(R (R Z6981 u58 58) u122 122),Z2344,Z2344⟩,⟨Z3318,(R Z7641 u118 118),Z3318,Z3318⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4860 u72 72),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1796,Z5777,Z1796,Z1796⟩,⟨(R u49 Z2515 49),(R Z7102 u108 108),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3671,(R (R Z7717 u58 58) u122 122),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4022 u72 72),(R (R Z7840 u116 116) u118 118),(R u65 Z126 65)⟩,⟨(R u24 Z1092 24),Z5186,(R u24 Z1092 24),(R u24 Z1092 24)⟩,⟨(R u38 Z2034 38),(R Z6332 u108 108),(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨(R (R Z2906 u116 116) u118 118),(R Z7252 u108 108),(R (R Z2906 u116 116) u118 118),(R (R Z2906 u116 116) u118 118)⟩⟩,⟨⟨Z455,Z4458,Z455,Z455⟩,⟨(R (R u26 Z1312 26) u58 58),Z5309,(R (R u26 Z1312 26) u58 58),(R (R u26 Z1312 26) u58 58)⟩,⟨(R (R Z2183 u108 108) u122 122),(R (R (R Z6707 u58 58) u116 116) u122 122),(R (R Z2183 u108 108) u122 122),(R (R Z2183 u108 108) u122 122)⟩,⟨(R Z3203 u58 58),(R (R (R Z7397 u58 58) u118 118) u122 122),(R Z3203 u58 58),(R Z3203 u58 58)⟩⟩,⟨⟨Z708,(R Z4776 u72 72),Z708,Z708⟩,⟨Z1510,Z5484,Z1510,Z1510⟩,⟨Z2361,(R Z6998 u116 116),Z2361,Z2361⟩,⟨Z3462,(R (R Z7659 u58 58) u122 122),Z3462,Z3462⟩⟩,⟨⟨(R Z914 u90 90),(R Z4884 u72 72),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨Z1830,Z5833,Z1830,Z1830⟩,⟨(R u113 Z2540 113),(R Z7140 u108 108),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3722,(R (R Z7740 u58 58) u122 122),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4152,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u24 Z1130 24),Z5206,(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2050,Z6518,Z2050,Z2050⟩,⟨(R u63 Z3024 63),(R Z7276 u118 118),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4588,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1388,Z5350,Z1388,Z1388⟩,⟨(R Z2238 u108 108),Z6901,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3249 127),(R Z7472 u118 118),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z727 15),(R Z4796 u72 72),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1551 u90 90),Z5505,(R Z1551 u90 90),(R Z1551 u90 90)⟩,⟨Z2390,Z7018,Z2390,Z2390⟩,⟨Z3547,(R (R Z7680 u108 108) u118 118),Z3547,Z3547⟩⟩,⟨⟨Z967,(R Z4900 u72 72),Z967,Z967⟩,⟨(R Z1919 u102 102),Z5857,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u113 Z2634 113),(R (R Z7164 u108 108) u116 116),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3764,(R Z7759 u108 108),Z3764,Z3764⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3794,(R Z7764 u118 118),(R u1 Z4 1)⟩,⟨Z974,Z5058,Z974,Z974⟩,⟨(R u38 Z1926 38),Z5867,(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨Z2664,(R (R Z7170 u116 116) u118 118),Z2664,Z2664⟩⟩,⟨⟨(R u65 Z237 65),Z4170,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1174,Z5215,Z1174,Z1174⟩,⟨(R (R Z2078 u72 72) u102 102),Z6540,(R (R Z2078 u72 72) u102 102),(R (R Z2078 u72 72) u102 102)⟩,⟨(R u127 Z3050 127),(R (R Z7282 u58 58) u122 122),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4638,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1394,Z5376,Z1394,Z1394⟩,⟨Z2245,Z6908,Z2245,Z2245⟩,⟨(R u127 Z3254 127),(R (R (R Z7488 u58 58) u118 118) u122 122),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z735 15),(R Z4803 u72 72),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u32 (R u24 Z1617 24) 32),Z5610,(R u32 (R u24 Z1617 24) 32),(R u32 (R u24 Z1617 24) 32)⟩,⟨(R Z2398 u102 102),(R (R Z7026 u58 58) u122 122),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨Z3572,(R (R Z7685 u116 116) u118 118),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3864,(R Z7798 u108 108),(R u65 Z30 65)⟩,⟨Z1051,Z5082,Z1051,Z1051⟩,⟨(R u38 Z1942 38),Z6140,(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u113 Z2744 113),(R Z7197 u108 108),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z300,Z4274,Z300,Z300⟩,⟨(R u24 Z1201 24),Z5255,(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨Z2121,(R Z6618 u116 116),Z2121,Z2121⟩,⟨(R (R (R Z3118 u108 108) u116 116) u122 122),Z7339,(R (R (R Z3118 u108 108) u116 116) u122 122),(R (R (R Z3118 u108 108) u116 116) u122 122)⟩⟩,⟨⟨(R u79 Z645 79),Z4696,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1464,Z5412,Z1464,Z1464⟩,⟨Z2317,(R Z6944 u118 118),Z2317,Z2317⟩,⟨(R u63 (R u32 Z3271 32) 63),Z7619,(R u63 (R u32 Z3271 32) 63),(R u63 (R u32 Z3271 32) 63)⟩⟩,⟨⟨(R u79 Z757 79),(R Z4835 u72 72),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1760 u102 102),Z5701,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2479,(R Z7050 u116 116),Z2479,Z2479⟩,⟨Z3620,(R (R Z7704 u58 58) u122 122),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3982 u72 72),(R (R Z7824 u108 108) u116 116),(R u65 Z67 65)⟩,⟨Z1081,Z5137,Z1081,Z1081⟩,⟨Z2016,(R Z6226 u118 118),Z2016,Z2016⟩,⟨(R u127 Z2850 127),(R (R Z7237 u58 58) u122 122),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u1 Z415 1),Z4348,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u26 Z1291 26),Z5297,(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨Z2147,(R (R (R Z6687 u58 58) u108 108) u122 122),Z2147,Z2147⟩,⟨(R u127 Z3162 127),(R Z7378 u108 108),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z693,(R Z4760 u72 72),Z693,Z693⟩,⟨Z1495,Z5452,Z1495,Z1495⟩,⟨(R u38 Z2350 38),Z6986,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨Z3395,Z7646,Z3395,Z3395⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4865 u72 72),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1814,Z5783,Z1814,Z1814⟩,⟨(R u113 Z2528 113),Z7122,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3686,(R (R (R Z7726 u58 58) u108 108) u122 122),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z175 68) 76),(R Z4032 u72 72),(R (R (R Z7846 u108 108) u116 116) u118 118),(R u76 (R u68 Z175 68) 76)⟩,⟨Z1107,Z5192,Z1107,Z1107⟩,⟨Z2039,Z6406,Z2039,Z2039⟩,⟨(R (R (R Z2911 u88 88) u116 116) u118 118),(R Z7260 u108 108),(R (R (R Z2911 u88 88) u116 116) u118 118),(R (R (R Z2911 u88 88) u116 116) u118 118)⟩⟩,⟨⟨(R Z481 u12 12),Z4502,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1356,Z5315,Z1356,Z1356⟩,⟨(R (R Z2188 u108 108) u122 122),Z6885,(R (R Z2188 u108 108) u122 122),(R (R Z2188 u108 108) u122 122)⟩,⟨(R Z3226 u122 122),Z7437,(R Z3226 u122 122),(R Z3226 u122 122)⟩⟩,⟨⟨Z714,(R Z4781 u72 72),Z714,Z714⟩,⟨(R u32 Z1515 32),Z5491,(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R u38 Z2366 38),(R Z7006 u116 116),(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨Z3489,(R (R Z7666 u58 58) u122 122),Z3489,Z3489⟩⟩,⟨⟨Z941,(R Z4889 u72 72),Z941,Z941⟩,⟨(R Z1844 u4 4),Z5842,(R Z1844 u4 4),(R Z1844 u4 4)⟩,⟨(R u49 Z2547 49),(R Z7147 u108 108),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3733,(R Z7745 u116 116),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3813,(R (R (R Z7768 u58 58) u118 118) u122 122),(R u1 Z18 1)⟩,⟨(R u24 Z981 24),Z5066,(R u24 Z981 24),(R u24 Z981 24)⟩,⟨(R u38 Z1930 38),Z5871,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨Z2668,Z7177,Z2668,Z2668⟩⟩,⟨⟨Z247,Z4182,Z247,Z247⟩,⟨(R Z1180 u88 88),Z5219,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R (R Z2082 u72 72) u102 102),(R Z6564 u118 118),(R (R Z2082 u72 72) u102 102),(R (R Z2082 u72 72) u102 102)⟩,⟨(R u127 Z3061 127),(R Z7287 u116 116),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u76 (R u68 Z593 68) 76),Z4656,(R u76 (R u68 Z593 68) 76),(R u76 (R u68 Z593 68) 76)⟩,⟨(R u32 Z1399 32),Z5380,(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨Z2253,(R Z6912 u108 108),Z2253,Z2253⟩,⟨(R u127 Z3258 127),(R Z7573 u108 108),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4808 u72 72),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5635,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R (R Z7030 u58 58) u108 108) u122 122),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3579,Z7689,Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z35,Z3874,(R (R Z7802 u58 58) u122 122),Z35⟩,⟨Z1063,Z5086,Z1063,Z1063⟩,⟨Z1977,(R Z6164 u118 118),Z1977,Z1977⟩,⟨(R u38 Z2773 38),Z7221,(R u38 Z2773 38),(R u38 Z2773 38)⟩⟩,⟨⟨(R u79 Z340 79),Z4298,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u26 Z1236 26),Z5273,(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2130,(R (R Z6628 u58 58) u122 122),Z2130,Z2130⟩,⟨(R (R Z3122 u108 108) u116 116),(R Z7350 u116 116),(R (R Z3122 u108 108) u116 116),(R (R Z3122 u108 108) u116 116)⟩⟩,⟨⟨(R u79 Z656 79),Z4708,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1470 u31 31),Z5416,(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨Z2327,Z6972,Z2327,Z2327⟩,⟨(R u127 Z3291 127),(R (R Z7630 u116 116) u118 118),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u15 Z762 15),(R Z4841 u72 72),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1765,Z5768,Z1765,Z1765⟩,⟨(R Z2502 u108 108),Z7058,(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨Z3639,Z7708,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3992 u72 72),(R (R Z7829 u58 58) u122 122),(R u65 Z71 65)⟩,⟨Z1085,Z5155,Z1085,Z1085⟩,⟨Z2027,(R (R Z6232 u58 58) u122 122),Z2027,Z2027⟩,⟨Z2860,(R Z7245 u116 116),Z2860,Z2860⟩⟩,⟨⟨(R u65 Z440 65),Z4358,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u26 Z1299 26),Z5302,(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨(R Z2159 u58 58),(R Z6696 u118 118),(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨Z3175,(R (R Z7389 u108 108) u116 116),Z3175,Z3175⟩⟩,⟨⟨Z697,(R Z4766 u72 72),Z697,Z697⟩,⟨Z1500,Z5468,Z1500,Z1500⟩,⟨Z2354,(R Z6990 u118 118),Z2354,Z2354⟩,⟨Z3451,(R Z7650 u118 118),Z3451,Z3451⟩⟩,⟨⟨(R u26 Z875 26),(R Z4877 u72 72),(R u26 Z875 26),(R u26 Z875 26)⟩,⟨Z1819,Z5787,Z1819,Z1819⟩,⟨(R u113 Z2532 113),Z7129,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3704,(R (R (R Z7731 u58 58) u116 116) u122 122),Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R u68 Z183 68),(R Z4040 u72 72),(R (R (R Z7850 u58 58) u116 116) u122 122),(R u68 Z183 68)⟩,⟨(R Z1123 u88 88),Z5198,(R Z1123 u88 88),(R Z1123 u88 88)⟩,⟨(R u38 Z2043 38),(R (R Z6446 u58 58) u122 122),(R u38 Z2043 38),(R u38 Z2043 38)⟩,⟨(R u113 Z2953 113),(R (R Z7264 u58 58) u122 122),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u76 Z496 76),Z4568,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨(R Z1366 u31 31),Z5321,(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨Z2198,Z6893,Z2198,Z2198⟩,⟨(R u63 Z3232 63),Z7446,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z718,(R Z4786 u72 72),Z718,Z718⟩,⟨Z1535,Z5496,Z1535,Z1535⟩,⟨Z2377,Z7010,Z2377,Z2377⟩,⟨Z3496,(R Z7671 u118 118),Z3496,Z3496⟩⟩,⟨⟨Z951,(R Z4893 u72 72),Z951,Z951⟩,⟨(R u68 Z1857 68),Z5849,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R (R (R Z2593 u116 116) u118 118) u122 122),(R Z7155 u116 116),(R (R (R Z2593 u116 116) u118 118) u122 122),(R (R (R Z2593 u116 116) u118 118) u122 122)⟩,⟨Z3756,Z7750,Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3831,(R Z7777 u108 108),(R u65 Z22 65)⟩,⟨Z998,Z5071,Z998,Z998⟩,⟨(R u38 Z1934 38),(R Z6090 u116 116),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨Z2672,Z7184,Z2672,Z2672⟩⟩,⟨⟨Z281,Z4216,Z281,Z281⟩,⟨(R u32 (R u24 Z1190 24) 32),Z5240,(R u32 (R u24 Z1190 24) 32),(R u32 (R u24 Z1190 24) 32)⟩,⟨Z2107,(R Z6582 u108 108),Z2107,Z2107⟩,⟨Z3071,(R (R (R Z7291 u58 58) u116 116) u122 122),Z3071,Z3071⟩⟩,⟨⟨(R u76 Z603 76),Z4672,(R u76 Z603 76),(R u76 Z603 76)⟩,⟨(R u26 Z1409 26),Z5399,(R u26 Z1409 26),(R u26 Z1409 26)⟩,⟨Z2263,Z6920,Z2263,Z2263⟩,⟨(R u127 Z3262 127),(R (R Z7587 u58 58) u122 122),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4812 u72 72),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5665,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z7034 u116 116) u118 118),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3595,(R Z7694 u116 116),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3881,(R Z7808 u108 108),(R u1 Z43 1)⟩,⟨Z1072,Z5096,Z1072,Z1072⟩,⟨Z2001,Z6174,Z2001,Z2001⟩,⟨(R u63 Z2826 63),Z7228,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u79 Z346 79),Z4306,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1280,Z5287,Z1280,Z1280⟩,⟨Z2135,(R (R Z6652 u58 58) u122 122),Z2135,Z2135⟩,⟨(R u63 Z3126 63),Z7355,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u79 Z660 79),Z4720,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1480,Z5439,Z1480,Z1480⟩,⟨Z2339,Z6978,Z2339,Z2339⟩,⟨(R u127 Z3296 127),Z7635,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R Z4846 u72 72),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨Z1786,Z5773,Z1786,Z1786⟩,⟨(R u49 Z2509 49),(R (R Z7081 u58 58) u122 122),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3649,Z7714,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4012 u72 72),(R (R Z7835 u108 108) u118 118),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u24 Z1089 24),Z5178,(R u24 Z1089 24),(R u24 Z1089 24)⟩,⟨(R u38 Z2031 38),(R (R Z6292 u58 58) u122 122),(R u38 Z2031 38),(R u38 Z2031 38)⟩,⟨(R u24 Z2875 24),Z7249,(R u24 Z2875 24),(R u24 Z2875 24)⟩⟩,⟨⟨(R u65 Z449 65),Z4444,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u26 Z1309 26),Z5306,(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨Z2169,(R (R Z6702 u116 116) u118 118),Z2169,Z2169⟩,⟨(R Z3200 u58 58),(R Z7393 u118 118),(R Z3200 u58 58),(R Z3200 u58 58)⟩⟩,⟨⟨Z705,(R Z4771 u72 72),Z705,Z705⟩,⟨(R u32 Z1504 32),Z5472,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨Z2358,Z6994,Z2358,Z2358⟩,⟨Z3456,(R Z7655 u108 108),Z3456,Z3456⟩⟩,⟨⟨Z909,(R Z4881 u72 72),Z909,Z909⟩,⟨Z1824,Z5824,Z1824,Z1824⟩,⟨(R u113 Z2536 113),(R Z7134 u116 116),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3718,(R Z7736 u108 108),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4142,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1127 u118 118),Z5203,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2047,(R Z6486 u118 118),Z2047,Z2047⟩,⟨(R Z2961 u122 122),(R (R Z7271 u58 58) u122 122),(R Z2961 u122 122),(R Z2961 u122 122)⟩⟩,⟨⟨Z512,Z4580,Z512,Z512⟩,⟨Z1375,Z5326,Z1375,Z1375⟩,⟨Z2235,(R Z6898 u116 116),Z2235,Z2235⟩,⟨(R u63 Z3238 63),Z7454,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z722,(R Z4793 u72 72),Z722,Z722⟩,⟨(R (R Z1548 u90 90) u96 96),Z5500,(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨Z2384,(R Z7014 u118 118),Z2384,Z2384⟩,⟨Z3517,(R Z7676 u118 118),Z3517,Z3517⟩⟩,⟨⟨Z964,(R Z4897 u72 72),Z964,Z964⟩,⟨Z1911,Z5853,Z1911,Z1911⟩,⟨(R u49 Z2610 49),(R Z7161 u118 118),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3761,Z7755,Z3761,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3860,(R (R Z7788 u108 108) u116 116),(R u65 Z26 65)⟩,⟨(R (R Z1018 u88 88) u116 116),Z5076,(R (R Z1018 u88 88) u116 116),(R (R Z1018 u88 88) u116 116)⟩,⟨(R u38 Z1938 38),(R (R Z6099 u58 58) u122 122),(R u38 Z1938 38),(R u38 Z1938 38)⟩,⟨(R u49 Z2719 49),Z7190,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),Z4242,(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨(R u32 (R u24 Z1196 24) 32),Z5245,(R u32 (R u24 Z1196 24) 32),(R u32 (R u24 Z1196 24) 32)⟩,⟨Z2113,(R (R Z6600 u58 58) u122 122),Z2113,Z2113⟩,⟨(R Z3094 u58 58),Z7332,(R Z3094 u58 58),(R Z3094 u58 58)⟩⟩,⟨⟨Z618,Z4682,Z618,Z618⟩,⟨(R u76 Z1430 76),Z5405,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2300,(R (R Z6931 u58 58) u122 122),Z2300,Z2300⟩,⟨(R u63 Z3267 63),(R (R Z7604 u58 58) u122 122),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z751 79),(R Z4831 u72 72),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1736,Z5690,Z1736,Z1736⟩,⟨Z2475,Z7044,Z2475,Z2475⟩,⟨Z3615,Z7699,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3885,(R (R Z7814 u58 58) u122 122),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u24 Z1077 24),Z5125,(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨Z2007,Z6202,Z2007,Z2007⟩,⟨(R u127 Z2841 127),(R Z7233 u108 108),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u24 Z373 24),Z4322,(R u24 Z373 24),(R u24 Z373 24)⟩,⟨(R Z1286 u90 90),Z5292,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2140,(R (R Z6672 u58 58) u122 122),Z2140,Z2140⟩,⟨(R u127 Z3151 127),Z7363,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z689,(R Z4753 u72 72),Z689,Z689⟩,⟨Z1491,Z5444,Z1491,Z1491⟩,⟨Z2345,Z6982,Z2345,Z2345⟩,⟨Z3319,(R (R Z7642 u58 58) u122 122),Z3319,Z3319⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4861 u72 72),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1799,Z5778,Z1799,Z1799⟩,⟨(R u49 Z2524 49),(R (R Z7106 u58 58) u122 122),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3680,(R (R Z7722 u58 58) u122 122),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4024 u72 72),(R (R (R Z7841 u58 58) u116 116) u122 122),(R u65 Z127 65)⟩,⟨Z1093,Z5188,Z1093,Z1093⟩,⟨Z2035,(R Z6338 u116 116),Z2035,Z2035⟩,⟨(R (R (R Z2907 u88 88) u116 116) u118 118),Z7253,(R (R (R Z2907 u88 88) u116 116) u118 118),(R (R (R Z2907 u88 88) u116 116) u118 118)⟩⟩,⟨⟨Z459,Z4476,Z459,Z459⟩,⟨(R (R u26 Z1314 26) u58 58),Z5310,(R (R u26 Z1314 26) u58 58),(R (R u26 Z1314 26) u58 58)⟩,⟨(R Z2184 u108 108),(R (R (R Z6710 u58 58) u118 118) u122 122),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3213,(R (R Z7422 u58 58) u122 122),Z3213,Z3213⟩⟩,⟨⟨Z710,(R Z4777 u72 72),Z710,Z710⟩,⟨(R u32 (R u26 Z1511 26) 32),Z5486,(R u32 (R u26 Z1511 26) 32),(R u32 (R u26 Z1511 26) 32)⟩,⟨(R u38 Z2362 38),(R Z6999 u118 118),(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨Z3463,Z7660,Z3463,Z3463⟩⟩,⟨⟨(R Z915 u90 90),(R Z4885 u72 72),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1832,Z5835,Z1832,Z1832⟩,⟨Z2541,Z7141,Z2541,Z2541⟩,⟨Z3724,Z7741,Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4158,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u24 Z1136 24),Z5207,(R u24 Z1136 24),(R u24 Z1136 24)⟩,⟨Z2061,(R Z6522 u116 116),Z2061,Z2061⟩,⟨(R u63 Z3025 63),(R (R Z7277 u58 58) u122 122),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4624,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1389,Z5360,Z1389,Z1389⟩,⟨(R Z2240 u108 108),Z6902,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3250 127),(R (R Z7473 u58 58) u122 122),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4797 u72 72),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R (R Z1552 u90 90) u96 96),Z5506,(R (R Z1552 u90 90) u96 96),(R (R Z1552 u90 90) u96 96)⟩,⟨Z2393,(R Z7019 u116 116),Z2393,Z2393⟩,⟨Z3563,(R (R (R Z7681 u58 58) u108 108) u122 122),Z3563,Z3563⟩⟩,⟨⟨Z969,(R Z4901 u72 72),Z969,Z969⟩,⟨(R Z1920 u102 102),Z5858,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u113 Z2635 113),(R (R Z7165 u108 108) u118 118),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3765,(R (R Z7760 u108 108) u116 116),Z3765,Z3765⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3797,(R (R Z7765 u58 58) u122 122),(R u1 Z6 1)⟩,⟨(R u24 Z975 24),Z5060,(R u24 Z975 24),(R u24 Z975 24)⟩,⟨(R u38 Z1927 38),Z5868,(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨Z2665,(R (R (R Z7171 u58 58) u116 116) u122 122),Z2665,Z2665⟩⟩,⟨⟨(R u65 Z238 65),Z4172,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z1176 u88 88),Z5216,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R (R Z2079 u72 72) u102 102),(R Z6552 u108 108),(R (R Z2079 u72 72) u102 102),(R (R Z2079 u72 72) u102 102)⟩,⟨(R u127 Z3051 127),(R (R Z7284 u108 108) u116 116),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4640,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u32 (R u26 Z1395 26) 32),Z5377,(R u32 (R u26 Z1395 26) 32),(R u32 (R u26 Z1395 26) 32)⟩,⟨Z2247,Z6909,Z2247,Z2247⟩,⟨(R u127 Z3255 127),Z7567,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z737 15),(R Z4805 u72 72),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u32 (R Z1629 u31 31) 32),Z5613,(R u32 (R Z1629 u31 31) 32),(R u32 (R Z1629 u31 31) 32)⟩,⟨(R Z2399 u102 102),(R Z7027 u108 108),(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨Z3574,(R (R (R Z7686 u58 58) u116 116) u122 122),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3866,Z7799,(R u65 Z31 65)⟩,⟨Z1052,Z5083,Z1052,Z1052⟩,⟨(R u38 Z1943 38),Z6144,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u113 Z2745 113),(R Z7199 u116 116),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u15 Z308 15),Z4276,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u32 (R u24 Z1202 24) 32),Z5256,(R u32 (R u24 Z1202 24) 32),(R u32 (R u24 Z1202 24) 32)⟩,⟨Z2122,(R Z6620 u116 116),Z2122,Z2122⟩,⟨(R (R Z3119 u116 116) u122 122),(R Z7340 u116 116),(R (R Z3119 u116 116) u122 122),(R (R Z3119 u116 116) u122 122)⟩⟩,⟨⟨(R u79 Z646 79),Z4698,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1465,Z5413,Z1465,Z1465⟩,⟨Z2318,(R Z6969 u118 118),Z2318,Z2318⟩,⟨(R u63 Z3272 63),(R (R Z7622 u58 58) u122 122),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z758,(R Z4836 u72 72),Z758,Z758⟩,⟨(R Z1761 u102 102),Z5704,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2494,(R Z7051 u118 118),Z2494,Z2494⟩,⟨Z3632,Z7705,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3986 u72 72),(R (R Z7825 u108 108) u118 118),(R u65 Z68 65)⟩,⟨Z1082,Z5151,Z1082,Z1082⟩,⟨Z2019,(R Z6228 u118 118),Z2019,Z2019⟩,⟨(R u127 Z2852 127),Z7240,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u1 Z426 1),Z4350,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u26 Z1293 26),Z5299,(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨Z2149,(R (R (R Z6688 u58 58) u108 108) u122 122),Z2149,Z2149⟩,⟨(R u127 Z3163 127),(R Z7380 u116 116),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z694,(R Z4762 u72 72),Z694,Z694⟩,⟨Z1496,Z5465,Z1496,Z1496⟩,⟨Z2351,(R Z6987 u108 108),Z2351,Z2351⟩,⟨Z3397,(R Z7647 u108 108),Z3397,Z3397⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4866 u72 72),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1815,Z5784,Z1815,Z1815⟩,⟨(R u113 Z2529 113),(R Z7123 u108 108),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3688,(R Z7728 u118 118),Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z176 68) 76),(R Z4034 u72 72),(R (R (R (R Z7847 u58 58) u108 108) u116 116) u122 122),(R u76 (R u68 Z176 68) 76)⟩,⟨Z1108,Z5193,Z1108,Z1108⟩,⟨Z2040,Z6407,Z2040,Z2040⟩,⟨Z2912,Z7261,Z2912,Z2912⟩⟩,⟨⟨(R u76 Z486 76),Z4558,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨(R Z1362 u31 31),Z5317,(R Z1362 u31 31),(R Z1362 u31 31)⟩,⟨Z2189,Z6888,Z2189,Z2189⟩,⟨(R Z3227 u118 118),(R Z7442 u118 118),(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨Z715,(R Z4782 u72 72),Z715,Z715⟩,⟨(R u32 Z1516 32),Z5492,(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨Z2367,(R Z7007 u118 118),Z2367,Z2367⟩,⟨Z3491,Z7667,Z3491,Z3491⟩⟩,⟨⟨Z948,(R Z4890 u72 72),Z948,Z948⟩,⟨Z1845,Z5844,Z1845,Z1845⟩,⟨(R u49 Z2548 49),Z7148,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3735,(R Z7746 u118 118),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3823,(R Z7771 u108 108),(R u65 Z19 65)⟩,⟨(R u24 Z983 24),Z5068,(R u24 Z983 24),(R u24 Z983 24)⟩,⟨(R u38 Z1931 38),Z6032,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨Z2669,Z7178,Z2669,Z2669⟩⟩,⟨⟨(R u38 Z262 38),Z4186,(R u38 Z262 38),(R u38 Z262 38)⟩,⟨Z1181,Z5220,Z1181,Z1181⟩,⟨Z2083,(R (R Z6566 u58 58) u122 122),Z2083,Z2083⟩,⟨(R u127 Z3062 127),(R Z7288 u118 118),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u76 Z594 76),Z4660,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u32 Z1401 32),Z5381,(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨Z2254,(R Z6914 u116 116),Z2254,Z2254⟩,⟨(R u127 Z3259 127),(R (R Z7577 u58 58) u122 122),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4809 u72 72),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5636,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z7031 u116 116),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3589,Z7690,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3875,(R Z7805 u116 116),(R u1 Z40 1)⟩,⟨Z1065,Z5087,Z1065,Z1065⟩,⟨Z1978,(R (R Z6166 u58 58) u122 122),Z1978,Z1978⟩,⟨Z2775,(R Z7222 u108 108),Z2775,Z2775⟩⟩,⟨⟨(R u79 Z341 79),Z4300,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1273,Z5274,Z1273,Z1273⟩,⟨Z2131,(R Z6644 u116 116),Z2131,Z2131⟩,⟨(R (R (R Z3123 u108 108) u116 116) u122 122),(R (R Z7352 u58 58) u122 122),(R (R (R Z3123 u108 108) u116 116) u122 122),(R (R (R Z3123 u108 108) u116 116) u122 122)⟩⟩,⟨⟨(R u79 Z657 79),Z4710,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1471 u31 31),Z5417,(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨Z2328,Z6974,Z2328,Z2328⟩,⟨(R u127 Z3292 127),(R (R (R Z7631 u58 58) u116 116) u122 122),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u32 (R u15 Z766 15) 32),(R Z4842 u72 72),(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨Z1770,Z5770,Z1770,Z1770⟩,⟨(R Z2503 u108 108),(R Z7065 u116 116),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3641,(R Z7709 u116 116),Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z88,(R Z3998 u72 72),(R (R Z7830 u116 116) u118 118),Z88⟩,⟨Z1086,Z5156,Z1086,Z1086⟩,⟨Z2028,Z6268,Z2028,Z2028⟩,⟨Z2870,(R Z7246 u118 118),Z2870,Z2870⟩⟩,⟨⟨(R u65 Z441 65),Z4360,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u26 Z1300 26),Z5303,(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨(R Z2161 u58 58),(R (R Z6698 u58 58) u122 122),(R Z2161 u58 58),(R Z2161 u58 58)⟩,⟨Z3177,(R (R Z7390 u108 108) u118 118),Z3177,Z3177⟩⟩,⟨⟨Z702,(R Z4767 u72 72),Z702,Z702⟩,⟨(R u32 (R u26 Z1501 26) 32),Z5469,(R u32 (R u26 Z1501 26) 32),(R u32 (R u26 Z1501 26) 32)⟩,⟨Z2355,(R (R Z6991 u58 58) u122 122),Z2355,Z2355⟩,⟨Z3452,(R (R Z7651 u58 58) u122 122),Z3452,Z3452⟩⟩,⟨⟨Z887,(R Z4878 u72 72),Z887,Z887⟩,⟨Z1820,Z5788,Z1820,Z1820⟩,⟨(R u113 Z2533 113),Z7131,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3708,(R (R (R Z7732 u58 58) u118 118) u122 122),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z187 68) 76),(R Z4042 u72 72),(R (R (R Z7851 u58 58) u118 118) u122 122),(R u76 (R u68 Z187 68) 76)⟩,⟨(R (R Z1124 u88 88) u118 118),Z5200,(R (R Z1124 u88 88) u118 118),(R (R Z1124 u88 88) u118 118)⟩,⟨(R u38 Z2044 38),(R (R Z6447 u58 58) u122 122),(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨(R u113 Z2955 113),(R Z7267 u108 108),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u76 Z498 76),Z4570,(R u76 Z498 76),(R u76 Z498 76)⟩,⟨Z1369,Z5323,Z1369,Z1369⟩,⟨Z2212,Z6894,Z2212,Z2212⟩,⟨(R u63 Z3233 63),(R Z7450 u116 116),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z719,(R Z4789 u72 72),Z719,Z719⟩,⟨Z1536,Z5497,Z1536,Z1536⟩,⟨Z2378,(R Z7011 u108 108),Z2378,Z2378⟩,⟨Z3498,(R (R Z7672 u58 58) u122 122),Z3498,Z3498⟩⟩,⟨⟨Z952,(R Z4894 u72 72),Z952,Z952⟩,⟨(R (R Z1865 u108 108) u116 116),Z5850,(R (R Z1865 u108 108) u116 116),(R (R Z1865 u108 108) u116 116)⟩,⟨Z2594,(R Z7156 u118 118),Z2594,Z2594⟩,⟨Z3758,(R Z7751 u116 116),Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3854,(R Z7779 u116 116),(R u65 Z23 65)⟩,⟨(R u68 Z999 68),Z5072,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u38 Z1935 38),(R Z6092 u116 116),(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨Z2673,(R Z7185 u116 116),Z2673,Z2673⟩⟩,⟨⟨Z290,Z4228,Z290,Z290⟩,⟨(R u32 (R u24 Z1191 24) 32),Z5241,(R u32 (R u24 Z1191 24) 32),(R u32 (R u24 Z1191 24) 32)⟩,⟨Z2108,(R Z6592 u116 116),Z2108,Z2108⟩,⟨Z3079,(R (R (R Z7292 u58 58) u118 118) u122 122),Z3079,Z3079⟩⟩,⟨⟨(R u76 (R u68 Z605 68) 76),Z4674,(R u76 (R u68 Z605 68) 76),(R u76 (R u68 Z605 68) 76)⟩,⟨(R u32 Z1412 32),Z5400,(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨(R Z2264 u12 12),Z6922,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨(R u127 Z3263 127),(R (R Z7596 u58 58) u122 122),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4826 u72 72),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5668,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R (R Z7035 u58 58) u116 116) u122 122),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3596,(R Z7695 u118 118),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3882,(R (R Z7809 u108 108) u116 116),(R u1 Z44 1)⟩,⟨Z1074,Z5099,Z1074,Z1074⟩,⟨Z2002,Z6182,Z2002,Z2002⟩,⟨(R u127 Z2834 127),Z7229,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R Z349 u72 72),Z4310,(R Z349 u72 72),(R Z349 u72 72)⟩,⟨(R Z1282 u90 90),Z5288,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2136,(R Z6664 u116 116),Z2136,Z2136⟩,⟨(R u63 Z3127 63),(R Z7359 u116 116),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z669,Z4732,Z669,Z669⟩,⟨Z1481,Z5440,Z1481,Z1481⟩,⟨Z2342,(R Z6979 u116 116),Z2342,Z2342⟩,⟨(R u127 Z3298 127),(R Z7638 u108 108),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u79 Z788 79),(R Z4847 u72 72),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1788,Z5775,Z1788,Z1788⟩,⟨(R u49 Z2510 49),Z7097,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3656,(R Z7715 u116 116),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4018 u72 72),(R (R (R Z7836 u58 58) u108 108) u122 122),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u24 Z1090 24),Z5179,(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨(R u38 Z2032 38),Z6298,(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨(R u24 Z2878 24),Z7250,(R u24 Z2878 24),(R u24 Z2878 24)⟩⟩,⟨⟨(R u65 Z450 65),Z4448,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R (R u26 Z1310 26) u58 58),Z5307,(R (R u26 Z1310 26) u58 58),(R (R u26 Z1310 26) u58 58)⟩,⟨Z2171,(R (R Z6704 u116 116) u118 118),Z2171,Z2171⟩,⟨Z3201,(R (R Z7395 u116 116) u118 118),Z3201,Z3201⟩⟩,⟨⟨Z706,(R Z4772 u72 72),Z706,Z706⟩,⟨(R u26 Z1506 26),Z5481,(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u38 Z2359 38),(R Z6996 u108 108),(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨Z3458,(R Z7657 u116 116),Z3458,Z3458⟩⟩,⟨⟨(R Z911 u90 90),(R Z4882 u72 72),(R Z911 u90 90),(R Z911 u90 90)⟩,⟨Z1826,Z5825,Z1826,Z1826⟩,⟨(R u113 Z2537 113),(R Z7135 u118 118),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3719,Z7737,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4144,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R (R Z1128 u88 88) u118 118),Z5204,(R (R Z1128 u88 88) u118 118),(R (R Z1128 u88 88) u118 118)⟩,⟨Z2048,(R (R Z6490 u58 58) u122 122),Z2048,Z2048⟩,⟨Z3018,(R Z7273 u108 108),Z3018,Z3018⟩⟩,⟨⟨(R u15 Z529 15),Z4584,(R u15 Z529 15),(R u15 Z529 15)⟩,⟨Z1376,Z5342,Z1376,Z1376⟩,⟨(R Z2236 u108 108),(R Z6899 u118 118),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u63 (R Z3247 u31 31) 63),(R Z7466 u118 118),(R u63 (R Z3247 u31 31) 63),(R u63 (R Z3247 u31 31) 63)⟩⟩,⟨⟨Z723,(R Z4794 u72 72),Z723,Z723⟩,⟨(R (R Z1549 u90 90) u96 96),Z5503,(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨Z2386,(R (R Z7015 u58 58) u122 122),Z2386,Z2386⟩,⟨Z3519,(R (R Z7677 u58 58) u122 122),Z3519,Z3519⟩⟩,⟨⟨Z965,(R Z4898 u72 72),Z965,Z965⟩,⟨Z1912,Z5854,Z1912,Z1912⟩,⟨(R u113 Z2632 113),(R (R Z7162 u58 58) u122 122),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3762,(R Z7757 u118 118),Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3861,(R (R (R Z7790 u58 58) u108 108) u122 122),(R u65 Z27 65)⟩,⟨Z1023,Z5078,Z1023,Z1023⟩,⟨(R u38 Z1939 38),(R (R Z6100 u58 58) u122 122),(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨(R u113 Z2738 113),Z7191,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R (R Z297 u72 72) u102 102),Z4246,(R (R Z297 u72 72) u102 102),(R (R Z297 u72 72) u102 102)⟩,⟨(R u32 (R u24 Z1197 24) 32),Z5248,(R u32 (R u24 Z1197 24) 32),(R u32 (R u24 Z1197 24) 32)⟩,⟨Z2115,Z6604,Z2115,Z2115⟩,⟨(R Z3095 u58 58),Z7333,(R Z3095 u58 58),(R Z3095 u58 58)⟩⟩,⟨⟨(R u15 Z621 15),Z4684,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u76 Z1440 76),Z5406,(R u76 Z1440 76),(R u76 Z1440 76)⟩,⟨Z2303,Z6935,Z2303,Z2303⟩,⟨(R u63 (R u32 Z3268 32) 63),Z7608,(R u63 (R u32 Z3268 32) 63),(R u63 (R u32 Z3268 32) 63)⟩⟩,⟨⟨(R u79 Z752 79),(R Z4832 u72 72),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1752,Z5693,Z1752,Z1752⟩,⟨Z2476,Z7046,Z2476,Z2476⟩,⟨Z3616,(R Z7700 u108 108),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3886,(R (R Z7815 u116 116) u118 118),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u24 Z1078 24),Z5132,(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨Z2009,Z6204,Z2009,Z2009⟩,⟨(R u127 Z2846 127),Z7234,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R Z375 u4 4),Z4329,(R Z375 u4 4),(R Z375 u4 4)⟩,⟨Z1287,Z5294,Z1287,Z1287⟩,⟨Z2141,(R (R Z6680 u108 108) u116 116),Z2141,Z2141⟩,⟨(R u127 Z3152 127),(R Z7367 u116 116),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z690,(R Z4755 u72 72),Z690,Z690⟩,⟨Z1492,Z5448,Z1492,Z1492⟩,⟨Z2347,Z6983,Z2347,Z2347⟩,⟨Z3320,Z7643,Z3320,Z3320⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4862 u72 72),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1808,Z5779,Z1808,Z1808⟩,⟨(R u113 Z2525 113),(R Z7115 u116 116),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3682,(R Z7723 u108 108),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4026 u72 72),(R (R (R Z7842 u58 58) u118 118) u122 122),(R u65 Z128 65)⟩,⟨Z1094,Z5189,Z1094,Z1094⟩,⟨Z2036,(R (R Z6346 u58 58) u122 122),Z2036,Z2036⟩,⟨(R (R (R Z2908 u88 88) u116 116) u118 118),(R Z7254 u116 116),(R (R (R Z2908 u88 88) u116 116) u118 118),(R (R (R Z2908 u88 88) u116 116) u118 118)⟩⟩,⟨⟨(R u26 Z476 26),Z4488,(R u26 Z476 26),(R u26 Z476 26)⟩,⟨Z1341,Z5311,Z1341,Z1341⟩,⟨(R (R Z2185 u108 108) u122 122),(R (R (R Z6711 u58 58) u118 118) u122 122),(R (R Z2185 u108 108) u122 122),(R (R Z2185 u108 108) u122 122)⟩,⟨Z3219,Z7424,Z3219,Z3219⟩⟩,⟨⟨Z711,(R Z4778 u72 72),Z711,Z711⟩,⟨(R u32 (R u26 Z1512 26) 32),Z5487,(R u32 (R u26 Z1512 26) 32),(R u32 (R u26 Z1512 26) 32)⟩,⟨(R u38 Z2363 38),(R (R Z7000 u58 58) u122 122),(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨Z3465,Z7663,Z3465,Z3465⟩⟩,⟨⟨Z917,(R Z4886 u72 72),Z917,Z917⟩,⟨Z1835,Z5839,Z1835,Z1835⟩,⟨(R u49 Z2542 49),(R Z7142 u116 116),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3725,Z7742,Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4160,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1167,Z5210,Z1167,Z1167⟩,⟨Z2062,(R (R Z6530 u58 58) u122 122),Z2062,Z2062⟩,⟨(R u63 Z3037 63),(R Z7278 u108 108),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4628,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1390,Z5362,Z1390,Z1390⟩,⟨Z2241,Z6905,Z2241,Z2241⟩,⟨(R u127 Z3251 127),(R (R Z7481 u108 108) u118 118),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4798 u72 72),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5507,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R Z2395 u102 102),(R Z7020 u118 118),(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨Z3566,(R Z7682 u116 116),Z3566,Z3566⟩⟩,⟨⟨Z970,(R Z4902 u72 72),Z970,Z970⟩,⟨(R Z1922 u102 102),Z5859,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u113 Z2636 113),(R (R (R Z7166 u58 58) u108 108) u122 122),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3767,(R (R Z7761 u108 108) u118 118),Z3767,Z3767⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3799,(R (R Z7766 u116 116) u118 118),(R u1 Z7 1)⟩,⟨(R u24 Z977 24),Z5061,(R u24 Z977 24),(R u24 Z977 24)⟩,⟨(R u38 Z1928 38),Z5869,(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨Z2666,(R (R (R Z7172 u58 58) u118 118) u122 122),Z2666,Z2666⟩⟩,⟨⟨(R u65 Z239 65),Z4176,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1177 u88 88),Z5217,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R (R Z2080 u72 72) u102 102),(R Z6558 u116 116),(R (R Z2080 u72 72) u102 102),(R (R Z2080 u72 72) u102 102)⟩,⟨(R u127 Z3056 127),(R (R Z7285 u108 108) u118 118),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z556 79),Z4648,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u26 Z1396 26),Z5378,(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨Z2248,Z6910,Z2248,Z2248⟩,⟨(R u127 Z3256 127),Z7569,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R (R u15 Z741 15) u31 31),(R Z4806 u72 72),(R (R u15 Z741 15) u31 31),(R (R u15 Z741 15) u31 31)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5614,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2400 u102 102),(R (R Z7028 u108 108) u116 116),(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨Z3575,(R (R (R Z7687 u58 58) u118 118) u122 122),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3868,(R Z7800 u116 116),(R u65 Z32 65)⟩,⟨Z1053,Z5084,Z1053,Z1053⟩,⟨(R u38 Z1944 38),Z6156,(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R Z2750 u118 118),(R Z7200 u118 118),(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨(R u15 Z309 15),Z4286,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u24 Z1205 24),Z5270,(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z2125,(R Z6624 u118 118),Z2125,Z2125⟩,⟨(R (R Z3120 u108 108) u122 122),(R Z7341 u118 118),(R (R Z3120 u108 108) u122 122),(R (R Z3120 u108 108) u122 122)⟩⟩,⟨⟨(R u79 Z647 79),Z4700,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1468 u31 31),Z5414,(R Z1468 u31 31),(R Z1468 u31 31)⟩,⟨Z2319,(R (R Z6970 u58 58) u122 122),Z2319,Z2319⟩,⟨(R u63 (R u32 Z3273 32) 63),(R (R (R Z7626 u58 58) u108 108) u122 122),(R u63 (R u32 Z3273 32) 63),(R u63 (R u32 Z3273 32) 63)⟩⟩,⟨⟨(R u15 Z760 15),(R Z4837 u72 72),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1762,Z5764,Z1762,Z1762⟩,⟨Z2495,(R (R Z7052 u58 58) u122 122),Z2495,Z2495⟩,⟨Z3633,Z7706,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3988 u72 72),(R (R (R Z7826 u58 58) u108 108) u122 122),(R u65 Z69 65)⟩,⟨Z1083,Z5153,Z1083,Z1083⟩,⟨Z2024,(R (R Z6230 u58 58) u122 122),Z2024,Z2024⟩,⟨Z2855,Z7241,Z2855,Z2855⟩⟩,⟨⟨(R u65 Z434 65),Z4354,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u26 Z1294 26),Z5300,(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨Z2151,(R Z6690 u116 116),Z2151,Z2151⟩,⟨(R u127 Z3165 127),(R Z7381 u118 118),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z695,(R Z4764 u72 72),Z695,Z695⟩,⟨Z1497,Z5466,Z1497,Z1497⟩,⟨Z2352,Z6988,Z2352,Z2352⟩,⟨Z3417,Z7648,Z3417,Z3417⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4867 u72 72),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1817,Z5785,Z1817,Z1817⟩,⟨(R u113 Z2530 113),(R (R Z7127 u58 58) u122 122),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3697,(R (R Z7729 u58 58) u122 122),Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z181 68) 76),(R Z4036 u72 72),(R (R (R (R Z7848 u58 58) u108 108) u118 118) u122 122),(R u76 (R u68 Z181 68) 76)⟩,⟨Z1110,Z5195,Z1110,Z1110⟩,⟨(R u38 Z2041 38),(R Z6438 u116 116),(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨(R u49 Z2932 49),(R Z7262 u116 116),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u76 Z489 76),Z4560,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R Z1363 u31 31),Z5319,(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨Z2191,Z6891,Z2191,Z2191⟩,⟨(R (R Z3228 u118 118) u122 122),(R (R Z7443 u58 58) u122 122),(R (R Z3228 u118 118) u122 122),(R (R Z3228 u118 118) u122 122)⟩⟩,⟨⟨Z716,(R Z4783 u72 72),Z716,Z716⟩,⟨(R u26 Z1519 26),Z5493,(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u38 Z2368 38),(R (R Z7008 u58 58) u122 122),(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨Z3493,(R Z7668 u108 108),Z3493,Z3493⟩⟩,⟨⟨Z949,(R Z4891 u72 72),Z949,Z949⟩,⟨(R u68 Z1848 68),Z5847,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u49 Z2551 49),(R Z7150 u118 118),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3739,(R (R Z7747 u58 58) u122 122),Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3828,(R Z7774 u118 118),(R u65 Z20 65)⟩,⟨Z985,Z5069,Z985,Z985⟩,⟨(R u38 Z1932 38),Z6034,(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨Z2670,Z7179,Z2670,Z2670⟩⟩,⟨⟨(R u38 Z263 38),Z4188,(R u38 Z263 38),(R u38 Z263 38)⟩,⟨(R u32 (R u24 Z1184 24) 32),Z5221,(R u32 (R u24 Z1184 24) 32),(R u32 (R u24 Z1184 24) 32)⟩,⟨Z2084,(R (R Z6567 u58 58) u122 122),Z2084,Z2084⟩,⟨(R u127 Z3063 127),(R (R Z7289 u58 58) u122 122),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u76 (R u68 Z599 68) 76),Z4664,(R u76 (R u68 Z599 68) 76),(R u76 (R u68 Z599 68) 76)⟩,⟨(R u32 (R u26 Z1405 26) 32),Z5393,(R u32 (R u26 Z1405 26) 32),(R u32 (R u26 Z1405 26) 32)⟩,⟨Z2256,(R Z6915 u118 118),Z2256,Z2256⟩,⟨(R u127 Z3260 127),Z7581,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4810 u72 72),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5641,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z7032 u118 118),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3591,Z7691,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3879,(R Z7806 u118 118),(R u1 Z41 1)⟩,⟨Z1070,Z5089,Z1070,Z1070⟩,⟨Z1998,(R (R Z6167 u58 58) u122 122),Z1998,Z1998⟩,⟨Z2806,(R (R Z7226 u58 58) u122 122),Z2806,Z2806⟩⟩,⟨⟨(R u79 Z343 79),Z4302,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1274,Z5275,Z1274,Z1274⟩,⟨Z2133,(R Z6648 u118 118),Z2133,Z2133⟩,⟨Z3124,Z7353,Z3124,Z3124⟩⟩,⟨⟨(R u79 Z658 79),Z4712,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1478,Z5431,Z1478,Z1478⟩,⟨Z2329,Z6975,Z2329,Z2329⟩,⟨(R u127 Z3293 127),(R (R (R Z7632 u58 58) u118 118) u122 122),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u15 Z767 15),(R Z4843 u72 72),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1771,Z5771,Z1771,Z1771⟩,⟨Z2504,(R (R Z7067 u58 58) u122 122),Z2504,Z2504⟩,⟨Z3642,(R Z7710 u118 118),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4002 u72 72),(R (R (R Z7831 u58 58) u116 116) u122 122),(R u1 Z104 1)⟩,⟨(R u24 Z1087 24),Z5166,(R u24 Z1087 24),(R u24 Z1087 24)⟩,⟨Z2029,(R (R Z6290 u58 58) u122 122),Z2029,Z2029⟩,⟨Z2871,(R (R Z7247 u58 58) u122 122),Z2871,Z2871⟩⟩,⟨⟨(R u65 Z446 65),Z4366,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u26 Z1302 26),Z5304,(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨(R Z2162 u58 58),(R (R Z6699 u58 58) u122 122),(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨Z3197,(R (R (R Z7391 u58 58) u108 108) u122 122),Z3197,Z3197⟩⟩,⟨⟨Z703,(R Z4768 u72 72),Z703,Z703⟩,⟨(R u32 Z1502 32),Z5470,(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R u38 Z2356 38),Z6992,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨Z3454,Z7652,Z3454,Z3454⟩⟩,⟨⟨Z902,(R Z4879 u72 72),Z902,Z902⟩,⟨Z1821,Z5819,Z1821,Z1821⟩,⟨(R u113 Z2534 113),(R Z7132 u108 108),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3710,Z7733,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R (R u68 Z190 68) u72 72),(R Z4046 u72 72),(R (R (R (R Z7852 u58 58) u116 116) u118 118) u122 122),(R (R u68 Z190 68) u72 72)⟩,⟨(R (R Z1125 u88 88) u118 118),Z5201,(R (R Z1125 u88 88) u118 118),(R (R Z1125 u88 88) u118 118)⟩,⟨(R u38 Z2045 38),(R (R Z6448 u58 58) u122 122),(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨(R u113 Z2956 113),Z7268,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u76 Z500 76),Z4572,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨Z1370,Z5324,Z1370,Z1370⟩,⟨Z2214,Z6895,Z2214,Z2214⟩,⟨(R u63 Z3234 63),(R Z7451 u118 118),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z720,(R Z4791 u72 72),Z720,Z720⟩,⟨Z1546,Z5498,Z1546,Z1546⟩,⟨Z2380,Z7012,Z2380,Z2380⟩,⟨Z3500,(R Z7673 u108 108),Z3500,Z3500⟩⟩,⟨⟨Z960,(R Z4895 u72 72),Z960,Z960⟩,⟨Z1871,Z5851,Z1871,Z1871⟩,⟨(R u49 Z2597 49),(R (R Z7157 u58 58) u122 122),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3759,(R Z7752 u118 118),Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3858,(R Z7780 u118 118),(R u65 Z24 65)⟩,⟨(R u68 Z1004 68),Z5073,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u38 Z1936 38),(R Z6096 u118 118),(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R u49 Z2706 49),(R Z7186 u118 118),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R Z294 u72 72),Z4232,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u24 Z1192 24),Z5243,(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨Z2110,(R (R Z6598 u58 58) u122 122),Z2110,Z2110⟩,⟨Z3091,(R Z7305 u118 118),Z3091,Z3091⟩⟩,⟨⟨(R u76 (R u68 Z608 68) 76),Z4676,(R u76 (R u68 Z608 68) 76),(R u76 (R u68 Z608 68) 76)⟩,⟨(R u76 Z1428 76),Z5401,(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨(R Z2266 u12 12),(R Z6929 u116 116),(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨Z3264,Z7598,Z3264,Z3264⟩⟩,⟨⟨(R u79 Z749 79),(R Z4828 u72 72),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1712,Z5669,Z1712,Z1712⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R (R Z7036 u58 58) u118 118) u122 122),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3613,(R (R Z7696 u58 58) u122 122),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3883,(R (R Z7810 u108 108) u118 118),(R u1 Z45 1)⟩,⟨Z1075,Z5101,Z1075,Z1075⟩,⟨Z2004,Z6186,Z2004,Z2004⟩,⟨(R u127 Z2837 127),Z7230,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u24 Z356 24),Z4312,(R u24 Z356 24),(R u24 Z356 24)⟩,⟨(R Z1283 u90 90),Z5289,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2137,(R (R Z6670 u58 58) u122 122),Z2137,Z2137⟩,⟨(R u63 Z3128 63),(R Z7360 u118 118),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z671,(R Z4751 u72 72),Z671,Z671⟩,⟨Z1482,Z5441,Z1482,Z1482⟩,⟨Z2343,(R Z6980 u118 118),Z2343,Z2343⟩,⟨(R Z3316 u96 96),(R Z7640 u116 116),(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),(R Z4848 u72 72),(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨Z1789,Z5776,Z1789,Z1789⟩,⟨(R u49 Z2514 49),Z7101,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3658,(R Z7716 u118 118),Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4020 u72 72),(R (R Z7839 u58 58) u122 122),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u24 Z1091 24),Z5183,(R u24 Z1091 24),(R u24 Z1091 24)⟩,⟨(R u38 Z2033 38),Z6300,(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨Z2880,Z7251,Z2880,Z2880⟩⟩,⟨⟨(R u65 Z452 65),Z4456,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R (R u26 Z1311 26) u58 58),Z5308,(R (R u26 Z1311 26) u58 58),(R (R u26 Z1311 26) u58 58)⟩,⟨Z2180,(R (R (R Z6706 u58 58) u116 116) u122 122),Z2180,Z2180⟩,⟨(R Z3202 u58 58),(R (R (R Z7396 u58 58) u116 116) u122 122),(R Z3202 u58 58),(R Z3202 u58 58)⟩⟩,⟨⟨Z707,(R Z4774 u72 72),Z707,Z707⟩,⟨(R u26 Z1507 26),Z5482,(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨Z2360,Z6997,Z2360,Z2360⟩,⟨Z3460,(R Z7658 u118 118),Z3460,Z3460⟩⟩,⟨⟨(R Z912 u90 90),(R Z4883 u72 72),(R Z912 u90 90),(R Z912 u90 90)⟩,⟨Z1829,Z5832,Z1829,Z1829⟩,⟨(R u113 Z2538 113),(R (R Z7136 u58 58) u122 122),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3721,(R Z7738 u116 116),Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4150,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1129,Z5205,Z1129,Z1129⟩,⟨Z2049,(R (R Z6492 u58 58) u122 122),Z2049,Z2049⟩,⟨(R u63 Z3019 63),(R Z7275 u116 116),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u15 Z531 15),Z4586,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1381,Z5349,Z1381,Z1381⟩,⟨(R Z2237 u108 108),(R (R Z6900 u58 58) u122 122),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3248 127),(R Z7471 u116 116),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4795 u72 72),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1550 u96 96),Z5504,(R Z1550 u96 96),(R Z1550 u96 96)⟩,⟨Z2387,(R Z7017 u108 108),Z2387,Z2387⟩,⟨Z3546,(R (R Z7679 u108 108) u116 116),Z3546,Z3546⟩⟩,⟨⟨Z966,(R Z4899 u72 72),Z966,Z966⟩,⟨(R Z1918 u102 102),Z5855,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u113 Z2633 113),(R Z7163 u108 108),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3763,(R (R Z7758 u58 58) u122 122),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3862,(R (R (R Z7795 u58 58) u116 116) u122 122),(R u65 Z28 65)⟩,⟨Z1046,Z5080,Z1046,Z1046⟩,⟨(R u38 Z1940 38),Z6102,(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨(R u113 Z2739 113),Z7192,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R Z298 u102 102),Z4254,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u32 (R u24 Z1199 24) 32),Z5252,(R u32 (R u24 Z1199 24) 32),(R u32 (R u24 Z1199 24) 32)⟩,⟨Z2116,(R Z6612 u108 108),Z2116,Z2116⟩,⟨Z3096,Z7334,Z3096,Z3096⟩⟩,⟨⟨(R u15 Z622 15),Z4688,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R (R Z1442 u90 90) u96 96),Z5409,(R (R Z1442 u90 90) u96 96),(R (R Z1442 u90 90) u96 96)⟩,⟨Z2304,Z6936,Z2304,Z2304⟩,⟨(R u63 Z3269 63),(R (R Z7611 u58 58) u122 122),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z753 79),(R Z4833 u72 72),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1758,Z5699,Z1758,Z1758⟩,⟨Z2477,Z7047,Z2477,Z2477⟩,⟨Z3618,(R Z7702 u116 116),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z3978 u72 72),(R (R (R Z7816 u58 58) u116 116) u122 122),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u24 Z1079 24),Z5135,(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨Z2010,Z6210,Z2010,Z2010⟩,⟨(R u127 Z2847 127),(R Z7235 u116 116),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z406,Z4332,Z406,Z406⟩,⟨(R u26 Z1289 26),Z5295,(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨Z2143,(R (R Z6684 u108 108) u118 118),Z2143,Z2143⟩,⟨(R u127 Z3153 127),(R Z7374 u116 116),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z691,(R Z4756 u72 72),Z691,Z691⟩,⟨Z1493,Z5450,Z1493,Z1493⟩,⟨Z2348,Z6984,Z2348,Z2348⟩,⟨Z3324,Z7644,Z3324,Z3324⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4863 u72 72),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1812,Z5780,Z1812,Z1812⟩,⟨(R u113 Z2526 113),(R (R Z7117 u58 58) u122 122),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3683,(R (R Z7724 u108 108) u116 116),Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4028 u72 72),(R (R Z7844 u108 108) u118 118),(R u65 Z129 65)⟩,⟨Z1095,Z5190,Z1095,Z1095⟩,⟨Z2037,(R (R Z6347 u58 58) u122 122),Z2037,Z2037⟩,⟨(R (R Z2909 u88 88) u118 118),(R Z7255 u118 118),(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩⟩,⟨⟨(R u26 Z478 26),Z4492,(R u26 Z478 26),(R u26 Z478 26)⟩,⟨Z1343,Z5312,Z1343,Z1343⟩,⟨(R (R Z2186 u108 108) u122 122),(R (R (R Z6712 u58 58) u118 118) u122 122),(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,⟨(R (R Z3224 u118 118) u122 122),Z7427,(R (R Z3224 u118 118) u122 122),(R (R Z3224 u118 118) u122 122)⟩⟩,⟨⟨Z712,(R Z4779 u72 72),Z712,Z712⟩,⟨(R u32 (R u26 Z1513 26) 32),Z5488,(R u32 (R u26 Z1513 26) 32),(R u32 (R u26 Z1513 26) 32)⟩,⟨Z2364,Z7002,Z2364,Z2364⟩,⟨Z3467,(R Z7664 u116 116),Z3467,Z3467⟩⟩,⟨⟨Z939,(R Z4887 u72 72),Z939,Z939⟩,⟨(R Z1842 u4 4),Z5840,(R Z1842 u4 4),(R Z1842 u4 4)⟩,⟨(R u49 Z2544 49),(R (R Z7144 u58 58) u122 122),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3729,(R Z7743 u108 108),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4164,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1168,Z5212,Z1168,Z1168⟩,⟨Z2064,(R (R Z6531 u58 58) u122 122),Z2064,Z2064⟩,⟨(R u127 Z3045 127),Z7279,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4634,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1392,Z5374,Z1392,Z1392⟩,⟨Z2243,Z6906,Z2243,Z2243⟩,⟨(R u127 Z3252 127),(R Z7484 u118 118),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4800 u72 72),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5508,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R Z2396 u102 102),(R (R Z7021 u58 58) u122 122),(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3569,(R Z7683 u118 118),Z3569,Z3569⟩⟩,⟨⟨(R u24 Z971 24),(R Z4903 u72 72),(R u24 Z971 24),(R u24 Z971 24)⟩,⟨Z1923,Z5862,Z1923,Z1923⟩,⟨(R Z2645 u116 116),(R Z7168 u118 118),(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3773,(R (R (R Z7762 u58 58) u108 108) u122 122),Z3773,Z3773⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33714 ok33714)
