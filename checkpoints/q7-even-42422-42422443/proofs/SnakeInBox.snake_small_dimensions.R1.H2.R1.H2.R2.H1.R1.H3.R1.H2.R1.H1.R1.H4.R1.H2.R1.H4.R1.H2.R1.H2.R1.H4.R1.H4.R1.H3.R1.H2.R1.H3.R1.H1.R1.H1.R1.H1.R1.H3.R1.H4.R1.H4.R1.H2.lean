import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1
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
private def s29585 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3219847) (lf 90117) (lf 90117)) (node (lf 1035927981061849222) (lf 9298140877041540218896) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 130305886871749) (lf 927853679062138956) (lf 130305886871749) (lf 130305886871749)) (node (lf 16175194287) (lf 990873288862040084) (lf 16175194287) (lf 16175194287))) (node (node (lf 900799099506311300) (lf 878301993364799516) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 100617462112403) (lf 117653516222488) (lf 100617462112403) (lf 100617462112403)) (node (lf 12618104419557713690646) (lf 1004411579561197604) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 16712130745) (lf 8117333095634495160358) (lf 16712130745) (lf 16712130745))) (node (node (lf 12013756563) (lf 981884785264377910) (lf 12013756563) (lf 12013756563)) (node (lf 94905178124558541550600218) (lf 95663149137964) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 6241869853) (lf 122610311299164) (lf 6241869853) (lf 6241869853)) (node (lf 2105585) (lf 972878681561825336) (lf 2105585) (lf 2105585))) (node (node (lf 14832345243) (lf 963849490866044944) (lf 14832345243) (lf 14832345243)) (node (lf 118211393151111) (lf 7896026217641687826484) (lf 118211393151111) (lf 118211393151111)) (node (lf 1876165) (lf 7969876220142187741192) (lf 1876165) (lf 1876165)) (lf 3359035))) (node (node (node (lf 1335435) (lf 734172510832263184) (lf 1335435) (lf 1335435)) (node (lf 58827831877675) (lf 5637505048) (lf 58827831877675) (lf 58827831877675)) (node (lf 999912930287337614) (lf 963883575726997582) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 7986896979) (lf 765702100633337892) (lf 7986896979) (lf 7986896979))) (node (node (lf 11476885643) (lf 95668450738220) (lf 11476885643) (lf 11476885643)) (node (lf 33538930286613) (lf 837755296490553372) (lf 33538930286613) (lf 33538930286613)) (node (lf 66526426882133) (lf 1004423674323501094) (lf 66526426882133) (lf 66526426882133)) (node (lf 16846315739) (lf 7453367402570055188518) (lf 16846315739) (lf 16846315739))) (node (node (lf 98966046916740) (lf 918844288233209928) (lf 98966046916740) (lf 98966046916740)) (node (lf 33538661785629) (lf 900822184887795756) (lf 33538661785629) (lf 33538661785629)) (node (lf 121510733389981) (lf 6272631650169745866760) (lf 121510733389981) (lf 121510733389981)) (node (lf 3375385) (lf 115455700910140) (lf 3375385) (lf 3375385))) (node (node (lf 1269911) (lf 900799095143497744) (lf 1269911) (lf 1269911)) (node (lf 7047028805) (lf 981883680853753908) (lf 7047028805) (lf 7047028805)) (node (lf 8121098345) (lf 6567779561946705330196) (lf 8121098345) (lf 8121098345)) (lf 3227975))) (node (node (node (lf 1220741) (lf 981891930814890000) (lf 1220741) (lf 1220741)) (node (lf 11068532865973856059428) (lf 900819985864507416) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 925713) (lf 1135039055815114836) (lf 925713) (lf 925713)) (node (lf 16980582581) (lf 8117396144929766834212) (lf 16980582581) (lf 16980582581))) (node (node (lf 1171471) (lf 810743601377476654) (lf 1171471) (lf 1171471)) (node (lf 93696104730989123407757334) (lf 9150395794262824747036) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 66526426767385) (lf 1004418177973239864) (lf 66526426767385) (lf 66526426767385)) (node (lf 17249050861) (lf 990885382684377130) (lf 17249050861) (lf 17249050861))) (node (node (lf 31337759285257) (lf 1080976071694614604) (lf 31337759285257) (lf 31337759285257)) (node (lf 1614019) (lf 963883575726948396) (lf 1614019) (lf 1614019)) (node (lf 942181) (lf 7305658325498614562824) (lf 942181) (lf 942181)) (node (lf 3227941) (lf 8707836088069808390212) (lf 3227941) (lf 3227941))) (node (node (lf 1319057) (lf 810727103401459728) (lf 1319057) (lf 1319057)) (node (lf 972888033719779464) (lf 9150666024534118629430) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 16846250155) (lf 8707628896098669903892) (lf 16846250155) (lf 16846250155)) (lf 3539291))) (node (node (node (lf 11208351879) (lf 109964249595928) (lf 11208351879) (lf 11208351879)) (node (lf 131403384971407) (lf 963880277192015896) (lf 131403384971407) (lf 131403384971407)) (node (lf 51132995625029) (lf 1004418174752014344) (lf 51132995625029) (lf 51132995625029)) (node (lf 16712130743) (lf 8707745998485074772004) (lf 16712130743) (lf 16712130743))) (node (node (lf 1187857) (lf 900827139937992756) (lf 1187857) (lf 1187857)) (node (lf 8120639543) (lf 9150503880653881835548) (lf 8120639543) (lf 8120639543)) (node (lf 121510733439179) (lf 1004413780866187334) (lf 121510733439179) (lf 121510733439179)) (node (lf 2056415) (lf 7969876243231931924530) (lf 2056415) (lf 2056415))) (node (node (lf 12550643867) (lf 136352529055828) (lf 12550643867) (lf 12550643867)) (node (lf 1026930679425286276) (lf 7379508373079091216430) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1925315) (lf 7231952413996934955016) (lf 1925315) (lf 1925315)) (lf 3408175)) (node (node (lf 98967120789636) (lf 7600977371862391160848) (lf 98967120789636) (lf 98967120789636)) (node (lf 8634058124478226456770) (lf 9298077857433082495048) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 132507057823949) (lf 972858889278554132) (lf 132507057823949) (lf 132507057823949)) (lf 3309933)))) (node (node (node (node (lf 155655) (lf 3441021) (lf 155655) (lf 155655)) (node (lf 7046750245) (lf 918820090991050776) (lf 7046750245) (lf 7046750245)) (node (lf 15906480331) (lf 9298086866831360507980) (lf 15906480331) (lf 15906480331)) (node (lf 16040911023) (lf 6567788577942053109796) (lf 16040911023) (lf 16040911023))) (node (node (lf 109960827576452) (lf 900827138327379996) (lf 109960827576452) (lf 109960827576452)) (node (lf 8929061901273753084066) (lf 138546787287064) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 135804250415303) (lf 1004423674189283364) (lf 135804250415303) (lf 135804250415303)) (node (lf 16711884985) (lf 7231925408891845099558) (lf 16711884985) (lf 16711884985))) (node (node (lf 1220629) (lf 918836589504331834) (lf 1220629) (lf 1220629)) (node (lf 138001260044443) (lf 918833285130780716) (lf 138001260044443) (lf 138001260044443)) (node (lf 68725718605853) (lf 6124985639985762959368) (lf 68725718605853) (lf 68725718605853)) (node (lf 3285391) (lf 1062950674377801784) (lf 3285391) (lf 3285391))) (node (node (lf 990879889489084564) (lf 1134986279256260624) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 8486466154191170060422) (lf 900818887158333492) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7047274567) (lf 891787499989942280) (lf 7047274567) (lf 7047274567)) (lf 3506491))) (node (node (node (lf 7158066364012550996100) (lf 878297594512916496) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 90068884532266470469812234) (lf 918829986595848216) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 647245) (lf 8855401038958056620110) (lf 647245) (lf 647245)) (node (lf 2056435) (lf 765702103586127908) (lf 2056435) (lf 2056435))) (node (node (lf 13758505099) (lf 109962102112300) (lf 13758505099) (lf 13758505099)) (node (lf 101716973740181) (lf 85767544471580) (lf 101716973740181) (lf 101716973740181)) (node (lf 5973401625) (lf 1004403883919212594) (lf 5973401625) (lf 5973401625)) (node (lf 16846119099) (lf 945847188192903206) (lf 16846119099) (lf 16846119099))) (node (node (lf 3691192343) (lf 109964249694280) (lf 3691192343) (lf 3691192343)) (node (lf 11658617006051033448476) (lf 927851479636181036) (lf 11658617006051033448476) (lf 11658617006051033448476)) (node (lf 121510666272924) (lf 7231862342004387381256) (lf 121510666272924) (lf 121510666272924)) (node (lf 3375389) (lf 120953259130940) (lf 3375389) (lf 3375389))) (node (node (lf 1826967) (lf 963849490866208784) (lf 1826967) (lf 1826967)) (node (lf 57729259970569) (lf 9150548929844295155764) (lf 57729259970569) (lf 57729259970569)) (node (lf 1925227) (lf 7748371182666264117268) (lf 1925227) (lf 1925227)) (lf 3244369))) (node (node (node (lf 13221666949) (lf 1134996725959720976) (lf 13221666949) (lf 13221666949)) (node (lf 25841409253391) (lf 1080963973643681816) (lf 25841409253391) (lf 25841409253391)) (node (lf 63228026216531) (lf 9298239996915272777818) (lf 63228026216531) (lf 63228026216531)) (node (lf 1135043461781422260) (lf 891802890870947876) (lf 1135043461781422260) (lf 1135043461781422260))) (node (node (lf 5301723143) (lf 878304193596047406) (lf 5301723143) (lf 5301723143)) (node (lf 101717107859607) (lf 9150422815860589019164) (lf 101717107859607) (lf 101717107859607)) (node (lf 16644776150) (lf 1062972119954849848) (lf 16644776150) (lf 16644776150)) (node (lf 1056891) (lf 882798992432857130) (lf 1056891) (lf 1056891))) (node (node (lf 84628054144109948558278664) (lf 963883583041880142) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 1613893) (lf 117653516222508) (lf 1613893) (lf 1613893)) (node (lf 876579) (lf 8707610875103090622472) (lf 876579) (lf 876579)) (node (lf 3375401) (lf 8117540281008563880010) (lf 3375401) (lf 3375401))) (node (node (lf 417827) (lf 9150395787665754980368) (lf 417827) (lf 417827)) (node (lf 50033081294923) (lf 8855337977568157040698) (lf 50033081294923) (lf 50033081294923)) (node (lf 68727060930605) (lf 7231952420594004721684) (lf 68727060930605) (lf 68727060930605)) (lf 3440993))) (node (node (node (lf 13356032135) (lf 10939432984) (lf 13356032135) (lf 13356032135)) (node (lf 16174669969) (lf 927853678659469336) (lf 16174669969) (lf 16174669969)) (node (lf 51133264076821) (lf 1062972116733624328) (lf 51133264076821) (lf 51133264076821)) (node (lf 16577781943) (lf 909817291662245924) (lf 16577781943) (lf 16577781943))) (node (node (lf 1319057) (lf 981883685752750132) (lf 1319057) (lf 1319057)) (node (lf 66524279119897) (lf 8855364982673246896156) (lf 66524279119897) (lf 66524279119897)) (node (lf 120410684874907) (lf 122608834904134) (lf 120410684874907) (lf 120410684874907)) (node (lf 1153058960071049438) (lf 101162049568824) (lf 1153058960071049438) (lf 1153058960071049438))) (node (node (lf 12550627467) (lf 1117024662070427760) (lf 12550627467) (lf 12550627467)) (node (lf 47834057990151) (lf 7527172397661583638574) (lf 47834057990151) (lf 47834057990151)) (node (lf 1597603) (lf 8117396129536604045320) (lf 1597603) (lf 1597603)) (lf 3522863)) (node (node (lf 1368103) (lf 8855355968876922372112) (lf 1368103) (lf 1368103)) (node (lf 8634058124478159274122) (lf 8855365006862502707272) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1135039063399416036) (lf 7748515297854340235284) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3441009)))) (node (node (node (node (lf 1204357) (lf 3359103) (lf 1204357) (lf 1204357)) (node (lf 3825508361) (lf 1080949679992307736) (lf 3825508361) (lf 3825508361)) (node (lf 1062970472097464516) (lf 1117004865827668044) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 7584211053) (lf 7305658340891777351716) (lf 7584211053) (lf 7584211053))) (node (node (lf 5033385995) (lf 107212853379100) (lf 5033385995) (lf 5033385995)) (node (lf 1482805) (lf 1080983764853276696) (lf 1482805) (lf 1482805)) (node (lf 118211661586583) (lf 1004400584578973734) (lf 118211661586583) (lf 118211661586583)) (node (lf 8389615707) (lf 7453313359374526644262) (lf 8389615707) (lf 8389615707))) (node (node (lf 46732801187861) (lf 107214866645050) (lf 46732801187861) (lf 46732801187861)) (node (lf 137451504222362) (lf 981883680853491756) (lf 137451504222362) (lf 137451504222362)) (node (lf 8389369933) (lf 666607515668217864) (lf 8389369933) (lf 8389369933)) (node (lf 3211529) (lf 990899676335603772) (lf 3211529) (lf 3211529))) (node (node (lf 221199) (lf 7600761199080276983824) (lf 221199) (lf 221199)) (node (lf 48933166964805) (lf 7600977391653600460852) (lf 48933166964805) (lf 48933166964805)) (node (lf 16040911047) (lf 8117513223126915891208) (lf 16040911047) (lf 16040911047)) (lf 3178821))) (node (node (node (lf 4630585349) (lf 878301992559493136) (lf 4630585349) (lf 4630585349)) (node (lf 1053937981793255562) (lf 900818886352863256) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 7583948817) (lf 9298239990318203011150) (lf 7583948817) (lf 7583948817)) (node (lf 16577880243) (lf 7969795170742057713700) (lf 16577880243) (lf 16577880243))) (node (node (lf 13758603409) (lf 13086916652) (lf 13758603409) (lf 13758603409)) (node (lf 12416622757) (lf 1116978477548273692) (lf 12416622757) (lf 12416622757)) (node (lf 8120901717) (lf 1004418177570586674) (lf 8120901717) (lf 8120901717)) (node (lf 14020102025499227553884) (lf 990883184466690086) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 14429642899) (lf 1080973874818842696) (lf 14429642899) (lf 14429642899)) (node (lf 516143) (lf 1135017065582231596) (lf 516143) (lf 516143)) (node (lf 1827035) (lf 8117306057544056471560) (lf 1827035) (lf 1827035)) (node (lf 3490077) (lf 891820485338775620) (lf 3490077) (lf 3490077))) (node (node (lf 2214830105) (lf 1134986279256424464) (lf 2214830105) (lf 2214830105)) (node (lf 57730333745161) (lf 9298239976024551850036) (lf 57730333745161) (lf 57730333745161)) (node (lf 7181262891) (lf 8707601874500905631764) (lf 7181262891) (lf 7181262891)) (lf 3424597))) (node (node (node (lf 4764803079) (lf 13086588952) (lf 4764803079) (lf 4764803079)) (node (lf 11142328850567594852366) (lf 918836583665713176) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1089990970954113218) (lf 1004393985495842824) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 138555109966004) (lf 990882084149493796) (lf 138555109966004) (lf 138555109966004))) (node (node (lf 11745239183) (lf 107214061338670) (lf 11745239183) (lf 11745239183)) (node (lf 1107986675685277862) (lf 8855337961075482624028) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 51133398278219) (lf 122610311200828) (lf 51133398278219) (lf 51133398278219)) (node (lf 974959) (lf 8707836073776157229098) (lf 974959) (lf 974959))) (node (node (lf 84628054252200188107194376) (lf 1117005970372755534) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 97926681115941660810297348) (lf 138546787287084) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990885) (lf 7453250292487068925960) (lf 1990885) (lf 1990885)) (node (lf 3244331) (lf 990907373722501202) (lf 3244331) (lf 3244331))) (node (node (lf 1466531) (lf 8855274904083629555728) (lf 1466531) (lf 1466531)) (node (lf 99740291233316286277107722) (lf 1135009369000935482) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 110016382146554406048989228) (lf 7969822183543728963604) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3539297))) (node (node (node (lf 1677860873) (lf 131954482479128) (lf 1677860873) (lf 1677860873)) (node (lf 32439284441139) (lf 1080976068271767576) (lf 32439284441139) (lf 32439284441139)) (node (lf 12544200349672429731860) (lf 122605479100436) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 66527500640313) (lf 945846088681275428) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 5570207763) (lf 1135006073083625524) (lf 5570207763) (lf 5570207763)) (node (lf 16711622839) (lf 1080949679992766492) (lf 16711622839) (lf 16711622839)) (node (lf 8191345281055680184474) (lf 122609103339594) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 8658034801) (lf 8117450199120411656248) (lf 8658034801) (lf 8658034801))) (node (node (lf 1286173) (lf 783705503086870544) (lf 1286173) (lf 1286173)) (node (lf 98531217785703672605851654) (lf 927837186387722286) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7047258181) (lf 891787497708158984) (lf 7047258181) (lf 7047258181)) (lf 3309875)) (node (node (lf 6912663591) (lf 8855364976076177129488) (lf 6912663591) (lf 6912663591)) (node (lf 7315497035) (lf 981894675970031688) (lf 7315497035) (lf 7315497035)) (node (lf 1135039063399366860) (lf 8707745989688981749780) (lf 1135039063399366860) (lf 1135039063399366860)) (lf 3539313)))) (node (node (node (node (lf 1204359) (lf 3539327) (lf 1204359) (lf 1204359)) (node (lf 1333122668064718884) (lf 100059182366744) (lf 1333122668064718884) (lf 1333122668064718884)) (node (lf 131405532717255) (lf 8855419052257054507084) (lf 131405532717255) (lf 131405532717255)) (node (lf 16175194349) (lf 8117315080136474017828) (lf 16175194349) (lf 16175194349))) (node (node (lf 1400971) (lf 1080953531236483100) (lf 1400971) (lf 1400971)) (node (lf 33538661834789) (lf 1135043453861691416) (lf 33538661834789) (lf 33538661834789)) (node (lf 9076798002144061472918) (lf 1004411579695415334) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16980599027) (lf 972868784883204134) (lf 16980599027) (lf 16980599027))) (node (node (lf 99516339626117) (lf 1080966176089964602) (lf 99516339626117) (lf 99516339626117)) (node (lf 68723570860085) (lf 900819985864507436) (lf 68723570860085) (lf 68723570860085)) (node (lf 51132995575837) (lf 8117233999950018412552) (lf 51132995575837) (lf 51132995575837)) (node (lf 3490065) (lf 990902974870536252) (lf 3490065) (lf 3490065))) (node (node (lf 1319067) (lf 9297861653864642740240) (lf 1319067) (lf 1319067)) (node (lf 4899528713) (lf 9150503893848021368884) (lf 4899528713) (lf 4899528713)) (node (lf 15503777959) (lf 990866691792273416) (lf 15503777959) (lf 15503777959)) (lf 3293509))) (node (node (node (lf 1122437) (lf 927831143100301328) (lf 1122437) (lf 1122437)) (node (lf 59926403964965) (lf 963869282075574296) (lf 59926403964965) (lf 59926403964965)) (node (lf 630801) (lf 1135024762163740756) (lf 630801) (lf 630801)) (node (lf 16980582643) (lf 7305739405685070168100) (lf 16980582643) (lf 16980582643))) (node (node (lf 112159850840196) (lf 131952334995500) (lf 112159850840196) (lf 112159850840196)) (node (lf 1499191) (lf 783712102706954268) (lf 1499191) (lf 1499191)) (node (lf 66526426865689) (lf 122607895019576) (lf 66526426865689) (lf 66526426865689)) (node (lf 14020102025498287898684) (lf 7969822195638356869162) (lf 14020102025498287898684) (lf 14020102025498287898684))) (node (node (lf 963870385950048390) (lf 927853684363739212) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 565315) (lf 981896874993221676) (lf 565315) (lf 565315)) (node (lf 1056861) (lf 6567788562548890320904) (lf 1056861) (lf 1056861)) (node (lf 3440927) (lf 8117513256112264724548) (lf 3440927) (lf 3440927))) (node (node (lf 270361) (lf 6862999522521609830416) (lf 270361) (lf 270361)) (node (lf 119310502109321) (lf 7527172402059630149686) (lf 119310502109321) (lf 119310502109321)) (node (lf 15906726059) (lf 8117315071340380995604) (lf 15906726059) (lf 15906726059)) (lf 3490135))) (node (node (node (lf 9597689991) (lf 100066497314840) (lf 9597689991) (lf 9597689991)) (node (lf 16040452267) (lf 1116994970222805016) (lf 16040452267) (lf 16040452267)) (node (lf 8929206034056095482002) (lf 122604673794056) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 7986667575) (lf 7748515306650433257508) (lf 7986667575) (lf 7986667575))) (node (node (lf 11745222791) (lf 1116988376039227438) (lf 11745222791) (lf 11745222791)) (node (lf 1515577) (lf 918820091528314908) (lf 1515577) (lf 1515577)) (node (lf 50033349713947) (lf 1004413780731969604) (lf 50033349713947) (lf 50033349713947)) (node (lf 2105583) (lf 7969822200036403380274) (lf 2105583) (lf 2105583))) (node (node (lf 6107127819) (lf 119857706909780) (lf 6107127819) (lf 6107127819)) (node (lf 125907571875973) (lf 1135026961187029036) (lf 125907571875973) (lf 125907571875973)) (node (lf 1990887) (lf 801715504489578504) (lf 1990887) (lf 1990887)) (node (lf 3440941) (lf 1062968266563846232) (lf 3440941) (lf 3440941))) (node (node (lf 6778363941) (lf 8043681215233716191248) (lf 6778363941) (lf 6778363941)) (node (lf 129207314784459) (lf 7896125307828606435400) (lf 129207314784459) (lf 129207314784459)) (node (lf 139104396091627) (lf 882786895388966932) (lf 139104396091627) (lf 139104396091627)) (lf 3211625))) (node (node (node (lf 79791760533807327459983364) (lf 783715955829489692) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 63225878470707) (lf 963883575726948376) (lf 63225878470707) (lf 63225878470707)) (node (lf 65426781003847) (lf 1004400584444756004) (lf 65426781003847) (lf 65426781003847)) (node (lf 13872496543862660726840) (lf 990882084955062308) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 12013707411) (lf 918841538581725238) (lf 12013707411) (lf 12013707411)) (node (lf 33539064487979) (lf 9150666010240467468316) (lf 33539064487979) (lf 33539064487979)) (node (lf 1810525) (lf 122609640210514) (lf 1810525) (lf 1810525)) (node (lf 17249050865) (lf 7969903268128231079992) (lf 17249050865) (lf 17249050865))) (node (node (lf 10478164998020239958042) (lf 900799095143333904) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 113812943986823) (lf 1116988373153251374) (lf 113812943986823) (lf 113812943986823)) (node (lf 6778560549) (lf 74773770502152) (lf 6778560549) (lf 6778560549)) (lf 3424567)) (node (node (lf 127005875298439) (lf 981863889644453904) (lf 127005875298439) (lf 127005875298439)) (node (lf 6241755205) (lf 9150548940839411433544) (lf 6241755205) (lf 6241755205)) (node (lf 7449731119) (lf 8707809040083765051412) (lf 7449731119) (lf 7449731119)) (lf 3449251))))) (node (node (node (node (node (lf 155653) (lf 3375485) (lf 155653) (lf 155653)) (node (lf 8486322024707295297670) (lf 9150666003643397701648) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 13758980293) (lf 7896134317226884448332) (lf 13758980293) (lf 13758980293)) (node (lf 16040943823) (lf 8707854076080038838292) (lf 16040943823) (lf 16040943823))) (node (node (lf 900799099506311300) (lf 837759151358033948) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 102816485367955) (lf 119852807913496) (lf 102816485367955) (lf 102816485367955)) (node (lf 119311441748167) (lf 1004413778584485924) (lf 119311441748167) (lf 119311441748167)) (node (lf 136905775325369) (lf 765703203097755686) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 14161240211) (lf 1080963977066709046) (lf 14161240211) (lf 14161240211)) (node (lf 102816351084699) (lf 963865983540641836) (lf 102816351084699) (lf 102816351084699)) (node (lf 68725718605909) (lf 1062972122370768988) (lf 68725718605909) (lf 68725718605909)) (node (lf 3162371) (lf 8707836081472738623544) (lf 3162371) (lf 3162371))) (node (node (lf 10805813397) (lf 981863889643962384) (lf 10805813397) (lf 10805813397)) (node (lf 8486466157489772093634) (lf 9150422829054728552500) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1876133) (lf 8117450172732132589576) (lf 1876133) (lf 1876133)) (lf 3391803))) (node (node (node (lf 1597579) (lf 878287698908119056) (lf 1597579) (lf 1597579)) (node (lf 32438747488267) (lf 117653515894808) (lf 32438747488267) (lf 32438747488267)) (node (lf 1071978770998050958) (lf 981897974504915022) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 8255332435) (lf 7231889378995314442276) (lf 8255332435) (lf 8255332435))) (node (node (lf 13624369291) (lf 98966985670700) (lf 13624369291) (lf 13624369291)) (node (lf 31339638464533) (lf 900805692213264412) (lf 31339638464533) (lf 31339638464533)) (node (lf 48934106603545) (lf 122606687420454) (lf 48934106603545) (lf 48934106603545)) (node (lf 16846315707) (lf 882796793409601574) (lf 16846315707) (lf 16846315707))) (node (node (lf 810733704834072708) (lf 927851485340483656) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 68723570810925) (lf 918836583665713196) (lf 68723570810925) (lf 68723570810925)) (node (lf 139103053766813) (lf 6567779555349635563528) (lf 139103053766813) (lf 139103053766813)) (node (lf 3424537) (lf 990910671452045372) (lf 3424537) (lf 3424537))) (node (node (lf 1269903) (lf 918813493921415184) (lf 1269903) (lf 1269903)) (node (lf 4899512329) (lf 1080962874132299828) (lf 4899512329) (lf 4899512329)) (node (lf 7584161865) (lf 6789140490831622602772) (lf 7584161865) (lf 7584161865)) (lf 3162443))) (node (node (node (lf 1351813) (lf 1080953530431176720) (lf 1351813) (lf 1351813)) (node (lf 1351139265865949226) (lf 918834384642424856) (lf 1351139265865949226) (lf 1351139265865949226)) (node (lf 12396716463577138528272) (lf 1135043453861691476) (lf 12396716463577138528272) (lf 12396716463577138528272)) (node (lf 16711983285) (lf 828752498369429540) (lf 16711983285) (lf 16711983285))) (node (node (lf 3154255887) (lf 819750800632234030) (lf 3154255887) (lf 3154255887)) (node (lf 101717107957927) (lf 7527091322972686172188) (lf 101717107957927) (lf 101717107957927)) (node (lf 136903762043081) (lf 1004421476508172344) (lf 136903762043081) (lf 136903762043081)) (node (lf 17249050845) (lf 93465468174378) (lf 17249050845) (lf 17249050845))) (node (node (lf 48929945329673) (lf 1080976073842098252) (lf 48929945329673) (lf 48929945329673)) (node (lf 1630403) (lf 1080977167783411756) (lf 1630403) (lf 1630403)) (node (lf 876647) (lf 7969741112153366380552) (lf 876647) (lf 876647)) (node (lf 3309861) (lf 1062957271447568452) (lf 3309861) (lf 3309861))) (node (node (lf 303139) (lf 7896017190651223769104) (lf 303139) (lf 303139)) (node (lf 118760746303624) (lf 9298276005921082507318) (lf 118760746303624) (lf 118760746303624)) (node (lf 15772246187) (lf 7969795161945964691476) (lf 15772246187) (lf 15772246187)) (lf 3318163))) (node (node (node (lf 13355835527) (lf 112161125400600) (lf 13355835527) (lf 13355835527)) (node (lf 1071952929991475342) (lf 1080973869248479256) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 51132995624981) (lf 1004421473286946824) (lf 51132995624981) (lf 51132995624981)) (node (lf 16577880279) (lf 7748524313849688014884) (lf 16577880279) (lf 16577880279))) (node (node (lf 1224996691971784712) (lf 918833290969448500) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 66524279136281) (lf 9298077833243826683932) (lf 66524279136281) (lf 66524279136281)) (node (lf 121510733439131) (lf 1004418178912763974) (lf 121510733439131) (lf 121510733439131)) (node (lf 2023663) (lf 1062947375842918450) (lf 2023663) (lf 2023663))) (node (node (lf 14698127515) (lf 138551552344148) (lf 14698127515) (lf 14698127515)) (node (lf 1026932878448541828) (lf 810743596075876398) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1925283) (lf 7453313342881852227592) (lf 1925283) (lf 1925283)) (lf 3440943)) (node (node (lf 125355399856260) (lf 918813494458548240) (lf 125355399856260) (lf 125355399856260)) (node (lf 8043708269824413548682) (lf 927851480038883400) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 139104396091597) (lf 990873288056471572) (lf 139104396091597) (lf 139104396091597)) (lf 3342701)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473789) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3825524745) (lf 85767544340504) (lf 3825524745) (lf 3825524745)) (node (lf 14832738501) (lf 963882476215369804) (lf 14832738501) (lf 14832738501)) (node (lf 16040714415) (lf 6789149506826970382372) (lf 16040714415) (lf 16040714415))) (node (node (lf 1138699) (lf 918823944650850332) (lf 1138699) (lf 1138699)) (node (lf 8929043885775664726162) (lf 1080981565829988376) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 119311441649815) (lf 122606553202724) (lf 119311441649815) (lf 119311441649815)) (node (lf 141303956054201) (lf 801732000116785190) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 29139004497941) (lf 918841538850160698) (lf 29139004497941) (lf 29139004497941)) (node (lf 102816283967642) (lf 927840484519739436) (lf 102816283967642) (lf 102816283967642)) (node (lf 6241820749) (lf 6272559592575707807752) (lf 6241820749) (lf 6241820749)) (node (lf 3293443) (lf 909834881834975292) (lf 3293443) (lf 3293443))) (node (node (lf 270363) (lf 702640709660016656) (lf 270363) (lf 270363)) (node (lf 8486466157489704943750) (lf 7896107282434980642868) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7047274535) (lf 909801898499457032) (lf 7047274535) (lf 7047274535)) (lf 3326269))) (node (node (node (lf 1089541) (lf 810737552788455440) (lf 1089541) (lf 1089541)) (node (lf 129204361715851) (lf 95663149137944) (lf 129204361715851) (lf 129204361715851)) (node (lf 647241) (lf 8855419053356566134862) (lf 647241) (lf 647241)) (node (lf 1990867) (lf 6789203550022498926628) (lf 1990867) (lf 1990867))) (node (node (lf 13758603403) (lf 109964249595948) (lf 13758603403) (lf 13758603403)) (node (lf 12416622771) (lf 963856087935975452) (lf 12416622771) (lf 12416622771)) (node (lf 48934106505241) (lf 122607492366386) (lf 48934106505241) (lf 48934106505241)) (node (lf 9298289549712696230074) (lf 8117540261217354580006) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 5838675991) (lf 963880282359513160) (lf 5838675991) (lf 5838675991)) (node (lf 11658900734476825231388) (lf 109956800512044) (lf 11658900734476825231388) (lf 11658900734476825231388)) (node (lf 138553297944732) (lf 7305649318299359805448) (lf 138553297944732) (lf 138553297944732)) (node (lf 3391773) (lf 1062970465587003452) (lf 3391773) (lf 3391773))) (node (node (lf 1826959) (lf 981863889644126224) (lf 1826959) (lf 1826959)) (node (lf 7047159881) (lf 8855419039062914973748) (lf 7047159881) (lf 7047159881)) (node (lf 7315742795) (lf 7969732111551181389844) (lf 7315742795) (lf 7315742795)) (lf 3162451))) (node (node (node (lf 13221798021) (lf 89620666875928) (lf 13221798021) (lf 13221798021)) (node (lf 61026049810447) (lf 1116992771199516696) (lf 61026049810447) (lf 61026049810447)) (node (lf 102158438002440724053245970) (lf 14966128703) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 138555110080692) (lf 909817289648865316) (lf 138555110080692) (lf 138555110080692))) (node (node (lf 5301985295) (lf 900827139535339566) (lf 5301985295) (lf 5301985295)) (node (lf 135802102669479) (lf 7527172387765978988572) (lf 135802102669479) (lf 135802102669479)) (node (lf 136354006221000) (lf 122608834625596) (lf 136354006221000) (lf 136354006221000)) (node (lf 1056887) (lf 8707746001783609655338) (lf 1056887) (lf 1056887))) (node (node (lf 84628054252200188107210772) (lf 981897981551394894) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 97926681115943860034904130) (lf 119852807913516) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 106994141370981130044981282) (lf 6789167505832317108232) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3424553) (lf 990902975675990090) (lf 3424553) (lf 3424553))) (node (node (lf 1351843) (lf 9297969740255699828752) (lf 1351843) (lf 1351843)) (node (lf 50033081278475) (lf 9298059835337991585850) (lf 50033081278475) (lf 50033081278475)) (node (lf 62129722466349) (lf 7305739396888977145876) (lf 62129722466349) (lf 62129722466349)) (lf 3473761))) (node (node (node (lf 7305658333200028598407) (lf 13086916632) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1974417) (lf 112155823800344) (lf 1974417) (lf 1974417)) (node (lf 48933972254741) (lf 1004392886789505044) (lf 48933972254741) (lf 48933972254741)) (node (lf 16577650871) (lf 8707773020082839044132) (lf 16577650871) (lf 16577650871))) (node (node (lf 10805715081) (lf 1080962877555081268) (lf 10805715081) (lf 10805715081)) (node (lf 8120639513) (lf 9298086840443081441308) (lf 8120639513) (lf 8120639513)) (node (lf 138003407855771) (lf 1062972120894373958) (lf 138003407855771) (lf 138003407855771)) (node (lf 8658067577) (lf 1062950674377441336) (lf 8658067577) (lf 8658067577))) (node (node (lf 14698111115) (lf 1135039058432458864) (lf 14698111115) (lf 14698111115)) (node (lf 56630687883271) (lf 900815588623450158) (lf 56630687883271) (lf 56630687883271)) (node (lf 8929278100447367282850) (lf 828737105206640648) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3162419)) (node (node (lf 3691372583) (lf 9298077826646756917264) (lf 3691372583) (lf 3691372583)) (node (lf 1679437) (lf 9150512912042392404040) (lf 1679437) (lf 1679437)) (node (lf 1080994218402152652) (lf 7969876226739257507860) (lf 1080994218402152652) (lf 1080994218402152652)) (lf 3457393)))) (node (node (node (node (lf 1335429) (lf 3383707) (lf 1335429) (lf 1335429)) (node (lf 7046897701) (lf 1116978477548142616) (lf 7046897701) (lf 7046897701)) (node (lf 1695823) (lf 1135019264605585484) (lf 1695823) (lf 1695823)) (node (lf 7584194665) (lf 7453232293481722200100) (lf 7584194665) (lf 7584194665))) (node (node (lf 5033517067) (lf 963877533110681628) (lf 5033517067) (lf 5033517067)) (node (lf 33538930286643) (lf 1135026961187029016) (lf 33538930286643) (lf 33538930286643)) (node (lf 9076798002144061571270) (lf 1004403883113906214) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8389615675) (lf 7969822193439333613606) (lf 8389615675) (lf 8389615675))) (node (node (lf 83418980840614172431630340) (lf 963872585778118714) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1126002723126591642) (lf 1080962874132037676) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 6241755165) (lf 7231790284410349322248) (lf 6241755165) (lf 6241755165)) (node (lf 3375377) (lf 107759119401020) (lf 3375377) (lf 3375377))) (node (node (lf 188431) (lf 702640712344371216) (lf 188431) (lf 188431)) (node (lf 57729259987013) (lf 918833285667848244) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040911015) (lf 8117540244724680163336) (lf 16040911015) (lf 16040911015)) (lf 3195205))) (node (node (node (lf 2483200005) (lf 837759150552727568) (lf 2483200005) (lf 2483200005)) (node (lf 1053944578863022218) (lf 918833285130780696) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 630857) (lf 981902372551442516) (lf 630857) (lf 630857)) (node (lf 16846315731) (lf 801730900605157412) (lf 16846315731) (lf 16846315731))) (node (node (lf 13758603397) (lf 117658683621420) (lf 13758603397) (lf 13758603397)) (node (lf 12416622741) (lf 1134992876326191132) (lf 12416622741) (lf 12416622741)) (node (lf 5973385241) (lf 1004421476105519154) (lf 5973385241) (lf 5973385241)) (node (lf 14020102025499227553852) (lf 1062940778773151782) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 12282159239) (lf 1117002669690388552) (lf 12282159239) (lf 12282159239)) (node (lf 1515681) (lf 927853678659469356) (lf 1515681) (lf 1515681)) (node (lf 1827031) (lf 738665112659066888) (lf 1827031) (lf 1827031)) (node (lf 3522845) (lf 7969903274725300846660) (lf 3522845) (lf 3522845))) (node (node (lf 2214830097) (lf 6641611572038928285712) (lf 2214830097) (lf 2214830097)) (node (lf 119310502125765) (lf 9298276004821570879540) (lf 119310502125765) (lf 119310502125765)) (node (lf 16040960235) (lf 6789149498030877360148) (lf 16040960235) (lf 16040960235)) (lf 3359063))) (node (node (node (lf 4764852231) (lf 95668450738200) (lf 4764852231) (lf 4764852231)) (node (lf 11142328850567594819598) (lf 102260219002904) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 981902380672499858) (lf 1004396184519131144) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 2023543) (lf 90166933291044) (lf 2023543) (lf 2023543))) (node (node (lf 13892722831) (lf 963877534318641198) (lf 13892722831) (lf 13892722831)) (node (lf 1107986675685277846) (lf 9150485866255372320796) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 67626206978131) (lf 6979838012) (lf 67626206978131) (lf 67626206978131)) (node (lf 14093889000144529899582) (lf 8707854088174666743850) (lf 14093889000144529899582) (lf 14093889000144529899582))) (node (node (lf 1269787) (lf 1135020368882270286) (lf 1269787) (lf 1269787)) (node (lf 97926681115943859833552900) (lf 1080981565829988396) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1876163) (lf 765686710423339016) (lf 1876163) (lf 1876163)) (node (lf 3260715) (lf 1062964968028962898) (lf 3260715) (lf 3260715))) (node (node (lf 1351717) (lf 7527172381168909221904) (lf 1351717) (lf 1351717)) (node (lf 120410416455883) (lf 9298276008120105762874) (lf 120410416455883) (lf 120410416455883)) (node (lf 110016824881924623630434348) (lf 8117396136133673811988) (lf 110016824881924623630434348) (lf 110016824881924623630434348)) (lf 3162467))) (node (node (node (lf 40133852274697) (lf 136352529055768) (lf 40133852274697) (lf 40133852274697)) (node (lf 32439150206995) (lf 1117004865827602456) (lf 32439150206995) (lf 32439150206995)) (node (lf 12544200349672429617172) (lf 1004411578487455764) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 13872528070710259417176) (lf 8117540260117842952228) (lf 13872528070710259417176) (lf 13872528070710259417176))) (node (node (lf 5570453523) (lf 837769597188259894) (lf 5570453523) (lf 5570453523)) (node (lf 16711622837) (lf 1134992876326518812) (lf 16711622837) (lf 16711622837)) (node (lf 9224371956933029675162) (lf 1062972121162809418) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1056889) (lf 882806689014251576) (lf 1056889) (lf 1056889))) (node (node (lf 51131384569877) (lf 810727101253746704) (lf 51131384569877) (lf 51131384569877)) (node (lf 98531217821732469624815622) (lf 963865983540953134) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7047258149) (lf 909801896486076424) (lf 7047258149) (lf 7047258149)) (lf 3375413)) (node (node (lf 88859811120685952352403462) (lf 9150512881256066826256) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 51132458688581) (lf 1080973869248577608) (lf 51132458688581) (lf 51132458688581)) (node (lf 1957999) (lf 7969903248337021779988) (lf 1957999) (lf 1957999)) (lf 3252619)))) (node (node (node (node (lf 1335431) (lf 10939293740) (lf 1335431) (lf 1335431)) (node (lf 1400875) (lf 109955994976280) (lf 1400875) (lf 1400875)) (node (lf 131405532717199) (lf 9298140910026889052236) (lf 131405532717199) (lf 131405532717199)) (node (lf 17248952557) (lf 747687705076613156) (lf 17248952557) (lf 17248952557))) (node (node (lf 1663115) (lf 1080971123422527516) (lf 1663115) (lf 1663115)) (node (lf 33538661834773) (lf 783712100156801052) (lf 33538661834773) (lf 33538661834773)) (node (lf 9076798001593970114710) (lf 1004413778718703654) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980599019) (lf 990883183661121574) (lf 16980599019) (lf 16980599019))) (node (node (lf 810733704834072708) (lf 1116994973108994106) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 33539064438813) (lf 918834384642424876) (lf 33539064438813) (lf 33539064438813)) (node (lf 68725718556701) (lf 666607518621007880) (lf 68725718556701) (lf 68725718556701)) (node (lf 3178773) (lf 111057654333500) (lf 3178773) (lf 3178773))) (node (node (lf 1319063) (lf 810727101253910544) (lf 1319063) (lf 1319063)) (node (lf 57730333745223) (lf 8855364995867386429492) (lf 57730333745223) (lf 57730333745223)) (node (lf 1108016365720617126) (lf 1062924286098735112) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3342661))) (node (node (node (lf 10000343173) (lf 927848735286345744) (lf 10000343173) (lf 10000343173)) (node (lf 59927477723179) (lf 981883680853491736) (lf 59927477723179) (lf 59927477723179)) (node (lf 925769) (lf 1080983764853276756) (lf 925769) (lf 925769)) (node (lf 16712097973) (lf 7453313358275015016484) (lf 16712097973) (lf 16712097973))) (node (node (lf 112160656195722) (lf 136350381572140) (lf 112160656195722) (lf 112160656195722)) (node (lf 93694038668630720082395158) (lf 7527082315773431414812) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 8120901705) (lf 1004410481391730744) (lf 8120901705) (lf 8120901705)) (node (lf 16980599021) (lf 8707691958588081111082) (lf 16980599021) (lf 16980599021))) (node (node (lf 13745439023113) (lf 927853686511222860) (lf 13745439023113) (lf 13745439023113)) (node (lf 581699) (lf 1080976068271767596) (lf 581699) (lf 581699)) (node (lf 1585337443753328672) (lf 6789149491433807593480) (lf 1585337443753328672) (lf 1585337443753328672)) (node (lf 3490079) (lf 8707809066472044118084) (lf 3490079) (lf 3490079))) (node (node (lf 270353) (lf 7379508356586416799760) (lf 270353) (lf 270353)) (node (lf 118760746303684) (lf 8855337975369133785142) (lf 118760746303684) (lf 118760746303684)) (node (lf 16040943819) (lf 747678908983590932) (lf 16040943819) (lf 16040943819)) (lf 3359067))) (node (node (node (lf 10134560903) (lf 102265520603160) (lf 10134560903) (lf 10134560903)) (node (lf 11745419407) (lf 918844280247222296) (lf 11745419407) (lf 11745419407)) (node (lf 51133264076883) (lf 1004410478170505224) (lf 51133264076883) (lf 51133264076883)) (node (lf 16712130803) (lf 7969876235535350530084) (lf 16712130803) (lf 16712130803))) (node (node (lf 13892706439) (lf 1135002774548742190) (lf 13892706439) (lf 13892706439)) (node (lf 3825655861) (lf 7896125283639350624284) (lf 3825655861) (lf 3825655861)) (node (lf 12765696388745191374922) (lf 1004418178778546244) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 2105567) (lf 972875381952970802) (lf 2105567) (lf 2105567))) (node (node (lf 6107389979) (lf 119859854393428) (lf 6107389979) (lf 6107389979)) (node (lf 1026932878649893058) (lf 1117024657037197356) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1892547) (lf 7231925392399170682888) (lf 1892547) (lf 1892547)) (lf 3457325)) (node (node (lf 3557072901) (lf 8855337954478412857360) (lf 3557072901) (lf 3557072901)) (node (lf 120410282221707) (lf 8043699260418551283784) (lf 120410282221707) (lf 120410282221707)) (node (lf 132507057873101) (lf 891794094777925652) (lf 132507057873101) (lf 132507057873101)) (lf 3178861))) (node (node (node (lf 110510650499207) (lf 878297595318222876) (lf 110510650499207) (lf 110510650499207)) (node (lf 92487031301390908245950482) (lf 1080977167783411736) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 12618104419557713788998) (lf 1004403882979688484) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 113643749955258445145505848) (lf 8707854084876131860516) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 14161191059) (lf 927848737836482614) (lf 14161191059) (lf 14161191059)) (node (lf 67624059232299) (lf 9298239962830412316700) (lf 67624059232299) (lf 67624059232299)) (node (lf 6241869909) (lf 1004423677678944344) (lf 6241869909) (lf 6241869909)) (node (lf 2105597) (lf 909828286778523704) (lf 2105597) (lf 2105597))) (node (node (lf 10478164998020038606868) (lf 918813493921251344) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 127008023060679) (lf 1135002771931168814) (lf 127008023060679) (lf 127008023060679)) (node (lf 1941733) (lf 1062924286098374664) (lf 1941733) (lf 1941733)) (lf 3473719)) (node (node (lf 819750800901554310) (lf 1080943082922999824) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 7315497029) (lf 8855419050058031251528) (lf 7315497029) (lf 7315497029)) (node (lf 16175194347) (lf 8117540251321749930004) (lf 16175194347) (lf 16175194347)) (lf 3506553))))) (node (node (node (node (node (lf 286725) (lf 3391869) (lf 286725) (lf 286725)) (node (lf 3825524773) (lf 9298239956233342550032) (lf 3825524773) (lf 3825524773)) (node (lf 130306960629963) (lf 8855365009061525962828) (lf 130306960629963) (lf 130306960629963)) (node (lf 16040943791) (lf 1062930883168501780) (lf 16040943791) (lf 16040943791))) (node (node (lf 109960357789828) (lf 878304192388087836) (lf 109960357789828) (lf 109960357789828)) (node (lf 133603213615283) (lf 131948912214040) (lf 133603213615283) (lf 133603213615283)) (node (lf 135804250415315) (lf 1004418176631062564) (lf 135804250415315) (lf 135804250415315)) (node (lf 17249018073) (lf 8707628905994274553894) (lf 17249018073) (lf 17249018073))) (node (node (lf 14161436819) (lf 1080971125167358006) (lf 14161436819) (lf 14161436819)) (node (lf 138001260109995) (lf 1080959575597105196) (lf 138001260109995) (lf 138001260109995)) (node (lf 51133398294557) (lf 129757338239080) (lf 51133398294557) (lf 51133398294557)) (node (lf 3187075) (lf 990893080071340088) (lf 3187075) (lf 3187075))) (node (node (lf 14832378013) (lf 1080943082922508304) (lf 14832378013) (lf 14832378013)) (node (lf 7896134315035445444742) (lf 7527172400960118521908) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 15369543845) (lf 882780300735184904) (lf 15369543845) (lf 15369543845)) (lf 3440955))) (node (node (node (lf 1335443) (lf 89619861700624) (lf 1335443) (lf 1335443)) (node (lf 58827831894059) (lf 131948911886360) (lf 58827831894059) (lf 58827831894059)) (node (lf 1071978770998018190) (lf 1080977167783460942) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 7718199347) (lf 7969759141945038684196) (lf 7718199347) (lf 7718199347))) (node (node (lf 13624500363) (lf 100066497314860) (lf 13624500363) (lf 13624500363)) (node (lf 33538661720085) (lf 918820090991181852) (lf 33538661720085) (lf 33538661720085)) (node (lf 5973401673) (lf 1062972118746890278) (lf 5973401673) (lf 5973401673)) (node (lf 16846250203) (lf 891803992664358950) (lf 16846250203) (lf 16846250203))) (node (node (lf 98966516703364) (lf 927851487487967304) (lf 98966516703364) (lf 98966516703364)) (node (lf 68723570810909) (lf 1080966172666970156) (lf 68723570810909) (lf 68723570810909)) (node (lf 139103053652125) (lf 6789140484234552836104) (lf 139103053652125) (lf 139103053652125)) (node (lf 3473689) (lf 118754235842620) (lf 3473689) (lf 3473689))) (node (node (lf 1826971) (lf 927820693310373904) (lf 1826971) (lf 1826971)) (node (lf 57730333745221) (lf 1116991671688134708) (lf 57730333745221) (lf 57730333745221)) (node (lf 8121032777) (lf 738671706776043540) (lf 8121032777) (lf 8121032777)) (lf 3195211))) (node (node (node (lf 1613957) (lf 1080971122617221136) (lf 1613957) (lf 1613957)) (node (lf 1351139265865949220) (lf 100061195714584) (lf 1351139265865949220) (lf 1351139265865949220)) (node (lf 1728595) (lf 9150666042126304673878) (lf 1728595) (lf 1728595)) (node (lf 16980418741) (lf 8707691955289546227748) (lf 16980418741) (lf 16980418741))) (node (node (lf 5301739535) (lf 878301994572759086) (lf 5301739535) (lf 5301739535)) (node (lf 101717107957911) (lf 7379535384781250838556) (lf 101717107957911) (lf 101717107957911)) (node (lf 136354006221000) (lf 1004423675531460664) (lf 136354006221000) (lf 136354006221000)) (node (lf 16980484317) (lf 1062942977796046890) (lf 16980484317) (lf 16980484317))) (node (node (lf 48932092846101) (lf 113255335444515) (lf 48932092846101) (lf 48932092846101)) (node (lf 1663171) (lf 1117005965339246636) (lf 1663171) (lf 1663171)) (node (lf 942183) (lf 8117315064743311228936) (lf 942183) (lf 942183)) (node (lf 3326245) (lf 8117540278809540624454) (lf 3326245) (lf 3326245))) (node (node (lf 319523) (lf 8043591143241168617488) (lf 319523) (lf 319523)) (node (lf 118760746287240) (lf 7527172404258653405242) (lf 118760746287240) (lf 118760746287240)) (node (lf 1941613) (lf 801722104512135188) (lf 1941613) (lf 1941613)) (lf 3375457))) (node (node (node (lf 11208417415) (lf 112163272884248) (lf 11208417415) (lf 11208417415)) (node (lf 1433745) (lf 1117002666804314136) (lf 1433745) (lf 1433745)) (node (lf 46734814781461) (lf 1004423672310235144) (lf 46734814781461) (lf 46734814781461)) (node (lf 16577880247) (lf 7969903257133114802212) (lf 16577880247) (lf 16577880247))) (node (node (lf 1187983) (lf 927848737702264884) (lf 1187983) (lf 1187983)) (node (lf 3825639449) (lf 927827290783072284) (lf 3825639449) (lf 3825639449)) (node (lf 138003542139083) (lf 1004421477447696454) (lf 138003542139083) (lf 138003542139083)) (node (lf 2023647) (lf 972878680487854136) (lf 2023647) (lf 2023647))) (node (node (lf 12550627475) (lf 1080981571400237142) (lf 12550627475) (lf 12550627475)) (node (lf 1630279) (lf 9150395804158429397038) (lf 1630279) (lf 1630279)) (node (lf 1990851) (lf 7748461248061741924360) (lf 1990851) (lf 1990851)) (lf 3457327)) (node (node (lf 1026919682161262724) (lf 7896125277042280857616) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 8634004080183119200394) (lf 7896134315027861192776) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 139104127590605) (lf 81370840268820) (lf 139104127590605) (lf 139104127590605)) (lf 3375473)))) (node (node (node (node (lf 1106053) (lf 3506557) (lf 1106053) (lf 1106053)) (node (lf 7046897703) (lf 963856087935844376) (lf 7046897703) (lf 7046897703)) (node (lf 15906480325) (lf 981896874993287244) (lf 15906480325) (lf 15906480325)) (node (lf 8855513644349823500462) (lf 747687702123823140) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 2885804043) (lf 927848736091652124) (lf 2885804043) (lf 2885804043)) (node (lf 8929061900174174208146) (lf 1117010363385823256) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 135804250415255) (lf 1062972118612672548) (lf 135804250415255) (lf 135804250415255)) (node (lf 1153058410315055288) (lf 828753594928267302) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 46731190542357) (lf 927843788759089210) (lf 46731190542357) (lf 46731190542357)) (node (lf 137451504287914) (lf 98961684070444) (lf 137451504287914) (lf 137451504287914)) (node (lf 8389369941) (lf 6567707497755597504520) (lf 8389369941) (lf 8389369941)) (node (lf 3318163) (lf 945863679390810172) (lf 3318163) (lf 3318163))) (node (node (lf 270359) (lf 6641530507245635469328) (lf 270359) (lf 270359)) (node (lf 1646665) (lf 8855337974269622157364) (lf 1646665) (lf 1646665)) (node (lf 7449927751) (lf 8707773004689676255240) (lf 7449927751) (lf 7449927751)) (lf 3350935))) (node (node (node (lf 1409359877) (lf 878300893047848976) (lf 1409359877) (lf 1409359877)) (node (lf 837765199679471754) (lf 1080959575597105176) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 925775) (lf 9298140911126400680014) (lf 925775) (lf 925775)) (node (lf 1990835) (lf 801730897652367396) (lf 1990835) (lf 1990835))) (node (node (lf 10537279621) (lf 112161125400620) (lf 10537279621) (lf 10537279621)) (node (lf 12148170917) (lf 981870486713892892) (lf 12148170917) (lf 12148170917)) (node (lf 66526426882073) (lf 1004411580500721714) (lf 66526426882073) (lf 66526426882073)) (node (lf 2072701) (lf 972868785957175334) (lf 2072701) (lf 2072701))) (node (node (lf 5838921751) (lf 963880284506996808) (lf 5838921751) (lf 5838921751)) (node (lf 516155) (lf 1080973869248479276) (lf 516155) (lf 516155)) (node (lf 1135028616763637916) (lf 7453223270889304653832) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 3440925) (lf 129749620686908) (lf 3440925) (lf 3440925))) (node (node (lf 999887088542466190) (lf 1080943082922672144) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 5973286921) (lf 9150566944242804670516) (lf 5973286921) (lf 5973286921)) (node (lf 7315742763) (lf 8117306064141126238228) (lf 7315742763) (lf 7315742763)) (lf 3277139))) (node (node (node (lf 1105927) (lf 107212852920344) (lf 1105927) (lf 1105927)) (node (lf 11142112669538808283150) (lf 1135007169977434136) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 102158438020455122562727954) (lf 1004384089891045384) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 136355684057268) (lf 945846087204700196) (lf 136355684057268) (lf 136355684057268))) (node (node (lf 9731956875) (lf 927848737299611694) (lf 9731956875) (lf 9731956875)) (node (lf 100617327796375) (lf 7600959364060951412764) (lf 100617327796375) (lf 100617327796375)) (node (lf 16644776136) (lf 122609103093820) (lf 16644776136) (lf 16644776136)) (node (lf 1007735) (lf 8707773023381373927466) (lf 1007735) (lf 1007735))) (node (node (lf 84628054252196339615170568) (lf 1080977171206242382) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 97926090784102505085681668) (lf 131948912214060) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1892581) (lf 765686707470549000) (lf 1892581) (lf 1892581)) (node (lf 3522857) (lf 8117540285406610391122) (lf 3522857) (lf 3522857))) (node (node (lf 1368227) (lf 7600896307069098344464) (lf 1368227) (lf 1368227)) (node (lf 99740291233317385855918146) (lf 918836584202731578) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 68726792233005) (lf 7453313349478921994260) (lf 68726792233005) (lf 68726792233005)) (lf 3490145))) (node (node (node (lf 1122313) (lf 117658683621400) (lf 1122313) (lf 1122313)) (node (lf 16107552912) (lf 963882476215304216) (lf 16107552912) (lf 16107552912)) (node (lf 51132995510293) (lf 1004393986301149204) (lf 51132995510293) (lf 51132995510293)) (node (lf 9150697582724241866934) (lf 7969939285930133831716) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1204243) (lf 1116991674574110772) (lf 1204243) (lf 1204243)) (node (lf 12416639157) (lf 963856087936303132) (lf 12416639157) (lf 12416639157)) (node (lf 138003407790235) (lf 1004421477716131914) (lf 138003407790235) (lf 138003407790235)) (node (lf 8658067569) (lf 7305793459875714990136) (lf 8658067569) (lf 8658067569))) (node (node (lf 14698373275) (lf 702640708586242064) (lf 14698373275) (lf 14698373275)) (node (lf 98531217821735768226848834) (lf 8855337970971087274030) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1876069) (lf 8707691939896383438856) (lf 1876069) (lf 1876069)) (lf 3227955)) (node (node (lf 6912598055) (lf 927820693713305616) (lf 6912598055) (lf 6912598055)) (node (lf 5167996997) (lf 9298086864632337252424) (lf 5167996997) (lf 5167996997)) (node (lf 1135039063399416012) (lf 8117450179329202356244) (lf 1135039063399416012) (lf 1135039063399416012)) (lf 3482023)))) (node (node (node (node (lf 1597573) (lf 3441023) (lf 1597573) (lf 1597573)) (node (lf 7046733833) (lf 1134992876326060056) (lf 7046733833) (lf 7046733833)) (node (lf 5302214727) (lf 8855401037858544992332) (lf 5302214727) (lf 5302214727)) (node (lf 8657969261) (lf 7748380198661611896868) (lf 8657969261) (lf 8657969261))) (node (node (lf 1171595) (lf 981874339434151964) (lf 1171595) (lf 1171595)) (node (lf 31339638579237) (lf 1117024657037197336) (lf 31339638579237) (lf 31339638579237)) (node (lf 8191327264458147414166) (lf 122606687060006) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8255266907) (lf 828753597881057318) (lf 8255266907) (lf 8255266907))) (node (node (lf 83418980840616371454885892) (lf 963877535123947578) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 33539064504365) (lf 1116991671687872556) (lf 33539064504365) (lf 33539064504365)) (node (lf 8389369885) (lf 7748299118475156291592) (lf 8389369885) (lf 8389369885)) (node (lf 3440913) (lf 1062957271447273532) (lf 3440913) (lf 3440913))) (node (node (lf 516111) (lf 8043483056850111528976) (lf 516111) (lf 516111)) (node (lf 40136939708425) (lf 8043699249423435006004) (lf 40136939708425) (lf 40136939708425)) (node (lf 16577781959) (lf 972852293282758664) (lf 16577781959) (lf 16577781959)) (lf 3227973))) (node (node (node (lf 4630683653) (lf 900827137522073616) (lf 4630683653) (lf 4630683653)) (node (lf 8633913991695749628042) (lf 927840484519739416) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 7583932489) (lf 1080981565829988436) (lf 7583932489) (lf 7583932489)) (node (lf 16846315699) (lf 828752495416639524) (lf 16846315699) (lf 16846315699))) (node (node (lf 85771571773572) (lf 119857706909740) (lf 85771571773572) (lf 85771571773572)) (node (lf 12148056213) (lf 7527055294175667142684) (lf 12148056213) (lf 12148056213)) (node (lf 66526426865737) (lf 1004423675128807474) (lf 66526426865737) (lf 66526426865737)) (node (lf 14020102025499227422780) (lf 828755793951522858) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 14429642887) (lf 1117002671837872200) (lf 14429642887) (lf 14429642887)) (node (lf 2105529) (lf 112155823800364) (lf 2105529) (lf 2105529)) (node (lf 1827023) (lf 8707601867903835865096) (lf 1827023) (lf 1827023)) (node (lf 3359007) (lf 909834883848290372) (lf 3359007) (lf 3359007))) (node (node (lf 270365) (lf 783705505637187600) (lf 270365) (lf 270365)) (node (lf 110514274869385) (lf 7379535399074901999670) (lf 110514274869385) (lf 110514274869385)) (node (lf 16846266603) (lf 747678906030800916) (lf 16846266603) (lf 16846266603)) (lf 3408215))) (node (node (node (lf 4764917767) (lf 107214061027352) (lf 4764917767) (lf 4764917767)) (node (lf 11745452199) (lf 963872580610506776) (lf 11745452199) (lf 11745452199)) (node (lf 1089988771729391762) (lf 1004400582565707784) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 8121147479) (lf 1062939679261163556) (lf 8121147479) (lf 8121147479))) (node (node (lf 11745222795) (lf 1080959579020197934) (lf 11745222795) (lf 11745222795)) (node (lf 1107986675685179542) (lf 9298059818845317169180) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 51133398278171) (lf 14966128700) (lf 51133398278171) (lf 51133398278171)) (node (lf 2105595) (lf 1062942977796407338) (lf 2105595) (lf 2105595))) (node (node (lf 3959660571) (lf 117653516222499) (lf 3959660571) (lf 3959660571)) (node (lf 125907840344261) (lf 1117010363385823276) (lf 125907840344261) (lf 125907840344261)) (node (lf 1876131) (lf 8707628889501600137224) (lf 1876131) (lf 1876131)) (node (lf 3375405) (lf 990910672257384536) (lf 3375405) (lf 3375405))) (node (node (lf 3557138469) (lf 7600959357463881646096) (lf 3557138469) (lf 3557138469)) (node (lf 129206509478091) (lf 7600977402648716738632) (lf 129206509478091) (lf 129206509478091)) (node (lf 110016824868412175078228012) (lf 828743702276407316) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (lf 3309923))) (node (node (node (lf 4899086345) (lf 138549404860440) (lf 4899086345) (lf 4899086345)) (node (lf 63225878454323) (lf 1135019264605519896) (lf 63225878454323) (lf 63225878454323)) (node (lf 1761367) (lf 122605479460884) (lf 1761367) (lf 1761367)) (node (lf 13872528070710259417144) (lf 972867686445547556) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 10134659219) (lf 878304194132918326) (lf 10134659219) (lf 10134659219)) (node (lf 136351858475188) (lf 8855419025868775440412) (lf 136351858475188) (lf 136351858475188)) (node (lf 9224371956933029609626) (lf 1004421478253002834) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1056881) (lf 8707746009480191049784) (lf 1056881) (lf 1056881))) (node (node (lf 10478164982626875818004) (lf 819734300642705424) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 118211393167559) (lf 981880382318870574) (lf 118211393167559) (lf 118211393167559)) (node (lf 7315693637) (lf 972852292208787464) (lf 7315693637) (lf 7315693637)) (lf 3359031)) (node (node (lf 100617059360903) (lf 9298086833846011674640) (lf 100617059360903) (lf 100617059360903)) (node (lf 59928551710789) (lf 1117002666804412488) (lf 59928551710789) (lf 59928551710789)) (node (lf 7584211023) (lf 7969939277134040809492) (lf 7584211023) (lf 7584211023)) (lf 3375481)))) (node (node (node (node (lf 1597575) (lf 95668450910254) (lf 1597575) (lf 1597575)) (node (lf 32438747504683) (lf 112155286667288) (lf 32438747504683) (lf 32438747504683)) (node (lf 131405532684431) (lf 9150666036628746534988) (lf 131405532684431) (lf 131405532684431)) (node (lf 140753663541484) (lf 8707610890496253411364) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 11476787339) (lf 1116982328255512604) (lf 11476787339) (lf 11476787339)) (node (lf 29140480991253) (lf 810733698323677212) (lf 29140480991253) (lf 29140480991253)) (node (lf 1777753) (lf 1004418176765280294) (lf 1777753) (lf 1777753)) (node (lf 16980599003) (lf 91266444918822) (lf 16980599003) (lf 16980599003))) (node (node (lf 85771907383428) (lf 1135009371618508858) (lf 85771907383428) (lf 85771907383428)) (node (lf 68723570860077) (lf 1080963973643681836) (lf 68723570860077) (lf 68723570860077)) (node (lf 68725718491165) (lf 8707529810309797806088) (lf 68725718491165) (lf 68725718491165)) (node (lf 3293461) (lf 972892974139195452) (lf 3293461) (lf 3293461))) (node (node (lf 1319055) (lf 819734300642869264) (lf 1319055) (lf 1319055)) (node (lf 57729259986953) (lf 9150512901047276126260) (lf 57729259986953) (lf 57729259986953)) (node (lf 7584161895) (lf 6125057704176870785044) (lf 7584161895) (lf 7584161895)) (lf 3162439))) (node (node (node (lf 11074084997) (lf 107212048072720) (lf 11074084997) (lf 11074084997)) (node (lf 59927477723173) (lf 1080962874132037656) (lf 59927477723173) (lf 59927477723173)) (node (lf 598033) (lf 1135026961187029076) (lf 598033) (lf 598033)) (node (lf 16980533429) (lf 7748461263454904713252) (lf 16980533429) (lf 16980533429))) (node (node (lf 112160656146564) (lf 136352529055788) (lf 112160656146564) (lf 112160656146564)) (node (lf 93696104730989123407855654) (lf 810733700471226396) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 5973286937) (lf 1004411580903374904) (lf 5973286937) (lf 5973286937)) (node (lf 16980599005) (lf 882798990016872490) (lf 16980599005) (lf 16980599005))) (node (node (lf 48929945346069) (lf 112161125466188) (lf 48929945346069) (lf 48929945346069)) (node (lf 614467) (lf 1117004865827602476) (lf 614467) (lf 614467)) (node (lf 843877) (lf 747672308961034248) (lf 843877) (lf 843877)) (node (lf 3522847) (lf 8117540277710028996676) (lf 3522847) (lf 3522847))) (node (node (lf 10805813393) (lf 7527082309176361648144) (lf 10805813393) (lf 10805813393)) (node (lf 972888033719779464) (lf 918834385179476022) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 16040943787) (lf 6789167512429386874900) (lf 16040943787) (lf 16040943787)) (lf 3391835))) (node (node (node (lf 11208302727) (lf 107214866432024) (lf 11208302727) (lf 11208302727)) (node (lf 16040452263) (lf 927851479636181016) (lf 16040452263) (lf 16040452263)) (node (lf 48933972369477) (lf 1004411577682149384) (lf 48933972369477) (lf 48933972369477)) (node (lf 16712130791) (lf 8117450188125295378468) (lf 16712130791) (lf 16712130791))) (node (node (lf 13892968591) (lf 819754099167117364) (lf 13892968591) (lf 13892968591)) (node (lf 31339772813337) (lf 8043699236229295472668) (lf 31339772813337) (lf 31339772813337)) (node (lf 12765696388745191374874) (lf 1004421477313478724) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 2056439) (lf 990889780730888242) (lf 2056439) (lf 2056439))) (node (node (lf 10537361555) (lf 131952334995540) (lf 10537361555) (lf 10537361555)) (node (lf 918844288368394372) (lf 1135039055815114796) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1892515) (lf 801715507442368520) (lf 1892515) (lf 1892515)) (lf 3522861)) (node (node (lf 6778429477) (lf 9150485859658302554128) (lf 6778429477) (lf 6778429477)) (node (lf 129207314800843) (lf 8855355999663247949896) (lf 129207314800843) (lf 129207314800843)) (node (lf 139104127639757) (lf 909808493555843092) (lf 139104127639757) (lf 139104127639757)) (lf 3195245))) (node (node (node (lf 110510650499205) (lf 810737553593761820) (lf 110510650499205) (lf 110510650499205)) (node (lf 92487031319405306755432466) (lf 1117005965339246616) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 12617969311018801217558) (lf 122606552842276) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 13872528070709319761976) (lf 1062939679261524004) (lf 13872528070709319761976) (lf 13872528070709319761976))) (node (node (lf 12013723795) (lf 107214598209590) (lf 12013723795) (lf 12013723795)) (node (lf 67623924949035) (lf 9298275991627431346204) (lf 67623924949035) (lf 67623924949035)) (node (lf 6241869901) (lf 122610042863704) (lf 6241869901) (lf 6241869901)) (node (lf 17249018097) (lf 945857083797553208) (lf 17249018097) (lf 17249018097))) (node (node (lf 10478164998020239958036) (lf 927820693310210064) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 118210990497927) (lf 9150666020136072118318) (lf 118210990497927) (lf 118210990497927)) (node (lf 15906676933) (lf 7305793433487435923464) (lf 15906676933) (lf 15906676933)) (lf 3506487)) (node (node (lf 1035927981531652258) (lf 1134986279256752144) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 7315628109) (lf 9150666034429723279432) (lf 7315628109) (lf 7315628109)) (node (lf 16175194343) (lf 972858890352525332) (lf 16175194343) (lf 16175194343)) (lf 3539321))))) (node (node (node (node (node (lf 90119) (lf 3416479) (lf 90119) (lf 90119)) (node (lf 2617548809) (lf 85764859985944) (lf 2617548809) (lf 2617548809)) (node (lf 14832738507) (lf 9150512914241415659596) (lf 14832738507) (lf 14832738507)) (node (lf 16040911055) (lf 6272640672762163413028) (lf 16040911055) (lf 16040911055))) (node (node (lf 109960827576454) (lf 900809546141335580) (lf 109960827576454) (lf 109960827576454)) (node (lf 6863008549520194945170) (lf 136347495596056) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 119311441748119) (lf 1004421475165995044) (lf 119311441748119) (lf 119311441748119)) (node (lf 17249018041) (lf 801731997163995174) (lf 17249018041) (lf 17249018041))) (node (node (lf 7748434236364146507923) (lf 1135007172595253302) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 138001260109979) (lf 900818886352863276) (lf 138001260109979) (lf 138001260109979)) (node (lf 68725718605901) (lf 6051198663690790535176) (lf 68725718605901) (lf 68725718605901)) (node (lf 3219847) (lf 8707854095871248138296) (lf 3219847) (lf 3219847))) (node (node (lf 14832345237) (lf 1116971880478343184) (lf 14832345237) (lf 14832345237)) (node (lf 8486430125394151096454) (lf 7600959377255090946100) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1892455) (lf 7969885227341442498568) (lf 1892455) (lf 1892455)) (lf 3473723))) (node (node (node (lf 1597587) (lf 783715955024183312) (lf 1597587) (lf 1597587)) (node (lf 90068884478223274941366282) (lf 136347495268376) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8781650092016033906830) (lf 1135020364117213262) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 2023667) (lf 8117333094534983532580) (lf 2023667) (lf 2023667))) (node (node (lf 10537279627) (lf 102265520603180) (lf 10537279627) (lf 10537279627)) (node (lf 11363464596172608782372) (lf 927827290380140572) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 8120901719) (lf 122606955855914) (lf 8120901719) (lf 8120901719)) (node (lf 16846250171) (lf 909818391173873702) (lf 16846250171) (lf 16846250171))) (node (node (lf 1237015) (lf 109962102210632) (lf 1237015) (lf 1237015)) (node (lf 68723570745373) (lf 918844280247222316) (lf 68723570745373) (lf 68723570745373)) (node (lf 138553297944780) (lf 738665109706276872) (lf 138553297944780) (lf 138553297944780)) (node (lf 3490073) (lf 1062968266563715132) (lf 3490073) (lf 3490073))) (node (node (lf 1237135) (lf 79170474704912) (lf 1237135) (lf 1237135)) (node (lf 48933166948361) (lf 8855401024664405458996) (lf 48933166948361) (lf 48933166948361)) (node (lf 108807751488355205487820872) (lf 7231862348601457147924) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3244363))) (node (node (node (lf 11074183301) (lf 1116999919636250640) (lf 11074183301) (lf 11074183301)) (node (lf 1433647) (lf 963870381587218456) (lf 1433647) (lf 1433647)) (node (lf 50033618231379) (lf 9298276023513268551766) (lf 50033618231379) (lf 50033618231379)) (node (lf 138555110080740) (lf 882795691481989156) (lf 138555110080740) (lf 138555110080740))) (node (node (lf 5301723147) (lf 837765199141748782) (lf 5301723147) (lf 5301723147)) (node (lf 135802102669491) (lf 7600896313666168111132) (lf 135802102669491) (lf 135802102669491)) (node (lf 14564376776) (lf 122607895380024) (lf 14564376776) (lf 14564376776)) (node (lf 1153060609606910172) (lf 7969876238833885413418) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 48932092846089) (lf 113262784577614) (lf 48932092846089) (lf 48932092846089)) (node (lf 1728707) (lf 1135020364117164076) (lf 1728707) (lf 1728707)) (node (lf 942187) (lf 747672311913824264) (lf 942187) (lf 942187)) (node (lf 3162407) (lf 972886378143219782) (lf 3162407) (lf 3162407))) (node (node (lf 352291) (lf 8855247882485865283600) (lf 352291) (lf 352291)) (node (lf 1663051) (lf 7600959380553625829434) (lf 1663051) (lf 1663051)) (node (lf 68727060930637) (lf 828743699323617300) (lf 68727060930637) (lf 68727060930637)) (lf 3408225))) (node (node (node (lf 13355901063) (lf 113262784528408) (lf 13355901063) (lf 13355901063)) (node (lf 1974447) (lf 1135017065582231576) (lf 1974447) (lf 1974447)) (node (lf 51133264076869) (lf 122604674154504) (lf 51133264076869) (lf 51133264076869)) (node (lf 16577781975) (lf 8117477209723059650596) (lf 16577781975) (lf 16577781975))) (node (node (lf 1187977) (lf 963869287243235380) (lf 1187977) (lf 1187977)) (node (lf 8120639541) (lf 8043708243428550230044) (lf 8120639541) (lf 8120639541)) (node (lf 138003407855819) (lf 1004423676470984774) (lf 138003407855819) (lf 138003407855819)) (node (lf 1958111) (lf 990893079265771576) (lf 1958111) (lf 1958111))) (node (node (lf 14698111123) (lf 1080983770423492698) (lf 14698111123) (lf 14698111123)) (node (lf 56630687948871) (lf 819750795330633774) (lf 56630687948871) (lf 56630687948871)) (node (lf 1990819) (lf 7969822176946659196936) (lf 1990819) (lf 1990819)) (lf 3506479)) (node (node (lf 1026919682161262724) (lf 8043699229632225706000) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 8634058123378647646346) (lf 8043708267617806041160) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 9298240007368016167116) (lf 1062930883168141332) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3408241)))) (node (node (node (node (lf 1138821) (lf 3539325) (lf 1138821) (lf 1138821)) (node (lf 7046750217) (lf 981870486713761816) (lf 7046750217) (lf 7046750217)) (node (lf 15906611405) (lf 1080976068271833164) (lf 15906611405) (lf 15906611405)) (node (lf 1974385) (lf 7231871364596804927524) (lf 1974385) (lf 1974385))) (node (node (lf 5033287691) (lf 89620667334684) (lf 5033287691) (lf 5033287691)) (node (lf 8929061901273685835922) (lf 1135024762163740696) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 135804116164807) (lf 1004396186532397094) (lf 135804116164807) (lf 135804116164807)) (node (lf 2056315) (lf 7231952430489609371686) (lf 2056315) (lf 2056315))) (node (node (lf 46732801155093) (lf 102265520816186) (lf 46732801155093) (lf 46732801155093)) (node (lf 137451504287898) (lf 963869282075574316) (lf 137451504287898) (lf 137451504287898)) (node (lf 6241820701) (lf 6789068426640514777096) (lf 6241820701) (lf 6241820701)) (node (lf 3326211) (lf 972885277557686332) (lf 3326211) (lf 3326211))) (node (node (lf 221207) (lf 7526974222785304559632) (lf 221207) (lf 221207)) (node (lf 4899528773) (lf 9150485879449511854132) (lf 4899528773) (lf 4899528773)) (node (lf 6912794663) (lf 7969939270536971042824) (lf 6912794663) (lf 6912794663)) (lf 3547567))) (node (node (node (lf 2483101701) (lf 819744752043212816) (lf 2483101701) (lf 2483101701)) (node (lf 1053944579064422562) (lf 819754091852234776) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 647185) (lf 9150666037728258162766) (lf 647185) (lf 647185)) (node (lf 16577880275) (lf 7231925407792333471780) (lf 16577880275) (lf 16577880275))) (node (node (lf 13758505093) (lf 113260637044780) (lf 13758505093) (lf 13758505093)) (node (lf 12148170901) (lf 1080949679992438812) (lf 12148170901) (lf 12148170901)) (node (lf 5973385289) (lf 1004413779524010034) (lf 5973385289) (lf 5973385289)) (node (lf 68726792364093) (lf 8707836071577133973542) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 12282159251) (lf 1080973872671359048) (lf 12282159251) (lf 12282159251)) (node (lf 516151) (lf 1117002666804314156) (lf 516151) (lf 516151)) (node (lf 138553297830044) (lf 7969732104954111623176) (lf 138553297830044) (lf 138553297830044)) (node (lf 3473693) (lf 7969885260326791331908) (lf 3473693) (lf 3473693))) (node (node (lf 1318945) (lf 1116971880478507024) (lf 1318945) (lf 1318945)) (node (lf 7047028745) (lf 9150666023434607001652) (lf 7047028745) (lf 7047028745)) (node (lf 7449960491) (lf 738671709728833556) (lf 7449960491) (lf 7449960491)) (lf 3391829))) (node (node (node (lf 2617319431) (lf 10939105304) (lf 2617319431) (lf 2617319431)) (node (lf 11142328850567594852390) (lf 900822184887795736) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 133605361377491) (lf 1004392885984198664) (lf 133605361377491) (lf 133605361377491)) (node (lf 138554707312820) (lf 972867685371576356) (lf 138554707312820) (lf 138554707312820))) (node (node (lf 9731956871) (lf 95668451049518) (lf 9731956871) (lf 9731956871)) (node (lf 828762948696850582) (lf 8043681221830785957916) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 1794139) (lf 122609640030268) (lf 1794139) (lf 1794139)) (node (lf 1007727) (lf 8117540263416377835562) (lf 1007727) (lf 1007727))) (node (node (lf 84628054252200188107210760) (lf 1080977173353726030) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 97926681079912863791333380) (lf 136347495596076) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1925349) (lf 7231889363602151653384) (lf 1925349) (lf 1925349)) (node (lf 3162411) (lf 8707836095766389784658) (lf 3162411) (lf 3162411))) (node (node (lf 1400995) (lf 837748701165731856) (lf 1400995) (lf 1400995)) (node (lf 99740291179273090748661770) (lf 1080966172667183162) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 110016824881924623630630988) (lf 7748461254658811691028) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (lf 3514795))) (node (node (node (lf 1677795335) (lf 117660831105048) (lf 1677795335) (lf 1677795335)) (node (lf 1466419) (lf 981896874993221656) (lf 1466419) (lf 1466419)) (node (lf 12544200349672429731908) (lf 1004403881905946644) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 2039929) (lf 8117513238520078680100) (lf 2039929) (lf 2039929))) (node (node (lf 3422724115) (lf 1116999922052169780) (lf 3422724115) (lf 3422724115)) (node (lf 136901614297269) (lf 981870486714220572) (lf 136901614297269) (lf 136901614297269)) (node (lf 9224371956933029675210) (lf 1004423676739420234) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1056893) (lf 7969876246530466807864) (lf 1056893) (lf 1056893))) (node (node (lf 8043618171440365453450) (lf 79167790186512) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 98530627489893313900199942) (lf 918829987132964910) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7315726437) (lf 882780298319200264) (lf 7315726437) (lf 7315726437)) (lf 3277107)) (node (node (lf 3691307015) (lf 7896134284241535614992) (lf 3691307015) (lf 3691307015)) (node (lf 6241755211) (lf 963880277192114248) (lf 6241755211) (lf 6241755211)) (node (lf 1135037413930598604) (lf 882786897804951572) (lf 1135037413930598604) (lf 1135037413930598604)) (lf 3506545)))) (node (node (node (node (lf 1138823) (lf 3506559) (lf 1138823) (lf 1138823)) (node (lf 7046897673) (lf 98959536521240) (lf 7046897673) (lf 7046897673)) (node (lf 7449731147) (lf 9150548943038434689100) (lf 7449731147) (lf 7449731147)) (node (lf 13577380161132323242088) (lf 7969741127546529169444) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 1269899) (lf 981891931620196380) (lf 1269899) (lf 1269899)) (node (lf 31339638579221) (lf 1135039055815114776) (lf 31339638579221) (lf 31339638579221)) (node (lf 9076798002144061571222) (lf 1004410480183771174) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8255135803) (lf 8707691956389057855526) (lf 8255135803) (lf 8255135803))) (node (node (lf 99516339626131) (lf 981891933633462330) (lf 99516339626131) (lf 99516339626131)) (node (lf 33539064504349) (lf 1135006070465789996) (lf 33539064504349) (lf 33539064504349)) (node (lf 68725718556749) (lf 7969660047360073564168) (lf 68725718556749) (lf 68725718556749)) (node (lf 3457297) (lf 108858631045180) (lf 3457297) (lf 3457297))) (node (node (lf 10551816850932691550222) (lf 8855139796094808195088) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 7047028807) (lf 8855355988668131672116) (lf 7047028807) (lf 7047028807)) (node (lf 16577781927) (lf 8707836055084459556872) (lf 16577781927) (lf 16577781927)) (lf 3260741))) (node (node (node (lf 4630814725) (lf 918841536031588368) (lf 4630814725) (lf 4630814725)) (node (lf 33538124898341) (lf 98961684070424) (lf 33538124898341) (lf 33538124898341)) (node (lf 925773) (lf 1117010363385823316) (lf 925773) (lf 925773)) (node (lf 16309182643) (lf 7231952429390097743908) (lf 16309182643) (lf 16309182643))) (node (node (lf 918820095555354756) (lf 119859854393388) (lf 918820095555354756) (lf 918820095555354756)) (node (lf 828761849185206420) (lf 7600842270470639566876) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 48933972287513) (lf 122607492726834) (lf 48933972287513) (lf 48933972287513)) (node (lf 114852675792889672121417788) (lf 7453313361573549899818) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 14429905047) (lf 1135017068199903304) (lf 14429905047) (lf 14429905047)) (node (lf 17181376672) (lf 963882476215304236) (lf 17181376672) (lf 17181376672)) (node (lf 761945) (lf 6272640657369000624136) (lf 761945) (lf 761945)) (node (lf 3408159) (lf 7969939303522319876164) (lf 3408159) (lf 3408159))) (node (node (lf 2214797329) (lf 6715425569931664982032) (lf 2214797329) (lf 2214797329)) (node (lf 119310502125705) (lf 8855274924974350483510) (lf 119310502125705) (lf 119310502125705)) (node (lf 15906726091) (lf 7231871355800711905300) (lf 15906726091) (lf 15906726091)) (lf 3424599))) (node (node (node (lf 4765048839) (lf 98966985670680) (lf 4765048839) (lf 4765048839)) (node (lf 11745452175) (lf 1080966172666970136) (lf 11745452175) (lf 11745452175)) (node (lf 1089990970752647314) (lf 1004403881100640264) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 8121147447) (lf 7453367401470543560740) (lf 8121147447) (lf 8121147447))) (node (node (lf 13892706443) (lf 1080971124630487086) (lf 13892706443) (lf 13892706443)) (node (lf 1107986125593821334) (lf 7600977378459460927516) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 67626072694859) (lf 1004411581708681284) (lf 67626072694859) (lf 67626072694859)) (node (lf 2105591) (lf 828760191998033970) (lf 2105591) (lf 2105591))) (node (node (lf 6107144219) (lf 117660831105108) (lf 6107144219) (lf 6107144219)) (node (lf 112713432342661) (lf 1080983764853276716) (lf 112713432342661) (lf 112713432342661)) (node (lf 1925351) (lf 6789203534629336137736) (lf 1925351) (lf 1925351)) (node (lf 3391789) (lf 8707854113463434182744) (lf 3391789) (lf 3391789))) (node (node (lf 3020201989) (lf 900799095949033488) (lf 3020201989) (lf 3020201989)) (node (lf 113813212455051) (lf 918844280784126024) (lf 113813212455051) (lf 113813212455051)) (node (lf 110016824881924623227781164) (lf 8707691946493453205524) (lf 110016824881924623227781164) (lf 110016824881924623227781164)) (lf 3178857))) (node (node (node (lf 4899151881) (lf 89620667007004) (lf 4899151881) (lf 4899151881)) (node (lf 32439284424723) (lf 113255335444504) (lf 32439284424723) (lf 32439284424723)) (node (lf 48934106587207) (lf 1004393987374891044) (lf 48934106587207) (lf 48934106587207)) (node (lf 13872528070710259286072) (lf 8707836070477622345764) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 10403094675) (lf 900827140072210486) (lf 10403094675) (lf 10403094675)) (node (lf 1531963) (lf 9298140883638609985564) (lf 1531963) (lf 1531963)) (node (lf 9224371956382669815962) (lf 1004423677276291154) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 17249050873) (lf 7969885253729721565240) (lf 17249050873) (lf 17249050873))) (node (node (lf 85837127663781805736280084) (lf 837748699420622864) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 127007486189767) (lf 1080959575597416494) (lf 127007486189767) (lf 127007486189767)) (node (lf 7315693605) (lf 990866690986704904) (lf 7315693605) (lf 7315693605)) (lf 3408183)) (node (node (lf 127005338427527) (lf 963849490866536464) (lf 127005338427527) (lf 127005338427527)) (node (lf 59929625469003) (lf 8855401035659521736776) (lf 59929625469003) (lf 59929625469003)) (node (lf 7584210991) (lf 8117513229723985657876) (lf 7584210991) (lf 7584210991)) (lf 3424633)))) (node (node (node (node (lf 1204363) (lf 107212047581200) (lf 1204363) (lf 1204363)) (node (lf 32438613270539) (lf 113254932512792) (lf 32438613270539) (lf 32438613270539)) (node (lf 1071978770998051014) (lf 9298239989218691383372) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 1990771) (lf 6789167521225479897124) (lf 1990771) (lf 1990771))) (node (node (lf 13624270987) (lf 1135014318951071772) (lf 13624270987) (lf 13624270987)) (node (lf 33538930286629) (lf 819740897712635932) (lf 33538930286629) (lf 33538930286629)) (node (lf 5973401685) (lf 1004421475300212774) (lf 5973401685) (lf 5973401685)) (node (lf 16980598971) (lf 1062940778772791334) (lf 16980598971) (lf 16980598971))) (node (node (lf 98966516703378) (lf 918844286085726280) (lf 98966516703378) (lf 98966516703378)) (node (lf 68723570860061) (lf 1116992771199516716) (lf 68723570860061) (lf 68723570860061)) (node (lf 139103053766861) (lf 6125057697579801018376) (lf 139103053766861) (lf 139103053766861)) (node (lf 3326229) (lf 990907372917112892) (lf 3326229) (lf 3326229))) (node (node (lf 1826977) (lf 837748699420786704) (lf 1826977) (lf 1826977)) (node (lf 5973286981) (lf 963869282075836468) (lf 5973286981) (lf 5973286981)) (node (lf 66528037642313) (lf 6272631656766815633428) (lf 66528037642313) (lf 66528037642313)) (lf 3211591))) (node (node (node (lf 13221568645) (lf 963877532305375248) (lf 13221568645) (lf 13221568645)) (node (lf 1351112876580225060) (lf 1116991671687872536) (lf 1351112876580225060) (lf 1351112876580225060)) (node (lf 7583899665) (lf 1117024657037197396) (lf 7583899665) (lf 7583899665)) (node (lf 16980582629) (lf 7969822192339821985828) (lf 16980582629) (lf 16980582629))) (node (node (lf 112160656195716) (lf 138549404860460) (lf 112160656195716) (lf 112160656195716)) (node (lf 93696104730989123407855638) (lf 8855247889082935050268) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8120901657) (lf 1004413779926663224) (lf 8120901657) (lf 8120901657)) (node (lf 139105067180253) (lf 972870983906459690) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 18143619751945) (lf 981896882039767116) (lf 18143619751945) (lf 18143619751945)) (node (lf 680003) (lf 113255335444524) (lf 680003) (lf 680003)) (node (lf 876645) (lf 7231871349203642138632) (lf 876645) (lf 876645)) (node (lf 3178789) (lf 972885278631592004) (lf 3178789) (lf 3178789))) (node (node (lf 1319069) (lf 7600869285471334072336) (lf 1319069) (lf 1319069)) (node (lf 110514207752328) (lf 1080963973643927606) (lf 110514207752328) (lf 110514207752328)) (node (lf 16846250187) (lf 765693304540315668) (lf 16846250187) (lf 16846250187)) (lf 3490139))) (node (node (node (lf 13355786375) (lf 109962102112280) (lf 13355786375) (lf 13355786375)) (node (lf 131403384971431) (lf 109956800512024) (lf 131403384971431) (lf 131403384971431)) (node (lf 48933972369429) (lf 1004413776705437704) (lf 48933972369429) (lf 48933972369429)) (node (lf 16712130775) (lf 882795693897973796) (lf 16712130775) (lf 16712130775))) (node (node (lf 7600842263877932630150) (lf 837768497676632116) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 3825655833) (lf 8855355975473992138780) (lf 3825655833) (lf 3825655833)) (node (lf 12765696388745191309338) (lf 122608700686404) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 2056431) (lf 97863514685490) (lf 2056431) (lf 2056431))) (node (node (lf 10537361547) (lf 131954482479188) (lf 10537361547) (lf 10537361547)) (node (lf 8412634141899923931268) (lf 1135043453861691436) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1990891) (lf 828737102253850632) (lf 1990891) (lf 1990891)) (lf 3359023)) (node (node (lf 88255274414894044026257412) (lf 9298059812248247402512) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 129206509461643) (lf 9150503904843137646664) (lf 129206509461643) (lf 129206509461643)) (node (lf 139104396091621) (lf 945837291111677972) (lf 139104396091621) (lf 139104396091621)) (lf 3244397))) (node (node (node (lf 79174032212100) (lf 819744752848519196) (lf 79174032212100) (lf 79174032212100)) (node (lf 102816619602099) (lf 1135020364117164056) (lf 102816619602099) (lf 102816619602099)) (node (lf 12618104419557713788950) (lf 1004410480049553444) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 16712130777) (lf 765703200144965670) (lf 16712130777) (lf 16712130777))) (node (node (lf 14161207443) (lf 963877534855512118) (lf 14161207443) (lf 14161207443)) (node (lf 94905178124558541550665754) (lf 918829986595848236) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8389369947) (lf 1062972122102333528) (lf 8389369947) (lf 8389369947)) (node (lf 2105593) (lf 8707809059874974351416) (lf 2105593) (lf 2105593))) (node (node (lf 10537361557) (lf 79170474541072) (lf 10537361557) (lf 10537361557)) (node (lf 127008023109831) (lf 7379517383576880857140) (lf 127008023109831) (lf 127008023109831)) (node (lf 15906676901) (lf 7748515291257270468616) (lf 15906676901) (lf 15906676901)) (lf 3522871)) (node (node (lf 1035923583015338118) (lf 9150548910053085855760) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 59929625468997) (lf 9298239987019668127816) (lf 59929625468997) (lf 59929625468997)) (node (lf 16175194319) (lf 8707836061681529323540) (lf 16175194319) (lf 16175194319)) (lf 3187075))))))
set_option maxRecDepth 524288 in
private def p29585 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xa3211ac1cf04690e2e1a1838a870f0d0c1c3438386860e0a1c2c34307090f961a283e487cf0d141f34457868e115a249c533092512562998494a0a317fc32844f78a6213da279c53109e513c629884f089eb14c427a4f69868a3da281fc343207d406e2bf8fb4a01b0d1c8064ffd839e3ff22b4c56920353f6e2c18fda83cb072c0f24f9d8a663e727d4c1d11f51413e0248f78a09b052c825c7c90e471fe439150499ede0f020ffc59903fd1cde39b8196a08f04547f883508e971fe43a5504580e234923dcc7cf0f711de63fc8778a087095c04e82308e933f1c3a450418bb2177c2b5412582d6049281fc0690b320e2a81ec0d901aa00a21a8c33906a140ee00a855303c540e62ad801d1f7d3f2621b8fc8a06f40ac30e4455868e115281ac15502ed40c63799031088e1eec3de8813100e1f143da8fe72067063423f47338f1e1cca818c15b0d2e40be22384dca05b1a7c1865007a00e39646d384631cb90d8601f83609bfb3cfc6fe846d1ea940ae2fe85fb0ad540a60ae8028a04f06d428786f31fce19cc812c7c90fef1fe43fb5023836a143c29d502180ba00ec03f4fef8b0a3fba80fc339006a044c7f8835088ab18dc0828454a03b0104044501b8ab600741004f9f808a3e7a80cc03d00ba01fa1b1c04b06c5405e00a801d00fd405601d811d2027006403f50118a661322807c05d04014036298853308a1402e2cb85930dd109ee0e4827a9e3f117c2328d809e3b0d1c07d84549e1b3c3423684651e3d3c367868f1ca0131a7c1874f1d9e223c7c1dc845f1e453c36234846302e63c341dc8f1ca00f401c6d484611b59401e23684651cdd3eb637c8faca00b1bec19b5003868e11527c3c57f03c51d7e7c3875ea003030c1294fff8d3e0c427fec5c3014a08ca0f3c1cb0b060ab40f34f47838a013c0f94f2f8c1218142b5434d86720d321cac3951e7e0e74797439587520e547a34ffb875215c41a84eb99a9636f40a18eb89ff31b7436a868c9fef071c04982289fe7072c7f94ff58aea0d4a3ccc7c30f3107962c2804b03c91c763e1871c9fe7010c0f34ff18f361c7e3c6871e9fdf012c0f14fed8aae15643554f6f8b323dba7f5c11102ed3fa636f81f704c53f9e258853a9fcb1bec36347e7900a201c3f34fdb83960ad47ed4fe386720fec2ba834e9fc33f0437b86e89fbf0d0c29a853307153f7604982268ed71ffc3b54fdb808e0792388c10508b10afe19782be80f300c41a780790e221e4a7ecc49f095229aa7ebc031069d3f561a1806301ba0e2a0ffc1cd00d209740ff4fd385863dba7e8c49f09522a227e7c09b07c53f360b1815f07c53f2e29985f1005205740d64fc9888210b44f04fc790261d7a7e2c7c70e57201c3954fc3897e174a7d9c6571f653f0634d86990ad502fe2dd860c817702ec00780be9f7f07340ff4fbd81360f927b7c1cd1edd3eee34e85230d8d2c0e4d4826516053ee60ab84de884714d406e84229f6f026c1f347cd8f9e1f327dac04303c53ece19781eb0bee094c0c982c09f631a5c0ad82fe9f5f1a9c7d6c5fb0dd13eae29886a90dd13ea631b810505153e96313856b0cba1932400c58f00ae0dca388c8010e210b361668f009f47039c03f41e1808607823a0c7050e813c0e3d988130e413b963ce87909db316ac2e847df8072039c05c47ad816a05fc0c181ac8e9f0d3c2ea870d8f2a1c163f987de859b15ec781870d0e0a160c71f85811dde00dc0e1856d0aaa154c2a68cc30e9e077c10482151d26359c02e820103fe096c7728dd1053a3b641668039005204043d681ac9dcb15542a9803b00523e443d6c0eb00fd1d3e2c18e3f0af63c0c11e8ee48e0b160c71f85811dde00dc19c857b1e0615b47d487051f4a0d3a382c5831c7e15ec7818fa30116005c0e185550a9a1e44382874f04123a4c0ff8255048e1eb475c4fa987ea026c77c470d8e861c343cc85831c7e16047778037067215b47d483fb069d3ea62c08fa51ddd3e9e335813705a53e961d08f008f471e8c3ff87909f4708e404c8eb89f43005c00780829f3f102c1b14f9d8cd604dc24b4f9b836a065c29d873510261f127ccc4df032e1ef440387368baf1c9c3e787fa8ba70cbc0948657058219ec3ba88130fe9049634e84f2823f0494008811e8113026405a408781120034043453f8bae14fc2e94f979f22046a7cac5ab07ee17527c9c09904aa08c27c8c0f701ea06b2211c60b08453e3e29a860b084d389e11d8e2686bb0d041ae4f8d83a20abc7b54f8b8a6a108a7c4c25504d93dee7bd874e9f0f204c3f24f858ffe1e8a7c1c34106c51e76382879c9ef30d047bc4f818ffe1d3a7bfc79f0f49001600280010f5b16b411347098e121eb23ecc58906e11c1e38387d88edf1c243b7479f8e0e1e7a7bec34106c13dee3ff87da9ef316041b1476d839607820f1c1cb03c51d1e3ff87468ea31db43f987509eef072c0f34f758f961c5e3f687168be304c409a80288bdb17c42a785ec9ee704cc09780289ee31a740b184f29edf01a410046518a620f4c2114195832a064434983010d6e1e0440988028c9719442a8864a9edb12cc258849f15193dae07c862d0515305e53984a9182d3da60af816307cd3d9e36a8f6582c20c3a7b1c44113a53d8621c89da9eb701147ad41238082048a7afc45d08ce37da7aec33908d60d327adc40306c5) (ReplayFast.packedGroup 6 0x2e3c47788ed0e020cdc85d902901b628fc5d280710a1a01fc6bb50298a6a10940d6837920512ebe5d7844113922b0421b80b117311f2e86589c904d61f2c5cc8437175d432e3e5843917311f2e3e58ba981622b025b2cf9102411f2e56089c908822ebc21e8b8f037614945d986ef174a13e41338b650186101c8658ba9093e14ec51f87cb00e21c5c07150cb888210bc5d78b9d0bfe0dd420f50ab8e7601fa839d0310a7541862e18f8a9f671be42f190b6975b1a748394ac195823ecc1358baf038223bc47681b5086e1bd421d842d17322e3c5ce80af015214d40698b1521562ecc37d900504ca039c85d81e116ca06b40a99061175a432c18d8b830d3e059436380290812427e1bc8420975b23bc4768501213e2eb4204816708420de401450cb8bee05e46bb8e510e521cbc10a82071f8e1fac12782390c2d41860a9843717322c542168b9d01a602a4057843b171e23bc47684f9080e10845d2837920c200a418d8165170542ae1358baf086e2e6458a842d173a034c28a83270b9242ac79580e70812406c6bb8f8b0842394410381ff1d3542ae1358baf085a2e740698437173210ec5c78407081e108c7c584210c0e0de40738fbf03c235ec74f82071ca941ae0da84b3021a42ac8114fb393922b042208baf0e02099c5b280c321922ecc58a8327017610bc28a8b9d219641ac4028d770e2600e43dd80b501ae3eca865c9c9085e2e742ff80bb081e1872864c441175e431e380842f08722e745cc90c58bfe430e2f1861ca1833dbc1e150bf8a9e157c3265081846208b42e19080a17b0de421250bb9ee60bd285cc375077542de36386df0c3942d63de87c6a167423c1a850b1815a3f2a0afc15d02be00a2857c1891e3b18ac78e50ad82c23ffa855d04b02a142a62c0864ca14f1b5c36e86c6a14b198c37446318c621ba2851c5f904a142860238f76a13f13e428086c70d3a2eb284ec1550d260c0284dc5b9045d42662c08f7ca12f087418050958f6e1202849c69d2123058c839435d808a0d72847c7450f3542367b982d4a107420c26f508b8d5213da844c659025a1202843c72b02f1421602080b6a1071eec394508182da13d2407c6b70e671ccc407507f82b6137a83ec05d1f7d41ee095814ea0f315fc7f9507782c613d283ac78d101941ce1e984f490070f4c21141958d261adc0ca88031f8e0942838c3d302da1aa427a506f86ea1082836c375084a1b8c24c506b80e228fa834c6010c39419e211826ca0cb00f47bb50639f8a05e2830c1b50dea10b45ce80d3080e05e4210872b06ea1f1c5d4849f0a75417e0aa8178a0bb026c05e505b886e09ac5d750598e061e4282bc1570d2240ba82ac7cd0fdd1e5e2fc82528e131c243cb50538d221372828c53b0d6e40c63f987c69f6717fc8288fb31f15409e39e87c4a00302740528f8a8e77016402d81ac8e171c2c39d4ffb832e1f527fac5ff08493f9e01c8fdd816a3f5e00b807e9f8717fc30e4fb986ea12627d9cbad078e1a447dc4fad807a1db27c9c6ef1ebb145429d4819820a18dc14647ad80821eb23a7c3390e9d205e32a903080f30ce403c481585c23eca409c4b1204d20463798fe68ba70b8c2e9480785c63f0a402c1b301c51ffe0188ffa8ff31a6c7d647ed866240023ecc3391fe91f3e19c8fd68f8716c47ee47bf86761f621e7c1cf1f25094619882508453071c1144227838e089a1b6c33b06d90dce19d837285830cbc16041f3838a07ca129c33104a50936198824c857b0cf41e742bb865e0af213ec32f0575093e198824e83bf070c0ef41c9839209f21a7c339069d1e3e01a8f5c86970ce41a5435386720d4a225c33f08950dbe19d836e86e30cec1b847398f1e1ce23bfc78f0efd1da63c787688ebb1e3c3ae474d8f1e1d320cbc7cf032d1cc63e787308f1b1f3c3df47198f9e1c62393c7cf0e4d002e3c6800a8f171e343c547458f1a1d12385c7c30e151fae3f687ea8ecb1fb43b2475b8fda1d6a3d8c7f90f611ede3fc87b68fe7201c40247bd900e1ef23d7c8070f5d1e0e40387828eaf201c3ab473d90261cf2387c8130e1d1eee40987ba8f67204c3d9478190261e023bac8130ee91ea63f987a88f4f1fcc3d3454b8ffe152a381c7ff0e051eae3ff87aa8da7206436947d5902e1b4a3e9c8150da51cf640886d28a971f4c2a5473b8faa152a0cbc73b032d1ce639e81968e6b1ce40cb470f8e6a065a005c70f00151c2e385800a8e071c0c005504380923e0a17fc32d05fd0c06196830087a30cf41e843cd867a0f32226c33f08993d7e2358f5ea01f073c82141258a6204921b0c34106c13fde0e6900e9f3f0d047cf436386820d8a7e9c5991fa507860e581e09fd316c47fb40d981b23fa27e6c3451f993f3e1a28fce8e2318dc3884fb7868a3eda7d8c32d1f613ef61a28fbc90030cec4004f718a463dc2213c535084d08b60e7822c8463073c118422f839e08ba7adc3451eb50d7e1a0835e89df14c4277435b86820d6a1f4c34507d10f8e1a283e287c30d141f04f6b83a23daa210c5350841107e29a841e884b14d42124451868e1142100c1cd040107f60e681fc840707341014233839e08ca143c1d1050d0a2e0e8828a88b30d1c22c4453868e114a0fdc1cd03f50e261a18388893714cc24d44998a66126224bc533092d0a3e0e8828e85130744144428d83a2)) (q (ReplayFast.packedGroup 6 0x79c37386db147631d430e80c92336102c66f40c98a6a29dc2168a84818f031c0648702947729e4298919519f228ec5498447151128ee51d81e70a4a190408f4a3b94f214cc2648cfd1eda40321e4c5310a6a28ec8c58cf123562a4c53f83c914e946ae36281e6a01b129c5434a3b881e079e0f38d010a6213fc8d641e79a0214c40f391ab1525283e29891b083cf403437086db19aa1b1c51d81e7008241e46458299196e1c4607c812083cf403437086db14761b1c66a8d010a66067c0d285310a6a31d40c48173054a0a6c507884d191632dc27e8711141233e42ee84d103ce33c400783e8a01b46bc680819f034a0acc0c4900ca1cf439c28085151525403629985310c8218f480684c919f233f422d91b19506140450551af8db6067c19b51ad8a1a2a0a8d5c4fb151128ee6808531147613ec51b51a98c5a193a850c5832141469e14881e0a34b31d47f991a4a147032c85151a58546322a8d1cfdb191546861db9186a33f14cc540519d840e322a4f7c5310a6a3f3a4f2c5330a6a46744f2842913dd46762998535085e10e4601519b88ca46668cb8cf89027195c4094a798a6614d453c9199085a2a2a8ccc5330a6a29e4217826b1301465629985312329465e315900ca32b03ec22951938d1213228c8c3470e21463e15c827aa31b00f47c3518b8a6214d48c4c5b707c1461e02f8384a30b2bcc8c1c4ff15dd4606354816d062145262d58575229145fe28690ed9022409433b5063a1da418c56650e7a1ce283a8bec6fd0d1945ee86f900293ff12fc4ff51798abe08ca8bbc6df09dd45d6371861c8013112c0048372a2e71a74277517189a230328b7c5b90bd545b612a90caa2d716dc1f25169897e29aa8b3c5571f7d459626691430dfa1ba28b1c16309ed450e266865f098d43862d5861321c10e762c4839d228545861618200a1d31c7c089476f8cd643a23a9c3830716017c1e24541806e077a0f8c0f3053207240f881de845300cc17c80ef04521d4c7c0876f0e7e07242a081de83e31dac39f41ef838a07bc0f8870a889b03cc312844ca2bf1b148aec57b0c9d456e344864ca2b31a24325515781f604728aac54f22a7157c32351518022007c05c514f8b5a17428a6c0170171447601c911ca297004400f80b6a2930d4c38685d08e131c2422551478aa2157c2f75121881244828a2c3a1069d1d063a085d0a287014489f514187863df289fc41506e1000617c80009eff3dfc15e513d8c56400a89dc0f1022544e63578f94a26f155c2f75135801a078a39ac7790e6944ce2ab85e6a26315342ab85eaa25f175c0a5512d8b6e3ef2895c57b0d8a191a894c55f0c91449e0068019024143861f885d0982f305c8708a6ca24b16c415e4c1788ea129c60b49ff93fe12a44c351238196065a890c5b71f6d447e2be8f829f2b15dc0ef87411f294476040911b802e02da88cc0930b620f4288bc5811f3d44562068f82a22718ac3235111820a18dc147435f808a3e0a001c40d06bd0006000800304521d440e447698ed21b4a887c58303c54436117822d0a9e003c0f14123830e048a1b0c58106c1442e31280f30895442601d910781f60482882c58122070ee41b05101813208b287fc0111eed43f63168288a1e312b487849d5a1fa110421689d4a1fb276c2178be88c6318d431850fb8d261ada87cc16d0d5213ca35ac6ef0d6943de06680cf005143d632c812d05814276193821d213943ce28a8178a1e304ac32a847e8f0b1de43c24a1f885a287a407c31f101d43be86f8028988f12fc2548c4685033dcc014828105a5307e604842d183d434e6b681431bad2fae869843b085a2faa876c43b08562ba2831c42d15a12ede0da81570a022ed6831853a8e6306d4398459f976a167c5db50dd85c604a432b82c08ba716842e94bf9a1ba2a1c2578a64951b2a345fc50eba1d62d642808ab2a1d713fc28a8aac951b12f454650e9826e126a873c4ff142943960dc814e97f343945fc84bf14c1439625384a914c92a3625d84a51519438e32a8676a1c312fc60b50df820603fc0d64bf5897a12cc5fa50dd897612c452f50db8a22144c2858af2a1b316846fe50d782c206b285ec0db0bfe42f286ac1610621434e5fe842b185d4186118860320c127ce4f98a03085e30ba4f9c441085a27ca868c60b01ba1092866d0cd16b5433e04c90caa19b11044d750cb8b7208c2864c781060141fe34b907ea127147c84950c7885210e421989d4a1770584804505b87b605b48408310a063068c80783108e63055434b850106021cc40bc5029807202d25cecb9d02ce0a1a5d9c1a705ad2e767d48b9d05112ebe0c783009753042c0d88176974b1a4435b47278e4e1df25cec63509e52e6601d8080971f04dc24c46b58a7640c435a477f8efe1b4a0cac21d03292e0e1a3834509e12c560b0818887b70f6c0b584f4958327240a74a3f8e6605e2398c7310f11203e0aa8693101e05e24e4c7230e6923be02080b491db068c27a47cb975e1f2c13589c88f972b048648bb3037e2b043e58baf085e2e7429a8439173223bc4768a3f170605840c480b301561c041338337217606b406d802901f20c3c18586a7046128fe51f831d162928fe51f8b8f20b62e625c7cba9147f2ebc4e48a3f218e2eca51fcac1037e2b043e58baf139210e45cc80ab016610bc5ce85ff087a) (ReplayFast.packedGroup 6 0x27240058a7903ce46dc2968cc5053e3342296d1b719a20a6465a8f8d0586082465041e794f2002c4e485312242308c2968c490412079a624c29f1999308e8ca8c2300164654667829919623e3416182091939308e660829f199d2d1e34490108a5b2d1c00589c9184631242968c4b0a6e0854631452d89a214dc2968ce4989714cc29a9186989301041dd83c500be3e8a616c0410dc2069407c833f005202641884c2394f22724020829120221a2409080f9052b308c14a829f1955308e65c829919513086611850d1859302623083f322e12f9e25384bf14712d1e8da89c894f3272400582130412085453c8c511926039c15985ae94f329e45768c5694f346d42989121056629e2576c0e7204129e629a8533207e29e40738c5d077e317c20a8b8694f314d4299903f14f226ec2178b8694f340841df49c98e06002c6358209042a31b4626895580ba251601c8fa2800715f40228002882f14c429a84168fab01147be47c18a6214d42018fce818f1b9c36d85330a6a2f9430e80c68e870e6c1c98cdc8ce719cc57d47038086443a369c01f001e047234ac42f168d15b629985350b1616242b646738a023122311c291023d188614881208c3f321466d8c610b0a440a1e5c415079516be01d90130241163e1d487ce8b1b15c48a2456d99d640fc6524047808e3e1a2a3c58b0b12150663b903f190114e629985350b161624636903f18e514b62988535072e10545f344df8a66131a26cc5330a6a162c2c48c9b207e3382004c5470a86002226bc9c9029113562998535234111e629985350b16162464b903f19ad11362998535193e40fc67243e380760174042436b8a6614d42c58589194240fc67343698b7217a21b3c4d108990cfe31680f9055e0a320f3cccd0532326c65f8caf05863e320acc5790a8104f633987f70fa5031e299842d17ed0236298840f0d8a14b2005c08d19fa002c29b8d008017002c8d5408d8016337c04691171a0102360058cdf011a31d482783eb0a66131c1d98ce919aa16048cb8cf90dc21b6c27c91151eb634143638cf10d5e1054604408d8016337c0f38533220a132463386890282331a005ccd5011a322c2bc8037232e33e4005845d19fa14cc2648689198e11846808a79053e031c682823d03be1d0c3cc834f07d64032063d19719f2002c23091b71a010236005919b2375002e046800b006a00dc8d18c74811b15b42bc8c8b235e01561588ff28017465c67c8533027a13243448cc7001603b407880f318ea32dc1578121007646e4633400b801614c429a8c23085e10b44fc826b1875014e2038fce801704f453c83510f220da4674919719f2002c02984d509b2340467891c113dd014e29984c90d12331c20a81e703721eac3ce919719f20cfc6258cf12332329c0e380c700a6112c2a2861f0c4a0dcc65b808d0c4601547cc408d8a6613fc2808c3915da18fc32090ad173e0a3407c91a480a70cfc2248366801704f453c83510f220da467481e7037214cc24e87950e0a3e143ce879b232e33e419f8c4b0dce1b6c298853518422514095847900a61c0c1b8808b02b2150c2c6800b19e246641f483e3194e16dc0468d050c3a065c61284070c2a340426987d4801705640f381b9232e33e419f8c4b07da135c268800b1a021ce48db86d31a0a1bd437785ce80a7465c67c85350a66308423c844903ce04ac4a281b9067e312c029836b0a9616a42c78739032e1f443e084df09a216ac680853b1a0a1bbc3628c2689bf1a546258cf109be466429c8ca70b5e1f522c7c5310a6a135426c8d0119e247041f043cb80ae163c1b843698a6613243448cc714f2470c29a903f076e328c1058c6686cf14c429a836906ce1c0c2a5808b079616a41f48cf0827b29e409e8350882f026c1f4413d99fa1e443d5919719f2079c62586db0a661b942988535095212fc6108955186630dc346919d187213fc68085272382101c678813d18ea0acc7b591c5196e1894225413d8d221bbc25481b90f560cfc078813d0896031c3108739082e1b4a8cec1e7095214cc25f8c370f56465c67c8641173e47142258625196e3dac63a810b15da14cc0cf81a5031246dc292900d18153dae7b580f9233947168cb8cf901da03c40798c75196e3dac8cec121058600ec0238ca3233a319a8e1c1e70a66131c5f784a919f929e6299838d14f2131c67e4c098a6214d46168c0909a2100c6785115808a15f488a51c189b2101c678454983721bcc29d90250cf5002e0478053057a152400551bf825606e425486ef237b413429d51bb9fb631d27efc05f1fbd46e610891a2a36714cc29a91b294f329e41c88ce8a26f153489b51b78a621b142078526a36b103482751b380be0ed41c250438afa410a8d8c04b1eed0d4e1a9908f0a8146b62af8458a1d343a43cd4af38a622bcc2808c3ca33314c429a80a50b860fa251dc62d05190f2600b80b483cf46b467c853103ce0f24356852b1476102c0c3919919be119463a51ad9476079c8ca8c75081646648cd8cdea33328ec0f386e70db6103c30e80c894f314cc29a838d074e0e1402f8c6694770f2435681e70a62149a1e4ca3b0792079c53c8531201a29bc535844723314036682900d2357445c66f518b8a6214d41f183e1001e153c7c1500d93de0fd46784a93885210b45384a7f94d210dc53d4a3b8792))) (q (q (ReplayFast.packedGroup 6 0xfd47e78cec87c716a42d5841719d9031e33881e51392465429c803d0e86079c324836507761c0c4e4803d0e86002419d83e3018e31e464287ff08ee1894079845d0e11031e4e487030ae200dc49587910f261eac383871d018e08546308c5508ee442a063c4a1018d24ae298834f06a20fac65a892a8fff313c642845d0ffd1c762b881130b4e184c38e492b88ba119c67b4671807a0d9429c874303ca1c0c0f389c900123e34161919507761b9436d868d0e8619c46438213198519c637386db0a6a1874495867117d524ae37386db0c3a14cc6608cc908ee1ece3098bf68ee30aac145476b885a2ca20f2c1e512aa00220f2c1e50a7200f43a183650a660f043b5877109522fba3b8c53918c605046618539042a0154643476b8a7200f41b283c103ca1d0c52f471ba32e336a324c70318fe00244aa821518b5162e31686488a731c0c2c5871b0a711c76646821518d114e65a385388e37084c10b8c7f220a313a310d0e30c3f1ecc3fa458b807a0d24004836509be25541df45458de62eda0b9cc8902e631f22a0c54118f20a946554541853a0a6c63e453980121c0c63d821512aa315a1cdcc25085e27ea13dc09904aa08b2004c009193e1c0c63b8b470426324a004c03d073614e40048c970a8207941b0827b18a115062998535139246543e08c9d193611dc20a8be4801314e401e839b022615c42a085450e06272463b81c318ce0cec299847708ba24ac49683510f221e743d5800906e6152c0268625185a32422a2c539007a0e6c29981e5232e327423b8bee8a8300dc3818c768a7314e401e8365093a0eea29cc537222e3282226c68905e907968cb844d03ca11ac2328cf5168e084c66041e5a32e11340f28cdb08be33745a38213197511362269197190a160c02a853d1982085c63040558b060152226c1e5007a119422f8c7f19ba11241b28533077e131a224c5830a7907962c081e522063e7c22441e583ca3e7c8cb844d08c6321410a8c60889b322410a8c648893465c22441e5807a0d940258f7d03ca0f0a224c44908d2118c67a444999ee117c67d41e5a32e074c1a481090a66067c0d2836b09920794320911703121124662821718c91126298846321ce187c0a08cc08673466437086db034a14c429a86c7062216dc146801f07d109ee0a18a5e807b00f438181f38a6614d42a0403d84f607cc2998535207e0ce463b803d0892184c7c38ca4889314d4299903f067231dc8d98c9709aa11342a289c908d6312c1c68571006a0d443c987070a72153408985a70ce231b415890648673465c0738545139232bc29a8533207e46cc64b84d5089a11ac625838d0ae200d41a887950e0a1e6c38f87910a72155c4e480f103863e1401a85710672044c20b8c9b07da162c64785b10126152c1e8844909a22794650840f194a08e4870458b813240a40b88115054a32522a2c5350a6640fc625838d2366325c26a844d0a72155c08491950e06079c6578c77194a117420b803707f6184c64d9149047a325229ec03d03c514e67ef81f289b30ac47d642b98072039c04141f380721362089c5870b161624089853d18ba3f7c38181f3057218842a242b98b0e162c2c4853d18ba3f7c29c8fdf057114f62c585890e36326429e854502261c0c0f9829918e91c6e2c585890a7a151408985330a6a40fc38181f30c430a64665456d8b02450229ec53d194e12742c4858b0db61b942b68c6d0d1a051c3388a868adb15b408982910c5a188415281e103e518862c5858902260a442c385330a6a31cc64c859d85860a2c00c91608adb272407c80410c42044a2a2c5330a6a32c229ec5890b1611345a385890b16085c636453998da044c2c4870303e60a7c665436b85620792089c5890b16044c2268b4719150ae664c805d22c1044e2c4858b0226465c6574113994e14cc29c811309522e7a089c53906d616046538113057246c40f942b98b16162413dc21518b9044e64585890b1615142c391b319323fdc02e91610572079465681f301e609ec3b8871d0226272482790210162047a089c033022514e61b58ca7191616242c585450b0e0ac415982ab03e614e401980f10a7a044c38d876b042a31748d98c99195a463c7fb453d828631748d9803f09b3326423cc05d1f45112e37386db0c390dae23c83a5194e322c29e85450a8614c4663836b08961c0c4e481e703e60acc2b68037174213641ff859d09fe1e5438285ce889714f42a2844a998f331c225c0f1006a407c1a887910f5612a42254cc7939232f61598cb7830e047a653c5890b16465c6538caf08ba11e2653c5890b16465c657845b194d32d60c38528996332b481f8c90995f14cc29a8c9d207e338a653d11706d53176299853518ba40fc6284c8b8b1616246368703042607ca26cc53d0a6214d41a783eb07ea3f3c26c4c758a6614d4639d03f192931b62998535197a40fc6494c67a32a3272624c2a90e2129e6104821518a11d1e154854781f20d9e020812083e714cc29a854683cf2724381800b0a6246540f38c85224246d48db8c8318fe32242b883f308c20d2c3c887470f560d9c63c833f1f1a29e41618c770b1607cc37081a5219e0c42611c099046107ce7c682c318ee0ae40e882471e8e07cc627804d01ce405c6164a7993923e3419f86e10352069437282d5062214b62dc83ce83cf) (ReplayFast.packedGroup 6 0xd1c87751bb8ab646ea8f0c097012a06b28efc045016947762de8230a3b702840d651d9894e2a028ebc1a105a5475600680170179474e02080bd003e04727b2c2e31ec93fde37584bf0a2214ea675c10d0a361bbc2598cea996332c438d4f9b8a02055c7cd4c8b8a2a3fdc64551d18b7a08ba8cdc12b0caa12e4174919aa25f1954095912f0cf53d963758f64a0b712e48cd4f65836212e4086905a94bb10b452e4ccd87721042142c2851ec9325632b8ccc973f32545cf47538ea60eea8e7c4b3095e286a454c8ab115215aa8e5d1cb21e947360f590f4a3971c9c87251b78dde46da8e4c43d21e5048e07c8122a38f460429451c58ab2157c306505b8252195c82d4c6d82aa31b28e1c2d305a204cc7df4c91861a324418751c182d208c28bfc6ef021614546754cffa2fe33fc51351bb8ac218328dcc155062e3faa8dbc1b90966043c28691bca367412c29d51b183722fda8d7c5b30bd146ae2c883bea34b058413f830ea34707340e882d0a34316f4611519da04a19e2675c1b10a761f243e387230e5633ac0a54df98b6617aa2a5c6070a9537c66fc845d1be1130600a8023017912de3738f91023912d625a8b2f144e12dc5a744b5896a130425c8b2a896b286c25a8a20a337043c82d5199808204728c7c497092604d41c35187868e0d0c249517f896233fc5104851909e21442b548bd917622f42b5504d896606e4086904d204545ee1c5806705ad45c634b815b09b945260a18d9ca28b32ac50b8a210222281a8a0c5f1093119f6315864c8cf319f43658678a247058c22b510b822211c2879c9a508562682798c4991e62124a781c09d04611cce78190e482ef1ccc0bb50e7a1ce10a42198a5ca1cf296c2158a68a0e741cc87d50e1a1c210cc2158b32a1c32ca42148b26a12314943634151821a054282fc52320ed416e89786768d731bcc19185cd0a221ae282bc01f0032037a813c27f1f4d408609b82d6a03f04b423f500da03e403455f501f821604345d1500d821e2bc2655d00d19562a72806c10b021a2c327fdc441085a26927fbcfc50a753eb602f84209f331bbc286853a9ee3111c23f4f6b837a1d0a0a7cf03029d3d1e09482e30bae3292798c13108ad3b8e2898e5c9cd7068416b4e6782522e7a72ec1b51caf0c6c82f44ef89ea13bc0b39002985f30bc2148c1c9b1319542404d878252052a51fca3f0e4135f63bc82c09a0b042c0a84d03895230d2680cf91027133fe25984bf169d33f61ba860c99f704040d645d78bae053a67cc16d02ca115a67bc4bf0de6053c2eb867699e304dc16a4cef897e2d5251fc775058105f686f845682f7055c51f8ba482a305ec0c5817c829b05440c6814c99d7063c0bb4c45952a12a46224ce9973610bc4e34ce780ca0802672ce7d1a6a0ea47304ce390320b5a670cc0f0b92304a66fc5c90b962f823f8c7f1075a0e7c69447f19a5e0e8c72d475d8eba1fc266accd5152a12cc61f4cdb82da0c4a651cca31cd639841f98e7a99af01a47df4cc180ca33024f8c9f1085227a266ac4bf09622a12668c65717ed333e033848b07112fe625e84bf17f92fd65fa8bf8999b1fdc33b4545897e1512665c65702523fea664c05d00b60b5a1e4c00d0791331e2538a2296ab289c2548b54998b1c343ec4cc18592080265ac77921e900b60168d289967043c0a54cb18d2e409a657c01f016932b686f84589957043c5544ca78d121332652c6570cf5328e6518e5d07ee395a651c3f507fe399a650c42f1685327e3fb87e8993b0be4771425f84be183264dc099017132563ba8c9496470c645914c9981fa0a2a64bc039017132563fa86769927005c1184c91814208c20f8c62503e1323e8cb917a84530a6c114474f8aea1d3a616c66318592fde3758bf6991706d48794c778d52416a40bc4a7102d1c6e0da871a86a715e41a943638a020d8a63ac0e7205131ce2b790e098db0cc48914bf5897e2fd2634c50520ad201e379880698a315e46284bad8a3e2eb2633c52121211f0e0e387c298cb034c7fa4c618a623dc2004c0091945314601b834e8b1f15c42c74c4b808a100c82e4c2d8ace15942f8802906fa1262615c3d701ae10825c7c66b171d30a631682ab0c992fde258917e973f195c15f49d593c227521cac16309e50e3e1ca8d87071e36024f2c5bb07d1278621e843b085627c2496c591070d24ae3718533026a1264031c063035921be219843d08562782436c43d087610cc4f447ff8ffe370c14c8daa8fff0a9414d8e308f8306f406781ac8f571f043ff87ab072e36123ffc7ff0f830e8c3e047ff8f5635f23e0c3af07323cc23d5c3a1071e3622154c2a903111d0e29a80d303591c760e683430b323f0238dc5010a751c26436886f0ad5079625381e48ce312cc2878dfa8c93111c2828df68a97180c2b545398c5a191a1a9c03706a5112e04c8232882f06fc19b43e388be11ac38d436382ae06d40bc41e58de6438a0e1c58506c5031e0638581232e070c01e911703ca0d7a19dc58106bd07963e086e70db614cc29a840d0c3a14dc67b8cef1a06184c20a84771851070e06391170f82465c29c803d0a6214d46768cfb19ea134488a844b19fe184c20a8c2a818f14e401e833b022614c429a87430c9215c40f287031392079c8ca8671018e321c67f8cf51966070c01b862507c6152c3c8834f07d6)) (q (ReplayFast.packedGroup 6 0x33f60ff83be817f02fc705820f1c8502fe10a82071d2902f6322835f125e02f40c081bd0c8a190431e8383077e02fc1148bd98ac633f2114c4c90686029c05681bd06fa03947e540bf86861b9c30580d11e5e06b400d848b23d502f63228921125e483c2609221234218f42a591d51f6a2f641c1838d0d5a0a4436f83bf0b2247ac2b580bf0906485c29485a923a613dc0cc8097017a401401582ab0452217c6938d291a6a34846c6922890bf37f46c68c510f361d140ac885f0f6536361f683fb1b1937f66c282091a7d08a61148ca7038f071c6c5c5750ae239f20e3c7b3145a362c10781c71b2736bc2328e709b17384c70e8e0707da48a2653ce471c5e397c7308e2305f2184c11d8b2497d315cc2bb85791e8508a610387b3042a28b46dd8ea71d1608dc1144bd98b262f640de8d8a97b3073426091d5244224b2497c921243d24b62c98fbe9243191407483830b6637e420689210c1640141798cfc924310341c182651241248e1048d3a924316cc8d5860c9153126c26448879cbe383c1078d2890bf08dc3f8cd53041234da3d9c7b31af2349c1048d3c8f671ecc729820f1c191ece10382151d390cf63d182bc838f071c107804f1cd2397c6d78e71067a024c1a880f120b10e0e1358382886b359c71f82071d250e0e1c186451f690e0e1c187f1086a02bc05480b1125a03a413286d90dbe1b1c28f84f90c8218f442f86e323da40146538bf505b248b45f287b290bf164c6c547b39d5e2fac83186f3036a14ec3e487f70cf2438c3d943838fe224b407486df0db21b1c31e91170f56164465383828fe310d405780a9016224b407480e50dbe1b9c3059061237619148028ca71fca48747be82d905e6147c5f48bf5035a049c3f8892f10be249c44386f520991fc691987f11eb208f421d88b8886b10d445485ff124225044918429123d2506322863d205522a621a85ff0bfa1b7c49680e90db21b1c31e835d246a0e0c3d5459f886610ec4a0443584ca48d449680e90dbe1b6437191bb234219148028fe506b60b6417982ed09f218f41558bf5205a10d48f6859f1f7602b4053922d17ca0e3c5f5893317b22f5c5ed88171789167e5fa90e117d6439c83186f3037214ec3e487c70fee1cac33c86771cba195c2cf4435a00a0bcc36c8bf50c7a0bb43228fb506b6180c303921d1b16483c7dd8fb7086a22a448f892f0b963aba21acf5924661fc411e8435115930be3018fb71ea92fa601281d1205a05ba4aece931e02083c6b34933886e10a45f445d383d6174a496c641222a18648c785e512ba03a40589235125a1eac12e840f015e406c07284b717ea24cc31e8f2f068e364c494492d8c160d0c496801b185d257691a918f081e102405780a90162179488a86190b66406c07480e50dbe1b9c36c91bb200a18f425b82f317ea2574499856b0a96402c78c84ef02fa364c5f1cbf3085a2f8a6c9cdfd200e08541048d42926724cc49790d9124d25763d58d930b2215ac21d895d0a1e226291ac6410999329e6539004a31f18642d986450bd524ae5eb84b117bd0e0e1c1892d231e48b4271892a9b1709740fe82ed200930762d285a318392df66f783a31a3528b6516820f042a381a516ce29040e3a0a21aca2d086a362c2d283a116fa2f040f58d3e9b1736141f68d8a945b01dc21a83af0746292451681eb1d453b267648d4f0742354a764c3af1d9148ce9198d79074235ba919c3af07463c4a7accf59075e365a918cdab028238fa78ace611d9608dc78a522f846e3c9a916c92d231e006422b522b806a48a611d874e820b18dc08252278066344a912c4151d4d3d4e6bd8f2d042a3952702ce051daa3d4c7a18e7d08ca08dc1a952239a9608e469252218c8a30ba114c09304514876322921ca43f1b7c36c86c6a43b18f42a5521b9f8e428a90cc5011819485e36f86d9230214a43634eed87420e5c7765215981e143c56f47878f0e1d94851521395b212cc50452118dce114e86f8452a41f004c01080bca3c70874851518f8dc616448c791e282fb1b9c0be520d885a2f52905c49915193b261d18ec8a4130b04900824e8ce304343384c9f993e185a8fbc7eb0c2d30de61b84a9150d47a61e9842099fb0efc1e28cfd0991470605480af1ee543be81691c120113c6637386e30be243bc0d684970b22040c30691f700513c461df91e907893c2e78883f907de3c2a788cf1907da3c428f8c34306820ef235bc6df02ca47c4189417782ee1ada617c63d1e5d301e6038c2e8b1715ec2c54cfd8b2233f2903c4b10a1a1ad2902c9bf085626ea2ebc12b0bae438a7aec6eb097e3d72901c2e9097e45fa900c7650ef547fe2238df4a3fb371c76b829d1c6947ee3f986b0820b041422b49d3a18e21bc4e951d784fe475c18751f9807202028fbc0db0be20e061c0806aa237003488d51f58b5a1d3a490c921124a10cc49d51f39dee3c041c98eee94bb10ec52e50738a2a41ca8f8c6e701fa33ea8f7c1b919ed47b62ae85630c1946ee1a191ba988b311425f84a7151547ae2c8838aa3d30dd426451e78c5a0a2a8ddc34523763d560698420980f10dc2168c06819f033c0354eaf9b2e39dc1038eae97e314042878bf09b27364c1d78f54a3cb2e3c54651e38b220e0a8a0c111150d2f968c3914097b32f642148be4924310ac2148920a1df1b9c371806b0936) (ReplayFast.packedGroup 6 0x43548c0830b0dba041493c42bb82c20aec160826f024e0c3c18590d70d4e403a142c701082e0b6454486eb04ce28ac135897f018628840df866f0c960bb4522865703d60a145298783863a0874349824d0ec61d843bc8783175e0b02142c0c302c20a1436e90d5061e086c137824d0ed3480415d428582c2030c2998faf050a086c807824d035a1d8c0938d7c850b0a1406190d523021a3c798876914ee0dd421e8a5ea5570bb467852a985e2198434652a79bae119477a51c38aae157c14691c2a54b0b9417587caa54704143b74b2386462c8a432c86510c600a2950c44721e14a7e2db83e69a0334040d6529d8b9617346204f4f888e3d3a8c7c1cf231d4a6e7ce8f6e99f72e3c66b8cf0825f04bc67d8f3b8cc20b4a6f8cdf11bfe3d042328f4e9be337c4235845f1e7546ae2d685d499132b6428a8c12838b4a5c3818c888097012c8d54057838a015a92cc01724b14a661d0800a867b0fb419e8c50a52f002c94ac209018d4a4e380861ca52314540da86b4976b1acc36786168a8f42ec0b0854703111ef632f84928f6b1b2c364844708fe13743de87b48c131824374416b836a2ed20b3c16b02cd431e01c90c6a51f1bfc3465279899a13241ba927908494a361788416a5171a842b583dd09e94a262d08616a4fb0dd493e528582da422c22a9284a50f05b4942c6a9061d3df602283771ef94a0e32f84c31f7149b693683baa5030efc266527f8aaa159c3235269868a15ec934526da4da3e0a0b3c167005149f624a8493034e1b8c212520da41a15aa93dc41f08421b8c93cc1a7093523b620f84210dbe23b2845c16d21151a9617983368d431a84352856aa4ef17fc7c5527581a61092939c0491ef949c60098025023949be12a8cd6a4db00fc1e1526b808602d2934c5b70ad51ea63d4834ea4cf1864374526581ce021a931c5ff24c31bf430e525f81361f7a92dc0e724b5497600c811ca4b70ed482e5259801e01fa92bc09b008202e292ac40924a7026c05c5251830e23ba927c24704d9493602f82b8a18f026c014507d812a026c7c5506581f600a21e8c5ab07a140062ff900121952f56832854d20f9274e4e990c7085e2f52652c1eb194a08643a687fca49718e431f854aa4931984374524783aa1724722524380d2490a922c013004202e2921c599070d49063338498a47f18c4144462f8c6618ba91ec6630dd218cc24d47a98f521e5291dc6290c4e1ba2281c6910a061ac291cc117023240f23cbc0cb0f2d330e66181aca46f17e40f587eca45b197432d856aa45716e422552298dfe0bcc20b52218caa12b433d521d8cbe0dd47dc81a70849362609584ad1b11454e06e860b22a6108a90bc69d0d321b74261863f1e620dec7e0520f86ea4342906c02107cd1fe690680d30bfe3e2c6328535037a02c490785350bfe1fe2907c595241e3da47db81ad23b23182907c6f90b6e1872906c5ff0df2483430e47f98df21fe4374869d1f6d48362ec85ff0bc6034c7c5920d18c23eda906cc6506860ddc2ef920d1f8217642b586f90bfe14d4317c62f0dd148362ff8c650bc6034c7c585d906ea00841f38c610ace009480151ed8df218728ecc49100ce0e228e9c65f093146ee2ca86e8a35716147be518f839a098a8a9cffd04c51d7e3af82528ed30cc42fc876904a544962bd91530bd1439e3158450a1c315342ab85e8a1b3020c02c805f084942ce0ea85a1211f39f482fce290476394a82ec05f010541660d9832702f53f2e2da85e89edb1b7c36a861c99c704dc5c78f9d19ae338a063c0c700153d6628784fb15e9205e27d881684bf16f412f4d8b8af2362a733c2e31ccd0a1635182849e871a7482f4cf18cd633c266bc59919ad3bb6776839f1de533be7808e3f04123a4a663ccc70426083470b4cc79cea08147564b5596aa33bc6634f198de614ea75bc0110032021261bcf6d186e3ac625f91d89657288425e8b2a9d5f28842548b489447127c2598a229d4f101c82e4e99966610b459d4e95887610cc2158c049d170dd45c74e719e4a3a641048e4e9cd301744964def8dbe1b8c24d81a109e536de05184e902dd2f666d38db7041237ba05ec0e7017924be5ec892f042a081c7584e198b2607f2681cd03150a127c5454d038966340a709c76f0991097e2c9825e9c1716ac2d68eb68ed71dac5964d9b9aa6083469b4d499c16366c1068d489c17085c1058eb29c0b36546a182091a5d071e0e38eb31cfa081c6cd41c7838e34d41048d48838f08540e34d8d94ba298a6a2c5a50b462a5267ed20d17b9329e0499124824b04948b54bd99a8a34c41048d98967f10b4553470b8382401202bc0570e1524be73c820f1c31248e5a6842d167d2486607842d1801217e1a18341077d12de0ac8579006e42ca05ec26b01790e0e734820f1c25071e70e820f1cf905f60ac908f18a102f636f86d9124202f488b86c6817b02f41e28382817b248436f86d9017a05f420586c6817f02fc0e38d331a3e083469241c7838e084c1028d46838f248c6b540bf817e085c10582111c3505f61c180bd015e02c449083eb0c8a3ed41c686ad052224bc28f84070c7a19041df83430b2233f413291a117b215ac2d481c1200a039425b817d055640b40e3885f1a4e34a46838d35245634820e3cd8d194e00c40e34d8d805e1ecc5168215040e381411b874f1d45)))) (q (q (q (ReplayFast.packedGroup 6 0x129c175812b0e6636223f5c5ff23d51f9e3f386168f5f1ebc03a807712dd1ebe4d0807114351e16335902089c31384082478386ea49d22e1d29b207d13962df84e507cd029605285c304611dee31784568eef160432747738c56138422b473582521cd473345d5847617547bd8fe882f3055418f817882f714240bd47698df642423b2c54f0abe193a3b0d11703111d7629990a48eb3432439447578c620a3a2f3c5510bcd1d5612d8fbe8e7306f40c4471986ea0ef42018f548d4b00ec832447384aa459c1e7432f865e04a439c4301952629fa142c1a1061d064629d84730f5e1f1a064c0c912fe06442178a7683230644064897f050a2a141808a870dfe3f0c2f192ac832303244bf8a210322282c1428a8506022a1c37f81b310d221ac54486ef0a2a10bc53b85ff087229ac30e85c50bc2176c82c880f245a2a0c7d58a5286030c0437d80c912fe110421c842f150a29ac8628a768a8f082c107867a86032a245108285150a06445058327019225fc28a8439085e10f45358a7714be17fc180841f078e0f4c54181570d22420c1b143018322282c28a8a21064e1bac064897f03660d941ba8a811d62195429d8c8b0f92063c84a428581920a12120c69f1fc90326510826504822a1c064821b0322282c515821d14a609ac8c08a8515061bc42fb83010a8e2a2438c83270b922e9440585a123ed151e064821b038240b41559004860309ac5428241150e06445058a37064207542d083008483070437f86a504ca28dc1208a89144207540c88a0b0642032410d81c1145608745298fff205a40140b282f1051629142ac855103d607f47f98e0c848328842a38a3703aa06445058325048217243768a370322282c19287190192086c87d8ba514a6460454142a78dfe09160e0833684831724405875b048903265108265145609ac54285f701922a243768719054e07040c88a0b064e17240ca8a530eaa0cdc37f8a87036a168430b82410fde07543e68a371e32409c758475585da0bc451b8a8703aa168412040c984ca0a9c0e080c905e24012117c22d045e007c8e140c9950e03242d085468193288406480bd146e07540c88a0b06420c060f08e52847f0dd47aa40c984d6032454382a70df609ac54281c1200a0bb411f869f0dd21994163864d0a9e43ba11fca21054e064450581c1200a0bb451b832103aa294c0aa823f146e0b9c52985a10de21d643aa87f70f020c043a4c6cd0ce90906120875d0c2d0a9e153854784d62a12153c5471512288437d8a450382064450587570d4a28dc19082db03aa1da43b086530da2196454082a70eca07ac127874904310a9e299886910d6168c52f92170dd218e4925863f14ee0a9c7978773243628aa3b4c6fb03821a9451b826f04e2294c34f9009205a40140d280a104ca477434086e88ec3151c5448757148a1bec0e086a5146e0b6c3b0876584ca28aa3b0c5f703d61da41274757950e1bc4522865704ca28ac2fb81eb0b420b8412787630fee19d22a3c54714411c660c885151415151e1358a850b92064450583270dda29140e08265145607ac2fb824f0ec23f1c3ab87e50482185c0ea85a1146e2a1c126c6ff0d49064e2a685590c9d06460c98a8504ce09345358191150e48a451b8a2103aa151c544832314561bfc15d8a4503d61c642e281e11c1a386430e475f83fa07ec2ab8c928e3328ac52281eb146e28840ea81e11caa38342068cd712aa48cc1df8a5e832706445439229146e151c544860f032629ac2e38a210bda0c8c0ea86b183c23952283c6ff082d064e22085068323064420b8701150a064c126844114d6141e058897e8327064420b87010a0e2a120c8c19305da2914358826703211ac60c98a8505da29140c8850784ca0a16220897e8327151c337864a83230b6432b854715121bac1268a6b145628840c98a8504d60a144bf8a811d6207ac0dd90f503221df452987cd085e14ec53b84f909fe41c4541419394420b642a38a890dd628ac2e485f703d616840c9875f0c2d09361268a2085771bfc946424d837e093419b8701086e2a12126c5471512173451581bf05b21c6451b82ed2452291454381eb0cae1bac0c88a5303260aec3bb877b0fe61d94129824d0d9e086c8c08a830a0e1ac215dd0f5233e0aea0c9c65703d6064c06182c112fe1dec13587eb150a17dc9444191863a1a4c10e87830322064c180878505811c660ea854715120c8c14885cd07d6078472a85ed04d610e44bf45478a8e476c4bf45478e3228dc0df86fb1afa099c5108a2b03aa10e453585e30a4a151c363869b045e07845d7525782c63d0c2918fbb0312102492b47198e320994133897f1afb11045424719837e40146be8a5305da291451581eb24522a1c32b82d9144208748ed897f018609343b187790582049c0df900505da29149148a8723b61c644bf51db84d602c4542843714d51c661598a2b1afa294c510821d03d6195c16c80e1018609343b187670ef21fdc38c90f505822a040c691db0346062429292ad887229aa8edc2d912fe038c03a8a5f0de610bc33b8a77093a41b27d7c22d013a476a6bec2ab21752ebe8568a530d4f0c5410e8e20850b2a2433782850c961c0420b82d904ce28ac135897f018628840df85330cde0bb4522865703d61e0c529816105761dec3b28253049a48dc2f9821b14ee) (ReplayFast.packedGroup 6 0x3d4440f842f10cd20b627d850f112d205e011801501691f463e884cd12c11f463e880b10bf2009c00e8023002a21923e8c435003a00542668fe880e7009c00a811d00e5072619881c8865f159419744c18cae13022fcc435105a039c15a834306824a022fac343068e24543b788f489830b8c8d8432f8aa6191a062c5650aa60314323416b928e4adc41e40c5818a4ae41a38c610981031642385f5018a22dc379843506820d14197893f0bc64ad44a5842f108202c4208889709f205540b5432f865e10e4420432f86863194214894a818b17d413580c50046005405c40c58bea211c21a80c5065e22447fb85010f8e1cac72e88b0865f178c1a08345065d03162f18341068a0314197c5250821031627d88470de64ad434b832d018a2e0c44691eb10f617e439e87c5102206e442640c5a3d6211c40b92b512c206d442386f302b61a5c19680c504d620da062c435108e3fdc3e881b502b620ec46688d3018a0cbc42a483b908e1bcc196843506860d1c0618f9b024e20ec47d85f91962194c454483b886a3fdc3e881b50de6056c1968657065e32c42fc8866906f20ec4148d91019617e4665881e8beb211c1a18345068e4a2441b85f512be259c40b8965113647ac46b85f924f6253a44dc343068e205c4b2876f120a195c34b84fb065a10d4658873d11361f1440881bb016221122fac8370bea10b44a592b70882210249dc447203d17d6220893b256e250c2fa85f723d623324a1d289088224ec21692b7065a211c21a8947102e23ec32b8cb10162223249dc84706860d141a3883d102e20fc216927b107520de4a8893b1286110441b493b908e0d0c1a28347085224ec21b895f12ce205c93d896492a34adc49d8429085a250a49dc94f086e24ea423d1db12d21104423842d256e2542896c1bf02c244b28edd2b512a210bc1358846a39b20d48c3c42f0882249495a8930a06b10ac21d894e9fef1bcc38d4fe981020ad2464c32d066223227bbc81f256e219a682c3211a093be60d881b710453bde04287aa9cb706e47fb4df38e02105a6f4c31f206923ee1a1834711f61dbc4a44d9186860d1c95648d386860d1c462876f11a52e0e1a183470caa195c8ed4961886a0ad40118c7492af47ec3e3493585b64732439c45f1e7121ae22d8de88e130d0c1a2842d1eaa249225dc0e70f5503ce31280f2886b21ac384849d230e12ec4398435097e24d2439c34106860eec43044bb897a12748c384bb10e51c264ab85650aa615842ad870890d7127c4b0886a8e1312cc3844963834a1ba2470c341068e23846c8846308da3cda470c341068a0d1c6f58df31bea37ec268846111c124a615a80e7202d1d4633082d0839347ac46840f381e60be40e487511fd123960b0830a91c3256c8e18b831112258a455cf55128d20b600a83eb256515a641692b711c910d61a0834307750ad61a08343071e0ad2142c27f05a20b3c36e8284856b238445591f1086a15a44948e5b1d5a082c10382b51ce9396e10a8217041e3a4c1588e169253350c6ca8209041a34bc1588d66886b10d44948d95042640ec697492991560bb46b34435915640ec17691f112520d0c1a28ef91dee10d481c8f51082a2492494c211042e39d215ac2b5125123861a08d8106823cfc10a903b1cb522ae7bb88ab11c23ddc8f590391c2e083c73a48e19a5e22ae8f888e103aa22aa7bbc553002a3dda772cee506a11e8e3d1834ca577134488c52b98a3e470a95bc343068a3d520cac31d032931a628a81b50dde127c63490b50a754ad61a1834522cd47ae13291ea9fd70c847f552b3804602e2958c5c9038d4abe1658200a1f7172487d52ad90621dbc41f52a983320cda94dc81f1046413441e528d8a1e13ec4118b8310814a2637986f512d1486e0e3892f0d5e1eca901c1bf200947ae1338f5106820d0c80b83bf13a9476e440876f1125470e1a2834722e5222628a850d112101ce44880731111467e26191878cbe461a85bcf211e5211847894f518c160d0c1a280dd084d3b4e0d0819b03113b067a884651c01389e6c18f2b1d8208e47284d839b06389c73d4d9186820d1c7a68f3d08ca37ea6c1c237047a3b4a68cc6f9216d01ce426838d003a0d0400a8823010201cc6c8919f1b06119468c519f88c611846894d9186820d1c68a8d9108da35fa5c1c1631705459e2ff841e85531bec0df82a892c312fc254916712c2197c4ab50f586860d1c094812b21e9459e24e84a9230e255a7c7c0dd1f1d44b6188830b0daa0aa61548416a25309fc79d50f591fa1dbc4ab50c99bba378c2688ddea14b057408b81888c6718cc2285095837e0622848c57b0bd5420e37484e70ef541c625d84bf14613bf66ea8ef308ca3bf2832c1550a2605ae18d816aa0b3028c1f450218b6616d43745009897e04a417190e49ef70c949014f358c56193a758d00d1422044451e4e618dee1a326c5c4230b85328665089ac9afb153c8944c939cb639b42328daa944304c45104c8b8c56115a5f4c6e30db21a321efc0d707bd2ebe5f48d8b1cc215bc72f4a938c7218fc2b54a878872271a53fc6ff2551294e32f866b05e908b6118822d0b820c3a522c3fb07e23cd2510c65f092d0ad615a82b11e0211ac6ea4a0b881244b2434cdaf053638ca29cc539056d0f7e1ef8f8a901f10bc53d414f895a04ac0a78d888e67)) (q (ReplayFast.packedGroup 6 0xd161a2889509f6223a1a2c5010a1e256213cc0dd0c16463a13bc2091d8508860e58013004210d405a421f839a1eca0f7c0e7040e35ea0ecc0710299075e45088530aca230c2fa8345118e207416f85f903ae17d417985691181075e42985f50036072c00981d7072609ac2b0882683af17d400d81cd039e004c0eb8e7f040e35342ad807e83af075c0ec881d068a231c2fa85651186088410f868504121c2413c827703dd1c260e88ede8d0b214c2fa801b039a004c2ad882700fe01c469e45f983a2072c0e681cf1c6a3b5c75a85f91d191596450868505da23040ea85f50ab61592342c1d1039a0b4416786d7010117e6110821f04f209dc0ec81d703dd17d61a288c70bf217d446045f98bf20bb446182f311b2195c42982d9068a231c0e581cd039e1a1413588d50de2168433a87f50eea399c17c8a2d01ce354a342c5f905da230c429812905e6236432b82d9104e06dc0388cf68cb3354c17c8d5c8bf30d1446381d1039617e446082b70c3e236c18f8879245249fa30fd20324e117e61a288c7062e0c6443c920311b517d618a88a08ad307541a288c703a2072c17888c304e238b22b2c8270036072c00988530ac301fc0388d268ab7072c21ac1cd01ce1eca1c9c8d9039623542d08e5286e7008400980b4868f1bb487d434583a2073c4728879068e0c2c0cc830d0daa0cdc42981cd03421b7416b88c3068a236c17988d91eca233a1a3c1d1039e159c2aa902d0c9d008e0b68022868b07440e7902c86871814131432f85da105a189c6dd0dae4aa41874269861e0c2c0d7c5c1184505ae10782151c2d04b600a86fd206d032e910861f1b11031633f86850dd102160c3809b2109020e2208437134501ce32e859a80df00c43a7402383a2073c3548312803b13345c74015819609a481d801d002a47ac81c80730046021405f402380e606bc0dc806f0dea008c062843502d610b4220832f0256439439187c90a76020c914888925364adc38589528107020c2b4407380e604b21a0ce39082a38ea0d7c06f035e10b47bb412d886a24a2065c347019601ba041c083068e01bc065844102d620f41b9812c810701bc216834706860d147aa892502d604b44a384f909f6020c4a5412d80de0d0c1a2842d08823ddc197812d115620f2197c949256e20fa096c06f0dea008c21a81b90256043c8de40cb8e124732041d1c30522032a039c689018901be0d7806f00e6008c21a832f010605ac8f5826b106220fc414881f025a07ac8e54083865e06bc0378073010609ac41a4083a3d600742ad8201068200541a1826b1062020c41481eb1a82351c1c98d3e865f158449881af065e21122b0c073120a01bc011843502d625944388659025a439439087750ac20b020d7c0e1202e06ba2b0c1eb23d6235a0d7c85f230e005400e80e1010606ba1b9c4f9251901be036885f00dd09a6036885e80df158400e80730ab608041a185651262218447b826900de232c0f583731d4a085481d8e1086e701cc47b893104d2232c0f5834318ca24941a285f5244a15c41b945f586820d1420a8ea086e707ac01180c50cde16242d387d70f2e1e743b18cb506e5159603681ae8ac315842b2886080e7031417880728acb01d440f456180ee01c441a432f86860d141974553a44635b226bc6591275008e0118347871a00741a0801506863bda197cf5520690ad628791b8850b03042134023850a008c43083410686405c1df42a98d8a17ba142c2d9055106be1a083430f55008e011832f050a0cbc21a81af056a0d0c1a384d70ede131a26bc02304d60b7c482432f835e217a154c2a701890a1621d8708835f039c011d017004505ae8cf80c4804710d415a82d9004601ce06286ff23d601ca040c19b066d008e16c80c523d6141c01188c90102031426184351df20b7c47a88ff106223f44628881025601c40618155021a135a040d1eb207640e400e801501020b6405f4073866e066c81c807280470b648f580c50dfe105c011833703360b7c81c88fd00e7198416a40278dde14ea011c2d90046031437f91eb068e0d148458027003a0d042ad8015023a05ac19b882d0a56066c039810d1bda3b048948203041a36e2039c435004e005408e8023068e0d14845852b11c2031437f8337038206bc8f5889f10f6225c03988231f32130c3e487c511261edc7e38447025611fc36886590fda22040f4828481971594065416b8aca0b6401180cb8aa6193a011c0c50dfe47ac01185610d3e0cdc0cc82310621031640b8347068a031484580cb0fa206e442386f3086a05ac4488b83105a43b20b5c0c5065e42ec13787d1108e10d40b582a90aca154c32642a9818a058419790bb0d3e17e48d288f90a4a0aa20b5c6f30cae04a45cf40c581961f440dc88470de60cbc2fc80c5086a2444485888502d64ae4292891709f620443e487230fee20ec0a5810911c2132423a85f50cae19da41dc32f03930b6490140cb908e1bcc3e8832f0bf2031421a80cb1222242c81192b90f92245c3db816b209a0b8c95085f482d71f440628129025617d2065c347068a422c42386f30fa210d48f58817107607244ad90f511a23e6c06180cb02d520ee42386f30fa210d41a0834320d601b494082b4902f1f4417588468fa31f4440b8341068620de07383be902f031442e832f102e008c2b090ad0462) (ReplayFast.packedGroup 6 0x4e0eb8021002607bc011821f002600840eb81cd039e015c08d821d03d639fa08dc05703e2004c01081d703a207340e781eb1cfe3a1c17e8271114617d434286f11175015e0f880230236480c16c86fb002600840eb81d103960734125878505760cbc13b821d044a088c40d88b31176213c45186f10b423a747298edf019607b40ee81db04ea09cc02b42778042208a125c0130042075c0e581cd039e229410e827683e3004c01081d7117207be10e8822802707bc010801b0026205a0f7c11b016207440e78023205a07c448c8909004215542b188a70bd6172c0f741f183a2073c011902d02361fe42b44021802a07c408d80b1086a008c0e881cf205a075c2b381cb0aaa00842b181cd0aba09ac37d85eb04fa1f7c7dd821d062a483412580bd05f60dcc516855b0fa115a648684291211156e01186fb086a046c0e881cf205a075c48c831503d623ac1978902886b07c408d8435016222b221ac11b004607c421b842911721fe44574373886e10b449c42fb81a63e2a13ec919086e2422125c8eb086e238a0f8c2fb00460dcc37c811b03ae006c0e581cd039e004c0f88825043a0c54415832f00fe20bc0f58e070ec61f420f8c11b00460dcc37c81bf24ae480c17d81d7039607340e781f1049607ac13e821d1c0e491411e85e31d0909f645d88b502b6075c06183310036004c03f827d109d092e0eb80c305b20cc40e881cd086a22ec45a88a502b61e14459824b109d10d618a81d7043a006c0e581cd039e004c03f8435065e21640388d371a42082432c443583ae030c16c833103a2073417a88e90f96215c3c2815b036e01c447384ad02562b020f8c11b05f6006c00985f5057601fc0f888a5062a23720f8c1d703a207340f581f11146213c13880711a7107c60eb821d062a07c442b42fb823607440e78023205a075c00d81cb039a004c41982fb123617d415d88a710b601fc46f88f303aa01c40f58d1e85f707440e78023205a216c379855b03a2073c011902d10660dcc17d843511e5156e08d81c9004510d60e881cf004640b40e687851226195409586f9023610d419788de886b06dc0e881cf004640b482d890e85f707440e78023205a20cc0eb801b002601fc03881eb0fa2229a13ec1b70e6a0be40f8424b895a04ac0db807115810886900827c83e3075c0e681cf03d601c469b411b823607c41108877036a07440e78023205a229c0aa81d7066215a417c82fb0bea213c45d86f3097e10d416c82ed114a195c64a873504961f4a21ac02303a2072c30f82b686e7493c0eb41f18236008400981f10ab602d20f8c1d1039e008c81681d7043a00840098569046e17d442d891b0de612fc05a81d1039e008c81685f51236075c385826b05b20bb448c85a1194a23ca08dc1f10236008c10fc26b104a1bec21c842f115a4314457411b83e207440e78023205a075c123826d117207042fb9005023615a4411411b85b2075c2fa82ed109e22ec08d88a483e307c40108013016a07440e78023205a075c13581c11232401437a88230ad217d4176885b123623cc25f85d283e307c418d882283e30dcc0e881cf004640b40eb826b113217dc41185690bea1c2c176884b113a0b6443f811b83d604a432b9208804b1e9c65340018c4a00040f8402383ae074401281cd039e004c4038023043e22fc0f586ed086a239418688770d1e1a1438488a3064a042c08d8db48d0b075c0f585f7066217d445d884f0cae1dfc86e421f804615542b1821f04d617a40eb81cb039a073c0f5881f03ae008c10f85550ac609ac2f481eb039e072c0e680e70fa2071c11d8a2c8047075c40385f70aaa158c10f826b0bd207440e581cd039e10d401188e51042240443f8907114a142419386ed0b923a7c72a82090d09208e0e581cd039e09de73f82771c4110d610f855b086a17d493f41ef8396073474f81ef1ca9201e2aa8563043e09ac2f481d712d622e440381eb1206208448c831d0ab520860e881cd039e0c3418586dd1cd5201e0e881cb039a073c403891911ca2264193881f9cfe383411c8e9e900f075c0e681cf043a0c7473f47ed863a087476247e783d6168440346858fce2e9210fc1d7048e09b40eb833103a2006c0e581cd039e004c34287ed117e209438486ef018606ec03f821f103e22940f581291a3e34e469b829905f2228c45385f50046239445d88b510ee12fc7cd481f8ace07442aa8563039a15743c288b3103a22f41788750903b04ac175865519ed1fb600d80130fda205e03f821e8fdb1a1438081d70036004c40b843500fe0dcc19787d103d6241c18e88f28fa3072c0e681cf1a3e08dc69b468583a2073c3e8882510921fb4193831d0d09205e0e88021039e004c47280b48fa301c438487ed0fa221d23f6c06d043d1f46193831d109607440e788e510b51d8e0e581cd039e08dc51647098ace15542b1855d10a11a1641988e5104119660e881cf0cb117e66638cee8beb48a42fa421f8396087a2fac1d103960bcc93882b68ad315a42fa88a70642220a2fac315062e21da2b4c8a311be0c6c43e4435886a228c46f831d11e110d621a83190646229a21ac8bf062a24720ebc1d704ce10d22b2c4b11f31158637c90c2886b10d42b281d704f211042b0456583ae10d413c8843085e25322b0c42d107110d613281d687273a5c78482091c89))) (q (q (ReplayFast.packedGroup 6 0xf8c37080f1022a05c4046453180161b6c94a8c82868f002c027834700132554004434783e60fb41fd805319e6013c104918d03e60fb41fd8173038a14c429a8c8d068e320a372d29903e51b860059197018e082464246dba31a013a26fc03901ce0d467eb80b883e70d4402781f309b24a5c63f41f386a232ec005820d018d013e0298703009e317c64182150015014e0b981c50a6214d4029404f82e6071488b800b0e0607cc627804f18fd07ce08987030ae607cc1f683a1006e0d3c3c8821509be29e43ce8f8518ba10541b88ca7009a11cc62941f38e06316c10a8c7e809f0e8408983ed0e06163c02787910f3a085426f913f03e5150624f84b314c10fbe5f784a914bd0e4600b92508673127c51c41a98ab21932091c0c7001608248d381a902462d1c64383ef18f218b41488541232e031c0058173038a457c1a88c7f074a0ce21a8c173222e071219ccc8d0ade32145a38c8708be044c63f8339006a0d447ef87930a9a1c1c614866f0c26169a19ccc851902323463f8391034a15d401a8ee48247469c1f7829102e6071436d8c59189e3154152812318990a5600f823283530a541f78ca903521b9406381e905aa3e3419c829507de32a431682910dca06a406381e905aa0a2c008876c87df0a441f7829b0a8305cc0e28cb713910fbe137829507de32e42a084d918b21b6e005820f018d14ce4c084a7130d0fbe1488c7102e632dc0e2434d801a3efa14ac70305290d2e87f828a852b031c14a82d906710a5616c86e5035207a416a82d91f1a0a5463c829318f90d1611c91aa86730ce41a28c6f053e31c21a2c2a3054a32e219ccc7b18d60a8463e41e7990a44ec63541c3828a00d4874878e80030be400041aba35a0fa208ac035022a3fc41a641a588ee20020cfc99909fe26520b9c173168e031c005820d02e6002c0898345109a212c41e81c307d614cc29a8cbb0ae2132442884c70cde19041c68849023e0d2c4e4879302161c1c572842d0b4d05ce2998173186e079c06381a9001606ac0cf81a50dcd079e0f38173018e002c299820f186e318a0f3c173018e002c29984d9041230dc64341738db61b9434686e109b221344258641109218e433780c70016044c1a29197107a070c1f584f90a6208246438c7f074a15c41a587930e0e169c42981e70a8205cc19c83ef15dd214e3098c8c8dc31b6c4258641018e002c27c86e109be41e43634345868a002c063820d041e137c1b58c5690a3213441e8a0e868b002c063820910a213641a28537190d2146063800b068a06ac0d486db0a66067c0d286e50d1a30dc373c20d1985137e0f48a79041e313a1a2d01109be0ecc06381e90dce1b942cd81c3109614c441e834509f21b8436d80150bba1b1a426c6e110961b6c27c86c71096070c2f1883d109a14c42168f58909720f4428884b15e5214627d8531109f143c2868af6909b213428285310a6a143c573484d8a6214d427d8ae6909720f429885152305212641e85311742140455e4845801e007c090484196a213fc5a5483f8a1a13ec5ac483d907a070c0588535107e13ec27f8c27085e27f241fc5310a6a20fc2178c20907f27e42868a00907b069427c81c30162067c0c486e10db61b1c2f1853513c221321f7cc8309a232120e1c83d09f2067c0d281c3108221140c441c38a620fbc4258535109e070c0f091971f9e21220e1c3ef0a62462c0e18c83232e413c642883f18d5213e42784fb03aa2ce2427c1d51669213608481e690972e5427d8b9290830fbc2988840909314c46428c7f1812320a423cfd914da12cc605484587de13e437086db0a6614c429a86c7232a46248218641182e404466e8cf5181233b2421cc1909f6303a420c8410a1a13ec60d4841982613fc606483f89a2118c606483d87de14c441e850f243120f656e84fb15b120e62af85510bd50fbe4f783ef10720fe466c4839a22a20e2027c04f00a200f241dc00d229920e61fe83ef19e520d6258902281030bb418991d705a61b5404048338dfe020479d48318c36499a417c5db0bc21552416c2f30e1520ae01c90aa9053190c31d8554904f335c5c74807a3020a3a367c80702621252128c2510d9e425a412cdfb1ebe37b23c3c21d0f0e4272411ca231d5d018e0338062861f05b435490f908aa0c3a410d12107ce16fc363481f837e058c6308523215d206e06d8028902f335c2119242900f124c5c7866305151fe602491068fe316448dd47d38942195427d84472066204200ac01515251a9600a86a48fa30054863477f802a4a2a350c0150d41059e00a81668ec70054858415f802a057a3a8c015242d1cd600a922c8e13005491c4685802a423232cc0152495189600a89408c3f00548e0454b802a152a2fac01521ed0a0600a82808be3005479745d3802a41022e5c015205515ae00a8fe08ad300547d24563802a3f022aec0151ee5156e00a85f0805300540144555802a15aa21ac4b319650f7e5aa81d506e72f9c3e54347880a462217ec3d305f50ad60e881cd05de1d4213ecdd50412368a13bc57500f109d651687f11a4109ce32f84c322f9092e26483c283bb06d40ee4225836a0ad2111c31d068d087e43789d283e3130c90e41ef8c060f7a0f6c015048e075c81e41dd8dde41ca0edcc2f24e9046e1c691c880af0c948bf40238c56323a010c1b11eb9) (ReplayFast.packedGroup 6 0x2bbe5778af31ca608446bc4af38426085c6934aef9dd238d410a8d5e95cb2b946bc820b1d392b9610b820d1a7929b65368e351c1a08347294a6d94da084c1028e9c95bb187c16a4acf9c7e3c0410a8d66958343e422a88fe957b04540fe412d8c7e04b2549c78519ae1dba544c61d1f862792541d1370c39209e413878494f33a3c1078d6094db3a341048ee8945b39446bb82151e51213e27d884e9447057c3174383870608dc5168d50941f48cc45082371d91259e340896693ff0c1c080828e93e3177c2ec89ef8e6a1aec37349ed8af6191a4f0c55d0052014c08082d6917b22f40294073876e01ca4e9c57b12b1272600f916a932b35a478282151c8125ae377905092d32a0c27f8a8892cf1b844144965818e04724b0c1eb0f2d257e24e83c311b9256e00b838a92b30f8c323495391661322488c91116d1254601f925a929f199c2cd46638ab62f949208663105d234633388d0929b3a3c71b82091de5252e10682131c1d24560e389150eda083c4a4d05f047a417c11c8ec2928f217c5f88ad49237246c69a4915922a08e411e8e7e92873a5c784820f1ad924fe49f83af07463bca2c1ceb51c6a08e477541cb8396160c4148ff292831b5c8ba493f9ac20e846b5493ba2d2304249cce230476391a498c0130029246e48d8d54803b0074265476d8eda348411d8d269253031c8cc49258522192a3b6c23d047235321c1c3831a590d367f9876d0a9a0d3248ec54d0ab2191a48dc2371af524669178ed0922f02bc0144549897e15221e5c5b107952456703823b1c190f2e04984151efe0f2a489cebb046e3baa488c1eb1771243e67d8c36921b17040464901860624021c2c009070a014a485c54d2269242674f8d7b041e3cb2483ce75042e34ba424c13710923e9a448c4ff11210b4e46382d2920b231c16b49038de219ea339c6730a2a13fc57a48f98df223e40464763814e1d8a480c05301fa21e247fc6a919b51aae37086aa91fb15ec6be85e891f717942ee88c6917b005c45e48f98dd20e2433185d291ef135480148f587ae3e2a479d00d1d622a12478c489099123ae004838891d3214c0fd48e7918e0232471c07f007e0eea470c5592005237e37b8390915b1db47f9800d1159237624e91e491b7045410048d9811a0454463820091af0b2c04646cf9f521b3a46ac5b50d461552469c75d0cce1552468c37b0b35233e3748fd4919b10b44f648a9915234740a28d9691973ff466648c98dd20e1a463c6690cca1552299c9ff0a6523160b384f491873f2446145bf8b7e0232461c43913e123063408687011922fe2dc8554917b007c09c448d891a04e2345c6830d16023245dcc230a9e3ed245cc0bd235d22de7af8f2308da378245ac5ef0d321552459c3bf09160f12458c099045922be04b80b4915b153410048ab8b2e4aba454c147028237fa453c20102be157402948a58346228e0ce81889143228469483af1cbd22861d083a31a6506160c2818100a50aa62bd82a8913f3dbc1df489d8d820f8a44dc045081a02e244cce4b082a39221c2c48b0709225e29880b8840704541014895a2fa15ec39a489381f200a2447c0e901ca014a23dc7c90f8a1edc3dd847b08fa1b3444748918d22009c3e487c50f6e1eec23e888f831e1372446c0591f5922262c08f34910b22144448973022225b2444c10d021e2632442c97f1382042c4c948838346069c083411b823643ca440d0710f9521fe2ad849a90fb006422c487b81fa04e208dc11b085e2ca243cc1e705152186430842b10c210ec5cd487589da21c62df83e889d713ac4b145d58b5a1752437c6a109e9219e34e816e90cb02a40144861971a10b45c3485f8a2a13fc567485d82d20594014485b81460f9a13fd27521b1020613f808090b32e9483a905290af07b4131485584aa0292429c06500c2014a428c1a31f9a3da43018424909b016c03d884b80b2048a424c30300a520f6344854d0c9920c6078882b82fe014a400c3f325751fc605080528f83168417586788f5b1a4c18f92908f271e4c5968b270b8e2cc23c9ccdf17ba17345ff478f8af645743b286270c521b9c2f4477b8cbe130c346406380c61d5e3ab81470286368a3abcd25028a341a031d2311a5d002600480628e770024855471f801220aa374c0090fe11b9e0048830818b002406246e5801248fa370c00920411b6e00490828c6300243bd462f80123402304c00916c916360048fae8ad700243ab454380121822097c009025d114e00484528a6b002491e45318012478226ac0090c5d0f8e004923a87230024924434780121f020f9c00922c9079e0048630838b002486b41ad8012437a0b9c0090e75048e00487ac822b00248054113801215aa078c0091f2d031e0048f90811b00243744053801206b2027c0090c5e32b201ec009039a1aec36085dd20161552005c54305790026004804f007205cc0e280e707223e8a004c9c900a6031c0058009009e08341048cbf09b2320a004c08d03e600d400583470b1a1e4c383879b0e3e15c408986e502120d2402781230e0603c42d38009007a082464084d5190e0f8c25f919703cd03c60058613252a3232004c1f3006a002c1a3858d0f221e74372804f07960022046c04f0a62463494b81f3006a002c1a3858d0f221e743728349009e048c0b981c5018e0f2c64084d5190e)) (q (ReplayFast.packedGroup 6 0x9ac4bf4533869a0dcc1358a3904e2261c1e283c31fde02fc66b81ff085e10e412d8a7d14e6100c7c5434d94724a941a643df9be602ea1a6c3a714724a941b9826b147209c41e283c31fde0f7c05f849324de1fe475c834d0ead0f7e29983df20890dce51c83731702241c0e98cff1885241e51c837317022b3c51c8cff06e7078451c89070f96292c51e85a104e228dc5178a3506e639d41088d94946b3a2c51a4a379472241c3e58a4b147a168478084b1146d292e51c89070f964a9425f83a6921f1fe41e249079472241c48792a505ce2a52487c90703aa28e466a8c42920f09c45c48b7f03aa241c51c8b7f254a0b9c16d8a4b19ce09944874ce7a54a0b9c220898696ff09c45c481d516fe16847214b7f83aa310c5bf8a3919ea339c9018a1303aa45046d14ce799ce33d654c88fd248d310e1668ff31c7d2dfe0ea827118862dfc673d203023d2dfe25f8b7e98871d5c5c4cfef07892dfe0ea8b7f03c21d5a5bfc4b303aa28e48508c43064638d2530c82f24c1291e04c8a4184b2477251cc27103c202fc53f90c093c3389411d8e4e91ff197c41148818a960bea255ceb9069b08dc577427184e2291c1d342719656078413884ab069a220467c434da54a23fc0f082e703aa2fd41a68b891a5d12ae67a827193c209c42558a4693c309c453f8b7f05b60b94520427184e20e9a23bc26b137509c613883a503aa2782138c1e1017e28e423b80630dfe09c251cc507023d23fe9528a6505ce28c2249cf9d1ede124c24a859719cd11de0ea8a3884e328c47fc8be90d1a0f8c1c88c87022a197c52081fd1ede006453082551c72479c23b8e2b1c7a09c422c88ff149d340632f917c99fb1bf405f8ff914fe099c55e4a4783c233e2255ca470dfe29fc346865f0955291e37f8a7f0d1a197c5234cf9920e08441098d9493c312bc4f04cf7817e3fe437f8a7f04ca2af267acbf5074d0ec61d68d24874f0b347f98ace874b0e941d883a71c863fbc77943a59a4a35ac7f783a51ac12e2603a898697034a9451382e7142d0d36952826b03aa0b9c5328a950b46365473a820b04ca0d347564a39946212cc5c444ab8956129451c44ab89560b7c5c04a4785ca0b6c52084a5148d2dfe5bf82df146133ce7208ee7047a3c1a602c0fd051921ce15385070175106e95282e718090f962dd83e509d2106c029486b8a96107a412cf5f104a11a443548259ebe21cc4124c339bd637d42308dfa916f22dc787496992d212a46194cef88c63cda583cb0708762c4a632c55f18c9278625e8a3682d305a44f04ced863a25aa65cc03912aa215a4faccb9085a11044fa4ce9893e12cc5474c03885a300a671c4c323a528d62168a3499bf08247944cdd8222043c5044169803e05a40294cdb81ce330a66ccee11e6e3ccc0798ec69987017c6614c399fa230e2665cc2f1ca5331e36086bb11cd30ce61c84ff1865330e01c807e997f10ac5a1497d82ce13da407c97d0882203a1a8c03906a132ee6c58cd6945f28bc3e54cb9940a10bc6184b1f85d60b7c58f4cb7806a411a65ac429168532ce2ad8497076e126a658cc550bd92f0e16f8bc291a323442b14cad8822109482c4a2f85d628ba654ceed23e5329659785a1165917a62bd86e10d7617a264aca3d09522e9a0b4c2d702d228ea5c1c6370edd13ae2758b82991b479c07ec10101fa014a62dc7cb0b4a16845c64c1d983a316a644c5bb07cd301616d8a4a95ef1bec57b45bfa38a0f8a2ddc5bb0b7d29ee21d8bd694bb363452e842b14f527a67e489e9085e30125cbce9519f92e465c8842d172d26fe6748441085a26fa0a6c14d037246ca5cdc4291735321e1c888da92fb2614216897c990b17042de88c099070b940644a2f85c228ba640c97b088229c263fc6610dc126f65cb8441137931f62a691328503198414044e189923e9c270876e98f710ec59d408381062cea63cc657025247ba638c9e318df11046074c6b9e1e05f47274b598dee2d624b3c68712cd31962a885e898c73cf40be8e7295f3168c2d28af898bf2ba4217899698bb152c2124c5b97be16845ee4c5995be10b456b4c5795be16845704c558af61b0437085ea98a73fb408a4c4f9822168460745e78abe179a626c011202530be61782a505323712617cedf053a3792426c017109900f62f2803c8a37146c8854435837210d245cc26b11710d162bb8344900f18b44034c23836a3e4a3b8c62d0ee120d6379883490670bc4419482f802620ba042c407010927fe31a89fe9843177c2ec80130aa9306e1708ca4966719ac6714281a3460a024d1c9a3085e2cca60cc5cb0b3530367678f451d560f2c7a44be781be014a5d0cbe7174130268c0919097e33d041fe8f3c97df11742358dce975305545d442d3895e1502167c2d3039a0b3a5f3c3f907fa3bd231bc63719f22062342d1a30d092e9624e920a97433c1c1fd8ef085070a0c1854b9f8ffe3784727829d1db52e56050823495c7436c5714b83835a18c2571cc890a1a143c571475d8cbe39822e9c5df0df2174c2b1875c91a7234c04641dd863e0772485c1fd121607ea5b2c6011c312d6639a86bb01192d2e05380ad00511aae0b186aa968f04d43b14b2ba39e2caa59cc6f3233a20d2594ccd7077d2bde34e808c95eb406c05f4af3822e0464014416b9c0a05ac75682071ce91aae4b181610d55) (ReplayFast.packedGroup 6 0xe7c1b94cfd858a0b1c183c30712c6014a25bce53096e3c4a66cc2091a112fb65ff842d17d9206e20c83be8c1b183404640d781ae206a635c86d182b3d8c5ee4c09884a035c94f4c039806305240ccc091031272607e856a916f209445b40f398d603cc0be8cd8932310b44c84125824a46224a7c37f129d13be2289003139213ba24bccaf092d26ee22089ba875b38cc704820f1a450e7e1d6839f0756361267dc2f1099933162648785198a1dba306c1150c1933de6ad8e89040e38ba64fc6f1193e240a67acf6f03fe239a183c053060e3012679c55d05ad18ce34e863291a31b7c4684c5398a63efa52fca5f00e2275a673cf9d186d13ae66b81fd11d238642cb81a1034613ac24d4cc5820a460440c49ff83fa23a44ff81149977040c6db40f39cda389473280f31c6132be36e86e311a5216e2db885a995343447b780fe990f03fc7b78f8e950f1ba42aa49bd950e26f2621c441093e12cc4c04a87886e2a1a31dc1370cd618ec3b74c218306225a517ca2f0ba1219e0fe81150d3e07f40fd88e9022a005c00c88669797084410b8e78860b0c6c1938bca852b170418282950ad513de35084f68a7f331429f47f1813a1fc25f8c011195d23be29888ee97df1224532495b96f608745e841ef83de256a242c4850db52fae37e80130c7218fc2e5861c97a70ddc1bf84c696ff3e2c43580db07112c7e5f6842f13bd255e3778957004d2b3e94385269593262c2178aa6951f2a8c18f8b2092371db448d4381826a0e0253ec1bb004d29e62d687408703036c1c0490d921a112a53bc5ff20f929662668062946b2fc41fc83fb1ead28be386834e8417366c10b820b1d05289e04f8052943f227435d86e9184128669528a3305ce29ca4f0d1a10c39257638180be927706ec0da896c92330c6c5e94907864e0c74564441b883628ba47fd2a71dfd1d5e01880371a49160e3ab8a770b05233e54784a71531231e49d84b3096229ca43dcef31ac2085471b40b78a6202da3a0c5770e82077a2a0c4d508a10fbe2a083ee8d1b168c5ad464381fa0a2a1ecc40f01750c4e3808fc280d70df4035422b8456098a138cd2d07963482031c06304e2190c1ec8fb50559018e1ec887b00c60ab41898fef118e23fc34689071b2a1ebc13288ce920f168c65248ff9ace3c0477783a91949231e1ec89068d1b28941758b5a87b3018c1ec86ff11fe1a3243dc8c722fa197437e8be91ff20e4443d826703fa0c4a483cb890559231e43d826b00c6099c46387af1ace0ab41898fef119f335c1c78a1b05d62cba463cb89055a21ee03183d911fe45f2438d03f119e0d0a432ca1f1449201e59e82eb143918ee2758052892702bc43243d980c633fa1d3cb1f144e0b8450c42d5918e0b521d2d16f1bf2098a1a6d2030e1602ea189c31312b9019e033855b10f50c4e1a683131a8503fe30580fe80c7018c38182ac86e70dcc6ca83a11b010dce1d783a31e7d0d36106820b1b290c4e10b820b1d590ab667c8ace85030a0448c823d04723afa140c9e11ced03fe06e826280c703fc1b980ff186e018c14080bf055a099c67d42ad808a3dbc2b6428181fe241a0f1c2550ebe02048804147813621c207fc063002609c437e82810c82190c07f8fef03c63f6c156801122fa3fe432f8735227a48a419b831304ce0664886814701922094297852b07b213da140c0630dfa004c13880ff03a63fbc31d8643221e3f6c2e5800d002245f47fc83a50cbe321c89e83c507de2fbc53c8ef281ff33f4031c70301fe30dc5fa8a35050209c405f806309260e9c7d3866b171e409c0828aef01920d342588a99063a29621d3c75f1ede0f042c0911314ce444415b40ff8e0629fc1408a3500c602fc138863b0ebe3dbc1d3865f0926474c79880ff100e0ada1d3ccf7074d28d67ed80bf04e20abc53e8a35186e1604024849322ae480c8894a7d84e248a44544147a036051a1a6c1ff15ed051e0a38145069a342c11d8d1094cf40140cc8ffe8ebf09543af4a65811a1ba433644ab801a49721d3c0c9093e26042208a8a850309c41408a6514ce1c0c57784ab14fa08f465483c11c860e9c3208a4a94fb02fc57784ab24de29de11d823d1c3d299e7f791170a6e33ca532c281222a0f145fa893f14be0b4c32f928e9497298c2d08a64946f107c2118e18922732ec1e148a9a3321b4c07b80f5111e23ba3abc9131c890ec602088a901110e9e1d88a630b92299a140c27105020dcc3218fb486e73fbc483428194961d5c140837309550a065258271050212fc51b892921c217b405f8409074d292e1388281017e292c2558aef047a08ec70f83cf04aa49bc2ab895f03f9292e1388281017e0abc8da8a34874f0f1440b895f17d63e3c0fe4281817e0a043ab83a7095608e45258eb8850302fc5778281095608ec11e8e1f149733dc7c442818c8202fc870804124520a0251cc0fd051d0dce11e8aee80c7051c0a2837300c528de031857b017e18f4577803d046e45bc75c4a3597ea30dc1e08fa71edd24a620685ec920f0f145fa48a981d2039449444ab9e1235b410a8e44874f1904321836909550dce1098d1a869b22a486942818da6047400c8281040109c651c827117020e9c51c8cff04e30dcc138834d078a0f0c7f7816b0a67099c66b434d869a0dcc51c82710a660f0c2588907085e30dc1ba8a76920f))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1f243db9089153e281c0958d89090211f45588653088a1bf45308913157d0536135898b087a391c503826b15922a8c552855f04d62b242ff898b03762a8c552849d00e2398420f83c707a62ab42028aab09862ac455486f305d613ec408814d0f921f1465587230f76402483f8a9f01022a82202caa304d62b245528e610bfe107c1e9898b00e2101440e8ab0880b09ac3808475155a2a8c5529261155215042f085e3080a0efc29e8cc3088e40546fb8f391cde043c0be4e618bfe09ac4c5836506ea0ddc555873315621bfc1f18a608abf157c85c8aaa8abf0eec2ff826b131621dc1b283770e662ac453092610abe08d444a4e47886e10e45578e4184d6262a71ec5b7212138de5878b17237e285a415c0a70082004c71b85f50382156c4154e37838203940634c91830e22a2610c041038218222c6c58d061230842de8c9096572cac0b54b0784d62c1a43fc65f10fd38ce043806290b7107c21281a710b538c68ce8f989c5f2cb422089a09c4b016406f41078346041a115c22b0ba5388e16581fc9c3f0bcc2664e15836605d2708c20f2291383e0f1816a9c1b13340b5425f8596097a6cac4cd1b290a5614a822c9c0f1bcc7034e09816222a26e2c5c1046131ee63d8dc5164d381e37a8b5a9c0b37b45514dff88762b7a6f6c43b155d37ae04c90609b9f1adc0144dc5886e2cb246ad0e106d223526dbc37d1b6d31ee2198c7a99c34a746704db98586190a181c2c506051e163c2813706070c0c0294db78ab6033a602cc0505ad219613588649b37121c647487d90fa0e2a567d0bb159d362e2148c2495f339d43098e7692c7398432744ed842608446c240a3814613b44b14ad395f22b4c2d08ad09aa336ec75484651d45332e9518fa69987143c2868ab2996b1aec3608a64994b02645208265066a30860d78962979707340348028972b312c5ca4bb38b0249ca46ac01311a92e6e17b833e932b2f2c4ca44ed89da0f9a0d4c54d03512e0e5c18fa691af097446b430381420c0c8bc8c04972332bc24d4b8f8c5a0402598c0fd171d097e12f808c896f332c25b4ad595a210dc5654ac5846e08f47654a8f944e0da2182ca8f060a2b5418e8ac4951f2a3c5984b8f8c86471443c4afd840a3a8a346cca50b4a1a32434cc2f0bd321a466541ab820606aa274c6dd0daa17a20d5c0a309d206aa4e9cb91086e2e6a000c5ad0001173645583a48487173412149199d3210dc65a4107834e041c06b413382660efa483cfab058e4a1a45fc595071521c6483891915f91b3e11c8ebc8d2b1a544d844ef971e1b3a092c4ef02491fae1ba886a8d0f02ec0208c20846b08d4009857b0d121a1c34087eb0d7618e41dd86e1150d1fae11a866585e61e3a2a1c409084508d63f5826d0af6274c35d86c10026330c17a854317660eec438855f07c61994316862b19ea182c11a48718a8615ec2f892690aaa22fc04684230cd621c25d9cd510fd609b400983b71766366a661cd511986274c36080130fd609b46a883b71b16366e868839e9aa3274c36086bb0fd60f142bd8013077e09b46a882f518521934264855f19ea1e126a8c6bb0d821ba42bd863d05da15542f88d5093a744943f5c61913a504ce371878505ae04cc3f549d38c3615ec00989d30bb2178c35d8a1f11a6132493649d38c36274a6ccc15d0311330e66183ba9b2f13241e24d9197e24662676c69319d93636193896a9aa316d45f786e08cd31ba46a845438cd2150a5d9c3351b1615ec17a88fd0bba331c12c825d1765362e2bd91250d76177431e85550992199c2a14d81801a00641bc460d8dc218326bec0150e6a150a5cac3b3084122f622e8da8846b3e748bd409d846a2e5404e88bc9a6334446f282151b49337e74d8cdf1ca12f2e5e58d99042634c2441c2631106215a6afc37718b9027e04f8c5c9abb0efc66b895c9ab7378c728829d1db90ad615a8828800308dc00049339d2a24ca3e8d11b0fa1209624e8824967309ac2f5494f81b6427a115c607129d035606a822a84c316f41304875814621d2449c1d1112522fe0e788be914f07344534831808220c20e1c46b0385175e25685d69043026c410481d83722072000c299000123362588b38909f213c8c2429594820a521cdc39b088223326aac60b1a1723d41bcc3791a1532867fd8ca083b30bac0ec4c5fa55613224c8cc5f0882264462f4d518bba15526a1c375077d35060c4815d02c6116269fc0f5093534e67d384c89a6f11044c54a278b7243bc84d4295852a0232041c083087210dc4d643078c160374183493b8b72426c781864321dd0a260dc893a82030a2c14481011ffd09861308f0290b7216c513929e9a5f01048a88120879738541e58e629a5b483c2644caf8dae32ba594cb29017d348612e80be91ab23541884d1d86ee181c20f4cc5a1aa471a4ddccc513762e3251bcf6f146d2f9e2118cd717cd31ae06b854b1f151886256865502561884240486d90da31aa685c0d70849331621d843d138d13de0b384f691eb00a406b88f48fa3004c8a587d0993f195464f4bb3998a0bd255fc1e717663e2a451c42510a2228a399c0710e6526364c68441157d31ae63584371ec1288e08c8a228cef1bcc33b4b97806200d4683493392662e5a684c68b09912f9e210841f01b624b24f4c85305922f9a461c483207d0e7e46189e886e7) (ReplayFast.packedGroup 6 0xefc135828b8bda315433f88f0839f09ac89085ed01ca3e2c3718c54819f000c13a87b3046e221c07286fb00261b1449783f9008e17742f280af015210241c181cf019d080e2168bc6819f1bec05f833304ea1aec06782030dd224c42aa86270c7a18b4138ccf305e9080e1fc8271079600c440084610f45033e31581ad0aaa00a422c86e9026a033a0e7c69d22e613d4462862b03422a1c06740db84ca073c2bd836901b630a454741cf8af60da4360824481b719040e7857b0dee16e435d8d7d151e08c400f91e705e21c2a066c6bb1af9011e066804718290336023821f123e03345f085ff0e0202ec41d907d017206fc92b80412242216c93b88f90d7e2292066c047043e1ab48a39137019a021c80d80bb22a220ec91482bb051608041339001170a239459187b2819b011c1ef8047043e17fc3568267019a036c2128f8b19ae16dc2f7857f0405036e023821f0d5a44dc06680db0eaa406c101c087125605aa066c5ff0666099c5b49001226e2c9c0238087019a036c3aa820310b6107c1ee91810bde2f142bf821d04e9080e0d1891f11d61224373857b0b69033689b84251f16333c2db80531ed202ea023c1c104d62c9c2f6883922621c2c132804704062e1448890cb019a157a488cb9d06420c5456590ad1789080e1358bdd04ca2da42fb870b05b2296c41682ed17be30745dc891103fa195c0948e1b1d3a08dc904404784d617b41328b690e161bec8988a5b17ba247c0e9857f20f246347c380470ac620b4176800d04062f7c60e8bb912221bc460d8d47028636ea5ced01b226217b460a870b04ca039c3d98e2318a929863768a60968f10ec65f442b97da10ac21d8c308b3b01ec661851516a10286807916d0ebe0284164859c968b498c2068234967f346c1d08d12907b156441e497992f211045314b1787de05aa015c02b01692c366ec83a11bc92bf657e8e5e9617058c1e9841110de3df447647dd873614344fa479f8072039c92a47078c26105463987dd06db16243cf870706da129c2d34b09a3f2447402c805b030908ae009822a95931a4427f896a958b10f4902400b9f0a1e74028841500160dc255fc62b1b352ace2ad8b909563178460c882e955f1b7c1ca89e48423085c108908e955b1c041338c52955740fc1684aa995522f0c54c4aa985d60b845264aa7a14e487c0894aa5a22a08d201dc03b01ce021c426c84d00fd19ee20b8df30db219ea23ec47d1925268e4d1843908522692551c52522a1098620f82610841252e4a5894c954315f41e242719a3e09c46954a2384ca0452269ca2312c9079e0f384d2953f2fa45ac48bd8b6e22f254ec6131c852a6e2168b4494c317dc2e48194942f06c463648df9cde117c6d640738dbe01cc7fc404d800e013411382471f7d045636e86d7022a388a2d9c40f0d8a0aa48a391370b66281c89541af84aa0f3c0f1875f035e46843b288df217d281e2bd85b50189262e4eb843917ad22d660491888b6b16d445a493b8a2a363247ec5810fa923d62bd8fcb235e230447e48bd8afa10042f548a38afa440a43bc05d05710bbe1778f3a90af07ec1768bd486b7100c1ad46319912007c3184569811a031485f8568903b228c7de481b887a278a1f9c3f31e151cf634f86c687e7328c5628d83046e08f41f98ecc8cf7215c13646539b36014a328c013168d190e3718c55243d180e3448c288ac3285c2b08b130c06110421b842d13362c2458585a101a6195425f86f3019619ec1b287fb016247a43e6807b0e362c42301c66f17011586135899b085e10e45858b090bfe195450b81b90cde158458b8b8117ee2c322cec33300a5157e49d8303144d150602080f089a733f432144818aa215342ce447d88fa11ac45e447d9cb2117c6d3447b8c260e8451744059f5243e45ce43d7a4da0d6a16ec1c5180905360df80eb81ce1c7a03ec157205d01ee0758aaf086e2a9403e807b131501f60758441155d01ee0a68aa301d62abc03e807b085a2a9c20280d30ca243aa0a6cded01d709ac03d887708f6391c0a68ac9154a0d5c85e8bf111e901f603e80ea856b04a416e843481d7262c03d8e4708822a942b08aae80fb11ec554826b155e01ec723842d154a2a9c20280d309f61944556407b80f601f4557407b88762a8c69b826b155e03ac2168aa701a60dd48378e47154a47a45568aa909f601ea075cb3f155617cc2ff860b155e2a6c19886f51c8e1104552898b01a6281c0758ab10caa168417592210a92032c3fd87f506ca1ee439e91e921e2134c55640eb955212cc0dc847b1c8e2a9403e8aaf088210b44c58aa70c0e180c06980eb017a2acc6618f9900f61f247aa906f0f6e0d945559089056a2a7a075c07d155e11044c5842d154e1bd47238aa508f61b7c43b8a9d01d613e427d8aad07a613d44a780af02cd03ae17280d3096606e429d807b0f9241bc3918aab025610d203ec26b0bfe2b2203dc3d3155a182c05283d7078e281c0dc80d30bfe2abc37a8877096614ec3e287bb20fe2a8423e807d00f603ac6e7447d8806206a23dcaa31c0a10f472044059c8e2a9420283d3155a11f40a68aaf0dea11044c592750f06281c1b28aab037212a429d847b088e2aa223ece4708062a92202ce47154a0bec20f898b06ca06ec21e844115462abc68e8375029a2aac1d983b51552158424f8ab3004e)) (q (ReplayFast.packedGroup 6 0xc5e18b8ba88be717cc31d868b85e60a9a2f9c0c9097e0994175826b16ee1684580842d08762dc45b580d31bd61a2c36d85f3193e10dc5b98b6f01621c6236dc0d304d62ddc37884250f060d940658b728d1709ac1328b770b922dec38582b1129118ee1328b788c6f197c3058fb906ea3e3c09886db0f79116e46f845b08d236a22cdd0a70b3623e2202c8e710f10a1e4a6894b15f90836106820504263aca106ce7d041a38720d5c1a10e7502de07380b705da021c1dc823524b20cd4199803912aa1c7c05c8fe70346058c0b08181199a2a247fe826d1952279413140b781ce0cd404383b7077208d405b90d11f8609b205bc33300721c7c03f81a103462f1c05b83330e3e068c04383b7066a06ac178863b099106ae199871f010e0ee411a82f50d1621d46668350816f0ccc38f81a3034200e403f8087077208d492c8c4d00261b8c5ea828719920bd42618405242206ac0b180b6880b00e403f808724b20d446668aaf07910a1e37181a100720ee411a8637196613241788287080a05844f280b7999a02da5eac3330e3e068c0d0803900fe2f1e0c283c8978b263c5e1c42f15ad2ee638e87a2973b05fc579818300112e1e1e187d4970b0ecc208497d8a56101c4be484f909e14042878515187913568e284d496ff0c5c1b04b7d8d120cda5b4ccd7125a49d259fd12701be1822593c93304d6087a591c1b11b0d2c361908a8f82160d82503ca0722f92a1e0b88a8714d633745194a87821604345c9435387fe0d4a011c4830045109e1e98426948b057c3b04261a1a202941304a0b8806494a1b0ca8f1a620aa46ec8a0b0816378c1548dd906c20ee429b8de086c30aa41b08dd894170aa46ec803f1ef10aa66f282a91bce184c1d083fb14163444522805d0aea2a3c6d28c510f2a1c1441b8a86951f282c6888a450d7e4062543c4731b7d29165058d11089236d46d282091bc9282e50587031b49282e03681d31a6121f60368062906f08e48a745858b0a14f235fcde501ce3444698821700aa371a20cce2f087626b2154c6bf1a220aa401f841907d6447a154c4190552376220cc6bf1a221e7c6ee80e7007237948c68da50ae620dc2068dd9161a00dc1a787911f0a106443e8dbf194e105482e8dda90fb1afc688918d1b4a379429682091b69106641b840d1bca1afc688918d1b4a10641098dc6906f1afc26f8d108d7f01b480d8d3085530fac1fc83ed1bc637742db82a8899f1c2c136448f881238f220cc419106e08d220cc419046a039c1c68dd9099e123c6f244cf899e1d246d244cf9bb20e3411a80e71a22036c6df820718a236d43c88f85081e10246f18ddd1002329c6ef841311860f12247c26b1c7a09ac41c85ed226215c468887cf0f223e1406d8dbf1bba446465384cf08261b1465890c9091e21f220cc2351bb210641f68ddc883309ac1f585ed01ce16dc2f58aa107f2378c50586bf06ea10646844a2f853e0a4c1508da08e930ac483c46b38e921aca38cc0e701a60dd438c8b95077d287e17e83d322ed0ba617490e292430f744904939a1520efa495c57b112a172c0624819890644f213ec27d1b6513be277881891bb237411e82371b8123766d8823b1b3d22e637e9068839f073c78a46a38d461a7c3bb40d781ae1082450c62d0eed2186199873a8ed7129c78c470784d602ea306c56f0e0d0ebe073925881df03bc65b429596fa0ebc59f428385f2175212fc3a30f9d08c6118829504d62d1a118c295019e099412f805501ce071c3d98915047a026411888a10a9e1f5212fc29504ca335c12f8fef05061eaa12fc265066a097c14a80cf04d6039c48d807714b9097e13580990ebe371412f42958b7e015406780e70c1a0a541788cfb0d9f2fd40b54295819e01542df860d01ce0cd413286cf02d6450c48a8099194a0a52367c26b17c612cc52e460d866a09940e0860d0ebe13ac26383ef05011836132811519ae0bc467d82c311ba0a0404c8ca5045916fe135876a839f24e411e86ce819f073c05880cf066a103480d80e701b6004c132826b143e183443083bf0b7e23d4274857b0cd1218683188610ed60c843d9460d84d60454274860c819f0aac17682f3066a073c20680b12036039c06d826504d616fc274857b157a0c3445c8a1f0f6624ac3b580cf06090da61b48c770609287e5078b4686d343ac5078946839f039c88a8369039d24ae046885717de0efa2fac01301f201042fa8c20902b3f1c3ba881492332eec0408bc8922330dc5cf4715814e05fc389c55d111d094e09481eb018601c440287150e261de47e382c10da2094a3a4c6c90e9123e62aa85630dc21b1a000c5770001141648c826b13450de61f88a4507fa445c7a5407d8a0a01f2121c3270485006e00d837890af039c1e2471981ce1c623aacdc521010f8628683e08c0b01843aa428380ba215a0b2c1650505035630280d481b709ac06d43e58dc60f9247bc1a31959216e2a58b7e8f47073467a4485890a23da3b1c575145d198e0de87628b6b05843b0455f8026198a1bcc00d06f113d637c8a1e89b7209461944778af6331a22cc69109fe136a1f3cb8710c210bc23b43e1837212cc01343df8fe208c204fc3e7013e0f821eec4371b150f2e21b842915d10da613585ed14163d0c8ea913101ce24cc1e283bf0716120c3629172839f09ac0e78933078a) (ReplayFast.packedGroup 6 0x140450043cb8d4213cc227877e861b2b141f34295813240a212cc69f061a096404641d185560c0c646410187963162037c2ab0c5a0ccc132810105e242a419982ab0df618b403781d10462039c30183c480df01bc14a833304ca040416182c5055607842a783df0b7d01be199826502021ab403742dd8e1a0d120e8c1d10a96034c0f342958666099408082c70df618b40e8857b0d76033c2a5808c80df0b0c178806f0af630a2080c2ab0c5a326408082f5190a0f7a037c2ab0bea0994199862d05e20b1c16290bf07be0ccc03780e505b901be073914503c20a540e3827517b216b41fd874f00de00dc683428d84e219142e6828c867f1274673428d8c5a0a340ae833f037e2a8c0c445f1893a3a2c5fa45cd8d3e42b413886450a9e172c90182f51fca0b14807818484e3172c6149202813f1aec360804f011a1b9c2bd8df901621034138809f046a480a138c62d03ae09b204fc6bb0d82013c04686e70af637e40588013013e196c4ea409f8d761b04027808d0dce15ec6fc80b3015602c400985cb04da06fc19b825d04e1013e04f86270026172c027818302fe01042e680e5111e02c438a8651226219b22e6c04f236a17c4890809f0c4e1b8c009857b0d76172c2e685dd0cd232bc20f84c9077627522e6c04f008217c4890809f0c4e004c2bd915118d60e7a027c5f122421b8c360804f037a0bec0678336809f027c027857b0d8a2294360883b037e0cdc2e6826c809f1b1445285f1013e189c37180130af61b042ee88fb007a02c40598caf009e06fc58a8a390896220c136404f837e013a2f8c6270dc6004c3628f4318c249a42db85950cce3c74204881c824b0394331409f8c4e1b8c009857b0bb213d465780130bb2178c135857b0d761b0436285cb0992027c0098f4324ae04940ce8c5c813f09ac04f916724da087a2e5c63f013a1aec00985cb0bb21cd437345cb813a1aec2e588c12405172e04e86390c7e075c13680b11bf1164600985ca867312cc19c41d7848e075c2f8456984b2474204ec6390c7e190437b8013013a1a7c85685910ad217c48d045918dee027439e8525215a1a7c04c87df14822304031409da4061a2434086f7002618e431f8641013a3fcc06f85910be20234089890d0d7a03640df82650c5e02ac059807f02be00a40c480c704b605aa317c6f71f76208415d8265190e0e7a2c8c0df0c8218fc7f9809d0d1244041368281057602b405880e701ca43f47c18c21078a2e7c583409d8c7e19042c8865d0d7a027437b81bf057609947f988230026158c34d8fbb0896036433280b302be01fc0c4862f04b62452332c84710420d7c1f9409d8cba1a6c35e86f71f761644340863f0c8206fc15d809d1fe6208c06f826d015a029c0588f8319120fcc423465d8b22004c31c863f0c8223042f885cb0dee0aec55e8ff304da474441185bf81ce24522c8c6890d021bdc7dd80130c7218fc3208f310cba3dbc33286df0cb217c42e585910ed216fc7f9826d01ce1b8648a85048ccb1a2431c86f71f761a04798863f00260234089875106fe08c433280df04d9199613389d48cbb3cc409b8b331f3a17c4082808d0e3a0b5a32dc63d0c8a152a2dfcc851261106620c843d1c5d16ce02d8b988a8f087c2f189d486d3262c160c433103507e6379896f097e06e409482e305821f2478c81f913620da403d904d134d0da637d81bf24ae26ac27d89a683f3195c0fc42c18cae0b8c09486f3097e1c8c3bc87f721ca151c16041f997ee269a097c5bf0235037e5f580738026199403986390bb21aec49540738cca15ec009807322fa22545f4865b0cba197c2db85db222a037c83e885b0fbe0f1206fc753164d01ce33280130dfa19fc370893b125615ec2f780df00722554417826b00262ac4039905c81bf09ac00986651276099c867901b0dfa19fc370857b0bde20bc20491150b6625746ae80df03f637cc1e440df8b321eac5f381f901be26541b48aee81bf004c05980ab037e00a406f812e929b2554039494b9baa0854687493b8cfe18a437346658cca1bf434086e10af6004c4f746ab8ab21aac1e448e38766426246fc5b724aa102459c46698af61b0433448bb89d221e68d780c522491f4607387d08ca7138c32947bd81a6198a139c84704e6231a38ccf2d193a3b52252c4bd094a2a02105c8bb0476082a347cb691c32360229ac26f1065049e2f989b5145606dc09381d70dfe10f42208439085e2dac5bb8b6f16e214d438c85ff0b8a176c2f085e316e62c0439a8b7b168a12a4046868f1276105c55c471f86420d8238cc1270be626d4220842f16ee2dc436dc5ff03e114d609385f3136a11042178b7724c62dc2096c6390259049e2f989b5024e06dc51541279456049c5b987190db62de42f989b5099210bc5b890bd0e660d94471824a890b2e1c1e041278be626d424287c90e4601c4093448596f21b6c38c84bf0be626d42178f1908722dc427c8b6f0bfe0dd420f83d316ea13fc7d98b7a824f1c64380871f0db62de42f989b5097e4394804842f024e2d9c5b88e8b0cd617fc1ba9279011a459c29a848509ce313466582ed12711c7e51582eb16f11c662f9826c8db72dac2f9843d13691afe0588af08b831704062463b950e2b622f9c5f304ca09ac5bb80b1086e2dba2f9c5f304ca2d8c0648ab90216047c58083210d7d))) (q (q (ReplayFast.packedGroup 6 0x35e41b081430f8104ee1988d331c5236bc10c813b027e09240cb412d846e354c103824e820f099448a82f105920b2c66b8ba519f60a02082c3c3127218ac70940c78ebe09545768aef05920b2c161833506661fc42c6822c813b004c80e809902fe060c44980291162095c063407f9f1229b200bd265002e039c01f884c802f16142c08f9f24ca0ed400b803f013a16040968013028a041408388bd243e01fa083c86b084218ac3168106820b00fc9328017013a0ee40a283b506c2160409680e7222a429c082847704e20adc14b89be820b16040968f79002619f415b810508aa1a741ed8be4828b16047bc8fb3025b14e4325409da22a49941da801706c20ee488b858117d2039c9308f5b083e04b404e880f0fba3b9c0a28f22825b039c1d2407f9b023e8a00bd265002e0ed4073803f00fe016c671836b05e616bc1b0805900ba21841dc8013222a12640b1818509c62234255812d1ce2337c2afc46912d112ae2558e7089c7100c42844ab99be11a41cd449981ce00fc7ee40178b6e0dac93283b50772039c01f85e5002e006402d805d00b2218461b8495093230b483684570206138c2558cdf06c211a42c08f7922260e6c2af90a68bcb00fc7d145b786d649941dc803f08f239c2243c2810816326a23bc0e713223c341cd43a587360d0e4c8810d101d0b5605b8a6c852f0d848fe82a3052e38b2066d005033a1bec00982d504da182c066857b0d7622741a1847711a632d486843438b7216dc5f38342819b09b416a86fb019a16e42db8c7f190d033613686fb002615ec06642d5819e0b542f2839e85ab1a8433490050336033c009819d04da0e942ee82d50cd61bec35d8d7d090e1b8c0eb862b0c7a41e420d82cd0992126c1db8d20890f1bec802819d04da0e942ee86bb002635f490188d31fce121a350c0cf13a919ae06786690df640140cd819d04da15ec24e8013074a177454f86bb0cd6234c61b466b893a075c61b862b092d19a6067839f04da097437d83e30079033e067870a8c631aec318466781fe2752296c52d181900967298e211c92392c0128d268ccb11045fe46638dea14ec82a86168a7b451408f814e879b0f343d042cd90fa359c16686630a7a38fa331c87d1ace3c0410489551d2519764d18a77010500d601b8b96805b00d4019802c8c5f40342e7c11f06c1040e08191228b6724bc66089948b1f335c497457f806608f41529138847308e453c452d907e21021d0c39b097227ca13ec045141508ee36a8394829f08ec6e49115047637242c0823b1b920d7c11d8dc91baa100c205814f0fa908ee11d8dd7203608ec2bf8dd6847708ec3098dd484770d2411d83a11ba908ee13e823b1b7a14b46d985b31ba908ee11d8da30c5e08ec6d180370af215fc6eb83fb0b5a11ec6ea457f9b4609f44a5423b8476343c6ea80e72032173a11dc57f2036375c11d8dc68aff010c2c783fb07da375c6e6857f11bd163e6ea85710b1e1e54382914f2036375a2e7cdb3041211246d143a19bae1c0c1d045b3841e343a1d0cdc907f60e84309856f1b4608246288db30f2a1c1441b8dbd10aa37342d98c72829f374c6eb83eb1b9a10442e78dcb076a053a2e7c6130b560e342b78415079a1e841ce87bf1a1e001c1dc82bd1ba20db43d243cd8b561e9c38283cd09fe173a13ed18d12aa09f2318c6c1011918be11b8dc68c4f06fc58a45b3847a371a2cac3eb067500961ce8415004a1e822a4c4b11c6104be5a3812e89cf166403488a689433e9c1c585951555121e264806288c704ac7b8404f809e429a1f2c181015a029c38942518d7a1b0c04641f182aa0874128414f8766018a071d0870e6d030650481f107ca2b6c256846304d6263c0388487036e41ec3928717029e0d945e28ff50182038a231c3e515b607c42508adf090e07c41f28adb0caa19bc62b89030ff61ee43788a0921e206e42a4912f08c62b62250c4a115b1121e2d981f087cb0f94565843d1bfe09ac4c743e5890e1c041f2898f03e228240388bc50bfe0dd49079167156a17d4561866b0ede023427386308beb0bac32b9009025207ac51f448795be0f94220898e87cb09ac1f286d90f0604021f2c26b0202483c55a80d320de0dd40f88a09097e06e42fa8f1909f2034c83783750f06039c0e08c4b03b6026c1de8def090e0f922fac0d304d62b7c0f887c5102a2b0c09b876f0382014c0ed816d197507c69098627131e17d40f88adf15c2222c17982f115762b0c21d8acb0202099455a868f03c207ac03d81d50d12385a313c1f108822b7a2facae103e22b7c22082a7131d07c65048ae103e218bc2fa8ad70bfe222c3139263217a27c489b8a0704ce198455a8fbf15860b7c0f584df1a75189e1358627131d18be135898f00e228220f8c1f104d6263c2ff8bc283e309ac4c78ae1141218bc25484bd15b62b2c0f88bc28c5f09ac4c7862704d6263c5708a0900e20bc4561812905b24394390877515c20bc456182f3157609ac4c7842f15ae099c0f88ab5126a2b6a313c43d159517d6135842f131d173637685cd0fee1acc33a880b0da247da2e6c6ed0fd220245da45bf915a24222d9c2eb1411117622e8f1f1afe11ac6c7445d9a26345c22e8d148a97483c13644858782160424244f3830620c21f3cfa10b66212c5cc41f9935e07e44ce43df805e489a0cfc19f0a2a) (ReplayFast.packedGroup 6 0x1ae09a806a814316e405040a38b76028a219c0e71fcd0d762a6835c87bf027c14643cb806e0f7a1dec5810cf9006e00c801a832f09ac0cb42d78566047c8ac809f0d121324529882b051a0bd409b82d7035218142794399a1aa058431a830a872f134c304436d872e0db21c9c52116150e3e2b8847a871300346db4381842a38421b4c90113910d7e1d5860c80170e64005420d841a0e4a1aec5591abd0d460d38abe84f309e46aa424d84b609b20edc57b03b6093445d42c7818a191a126d105049a0aa407382348553041c043424d83b6039c06641db89be09ac00989550af6178c2ed80870c3618641db83e3156220bc39a891c833f067c4a3843f0ce504ee126826b03b62c9c29b84f9058e058c0de8351055249d41af813b0b3e24dc4938517123d04ee0de800909f20d747b580d304d61ef42638389191e31f451a8b4b01ea039c1b9813b17ad0d7e2ac85510ace0f2c47542a989f214dc0ed824d058e0d440b1835d164e3dac13586df0c0e0e548ec835f0bce113c2638a3501ce0e3c154435f837a2c9c0698f6b0ca2323a1a8c163164e3dac0de80d304d631840d683510c8649d21a8c49111c24762163c24d04d60b1c289843315a90b1e126826b018248542878a7a849b2c9c43685ff049a0da4287850b0182027c8f6424d849a10f421c82a997c214345eb424d849a144421989de849b27ac28689e283b7093413581db086610ec421424d83b610cc21e89e709f6278a0edc1db17b613ec5eb41db887210dc27e89d904d62fea0cac15d080e06220c7c7c90f8e1c8c395814b031e05d20bdcd45149505ce06980e706ea41bc62583bc808f05cc7d1401f803e32040bd80c1008e29d400f8a71143a17242f68863060209940698a291bd6019c3f68a5080cf029c05680d3038246040e288e503b61574033417b808e29d400f8a71143a17243768515036a0c9c180826501a628a42fb81951bd629440bd918114dd011e00f8a71008e16841a88a72808f0aa419982c714e6093402342c7808e007c53886f105520b641768a430cae0b1c1328a29102a1fd433a43518c82011a163c01f19010aa600f8a710e1611044bd4047808e1bec5198a1d03aa007c53881e1069a0aa465e86bd011a230453982f50b420b1c2f442a983c20cec02386fb146628741a890a704820d7c528890d00820c540e78e27055211b453543519466287404f835086bf0d3419981e1008e1bec5198a1d03aa429c1208af714a224345378821062a38847138e4b043a13445148e4d04ca441c05d8ed3112d011e00f8643222e1b7c5198a1d008e0c8418a80c114a2291c86a404783c2007c640870b008e039c1df81ff0f650d4608f80c106420e02052ca9d1c89007e05281e106be007c0528a33143a07541338a2906a209ac05d858b14a208748808e2086bf007c0528a33143a07541a8826b10c60d7c83c8541046a38d44f88a18803f28741338351014a28cc3808863062a0c8452880c10d3e43542c586190bbe176400f458ba17609ac1464351814a28cc53a8351143a0c8c133806d0e0209ac0f087b3107624b45418fbe86a309ac1a88a75014a28cc50e832303aa078469340a594d6029453982f310e502962c5870104d625ec2c680a505da290c21e8a5b0b6e17ac3e28fc704ce3f0c514923714d117ae37981bb0a7613e468c45b786be08d2052c58d0de6162c380826b12f6105c19b8a1d01820674133850f20461f1c3958e5d085e29445349277014a299a2c6c26b12f606ec3808a750b1a105c05d458d85b20bb46688a428b17231c423854104d625ec21786db14d1150652d826b087a25ea26ac04912c9132e593927510d90d7e2be835e8957288c65840d58afa09b42f688bd084619a42f580d51135101604c91de803f426c8658a270d3e007c20244998b02180a247c0e7017511de151829f0551115632f84c300262f9402f802887b7107400983e30226193a06bc01301ad0e9608f85cb0ec90e0e0098c5c87032a1c1b041f19f8e1e040f8433180e61332138c92d0c39093e1c384c307150926330868484630dac1e2422d89aa115a10fc86d22ce087a0cbc6010bfe415a0a9c2e5097a015c03d8153032e10f40dc822d05e226bc2d28549134d08b61c68df30831065e1c6826b02d302c463d415385ca05a4135843d08762c7409491b702a505a6172843d133a04a48db89a6804f412c0134153934e09ac5a641458832483c650413f899a0b3209dc793098e37c2083c055008f041c932823101a6099402384b5027e04ec0a2413f808e041c25a92650462034c13281c1027e0bb40a2c12d1c1904fe25a826b0d1a4994069801305ea2c1c43482c3058a0b1c0b584cb18f60e040578168820f499411880d304ca011c178812d0d122caa023c04704ca08c40698dea808f039c132823101a6041c096813f122a09d40018237141e221c0a28f5507060fb4023840f0b1e14dc0b58e1f08990516135848e827f099411880d3020e1ecc096ccd71c321092083c23101a6099413582ed05e2039c0838003141e04ec0968c5b027e2b4c1908a8f149504fe009826b0162029c1f2873902c617b494f864305f504ee17680130382010438a8540825b1714096886900de162a096c26b05b21f2c5b08a31171a17dc37886170fd21fbc3f2874b0fee3f1c9108b8b026e223c0a9813b025a)) (q (ReplayFast.packedGroup 6 0x31c4490843b24ea2f5c00f836506ea0bac0658c0a80eb297c03b807512fd01860fd806102590b46520861c857f19944ee42b58f6608f40e3428b8556018a0f3c33303cd0a160d1819d0e75094e201841e84930024313423b85be094a112c38d0976021c3d54179887a10ec4c240cf96aa33c41d3403d84d6033c01e9124819f033c01ec03d054d033e01e817901ce033c03184c9081208fa0bcc26b222a039c1e2828b077d05a612484c8807b05a436280e704d600f41e288bd081a190c17d80ce807b05a4009806f0d761b042bd8689044a08ec2ee803d02f218ac17a84c904ca2a4a11dc26b095508960b480130af609ac11288391c7a220406742258d12004c03786bb0d8215ec2ee817905ea187c4824179817a234c26441698af609ac009816921c231944b3864682d309ac47a4145986e0b32085c16902a62d340b8814516a62894095810b02f22c4c17284350a7a1c84178877504ca2c7449a8b0482f3042c34581688217042c041416982162cec0a98b4d0a32289408681b1028a2d4c0958b5b1c0e1dac826919b0f8e0b641718b130e562c740408b2502aa37a470a8b5d0e1626b20a9c07b02d22d6c15a807b02d22d6c9148b13144a0b940a98a2500f605a45ad922916262d340878145237e2d4a0b4c07b02d22d740e486f3144a06e40858b3b028a2d4c40f8b5709fa11ea0b4c6f3144a06e40a28b5302162cec2888169163a0b8c23d4169944a042c59d8e5b028a2d4c25686f30f921fdc1748b130f6e36241b287c50f7614440dc812b01020cbc59286d9065a05a45ab842920fe056c5a183c7050a1c3a0b4c14516a6289425686f302162cec72d87c90fee0ba4589832f0daa0bb43db8d8906ca43c4222866f072a458c270813185d60b32085ca25028a2d4c0dc84a902161954379813116ba2d341f084c123362fdc3e48b1d16260b643db808121e210fc592844516ae1eb403d84170a4208ea098cb4d0262042c379866f144a06e40a28b530256004c8cd84c916261bec0b4881f0d3a01ec24d86c7209a19c458e863d007a23ec16c82af05a105a6512810b028a2d4c33784c9026212a45ab844709f6439c7a64131828a2d4c0858655144a12a40dc84f90a3e3c645a68b570f921edc21f410b828a2d4c51284a902562d6c0b4807b02f22d740858b25044a13e428f8b4d16ae055c3da90230f921f143db87bb0261089603d8a25028a2d4c3208639169a32ac08f830f08a219245ab410b82f22d745ad810b0c822c4a085cb5b02d201ec0a28b53144a12a40dc812b0216089439182e5029508965ad816900f61cb41128b4c848b06e429d8fc5062d05e65ad816900f605145a98a25095206e461185150f8e1cac0bc814516a628942548c230f921c8c37f812b164a0afc58982f30102091458e89ad05be01c487242bf828a2d4c51284a905ca015a0b4d2291626141c0b482b58b962d720b4c2d9028a2d4c512812b236e2d320a2c1451449054e2868b4c828b054c0a2826c82a705a45ad81b902a60ad4083920316ba1a34175854916990ad60a9801301ce0afc13282b501a61ef4347806a856b0ad40a942bf82a604dc15a81d9816208fc1ba88511ed505a60a981d902d2076420c42b5816214120eccb4d0986054c2e58b5d07c21f24391922914fe2c4c15a8b1c82a72d3403d81d916ba14540d883e1096604343e487c70e461ec43958de9164a0afc5898f7b02a60ad428d8b5b165a2c7422284c31f390afe03d810d01022c7416f8b2283b30afc589864116b60afc589807b097e2d3408688350f921c8c2518b1d05da1c2c0ec89ac89470b8c591449b96b60b8c0948e07209a2d3215fc2e500f62d342598291023e042c29e849b05e22c740948b23209a1c8431786cb0eea0afc14c868900aa36aa24dc07b169a143c259810b03622d6c0c7883489230dd4282441d8776076c1df43f799c22d341edcce116a2171c59a4397930a26244b7897714c225c2126cfef1ab906260df8163001206220f7c3d3047d065e16c870a826301f4366843e82430a746ac40958aae07ba027c30d03aa046a004c13102fe060c0208c49001248a441986ff220e1824090912701d63f6c51085cb03261a04100804f078a0dcc58b404f9766160424283db07150026027824d030605fc07582b1032e04c4009800917ea0254579885302d50256055886c8013013c126818302fe03ac1768197008204c400983c3173a002404a80ab01360e5c837839e849b060c0bf80eb0262004c0538107173a0f0a027c1830082182407282f5030601043048845032e312400981870c96013c1268cf2832f09ac1598d2f030605fc0208c490566211430481a707ee04840cb929287ef09ac00980730bb6178420482f5120a2f9c13389e8846b0cec1df4131a32608d409882b306cd08d602082350566441a11ac04102fe223c0c1853100a6004c11a887f0936133455283f70e12250413643f7846a294c24d423582fe223c34381830a62004c0c38489173a0cd41fb84cd076608d45c283750b760fa492b915887ef01040bf888f0306002404e853100a6130c1fb841d04ce199a20ec013173a060c0208b3f04da1074039926087ef096c66b43d19f0a0fdc1e8447b894e438c812876a88c7058c47b43a5874a42fa227c2e318f1096637d8258887f128c23141ab833606aa09ac577106d) (ReplayFast.packedGroup 6 0xbb40408bcf063e05543498131186a3e9c13782ff0f121f34010413185d601c437581b30bad030e0938c3f00ae27ec54280710186113c5df40c385da030a093c1270c823102093c02715e2049c193810a824f015c4fd843d17e60e6c377812700ce009c578826d241e200c6818bb71875042626382cc804f015c4fd8027087a2fca013c1bf02e6310402b89fb029604c454280710736483c6818027021204e20b9c05713f60e6c21e8bf3150a172c61f826d00ae27ec90790d1186a0d94399414984820034802402780ae27ec0dd920f186a200c0958c3b029213fc013414b80ae09b209cc0b301ba182c13c81951f1504c6033812780ae10e44fd40578216049c073805700ce2a142f98139187e33540988bbf03d643741ee877d0f7208d41b283751b1230d2098c131024e00f402b80670be6091c009814b0df60cbc7dd8c3b09fa10a461280d307ca37ac0f08e2682972a140dc805700ce310467085111cb633b43e38bcf0fe6020435c8ba2827304c49148ba303aa049c01e80570272310467083230d6104e62e58131821604c416c8af1024e00f402b80670e163104670851d064e14bc795413195e2015c033851302621274093803d0be6042c09c8bcf0296086c0b980d3172a46042948e2700aa2e820b9c0571241052e2f9805700ce2bc4098849d021604e45e78513150a052c6828ba301022efc490824701a601846f581eb230214a4740414b8be6015c033810b02722f3c093803d048e1ca43978fc70eb6428c1218c251882034c34f82411bd6331209cc21d20ca3b8c0aa831b0d921d62098c12700ae04e40988d028273015c09382cd027204c461a4139950a2bc40d885f3025604e461f82f305e22e8c4798bbf02961c9c49a4139950a2bc402b80670a2606c4379847a826305cc49040bd823e23cc0a740578262015c083870a80af04c40cb813101622bc40858057105a2e8c08f88f30e3d015e02b8c3b026202c45788501150a30fc66a8ff70f8a3f1c09c8c3503de30943c1823f017a101c0f941ef8262042c2f991e321461e5c4b08bcf043607a45df902d00de33c209cc6f30a0206e423d41318272049e08382a7020e049c5428c3f099a04c209ccc410216015c09c8cd5016230ec62086ef15e20c9c5db413982721a2c5d14139950a042c1488323016218ba093ca85097a2fca02bc127150a17cc00981c11a06042c0f785210a3e2bc46208c230f8a1e0484e8bcf027230941108ba31906015a09cc16d01520bf41e980d30e86290435b894f0c3e04e20f7c1c102162a1409380a9186a04ac2f9824700261d545608bcf03de309450f83d301a606b44a7891683df17cc54291e30ece285c35f4127821607bc61281270a42147c5788c41043e088654285f30f0e2f3c0409287177e09bc09482df12c207ac110421f98822bc45428ba303fb047c0ec412781622bc40938c25007a07c462085f3048e042c63b8787179d07ce5788a85007a2e8c08f88f31bf6130c61f86f31ef609146208241179d07c634e8fe4824f0dd41e988ec8187030c0858a85240602048028af1179e066418d81270f0207c461d85451f6214d461f41f1848e17cc1cd82470be627ec5d6843900cd049e18d82470be61ca477183630736019c4018c3a8187049c9018081200a1c2c5788bcf033227ec085821d01860c6c0f8842f0e621ca46128c3b1dc62eb403340a1879247e204fc5ed013e02ea043c9d50a8621b2039c85d062100963448958801f0f8c8ad400d801a0b8c552400d801a1024012800f0e9201cc17184cd17ce08aa027c009023d00961718749001a0fac00785e30c36186404381f3163e087c05080250666099c17688e9022a07ec35581fc804b205c08d830d009e0c8c012421f85c6087c3a484cd0455087e17982e3001a003c2f181f3163e046c0438749061a0c8c3d941f385c60034007811b010e1d2413390cf0581021e1718086801f0b8c4ea906708120036171886d164e00348a39137001e07cc10f422b810e1b3a10fc74905c6021c0b5807317e907ce171833110d9003e009926917cd0036171886d164e17fc00985d90bbe00345ac8bf4801b0b8c4368b270bfe1be42ef85d90e92003486c800f03e608ac263816a83e72f9c5dc88b4801f177c2ec86f900261a7447388d303e605ac40f833304ce219a006c2e310da2c9c2ff86f90bbe17643a48013001a003c34e86e711a6236439a84c5010e05aa007c00f10da2c9c2ff929f09ea087a171c03d020d0b062068a0e84771ab432541d9864a2a3a096c375046901de05380ad0ab60762033c06717ae01dc13582c080ef303c53d806789be019c03b8b35025a075400f89e300e208ec6938323062a304c5e6827387be42ea11dd1a700ed019e135892100ee2cd409681d50be60994148893d01a607846f580670d4e2f32096c291018218ec08f871e80ef2e4c00f812d00ee09ac13389e3024e08ec5de82ed069908ee03885f504760b8a03bcc0f0dea31bc4f1882d017a30446278076825b2e4c0968c0f07b609cc22089e285c7304491480c084e71a2c60785f30bee007c0dc8c11118e313c17587e7193e10b43318bbd18163004571813703b104b6133812704d6278c061801f00e21c046098b93025a304446385f5177a02041978bcd0f5a0302096d22905e603045718273100a3dd453e4077981e)))) (q (q (q (ReplayFast.packedGroup 6 0x1cfc7c08f8500a216540018ca701a9023e381829110d20b0c2408b8f235101262e2804880a3000c20980511e361f0c20a824719ae3c5a028c403073d01363818e530aee17146bc8f1324660fec3e787910f361e5457782950f663e043ce87450e0a05641ee808f1d8616b409a804d00a210c406340518e061ecc577923300a23c5c1b88587009221a4161916100321dc2024c7030092394a028c7030f662bbc7298fd301c50136028804d0b323c5a063d2330006031c7e983bf1341031e381804f10d1023e38187b30016000c7c4400b8e06394c6bc802f0c1e0254796857700163c4c91983fb0f9e1e5414a87b30e0a1d8c8a785a9079e3b0a005c0951e5a000c00585ab01a9002e00180951e5a023c07487030016183c14a8e531af200bc3a087b3018e21a2074c00b012a3cb430787031ca635e40178ec30472038e024886880171c0c14a8003012a3cb4047800b01ab09f478d400b8e06394c04a8f2d0aee183c6bc8ed90fb62bbc3d983ef1fa63b0c78b80930015023e13e837880f3025406a400380f23fbc03c80031e5a005c6bc8e53005e0a543d9808f06c2038c201840b01623c6c794807b228a0a440f182431f2a3b0c39f850901260f42071c33b00f1000e01e8002812301141c69098811f394c03c8017009101e6047809100f209ac2f686c502763ca2048cf13074601b479683fb0122394c1038e9d15de0a541ee817d01c63dbc1df810681c7039407482c3059221a4447804102fe03c2048c0791e260fec00f8055083a3ba4794814119220d8203cc08f00f201b4214407980f2023e0738d7880f3024478d808f01c63c4c1d180791e5a036c76185b101260cf480d8e5281c7104c20a92431e2d0246048808f81ce023c6bc409181ce10246bc80911e59023e01e8f2d00f33c4c1d1806d0b8a01e42088be701c6205c04740e39e26215c1df88c31922335c7908361048e11942f940799e2615d41fd825f0f2a1c143cd87450f223e0403680e101220efc66b8247015e101c79481fd24de01e476180070b5a089c8878948812301b4047841f080e3ca2047d2331e2635e40188fe30f221e741fd80e11e2e014413b8429011e104c1b784a908ea131c792408f9e260fec91980e11af2014413b80311fc61e54382879b0e8a1e443ce8cd3015e02c40fe8f291d4e3c6c20a800b159a0dbc048808f037204ac07141fd81623c4c1fd85c509f2104442a8ec30e06394c4a4834507ba01ec0fe8158883f107c92144299af23a741038e5315ca0154774441f8b8a13e407280e9016210449198f131af200c41fd83d307aa14dc792885f128e48d401181e1216e394c16e82071d860f3c74e441d87fa007c02a8ee902823f6c1b04087812a021c136413b8276025401e809e8803075472943ef85861d7a1f2c62d201e153c642864c813b010404e43db90a611ca14acaef0f6600347968949022b095408a822080ff0a540e98df300fd0b7616e87d880931ecc57783e500920f6c84c82b3209e238c3fc840312250f9679692331e260fec02783dd852205f40f1894887b7005c024856d002e0b5c5774073802600e4044807287af02544a042d385a612941f7427f8072493413f4395812a3f0c593437b812a3f0a1b1c039071a4174112434d8026231483b83c8866300244544317812a22e2187c50f004102561a68331061e0c5c04a836311460f5a1b1c30f012a10721a6c30f062e025411a4331861e02542be841c861f0cc41874095812a076c00681458a66257204ac013069a0d8c04a89f1001a07240a24095861e09ac18b861906f6025483e8c96812b0c3c1a6831704d62a841e285ef012a226a1bdc30f062e44dc006834d0716017c0314363861e0c5c383434d861e004c1bd834d0c32174a1a6c30f062e451c0068d0113d90c5e30d861907c6176c2068317001a2574009841d076e22542f189ec862f103420e861b0bb6178400985990f4618a42aa40d581aa24a443685470802419a0bcc17912f109e61cd89f30972203a06ac92904f20352137c84504dd0c3e135800d1c650a5e14b8a2f029e0a9414d8e2a80c343440304047807e011a186c0e9111e157447442ff99ae08d217ec50d00410ba662388ce85c733a461c42d18ca6115a163d2030a0e192a160c3df055e192a08ec11d22ae34fc26442798bc600f400680cc84df2acc264424581ce16ba110c0990441090e2bb81de845708f400b4221948e371419a808c843f3fb4163421d85860ccc19a89fe84371c0416841f3807e11e20f7c507086507ae274857b10f107761e581de8367011405c4197806608e20cad101050100061fd8d4f19ee34a40008d7e82e7004c0228a4482ab23741b0414b97221322098c9bf132227d40ec880e824f026c935402d805a369a061cb9b1aad009e0618127026227f40a58885004e173a0a5c9a705e6049c4c9813113fa03241448021064e172421b839b0876019c4eb86ff066e066c94189f70952077456489cf13f20f4c94241318c82049c4c9811f110a27041b08321134d049e0618021245227044d381d50a0e0aec00685cb13fa0c8c2e481271caa01b42df4127801a35ec26c8e5481871104010402793260c944e04021804e2bc40108ba3150a18bc02bc32102150086542805713f601c40108127089e30fa010c0c31882049c61f802715e2015c4fd8bbf150a) (ReplayFast.packedGroup 6 0x39c1c48124810f112c2de890c80d309ac60140619ece105a01ec0e700c600f4030806919e202b4053816880d300f403480d301a2335c0504069807a06f407380b1015a029c2738235010d018601e806901aa0184050c0b101410356034803d01ce02fc7f783bf010f06f413580b109961b6419b406981ce3dbc4ae403d854e01a4043803d01ce018c1d38b8104ca1c2c0408cd701e23fbc06a83bf044a0c12078c0e704ca1334594859d222e2652034c03d01ce01a406ac003042e0012034c2a7010e073401e870b0382099419b8cd70db249d4078841b121601a406a40f1807a021c0e681c1066e1b64073826519ae49d413580f1254a297418080a9077e092c1ab8b83061903c601e8087039a1c2c0e083370db2039c1328cd724ea09ac040887105d629741df8fef00d1021e153803d002609ac0e083370dae021c08583a715ba10dc4034087807a039c05f8ae504ca082c57a8d48807b0a9c073895d0e06048401e80e7039a018c135808719ae133c0e083370dae132403480f10b0603943af8849045d01a607380b500d214e2043c0e7024200f40e68063048e09542c1807b010e21ec1d980f121a201a4071814e810f039c03183490992039c1df826b021600f4031848301e217cc03480868243039c52c410985a6042206dc581222645540a5403782222dfa017c1710865001600287031a4d0016002802f006e036c4a0807903a61ecc12a822081b7000c002802f006e35ec309810b006e35ec0e9807902661eca03cc1d315dd00de06d8078805f074c01b802f1af500de00181d3041234f401b813315dd00de6b780370006082469e83fb0c2648cc00287630b520f3a002c00303a635340028d6f246600dc0908d7b1236184c2d683fb0ec504860e9802e800b001488a8d7a800b3534001857303a6184c3b685ad0276174409f87db0fc63e043a28aef000a0b5c090819706c100162c080031aea00146b883c306be0d6c6b94005800615cc66b8fd3048e3564002812f03be0a741b0413f83a61eca09dc3fd222e35da09ac03707f60e3a099c1150ed9048600b82d7093204841b0412f8662018a094c0951ed903c65c0853c805703c437c809504d61c0c1e4802b06f641a48f6811b148e0ae4082c271122900ae06f802a81db10cc031402b805603c413580ed0176102c21983c4805703c421980f104d603b405d840b077e0514078826b01da02ec2648013012a102c45983bf23da291c31286f920d236441c683eb0e061ab41998cd70a6200ac48a9145038e09d48fa8bd881e303b429284df01be099c90180ed0a4a09ac41d801301de17fc312892d164e445c1ef813305e903be04a91ec81db025468c40e9854a0a6c69140bd828e104202bc0ef01d2015c07680bd01e219045ff40f180ae03bc53180ed017a2b4401086ef19d6413418f8129123103be53180e901de2ffc1728641171903be531802101da2b44086850f03720f843e3872b1bd22f240778b8d01020b7c5dd40ef85ca298a076c0e900ae141a074cbfd14c60bac02b8a6317f204fa02bc0e917fe015c32084cd17fa008453184b300ae0ac408382a905da276c5dd807102d617d44ea8f6f21a22db2074ca6300ae008425981b91f321f24391810705e60bb44ed8bfd177601c4804405780ae2b440748107171a0034076828d21762f2418a810a81db2e345ff8323021503a6531805715a200845c6810f00120d8202bcb8d00ae00845c6811102e2173a071c26b10ca043449140d584d604bc83180d5064e1c2c21540d581ce2bba063c84f0a5624ba05ac3bf06b20d547bc40a181ce08d4593409f891222fa049c09301ce099408382f119ae0412049c0e71ede0bd434483c3020d022e32081e0810f23fc3098efc80ff172c08f4069915238240538b9d046901460348599049d012607380a08017445c0058e4f0a6e3942005c33b081639442068e5508060fac02280171a4e000c47186130ade392c7248899079a0e72001c7031ca6002c00b8f13000600e402880491e5a1e7c78d807f016a0f64044808b1e523b0c04385b1071a0cf420984151e2e0edc7928467073501fe0248f2d013e3ba4028807f039217b203fc00b00923cb43cf8f1b00fe3b0c2d88093002e3c4c1f6809f1dd200e43818e53006e15e40018013081e02ac7948087071a0d3c19e8791082a3e1478b880100be0edc79080291e4a1a94076836108ee070a03fc0491e5a027c381809922da29b2024c09f0092002c3818e53000601fc4a4409f80a201243818e530016005c7898579000600347f38f2d06c609b401d8171037e2524200825706c202dc79281d108d603bc76f405180921c0c04a8f2d1292026410d404980161c0c72980171e2600dc001836300a20124307809512823cb41fd876302fa16b423b8ec31dd2023e133822080a300ec00540498016005c00183630e06394c789836100923ba400680b71e5a3c941fd846b02fa12dc148805107ca0ccc0e840518016005c00183631e261c0c729803700923ba40068f2d1fc61e443ce83fb02fa0a441b080b71e4a11ac25b80511e2e0eec27788771e42069474e405199b6002a024c7031ca6002c00b8f1300060d8c23b817d07d60fec04f8f2c8017002c7968703005f0034577400b8e061ecc02487031ca60a54577804d0aee002c6bc802f00063e24761808f03be)) (q (ReplayFast.packedGroup 6 0x41a643a180021a521a1c001068509be009826e84f3000413c436380020d8a160c00105810afe00082be824f00040934131800204c20d9c00103650a160008284804f0004013439f8002152a0cfc001033d0e5e0008396873b0004202439b8002121a13ec00104f9033600080cc872700041d0438f800219721c4c00107cd0df600083de86f3004c2cd41ab800206aa1b8c0130cb501d6000807486df000420c435f80262bca1aec0130fd50d6e00988f8824700040914359800221821a3c0010fb90d16000867a867b00048ef433780260e4a18fc013154d0c560008b08861f0004712430d800238ca182c0131a15020e0008082860300047fd42ff8002263217ec00113750bee000886c8573004c27b42a7800226f214ec001101d0a560008c42851b004c24b42898026234213bc00117e109b600088ee84d700041444265800220ea12fc0010791093e00089f4849700041cf4243800226fa11fc001132108e60008c4c845f00041cd422d802621ba114c00124d5046e000811a844f0004457421780022212105c0011f1107f6009882883c7000464d4085800202120efc0011941074600087ae839b000492841678026059a0afc01302bd070e00091508383004c3a841bd80262f920dcc00113a906b600090cc834b00044f941138026044a0cbc0130ac50226000808882d3004c2ae41598026156a05cc001017102ee00080ba82a70004136414b800225fa0a3c0011309051600089c0827f00044dc413b8002272a099c001136d04be00089c2824b00044b94029802600a2090c001134d041e00089b0820300044cd40fd800225ba078c001135d039e000899c81cb00044e840e38002267a070c00112ed034e00089b2818300044e640b180022692057c001131102b600089de815300044d040a78002271a050c0011351024e000898080ef00044ba406f8002261a035c001132d01a6000896c809b0004501403d80022812018c0011331008e00089c4802b260c000c0f1002a0fac018804d000206f4072803d00aa029c056801301ce08d42e584e70142008a026c0310d1200f2018c013002a0fac00080e7067608d41148132802b03c400080b10029008e09d816a802b005401e8689000206f4009803d01ca015405380ad01ce08d427380a1108e05aa00ac067003e00040b8803d001a09ac4638265002a034c6f580550026008c2648281166e2cf457f81530fce1bc40dc8b1b23360bb42b0402380ee000200ac26b180e1bcc00f81b90026039c13288c700ce00f400680550a0a0cd400a80690992466c1408e0f13a5005600080a7015a06f413581250ab6028400c834706fa13ac0b1822d0edd000601e80550062039c13281c1066a008c000804d125d000601e80e704ca041c00a80e508160f140978cd7000201ac8c9400181ce00f4006801500aa0994205812f19ae071c08383c5066a008c09f826b013e088448a80010c26042a011c03d00aa00c408380e704ca0704006826b004624bc2c78a2d022a04bc1e18d8301ca13545ca810b00f6038c70186131c01008e01e801500aa041c0738265001a09ac20583c5025e335c011810b00de2452011c0e704ca00f40838015081604bc1e2802300df088434188f08047039c01e800d002a0154132840b025e335c0e386150c260704083802319220cd4072836500620b64135891510ca0004035806f01962a6c17982f1228a2cc44348e3680df10b45a04001807a00340738265002a102c0978cd700aa24540838c9101ca1ecc009838d038209ac24981ad01fa21a40008922804703942038013015e0bec4a786df092606b44be4015802a00c401e810701ce099402a82ff125d0056297803d020e039c13281c1001a015417f80e5002a1a747f2806f197a445c11a83c5250e008c34491010242245424840158df6024c2948014812700f402a803104ca0034282852904824404713404d90ce0bb40494031828a167401e81070a6e051405480d304ca37ac018843700aa13e40068281172a0134060841107a6213a026c1450152034c1328deb009a4604427404d8a1e14540a280a901a600f4083805504ca37ac29b800d05022e545e882650636256c01e80e701a601541328deb001a246c7108ec5042a0132018c03d00aa034c209838d001a039c13580e10216246c1408b95175e073c01883f90f52110a054c26b01520c3c13580a905fa2bea054c03d020202a427c8265001a10b40a3807b156e2bac2e484ff15ce31dc3aa87ed158d051e21685150a1e309a080c26b020214542898c1e828b1bec27c8145027e13e40a280e704ca13e401e800d0482440402a86fb0a6e0704363921f07c61a7405e8147032a24545be90a905da219a0a3c26b1246143c03d414581ce099401e800d0482440402a86fb020e0bfc00a86e0827f004c01e810701ce0054203840b05f608fc1e286590991005601e810701a6004c1ae800d01ce1b1c90f869b0ac61e0c00a85811b2d04ce0738132827700f400680e704d60b8c68192b1104504ce1e280f0801700140018215001504be07383bf01e10486073803d020e0efc1b2838d001a0b641358915038e1ecc08586150c2621a400080c9169e18845a4400181ce00f400681c71aa204841038d85000205f2090cd93110d03c6083803c81ab0f1c22c40d1893a209c54640a1814e) (ReplayFast.packedGroup 6 0x4601d81b91fb6004415982d7007e0f0c2e1809d02d50046009824b002202ac36940139fb600ec04e82ac802300ec7ed80bf0372004c1b383a5224e004407c80fb01ea01941df858104de0b3c01b81930401004e7ed803b017e06e412582af0026004400c80fb01ea03dc08b8065077e02d4052820103f615642c9859704aa04741858037043e445c20184f0814b0abc1778d3880cb12847b740139fb600ec05f81b9233204641af8bcb00ca0efc91492030025027611784b3053900fe884890e800f006c0038703007d01661898504807f255414340078036161400d9105000e19bc16692650bca016c02c803f186e41b413c403f87ae00ca003c09d000e006a019c951007e0ebc0de8c36800f254400383df08061f440df8046800f001c0f980c2800f0b3406685ab07e200cc0528e430ade25441d583c7068238e42c4836d0b4e1e943eb82bd0f3a001c3df4033802e08ac4a8803f07e216ac1e3803b029e0a1401982a508420c043a040c39d2238ec1048efa813b006c06681f30419006e0628d61222a35b40848d6301de35a400285810036053c2bf8fb51a49006e0628d61222a037c07781091ada35ac309856f1ac635a400286af17663f6c692823d0036352c14180c30ba9006e523809d0216006c01583a08213031413e8d6081df031488b8d6081bf03146b091151ada0fc413e8d62818b03140668d6c818b03146b483ff01de3f6c6928757000a08f435780df05ba14fc6a5860f041602fa06fc0ef1fb63494002823d0692037a062c3fb06920312077c3490e063494077823d000903be6928d61029e03bc6b4846d02260d4a077cd6107f6031606285c51ac203bc6b08085029e1c0c42a8d25123604d2077c7031ad6171469280ef035e154a077c1af01dd037e6b08d6b018a037c6b481090382053c1f583f508ca070c6b187731ac9037e236846708c2053c1668d65008222a4315819b0306441c29880de838335ac6b08109029e04d649f817d02270a940024109839a021404c80ef9c1604d2062cd3b1ad608243818d2480bb033495582ed02120314015870104ce37cc138805d049a03ba084c2fb02071c041ca40ef95c614bc4ca40df8206214c1af40c585f60e7c125408b842a3a8a03fc107006f037c1498641018a03bc1c5824114fe43f403f808b07ca18fc2e586f70d8e0e440e08109173e0fbc01b82a082130ce40b5871d170d037e1498641071607c4149864101de0e2c1208a7f21fa01fc04580df0c7218fc0848681063e044c5cf82d31e620dfc0dc411381be190417e4109818a022c077875d02120b4c67c40ef8c7218fc33f81d702260f340ce80ef17a60e0a077c07f0b9619041f280df0d12090c14e834305ca053a062c1d701de18fc1a5867f03ae044c0628689129a0d2c0eb80c50d3a19fc3189105052609fc05e893284ff075c13f434b8c820e2c149921f0c820e2c14986390c7e1bdc1a5895103e603ca1a5c5cb0c820d2c08f88c109b21bdc178869f0dca49941c8c64107160a4c1f2838d038218cc45b88251be211f426d87ff146a08f4631817d19dd0d2e31f8639052619044b1838b214d0a4e31c863f07ce0a4c1f286410b96047c1b08eb1023e0d84220821685270a4c0ebc6390c7e075c2c881528543127c2598a5485271af41f286410b961bdc04688c1018a197c08f8293059a053c19c811107dd0a4e35e86f7011a197c1f286410b960a4c19c83ef0642208a149c3ed0a3e19042e5811f0dee1af4015863f018a0e4431c82a705420a7c149834a87db1af437b86410b96047c015863f011a197c062839107ca18e487383ed07f20ce41fe8401088e04bc2208ba68803008c2208baa87fb047c6fa821708823ac21fcc2a1053e0a4c190834b07df127c2598a0c87db19042e5811f0dee1af4046865f018a0e4431c863f07da0a8414f829310460d2e6e1834b1b550fb687386410b960f9408f8b11228a208c8ff8b0e80ff190403f43e78b2203ba1f2c02b004d0b5616a87b287bf138c62540db81b61d921eec0cd1fc90f66066876887a303347dd4351812a18720cdc19b06a10f3e04a90e08363033437d8fba831f06c40c743cd8dee2df21e5c5f1186d0f262618636876f00ac55641eb9c1e0a02066c1eb01990d8e21d8362819b033400680ec819b033404a83b702c215ec46a43b7812a054c066809518ca0e2c1db922922550ede1c580cd24560254006857b235e07ac0df90a51972018a0f5c0cd03d50e9e54b831d14ad0e2e066878e86f332a40dc40cd812a003406641eb812a07aa1b1c43d00d50c561db90d0851f08e41d7803901da25144aa8285037e105c02d81c50dae1a141474313812a0c4a0f1c257030904b60518641025a1322079d21f06f1028e320863d0c8a04b461b83a705da028c35e86c3062a49b402f86e914ca0dc41c540a380720cec155863d05660ac4148812d001a487c8538a3503c6123c1408359066a0d8c0df8d41014603ca1d3c33b00560f1417d412d89be00ac09643a388fa0e8c22e403591ae236a016c035079600b2096c2fb025a092a1d1c215040e35420fcc02b017607e429180db1f6e092c211815283f307e4006921f017600244528f8b01760cd40c4882083f300ac12540db8b9642fa009c01301b5000600081f884e70004139409d80020272039c00100e505e60008178869b))) (q (q (ReplayFast.packedGroup 6 0xa440d880950376110404e80f509f645c485a8810812b19bc070801502b613ec34b84dd0f761f1404a88108203029c06f40ef8cde2492072c1bb0882159404440df81861104034403382a6424c01940d7836200ca04ac179019a06ec13580f7012a034e21b801e814f12c437982910cde05c408881b50a1e20d408f81910f921f1c32583490f621cac23891b9088a054c0bc80a71bf602e626480251a85029e0b8801d014e007c2948439086e422c07240a7836a147c0ba815700670054220809c804700ac0948023014e066c06990d1241e00cc1b280df01721f2c39980ee8173008c06f80a7037600dc05c81231122111c01040d580223d0a069c803030502f6012926480fb001c00d40238882051405e87cb004600dc09d402380fa008c0cd80bd0f96060c09483d301a64a0c0d3906e81a7060c03e802302520f4c0699285027d034e03e8023030604a4401850d01a62984080407d82521a440cd80bd0f9604941f084b30f921f143db87bb019604bc03e84d7034a0aec09940cb89864a0c93e8375034e111406a8420817b032c05e819b0cde004432540cb83f604a205ec441028a02f401184fb034a20d40ab81b50f8e1cac10b8174817b11040a281290306033433783d3017a104428f823b027502f60cd812903060f4c4a78d1d096203341a4835706aa059c19b822d0572069427c8445106a1f243d8846e816f0d94065409587b2149434c801121521042022c155039e11b4713400780da001c0128349007d00e604a82df01e5009601581db016e00944aa8039035608e421981ed037e0d140c281c5119500f6123802a804b04d418a802a802306c490181bf019a00741ee921f002209f40598009017a3664182401183621bec410400b801623f2007c195064e00f2005c22107660cec1dc840b222a01140058119023606cc85382410df6480c008808703be0552005d1150676102c1aa83b3008a0cc4015822107720cd419981190016003c17984c901ae051c90d825d0049035e08d811906aa102c88a90a7243e3f940a483e306b6021c14481f702aa05cc0ef400f8676102c88a81290646051c90f800e808b100c205804504a630ac06b84210db20cf40ce88a5082e4294027422186760d547da41b3843e0cec20581b31329087e868802a8437077c08d420b85c617240894209815e172407b4201815a172402b4125824a110407740ad815a110402b403d887a10ec01e41fb884600aa00ec407003904b669986131a690216220810a803b1b0c00e83d10175007600e852906fa02140968703056d007601b90bf1f6d004e00e80128023007400841f3803a0e9a0f5c01d06f1015e00e805682f300740bc41df803a0d0a0eec01d04f1075e00e82be826300740984027803a009a010c01d0041073600e83f6833f00740cf41c1803a0e5a085c01d021505ee00e817a837b00741b741b9803a19ca0d9c01d068d06b600e868c8107007404141a5803a0bfa0cdc01d05f9065600e8362830700741534153803a0a720a3c01d049d04d600e824a825300741214123803a325208ec01d047d046e00e822e823300740ef4113803a340a084c01d1889041600e81b8820700740d640fb803a069207bc01d028d039600e80e481eb007452b40f3803a2a52053c01d014d01ae00e806a81df007451e40df803a2e9a068c01d1515031600e8a4881870074508404d803a013201ec01d007902e600e8bb0816b0074574409d803a2a4204ac01d1781023e00e8afa8113007454b4033803a2eaa015c153003b00749328703006600744a2805b06260c5c1d7830f00be08e401c84550dfa0d445238e690bf60e34015809518ea048c05c8df3030a0fac1ac80b703124164044828102aa157c7134089904614b2019c01d006637cc219403380aa04a41eb801d075e0c4c1c68039005602544a2833506b2255402f826704360d443ef8c7521aa17ec1f5816303020fa42088ccd006606542964035806a098a00ec09d003a02d418b86fd02520bc455e401d813a0154044801d078a025404780b505860454380826706f60344140811a816b022400e83c50169023e04e80550252022400e83c5012a1c04133837b13c22af402cc9150235007600e8059046a040a02cc01d00b214cc04e805507ae02540478914803b030c044801d0a660efa00ec0c3025202743808267043a14cc55e88330039030e1f580b5071a0c4c04e8055012a071c0448baf07ae00ac307826704421ecc13a8915229e030c3f087e319221e643a2802d069e2f6444382a503b902d6189809d00aa025408d80b50132245205ac11b012a086c48a408984ce1c0404e836b012a0f5c110808903660994082838e81130f5c04e826704421c041a8837b025202240df800906d601140158095081602ac45280b5018a2d94273832f12be037c08d91590785037e8ac8280818b025448a80c3812a486c1d040b584ce1c0404a82f1157a486c48a83a08113011405d80890252102c625809d06d60cf4113834d04be04a404e802b0e020ccc1a885310bfa025418883b70b66245487540a5800a0854001409d9be6097c04a870104ce09c44ae4065813206ca009c013055618b414780628027004c0dc83c5007f336c1dd401380220adc12581b906ae16040ef80cd05e60cd414e839305020e6c0f58a47022a0ed41f180f312b1) (ReplayFast.packedGroup 6 0x7b2028c02b003a01940e1826500a2149a02cc0310c4e01940058049004a0074283841722aa1b548188953030900c613b80bb00ca0124012807300610146199833500dd00c601580bb00ca0124012801d00160efc01881190846101c875892f132a3dbc7e9808105e2008c044886880630124032800b004a0efc015801d01760334028920f06ee108c20383d5006207f4264403180460164190832303aa023c50a803100e204b202cc00303aa28b472a86130371014608e8147064e0b547b78051010208ea024c02b00ca0124313805901ba43440c2848b098d01660248627164e101c2118104809302ec02c880300ca012400e8423019a101c0cf81bd125e06bc713405980ca01dc12f8387248600741e78049017e0ccc19a88c900b2021c184838480ef4344082407380160efc40c908b080e43e2024c02500910196039806502da058400e809718ea08a4063407380ca0584039825f08e501ce00e806502c2025c63a806304520cf40d180cd005601cc36f826300ee02342128f6f0102008c1b983c503ae015c85981bc811b01940d18161033206841368097067a31d400e80730dbe00ac13181052092020409840898046042c03d90eb1ab60c942d08b5e80ef0bc48248f6f084a041200ec037003901ce032816d012e01cc01581a302c2097c63a8063006a182c4f280bb067a0334295841080e701940b0809718ea0cd4031406580ca018c0a680ed00cb0194039801d00ee0aac325407784d2095c185406580aa019403b83b10e8e0c2a03bc06500e60074199805300ee020416281371222008a03bc43304ee1dc4943830b07b6031a032c06503c2008c03b8099001209240df807301d60bd4043818506060b2409b8169173e02cc5aa8c17012601a2043c2570055019603b802b04ae092403b8a4700ca101c7c582b10025019603b81bf07b603ac158800900e6007406681c300ca0aac9438c8b074607340e3407791ca0aac039801d0c9501ce37f808705e20bcc03981bf049203ac015808911ca43541cc86dd0d4632641838076811300ac075804f03c2008c04c8a4704ae0da40c28b9f0ec22b3c0598159078a0b4a039c08705e6013c0f0802305e21bfc13b8433011200ac1998a47035e095c01b8369173e0234039809390d21ecc1c081d501d2341a039c07300410236085807b00e6042c0ec8441020d022617887710615021e37f841701d901ce2208014803b1a7c066827304be3f9400e91170056021c0398423200a03b40cc84cd1ffe0efc523809f04a1021e066869f1fca007401584230866097c198911700ee13341df809f04b20aac011815302322c3408e4077878a0412037d1810d5205b45238257011a241c24680528067020401140218066022403780c3004201a400f815302f200ac401920f013a31a4068406f80660224034801f00ee1bfc914802300de1a4404e85210312105a037c0210066022408583230dfe00540dd806f0d6a044c257805700560f240a940778066022400a81bb0042042c034801f01e60254011807703e6020406282e119a101de01080f3002a06ec90386910d26027407a8521250e0b04313406f80660224286802080670084034801f00de143c27d8033018501be034801f021600dc0bc8153002a06ec066802101e6204404a87c700461cac01480c31cae03d437d80810d3e090431e801d06e219140468d1d06ba19b2034c439002b03f40438069014e005428080f70dea06d40ab809304121844309814b01aa1c6c3e3872b02ea085c01b806f015e0384040881300ed02be0538015065a1a5c06b4093819a021c03481b502f2032c0578153014e005428080f70dea055c0a580d50e361f243e387b70e5603647f5831b0046038412080810c7a191400e807706ba135c04940d9819a00dc79380d3099103560bc815301ee0a54069d20f0055032e0438069014e005428080f70dea055c348832710b225ac0bb845f0295029e07b80d3014e033428f81f0814f021c034814b0a1e03dc21b815302f2007c1e98803038205b43548311250a0dd4130408782f2036405380d5015e0334043802301ee03f410481d502961434065852101a5032e73d819301b6072a053c0d9014e00dc05740a781961ab405340cb802a052c0a984ff0d2203640bc80f70dea140c406878d0196024c14a844712ae062c82940d9810e008c03780950295035e07b86f1096204f432b865502a605e403b809305da0dd466540878056035c01480fd041248a40df8087082e1b54066806f029612c40a98179241e319c06e80930992114c7a78014810f0024914806f05b203dc2d080d7005203f410480af037e173418e80b301c205842da815302f20d647884029837e149406683d90df6191413990a7214a02cc0cb802b010e02ac06c802881af034c07b40a7841203f204ac66f012a0404053844501be039406b844101a10396072809281bf0a4406f40e58caa03dc25886770ff610dc3e687b9003e1f4c23f8033031a2fdc05740a7820212c437980a701de06ec07284410a76318427d809c81df025404980d7814e040433784b10de60a4417390e30ff61ee43e980d70c95029e080866f012a0a443e487f7014e110404981e501bf072432540a7812a034417381e4812b029c06f80ef012a054c0bc8375002249ea04ac0ef020209cc0778101088a)) (q (ReplayFast.packedGroup 6 0x441488013005200d419a83330d12192c0d486bd0c0a113446b84c91f7e2a4c00c862b05a100a60088291023e08c4009801100520a4401a8b9f05ea0b2c01d83c103fe0944325403b80da0cfa009c05500261a240088291006200d4434801f0076042a01ac21d04b6097402c40138462004a014c2f12181004e00882910026047c1788f6f07820ccc148806d005218b4027402980062e7c22d802680270044148811f003e004414882f5058633fc5cf40118006004c05e8029002205c401182f3009a0ac40188035038e1ecc0058887005a0aac1d68fe30f361e2c19583290d5a0bdc17c9155089609d201ac0130052008c1768f6f002201aa014c023002602f417982b10052015c01a40298006008c00980bd05e60bb4158803100160efc7b780b9043600a401fcd07041e3672014c0031b5e3c4410d4013804600a41548013007d00ee2d08102802700ac158895121a2004a014c02300620bcc02682ed00520f1402b806e806b000c0d681d11a6500a617682b1006a00ec01480a280770ac4179802b007605ac038804080770cd4015825d07c6160401d4035805609f41ce8c8702a601cc08c4003800601240414003806a074c00180310089000e01583eb000600c403b805100460bcc176804d009201bc0be806080a300d40288215185d01de201842300920462037c10b035a02a459781d114362c6437881b7096a3d1a030c89f00ed014601a8003000a0a9414c8d0c809f087412d8050806b18b402780350eee00dc854404f806a000c005828a806b00d4024c0cd003e000c0e982b4806b00ac0248061066601e40278f8d00460a9401a806e809f01840118079054a0124161804f00dd01e600180a480df000c0e9806e80c30aac024c06100620122030c061052201e40be83eb010501e61c681bc80ef01dc103808a80ef000c6fe406f80de085466c4075985200dc8d440498006008c024814f054a01e2020c0410379018600181d300c101b61de80371111012614f80488077193c17986468007000c036926500fa0094015803b0866137c199813900ea074c0094075800601b4932807d086600ec26f8333005604e401181d50231000e932820504260b640e98025019a25541068ead000608f40f782d9019d00be0b88057005e01d402583c5006202ec02580cd073a102c03981550502389c23480c880eb00bc02b804b171101ce140891b02860552038c3c3186e0dd40ee4067a452008a02ec37500ce0172037cdaf1b76081c68d406b843e046201cc03905d60b84062404d871a01342d2926500ca01a61c6805703a1019e2138cca80cb2fd46ca406189da21ea02cc33503cd012e00e8059099200dc02c8011093a132413580270056012c0a38f990a1a1f1c39587f300c20084032806b085e02d2032c32702a10186111842d0882030202cc01100b2034c08e405980b200ac907815280b306d4261849d00560164021810d0a1e2044175818e80b300ac90780fa80af0104015401180ae0b1c008915880af00ac3818041004a033400f891524520074008809922aa08ca008c02b008200442118135019a0044292800b0821012e00f91528087483c08d4041803e041407f8423003a3ff2007c04300aa010c02580430082015c2838037001e112491940438082010c02c800b249a089202cc0430712015c154804517d21bfc0328a7f1d6e15aa021c041008602441b9404380ae010400580cd003a010c22585690b81015e020804d887610f4026404985460d82020c1d7006e02b4100926500ae0104066801f0562012202bc0cd003e071a024c02306462422020c4490402033400f8d49128500d612d8c8c803f01043818049001a0cd4199802b022a0cc400e825d04b605541f1805112aa246c021801f05e60bb47b7803505020f040a1817b149e252438c4035809200d400f82ed146e1c0c0208115001a2554021801d00b248d402b80ad04023d4c18e820280b3012400f82ed1ede255402083be803f01244aa8041006a007c7b78a3705ea1a241e08104803f012419883330056096c12e87030046010408a800d02aa00d417881f505920b2c298805300b202ec00f8185021e0fcc033405980b202cc0af4059803a09dc0b78af70c9501461558db88093007413d870312aa03342c182111235011615b82970045010e48d81cf075225240018ed5046e3392020c041001625540314041a22e445438181151c4e002c140803102aa11a44aa891b0286032201ac035008a3fbc015825d04b6033404d84071fb6010c7da81270082153c0df84e708c501160668955008a215448d40458056096c01a8407080600c442a8051008a160c19a833300b20bc416488d700a621d41e58049050101667b783bf03d5014616c8063005600d42038403006221540228049823601d40138d2c806b2154015825d04b6014419a809b01760994455803500923222028c8550e0603342c1925f0062246c0aa8141003d0126272818880834254093401f80d2007a018c031009e0b1c08f4031915200242838117005605fc00481bf008207b401d805300c6002c4a984cc803b019400e88a9008206fc004850700c2061c264802b01f21c4489681ed013205640e2401d8e0601640328689003a1324032401d8092007403284c30c9601640188627037e00ac02880b3015605640e281e302ca) (ReplayFast.packedGroup 5 0x9000600140258001000e00340314007800600bc005800500960004031800705b60b940078a992406284a007c00b000600140258a7f006e2932005c00b0006001402580010042018c17280068017000c2e480050096033400f806308920832002c0570007033400280850002000c031800b009a03c4054800d85ce001a005c06300020c340038a7f05b6039a001c085021600040018107240601ec00580f105ce168446681208017021403f8003893a021408580010006013407880a905ce168401286790ffa1d3400881e9234e02fa001c085007a000437f80030ef62c0c00a802702560b948db400380160334000804d035a2cbc00282e7234e000a005c0cd00020014283807b064a00c400b836080030004004c00d0009000600080570096018c0038449003e03342fc820d0012003c2e4800b240603b2007c10919e200e2005caa900260ba2004c0370dfe1dec105400180020c3400580850011002e031830d0dfe1dec00540018216003c01b9005009a02f400d819d010a00042168019016200a4015400f8046013404280a90013042c07885a10dea005400082eb085a02c4004800f003a087c05b80a080570074264401b83a22cbc50d82eb0035008e0428107093a019c03d8c230f8e1cac28a81b5002a06f42618027014204346f491bf01c60b7c01980e680170334224810b1046002a00ec05d0045006662f8022802f0a448a24013a556008a001c0031c8500460018218801f037401540098c1600aa002c0090552003c002804d06d61a241b9400f8006001400480110cde003c0348d330b46042a008c04d000b002402b8005006e07440d68064800b002402b8011015a074400e800506322c82005c00315f100260018011052200242248025048a002c19983350472004c4a280eb00b6017c0b08163030228ec6459007173e12540138c36802708e401284490522005c02381a102c2058c64580db0b0228ec1468b9f186e009c01b82a106320b8a005c433001301540048011052200c4009800b22b20df400c400b8006004414880090062002c1998013006a1a2441e91590c0a33040d88053030a0574645900709920bd40218a9280130044009800900aa121401683c5052200242c08075003100b6148801f006a3dbc5cf82bb19fd00a612e802a80270e340088291002600a4018804b0016015401683330d12456485f86ad099207e41f5800300aa004414882f5038e221c3a785ad04ea403c3c24029846200a431180108053004c0088291005200dc00c88a1078900a6009801105220bd40b5803b0789006600187b310d20eb414d803e8027))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29585 : (runProg 6 (evenMask 217) (s29585,get4 s29585 0) p29585).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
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
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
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
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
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
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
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
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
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
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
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
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6521 := (m.poolC false [29, 51] [30] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [18, 20, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  intro h20 h40 h48 h70 h76 h84 h86 h88 h94 h96 h104 h106 h112 h116 h122
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u32 := (R u96 Z1606 96)
  have u49 := Z2507
  have u113 := Z2508
  have u58 := (R u122 Z2965 122)
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s29585 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3868,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z967 u84 84),Z4897,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1956,(R Z5789 u106 106),Z1956,Z1956⟩,⟨(R u127 Z2841 127),(R Z7167 u116 116),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R Z189 u76 76),Z4140,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1264,(R (R Z5036 u76 76) u106 106),Z1264,Z1264⟩,⟨(R Z2214 u47 47),Z6200,(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R u122 Z3101 122),Z7303,(R u122 Z3101 122),(R u122 Z3101 122)⟩⟩,⟨⟨(R u65 Z449 65),Z4450,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1471,(R (R Z5320 u86 86) u106 106),Z1471,Z1471⟩,⟨(R u48 Z2352 48),(R Z6692 u116 116),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R u127 (R u96 Z3299 96) 127),(R Z7679 u116 116),(R u127 (R u96 Z3299 96) 127),(R u127 (R u96 Z3299 96) 127)⟩⟩,⟨⟨(R u70 Z706 70),(R Z4745 u76 76),(R u70 Z706 70),(R u70 Z706 70)⟩,⟨Z1809,Z5515,Z1809,Z1809⟩,⟨(R u122 (R u113 Z2575 113) 122),Z6843,(R u122 (R u113 Z2575 113) 122),(R u122 (R u113 Z2575 113) 122)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3978,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1032,(R (R (R Z4945 u76 76) u86 86) u106 106),Z1032,Z1032⟩,⟨(R Z2025 u104 104),(R Z5817 u106 106),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u49 Z2926 49),(R Z7191 u94 94),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4254 u86 86),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1300,(R Z5076 u86 86),Z1300,Z1300⟩,⟨Z2245,Z6280,Z2245,Z2245⟩,⟨(R u127 Z3162 127),Z7354,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z4556,(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨Z1517,(R Z5353 u86 86),Z1517,Z1517⟩,⟨Z2383,Z6749,Z2383,Z2383⟩,⟨Z3432,(R (R Z7720 u94 94) u116 116),Z3432,Z3432⟩⟩,⟨⟨(R u79 Z747 79),(R Z4789 u86 86),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u40 Z1830 40),(R Z5567 u106 106),(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨(R u20 Z2665 20),Z7040,(R u20 Z2665 20),(R u20 Z2665 20)⟩,Z3645⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z4032,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R Z1098 u24 24),(R Z4981 u76 76),(R Z1098 u24 24),(R Z1098 u24 24)⟩,⟨(R u48 (R u40 Z2050 40) 48),(R Z5851 u106 106),(R u48 (R u40 Z2050 40) 48),(R u48 (R u40 Z2050 40) 48)⟩,⟨(R u122 Z3004 122),Z7234,(R u122 Z3004 122),(R u122 Z3004 122)⟩⟩,⟨⟨Z300,Z4314,Z300,Z300⟩,⟨Z1366,Z5113,Z1366,Z1366⟩,⟨Z2262,Z6472,Z2262,Z2262⟩,⟨(R u122 Z3214 122),(R Z7440 u94 94),(R u122 Z3214 122),(R u122 Z3214 122)⟩⟩,⟨⟨Z579,Z4610,Z579,Z579⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5391 u86 86),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2511 49),Z6770,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3491,Z7761,Z3491,Z3491⟩⟩,⟨⟨(R u96 (R u79 Z792 79) 96),(R Z4819 u106 106),(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨(R Z1868 u116 116),Z5650,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u113 Z2744 113),Z7080,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3741⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4084 u76 76),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1171,(R Z5015 u76 76),Z1171,Z1171⟩,⟨Z2141,Z6008,Z2141,Z2141⟩,⟨(R u127 Z3051 127),Z7255,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z353,Z4384,Z353,Z353⟩,⟨(R u20 Z1403 20),Z5163,(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨Z2326,Z6572,Z2326,Z2326⟩,⟨(R u127 Z3255 127),Z7592,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4668 u106 106),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1762 u106 106),Z5421,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2535 113),Z6819,(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3538⟩,⟨⟨(R (R Z911 u84 84) u86 86),Z4868,(R (R Z911 u84 84) u86 86),(R (R Z911 u84 84) u86 86)⟩,⟨Z1918,Z5760,Z1918,Z1918⟩,⟨Z2791,(R Z7123 u94 94),Z2791,Z2791⟩,Z3816⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3876,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u20 Z974 20),(R Z4912 u76 76),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R u70 Z1960 70),Z5795,(R u70 Z1960 70),(R u70 Z1960 70)⟩,⟨(R u127 Z2850 127),Z7175,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z4152,(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨Z1283,(R (R Z5041 u76 76) u106 106),Z1283,Z1283⟩,⟨Z2223,Z6220,Z2223,Z2223⟩,⟨(R u122 Z3113 122),Z7322,(R u122 Z3113 122),(R u122 Z3113 122)⟩⟩,⟨⟨Z459,Z4478,Z459,Z459⟩,⟨Z1493,(R Z5331 u86 86),Z1493,Z1493⟩,⟨Z2358,Z6732,Z2358,Z2358⟩,⟨Z3324,(R Z7685 u116 116),Z3324,Z3324⟩⟩,⟨⟨(R Z720 u94 94),(R Z4750 u76 76),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨Z1815,(R Z5544 u106 106),Z1815,Z1815⟩,⟨(R u49 Z2597 49),(R Z6853 u116 116),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3595⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3992,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1048,(R Z4957 u76 76),Z1048,Z1048⟩,⟨(R u48 (R u40 Z2032 40) 48),Z5825,(R u48 (R u40 Z2032 40) 48),(R u48 (R u40 Z2032 40) 48)⟩,⟨(R u122 (R u113 Z2943 113) 122),(R Z7199 u116 116),(R u122 (R u113 Z2943 113) 122),(R u122 (R u113 Z2943 113) 122)⟩⟩,⟨⟨(R u70 Z277 70),(R Z4274 u86 86),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1317,(R (R Z5081 u86 86) u106 106),Z1317,Z1317⟩,⟨(R u48 Z2249 48),Z6404,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R u127 Z3166 127),(R Z7385 u116 116),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4564 u106 106),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R Z1521 u32 32),(R Z5374 u86 86),(R Z1521 u32 32),(R Z1521 u32 32)⟩,⟨(R (R Z2396 u106 106) u112 112),Z6754,(R (R Z2396 u106 106) u112 112),(R (R Z2396 u106 106) u112 112)⟩,⟨Z3451,(R (R Z7727 u94 94) u116 116),Z3451,Z3451⟩⟩,⟨⟨(R u79 Z753 79),(R Z4793 u86 86),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1834,Z5575,Z1834,Z1834⟩,⟨Z2700,Z7047,Z2700,Z2700⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4046,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1141,(R Z4988 u76 76),Z1141,Z1141⟩,⟨Z2095,Z5867,Z2095,Z2095⟩,⟨(R u122 Z3013 122),(R Z7239 u94 94),(R u122 Z3013 122),(R u122 Z3013 122)⟩⟩,⟨⟨(R u15 Z318 15),Z4324,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1375,Z5136,Z1375,Z1375⟩,⟨(R (R (R Z2291 u76 76) u106 106) u112 112),Z6488,(R (R (R Z2291 u76 76) u106 106) u112 112),(R (R (R Z2291 u76 76) u106 106) u112 112)⟩,⟨(R u63 Z3232 63),(R Z7450 u116 116),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z587,Z4628,Z587,Z587⟩,⟨Z1712,(R (R Z5397 u86 86) u106 106),Z1712,Z1712⟩,⟨(R u49 Z2520 49),Z6777,(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨Z3508,Z7808,Z3508,Z3508⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4824,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1873,Z5669,Z1873,Z1873⟩,⟨Z2768,Z7108,Z2768,Z2768⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4094 u76 76) u106 106),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u88 Z1218 88),(R Z5021 u76 76),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2149,Z6024,Z2149,Z2149⟩,⟨(R u127 Z3062 127),(R Z7269 u116 116),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u88 (R u70 Z393 70) 88),Z4402,(R u88 (R u70 Z393 70) 88),(R u88 (R u70 Z393 70) 88)⟩,⟨Z1410,Z5169,Z1410,Z1410⟩,⟨Z2339,(R Z6592 u116 116),Z2339,Z2339⟩,⟨(R u127 (R Z3263 u95 95) 127),(R (R Z7640 u94 94) u116 116),(R u127 (R Z3263 u95 95) 127),(R u127 (R Z3263 u95 95) 127)⟩⟩,⟨⟨(R u79 Z658 79),Z4724,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1783,Z5464,Z1783,Z1783⟩,⟨(R u113 Z2539 113),Z6825,(R u113 Z2539 113),(R u113 Z2539 113)⟩,Z3543⟩,⟨⟨Z917,Z4873,Z917,Z917⟩,⟨Z1923,Z5765,Z1923,Z1923⟩,⟨(R Z2801 u86 86),Z7131,(R Z2801 u86 86),(R Z2801 u86 86)⟩,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3880,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u20 Z984 20),(R Z4918 u76 76),(R u20 Z984 20),(R u20 Z984 20)⟩,⟨(R Z1971 u104 104),(R Z5800 u106 106),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u40 Z2862 40),Z7179,(R u40 Z2862 40),(R u40 Z2862 40)⟩⟩,⟨⟨(R u1 Z212 1),(R Z4164 u106 106),(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1288,(R Z5048 u76 76),Z1288,Z1288⟩,⟨Z2230,Z6244,Z2230,Z2230⟩,⟨(R u63 Z3127 63),Z7335,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z478,(R Z4488 u106 106),Z478,Z478⟩,⟨(R (R Z1497 u94 94) u95 95),(R Z5335 u86 86),(R (R Z1497 u94 94) u95 95),(R (R Z1497 u94 94) u95 95)⟩,⟨(R u48 Z2362 48),(R Z6737 u94 94),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3352,(R Z7693 u94 94),Z3352,Z3352⟩⟩,⟨⟨(R u15 Z732 15),Z4760,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1820,Z5551,Z1820,Z1820⟩,⟨(R u113 Z2632 113),Z6870,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3632⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4000,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1072 u86 86),(R Z4969 u76 76),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u40 Z2040 40),Z5836,(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R u113 Z2953 113),Z7222,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u70 Z288 70),(R (R Z4288 u86 86) u106 106),(R u70 Z288 70),(R u70 Z288 70)⟩,⟨(R u122 Z1329 122),(R Z5086 u86 86),(R u122 Z1329 122),(R u122 Z1329 122)⟩,⟨(R u48 Z2254 48),Z6428,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R Z3198 u58 58),(R Z7392 u116 116),(R Z3198 u58 58),(R Z3198 u58 58)⟩⟩,⟨⟨(R u79 Z551 79),Z4580,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5381 u86 86),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6760,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3456,(R Z7738 u116 116),Z3456,Z3456⟩⟩,⟨⟨(R u15 Z759 15),(R Z4798 u86 86),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1838,Z5585,Z1838,Z1838⟩,⟨(R u49 Z2719 49),Z7051,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3710⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4060 u76 76) u86 86),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1153 u24 24),(R Z4993 u76 76),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R Z2130 u106 106),Z5968,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u122 (R Z3017 u106 106) 122),(R Z7244 u94 94),(R u122 (R Z3017 u106 106) 122),(R u122 (R Z3017 u106 106) 122)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4344 u106 106),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R Z1389 u95 95),Z5154,(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z2300,(R Z6520 u94 94),Z2300,Z2300⟩,⟨(R u63 Z3241 63),Z7481,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z591,Z4644,Z591,Z591⟩,⟨Z1736,(R (R Z5402 u86 86) u106 106),Z1736,Z1736⟩,⟨(R u113 Z2527 113),Z6785,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3521,(R Z7837 u116 116),Z3521,Z3521⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4846,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1896,(R Z5692 u106 106),Z1896,Z1896⟩,⟨Z2776,Z7113,Z2776,Z2776⟩,Z3764⟩⟩,⟨⟨⟨(R u20 Z158 20),(R Z4112 u76 76),(R u20 Z158 20),(R u20 Z158 20)⟩,⟨Z1236,(R Z5026 u76 76),Z1236,Z1236⟩,⟨(R Z2159 u58 58),(R Z6128 u94 94),(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨Z3091,(R Z7280 u116 116),Z3091,Z3091⟩⟩,⟨⟨(R u1 Z415 1),Z4418,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u96 Z1427 96),(R Z5175 u106 106),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2343,(R Z6620 u116 116),Z2343,Z2343⟩,⟨(R u63 Z3269 63),Z7648,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z671,(R Z4736 u76 76),Z671,Z671⟩,⟨Z1788,(R Z5481 u106 106),Z1788,Z1788⟩,⟨(R u49 Z2544 49),(R Z6830 u94 94),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3560⟩,⟨⟨(R u20 Z926 20),Z4880,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R u40 Z1927 40),(R Z5769 u106 106),(R u40 Z1927 40),(R u40 Z1927 40)⟩,⟨(R Z2805 u86 86),Z7135,(R Z2805 u86 86),(R Z2805 u86 86)⟩,Z3832⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3886,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R u20 Z992 20) u24 24),(R (R Z4939 u76 76) u86 86),(R (R u20 Z992 20) u24 24),(R (R u20 Z992 20) u24 24)⟩,⟨Z2015,Z5808,Z2015,Z2015⟩,⟨(R u88 Z2889 88),Z7184,(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z4178,(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨Z1293,(R Z5056 u76 76),Z1293,Z1293⟩,⟨Z2240,Z6260,Z2240,Z2240⟩,⟨(R u127 Z3151 127),(R Z7348 u94 94),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z502,Z4502,Z502,Z502⟩,⟨Z1507,(R Z5342 u86 86),Z1507,Z1507⟩,⟨Z2366,Z6744,Z2366,Z2366⟩,⟨Z3397,(R Z7708 u94 94),Z3397,Z3397⟩⟩,⟨⟨(R u79 Z742 79),Z4767,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u40 Z1825 40),Z5557,(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R u113 Z2636 113),(R Z6878 u116 116),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3639⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z4018,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1083,(R Z4973 u76 76),Z1083,Z1083⟩,⟨(R u48 (R u40 Z2045 40) 48),(R Z5842 u106 106),(R u48 (R u40 Z2045 40) 48),(R u48 (R u40 Z2045 40) 48)⟩,⟨(R u122 Z2992 122),Z7229,(R u122 Z2992 122),(R u122 Z2992 122)⟩⟩,⟨⟨(R (R u70 Z296 70) u86 86),(R Z4302 u86 86),(R (R u70 Z296 70) u86 86),(R (R u70 Z296 70) u86 86)⟩,⟨Z1341,(R Z5095 u106 106),Z1341,Z1341⟩,⟨Z2258,(R Z6452 u94 94),Z2258,Z2258⟩,⟨(R Z3203 u58 58),Z7429,(R Z3203 u58 58),(R Z3203 u58 58)⟩⟩,⟨⟨(R Z562 u76 76),Z4590,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5385 u86 86),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u48 (R u40 Z2468 40) 48),Z6766,(R u48 (R u40 Z2468 40) 48),(R u48 (R u40 Z2468 40) 48)⟩,⟨Z3463,Z7755,Z3463,Z3463⟩⟩,⟨⟨(R u48 (R u15 Z765 15) 48),Z4814,(R u48 (R u15 Z765 15) 48),(R u48 (R u15 Z765 15) 48)⟩,⟨Z1859,Z5608,Z1859,Z1859⟩,⟨(R u113 Z2733 113),Z7064,(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3722⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4070 u76 76),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u88 Z1159 88),(R Z5000 u76 76),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2135,(R Z5988 u94 94),Z2135,Z2135⟩,⟨(R u63 Z3037 63),Z7251,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z343 79),Z4362,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1394,(R Z5158 u106 106),Z1394,Z1394⟩,⟨Z2313,Z6540,Z2313,Z2313⟩,⟨(R u127 Z3250 127),Z7573,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z633 15),(R Z4654 u106 106),(R u15 Z633 15),(R u15 Z633 15)⟩,⟨Z1754,(R Z5411 u86 86),Z1754,Z1754⟩,⟨(R u113 Z2531 113),(R Z6807 u94 94),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3530,(R Z7846 u116 116),Z3530,Z3530⟩⟩,⟨⟨(R u20 Z877 20),Z4863,(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1905,Z5755,Z1905,Z1905⟩,⟨Z2781,(R Z7118 u94 94),Z2781,Z2781⟩,Z3794⟩⟩,⟨⟨⟨Z163,Z4130,Z163,Z163⟩,⟨Z1248,(R Z5030 u76 76),Z1248,Z1248⟩,⟨Z2203,Z6184,Z2203,Z2203⟩,⟨(R Z3095 u58 58),(R Z7287 u116 116),(R Z3095 u58 58),(R Z3095 u58 58)⟩⟩,⟨⟨(R u65 Z440 65),Z4436,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1452,Z5190,Z1452,Z1452⟩,⟨Z2348,(R Z6664 u116 116),Z2348,Z2348⟩,⟨(R u127 Z3292 127),Z7662,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R Z695 u6 6),(R Z4741 u76 76),(R Z695 u6 6),(R Z695 u6 6)⟩,⟨Z1798,(R Z5492 u106 106),Z1798,Z1798⟩,⟨(R u49 Z2551 49),(R (R Z6836 u94 94) u116 116),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3575⟩,⟨⟨Z963,(R Z4884 u106 106),Z963,Z963⟩,⟨(R u40 Z1935 40),Z5777,(R u40 Z1935 40),(R u40 Z1935 40)⟩,⟨(R u63 Z2826 63),Z7161,(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3873,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z969,Z4901,Z969,Z969⟩,⟨(R u70 Z1957 70),Z5790,(R u70 Z1957 70),(R u70 Z1957 70)⟩,⟨(R u127 Z2846 127),Z7168,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R Z190 u84 84),Z4142,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1267,(R (R Z5037 u76 76) u106 106),Z1267,Z1267⟩,⟨Z2217,Z6204,Z2217,Z2217⟩,⟨Z3107,(R Z7304 u116 116),Z3107,Z3107⟩⟩,⟨⟨(R u65 Z450 65),Z4458,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1490,(R Z5321 u86 86),Z1490,Z1490⟩,⟨Z2354,Z6696,Z2354,Z2354⟩,⟨Z3317,Z7680,Z3317,Z3317⟩⟩,⟨⟨(R u70 Z708 70),(R Z4746 u76 76),(R u70 Z708 70),(R u70 Z708 70)⟩,⟨Z1812,Z5530,Z1812,Z1812⟩,⟨(R u122 (R u113 Z2576 113) 122),Z6844,(R u122 (R u113 Z2576 113) 122),(R u122 (R u113 Z2576 113) 122)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3980,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1037,(R (R Z4946 u76 76) u86 86),Z1037,Z1037⟩,⟨(R Z2027 u104 104),(R Z5818 u106 106),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u49 Z2929 49),Z7192,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4258 u86 86),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1302,(R Z5078 u86 86),Z1302,Z1302⟩,⟨Z2246,(R Z6284 u116 116),Z2246,Z2246⟩,⟨(R u127 Z3163 127),(R Z7359 u116 116),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R Z510 u106 106),Z4558,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1518,(R Z5354 u86 86),Z1518,Z1518⟩,⟨Z2384,Z6751,Z2384,Z2384⟩,⟨Z3434,(R Z7723 u94 94),Z3434,Z3434⟩⟩,⟨⟨(R u79 Z748 79),(R Z4790 u86 86),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u40 Z1831 40),(R Z5569 u106 106),(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R u20 Z2666 20),Z7041,(R u20 Z2666 20),(R u20 Z2666 20)⟩,Z3661⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z4038,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R (R Z1100 u6 6) u24 24),(R Z4982 u76 76),(R (R Z1100 u6 6) u24 24),(R (R Z1100 u6 6) u24 24)⟩,⟨(R u40 Z2053 40),(R Z5852 u106 106),(R u40 Z2053 40),(R u40 Z2053 40)⟩,⟨(R u122 Z3006 122),(R Z7235 u116 116),(R u122 Z3006 122),(R u122 Z3006 122)⟩⟩,⟨⟨(R u15 Z308 15),Z4318,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1369,Z5118,Z1369,Z1369⟩,⟨Z2276,Z6476,Z2276,Z2276⟩,⟨(R u122 Z3215 122),(R (R Z7441 u94 94) u116 116),(R u122 Z3215 122),(R u122 Z3215 122)⟩⟩,⟨⟨Z580,Z4612,Z580,Z580⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5394 u86 86),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2514 49),Z6774,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3495,(R Z7766 u116 116),Z3495,Z3495⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4820,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R (R Z1869 u104 104) u116 116),Z5652,(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨(R u113 Z2745 113),Z7102,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4086 u76 76),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1181 u95 95),(R Z5018 u76 76),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2143,Z6012,Z2143,Z2143⟩,⟨(R u127 Z3056 127),Z7259,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R (R Z374 u6 6) u24 24),Z4386,(R (R Z374 u6 6) u24 24),(R (R Z374 u6 6) u24 24)⟩,⟨Z1404,Z5164,Z1404,Z1404⟩,⟨Z2328,Z6580,Z2328,Z2328⟩,⟨(R u127 Z3257 127),(R Z7630 u116 116),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4672 u106 106),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1763 u106 106),(R Z5424 u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2536 113),Z6821,(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3539⟩,⟨⟨(R (R Z913 u84 84) u86 86),(R Z4869 u106 106),(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨Z1919,(R Z5761 u106 106),Z1919,Z1919⟩,⟨Z2793,(R Z7124 u94 94),Z2793,Z2793⟩,Z3817⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3877,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u20 Z978 20),(R (R Z4914 u76 76) u106 106),(R u20 Z978 20),(R u20 Z978 20)⟩,⟨(R u70 Z1968 70),(R Z5796 u106 106),(R u70 Z1968 70),(R u70 Z1968 70)⟩,⟨(R u127 Z2852 127),Z7176,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z194,Z4154,Z194,Z194⟩,⟨Z1285,(R Z5044 u76 76),Z1285,Z1285⟩,⟨Z2224,(R Z6224 u116 116),Z2224,Z2224⟩,⟨Z3116,(R Z7329 u116 116),Z3116,Z3116⟩⟩,⟨⟨Z471,Z4480,Z471,Z471⟩,⟨(R (R Z1494 u94 94) u95 95),(R Z5332 u86 86),(R (R Z1494 u94 94) u95 95),(R (R Z1494 u94 94) u95 95)⟩,⟨(R u48 Z2359 48),Z6733,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3325,(R Z7689 u94 94),Z3325,Z3325⟩⟩,⟨⟨(R u15 Z726 15),(R Z4752 u86 86),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1817,Z5545,Z1817,Z1817⟩,⟨(R u49 Z2598 49),(R Z6860 u116 116),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3604⟩⟩,⟨⟨⟨Z35,Z3994,Z35,Z35⟩,⟨Z1065,(R (R Z4959 u76 76) u106 106),Z1065,Z1065⟩,⟨(R u48 (R u40 Z2035 40) 48),Z5829,(R u48 (R u40 Z2035 40) 48),(R u48 (R u40 Z2035 40) 48)⟩,⟨(R u122 (R u113 Z2946 113) 122),Z7215,(R u122 (R u113 Z2946 113) 122),(R u122 (R u113 Z2946 113) 122)⟩⟩,⟨⟨(R u70 Z282 70),(R Z4276 u86 86),(R u70 Z282 70),(R u70 Z282 70)⟩,⟨(R u122 Z1318 122),(R Z5082 u86 86),(R u122 Z1318 122),(R u122 Z1318 122)⟩,⟨Z2251,(R Z6408 u94 94),Z2251,Z2251⟩,⟨Z3175,Z7388,Z3175,Z3175⟩⟩,⟨⟨(R u15 Z519 15),Z4566,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R Z1526 u32 32),(R (R Z5375 u86 86) u106 106),(R Z1526 u32 32),(R Z1526 u32 32)⟩,⟨(R (R Z2397 u106 106) u112 112),Z6755,(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨Z3452,(R Z7728 u94 94),Z3452,Z3452⟩⟩,⟨⟨(R u79 Z755 79),(R Z4794 u86 86),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u40 Z1835 40),Z5578,(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨(R u49 Z2706 49),Z7048,(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3697⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4050 u76 76),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1145,(R Z4989 u76 76),Z1145,Z1145⟩,⟨Z2107,(R Z5942 u116 116),Z2107,Z2107⟩,⟨(R u122 (R Z3014 u106 106) 122),(R Z7240 u94 94),(R u122 (R Z3014 u106 106) 122),(R u122 (R Z3014 u106 106) 122)⟩⟩,⟨⟨(R u15 Z320 15),Z4332,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1376,Z5148,Z1376,Z1376⟩,⟨(R (R Z2293 u76 76) u112 112),(R Z6500 u94 94),(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,⟨(R u63 Z3233 63),Z7451,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z588,Z4632,Z588,Z588⟩,⟨Z1733,(R (R Z5398 u86 86) u106 106),Z1733,Z1733⟩,⟨(R u49 Z2524 49),Z6781,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3510,(R Z7812 u116 116),Z3510,Z3510⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z4825,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1886,Z5671,Z1886,Z1886⟩,⟨Z2769,Z7109,Z2769,Z2769⟩,Z3761⟩⟩,⟨⟨⟨Z139,(R (R Z4096 u76 76) u106 106),Z139,Z139⟩,⟨(R u96 (R u88 Z1228 88) 96),(R (R Z5022 u76 76) u106 106),(R u96 (R u88 Z1228 88) 96),(R u96 (R u88 Z1228 88) 96)⟩,⟨Z2151,Z6104,Z2151,Z2151⟩,⟨(R u127 Z3063 127),Z7270,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u88 Z396 88),Z4410,(R u88 Z396 88),(R u88 Z396 88)⟩,⟨(R u20 Z1414 20),Z5171,(R u20 Z1414 20),(R u20 Z1414 20)⟩,⟨Z2340,Z6596,Z2340,Z2340⟩,⟨(R u63 Z3265 63),(R Z7641 u94 94),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z659 79),Z4726,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1785,(R Z5466 u106 106),Z1785,Z1785⟩,⟨(R u113 Z2540 113),(R Z6826 u116 116),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3553⟩,⟨⟨(R u20 Z922 20),Z4875,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1924,Z5766,Z1924,Z1924⟩,⟨(R Z2802 u86 86),Z7132,(R Z2802 u86 86),(R Z2802 u86 86)⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3881,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u20 Z985 20),(R Z4919 u76 76),(R u20 Z985 20),(R u20 Z985 20)⟩,⟨Z1977,(R Z5801 u106 106),Z1977,Z1977⟩,⟨(R u40 Z2871 40),Z7180,(R u40 Z2871 40),(R u40 Z2871 40)⟩⟩,⟨⟨(R u1 Z213 1),Z4168,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1289,(R Z5050 u76 76),Z1289,Z1289⟩,⟨Z2236,Z6248,Z2236,Z2236⟩,⟨(R u63 Z3128 63),Z7338,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z483,Z4490,Z483,Z483⟩,⟨(R Z1499 u95 95),(R Z5337 u86 86),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u48 Z2363 48),Z6738,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3392,(R (R Z7694 u94 94) u116 116),Z3392,Z3392⟩⟩,⟨⟨(R u15 Z735 15),(R Z4761 u106 106),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1821,(R Z5552 u106 106),Z1821,Z1821⟩,⟨(R u113 Z2633 113),Z6874,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4002,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1074 u86 86),(R Z4970 u76 76),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u48 (R u40 Z2041 40) 48),(R Z5838 u106 106),(R u48 (R u40 Z2041 40) 48),(R u48 (R u40 Z2041 40) 48)⟩,⟨(R u113 Z2955 113),(R Z7224 u116 116),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u70 Z291 70),(R Z4290 u86 86),(R u70 Z291 70),(R u70 Z291 70)⟩,⟨(R u122 Z1330 122),(R Z5087 u86 86),(R u122 Z1330 122),(R u122 Z1330 122)⟩,⟨(R u48 Z2255 48),Z6432,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R Z3199 u58 58),(R Z7395 u116 116),(R Z3199 u58 58),(R Z3199 u58 58)⟩⟩,⟨⟨(R u79 Z555 79),Z4582,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u96 (R u88 Z1649 88) 96),(R Z5382 u86 86),(R u96 (R u88 Z1649 88) 96),(R u96 (R u88 Z1649 88) 96)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6761 u116 116),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3458,Z7743,Z3458,Z3458⟩⟩,⟨⟨(R u15 Z760 15),Z4799,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1846,Z5586,Z1846,Z1846⟩,⟨(R u113 Z2727 113),Z7056,(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3716⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4062 u76 76),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1154 u24 24),(R (R Z4995 u76 76) u106 106),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R Z2131 u106 106),Z5972,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3018,(R (R Z7245 u94 94) u116 116),Z3018,Z3018⟩⟩,⟨⟨(R u79 Z335 79),Z4348,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R Z1390 u95 95),Z5155,(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2301,(R (R Z6521 u94 94) u116 116),Z2301,Z2301⟩,⟨(R u63 (R Z3247 u47 47) 63),Z7484,(R u63 (R Z3247 u47 47) 63),(R u63 (R Z3247 u47 47) 63)⟩⟩,⟨⟨Z618,Z4648,Z618,Z618⟩,⟨Z1737,(R Z5405 u86 86),Z1737,Z1737⟩,⟨(R u113 Z2528 113),(R Z6790 u116 116),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3522,(R Z7840 u116 116),Z3522,Z3522⟩⟩,⟨⟨Z864,Z4859,Z864,Z864⟩,⟨Z1899,Z5707,Z1899,Z1899⟩,⟨Z2777,Z7114,Z2777,Z2777⟩,Z3765⟩⟩,⟨⟨⟨Z159,(R Z4116 u76 76),Z159,Z159⟩,⟨Z1241,(R Z5027 u76 76),Z1241,Z1241⟩,⟨(R Z2162 u58 58),Z6136,(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨(R Z3092 u58 58),Z7283,(R Z3092 u58 58),(R Z3092 u58 58)⟩⟩,⟨⟨(R u1 Z426 1),Z4422,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u96 Z1433 96),(R Z5177 u106 106),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2344,Z6624,Z2344,Z2344⟩,⟨(R u63 (R u48 Z3270 48) 63),(R Z7649 u116 116),(R u63 (R u48 Z3270 48) 63),(R u63 (R u48 Z3270 48) 63)⟩⟩,⟨⟨Z690,(R Z4737 u76 76),Z690,Z690⟩,⟨Z1789,(R Z5488 u106 106),Z1789,Z1789⟩,⟨(R u49 Z2545 49),(R Z6831 u94 94),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3563⟩,⟨⟨Z943,Z4881,Z943,Z943⟩,⟨Z1929,(R Z5771 u106 106),Z1929,Z1929⟩,⟨Z2806,Z7147,Z2806,Z2806⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3911 u86 86),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1023,(R (R Z4942 u76 76) u86 86),Z1023,Z1023⟩,⟨Z2019,Z5810,Z2019,Z2019⟩,⟨(R u88 Z2900 88),(R Z7185 u116 116),(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z4180,(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨Z1294,(R Z5073 u86 86),Z1294,Z1294⟩,⟨Z2241,Z6264,Z2241,Z2241⟩,⟨(R u127 Z3152 127),(R Z7349 u94 94),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R Z506 u76 76),Z4506,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1508,(R Z5343 u86 86),Z1508,Z1508⟩,⟨Z2367,(R Z6745 u116 116),Z2367,Z2367⟩,⟨Z3412,(R (R Z7709 u94 94) u116 116),Z3412,Z3412⟩⟩,⟨⟨(R u79 Z743 79),(R Z4785 u86 86),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1826,Z5563,Z1826,Z1826⟩,⟨(R Z2645 u116 116),(R Z6881 u116 116),(R Z2645 u116 116),(R Z2645 u116 116)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4020,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1085,(R Z4974 u76 76),Z1085,Z1085⟩,⟨(R u48 (R u40 Z2047 40) 48),(R Z5844 u106 106),(R u48 (R u40 Z2047 40) 48),(R u48 (R u40 Z2047 40) 48)⟩,⟨(R u122 Z2995 122),Z7230,(R u122 Z2995 122),(R u122 Z2995 122)⟩⟩,⟨⟨(R (R u70 Z297 70) u86 86),(R Z4306 u86 86),(R (R u70 Z297 70) u86 86),(R (R u70 Z297 70) u86 86)⟩,⟨Z1362,Z5106,Z1362,Z1362⟩,⟨(R u48 Z2259 48),Z6456,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R u122 Z3208 122),Z7432,(R u122 Z3208 122),(R u122 Z3208 122)⟩⟩,⟨⟨Z567,Z4592,Z567,Z567⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5387 u86 86),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u48 (R Z2477 u47 47) 48),Z6767,(R u48 (R Z2477 u47 47) 48),(R u48 (R Z2477 u47 47) 48)⟩,⟨Z3465,Z7757,Z3465,Z3465⟩⟩,⟨⟨(R u48 (R u15 Z767 15) 48),Z4816,(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨(R (R Z1865 u104 104) u116 116),Z5614,(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R u113 Z2738 113),(R Z7065 u116 116),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4074 u76 76),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u88 Z1161 88),(R Z5012 u76 76),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2137,Z5992,Z2137,Z2137⟩,⟨(R u127 Z3045 127),Z7252,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z344 79),Z4366,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u20 Z1396 20),Z5159,(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨(R Z2316 u47 47),Z6548,(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨(R u127 Z3251 127),(R Z7583 u94 94),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4656 u106 106),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1759 u106 106),(R Z5415 u86 86),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u113 Z2532 113),Z6808,(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3531⟩,⟨⟨(R u20 Z878 20),Z4865,(R u20 Z878 20),(R u20 Z878 20)⟩,⟨Z1906,Z5756,Z1906,Z1906⟩,⟨Z2782,(R Z7119 u94 94),Z2782,Z2782⟩,Z3810⟩⟩,⟨⟨⟨Z174,Z4132,Z174,Z174⟩,⟨Z1259,(R Z5033 u76 76),Z1259,Z1259⟩,⟨(R Z2210 u47 47),Z6188,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3096,Z7288,Z3096,Z3096⟩⟩,⟨⟨(R u65 Z441 65),Z4440,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1456,Z5191,Z1456,Z1456⟩,⟨(R u48 Z2349 48),Z6676,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R u127 (R u96 Z3294 96) 127),(R Z7664 u116 116),(R u127 (R u96 Z3294 96) 127),(R u127 (R u96 Z3294 96) 127)⟩⟩,⟨⟨(R Z696 u6 6),(R Z4742 u76 76),(R Z696 u6 6),(R Z696 u6 6)⟩,⟨Z1799,(R Z5493 u106 106),Z1799,Z1799⟩,⟨(R u122 (R u113 Z2572 113) 122),(R Z6837 u94 94),(R u122 (R u113 Z2572 113) 122),(R u122 (R u113 Z2572 113) 122)⟩,Z3577⟩,⟨⟨(R Z964 u84 84),(R Z4886 u106 106),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u40 Z1936 40),Z5780,(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨(R u127 Z2834 127),Z7163,(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3874,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u20 Z972 20),Z4902,(R u20 Z972 20),(R u20 Z972 20)⟩,⟨Z1958,Z5793,Z1958,Z1958⟩,⟨(R u127 Z2847 127),(R Z7170 u116 116),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z4144,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1268,(R (R Z5039 u76 76) u106 106),Z1268,Z1268⟩,⟨Z2218,Z6212,Z2218,Z2218⟩,⟨(R u122 Z3109 122),Z7305,(R u122 Z3109 122),(R u122 Z3109 122)⟩⟩,⟨⟨(R u65 Z452 65),Z4460,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1491,(R Z5324 u86 86),Z1491,Z1491⟩,⟨Z2355,(R Z6704 u116 116),Z2355,Z2355⟩,⟨Z3318,(R Z7682 u116 116),Z3318,Z3318⟩⟩,⟨⟨(R u70 Z712 70),(R Z4748 u76 76),(R u70 Z712 70),(R u70 Z712 70)⟩,⟨Z1813,Z5542,Z1813,Z1813⟩,⟨(R u113 Z2577 113),(R Z6845 u116 116),(R u113 Z2577 113),(R u113 Z2577 113)⟩,Z3593⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z3986 u86 86),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1038,(R (R Z4949 u76 76) u86 86),Z1038,Z1038⟩,⟨(R Z2028 u104 104),(R Z5820 u106 106),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u49 Z2932 49),Z7197,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4262 u86 86),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1305,(R Z5079 u86 86),Z1305,Z1305⟩,⟨(R u48 Z2247 48),Z6288,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R u127 Z3164 127),(R Z7367 u116 116),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),Z4560,(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨Z1519,(R Z5360 u86 86),Z1519,Z1519⟩,⟨Z2394,Z6752,Z2394,Z2394⟩,⟨Z3436,(R (R Z7724 u94 94) u116 116),Z3436,Z3436⟩⟩,⟨⟨(R u79 Z750 79),(R Z4791 u86 86),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1832,(R Z5570 u106 106),Z1832,Z1832⟩,⟨(R u20 Z2667 20),(R Z7042 u94 94),(R u20 Z2667 20),(R u20 Z2667 20)⟩,Z3663⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z4040,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R (R Z1102 u6 6) u24 24),(R (R Z4984 u76 76) u106 106),(R (R Z1102 u6 6) u24 24),(R (R Z1102 u6 6) u24 24)⟩,⟨Z2083,Z5860,Z2083,Z2083⟩,⟨(R u122 Z3009 122),Z7236,(R u122 Z3009 122),(R u122 Z3009 122)⟩⟩,⟨⟨(R u15 Z309 15),Z4320,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1370,Z5128,Z1370,Z1370⟩,⟨(R (R Z2289 u106 106) u112 112),Z6480,(R (R Z2289 u106 106) u112 112),(R (R Z2289 u106 106) u112 112)⟩,⟨(R u122 Z3220 122),(R Z7442 u94 94),(R u122 Z3220 122),(R u122 Z3220 122)⟩⟩,⟨⟨Z581,(R Z4621 u106 106),Z581,Z581⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5395 u86 86),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2515 49),Z6775,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3496,Z7787,Z3496,Z3496⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4821,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R (R Z1870 u104 104) u116 116),Z5663,(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨Z2753,(R Z7104 u116 116),Z2753,Z2753⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4088 u76 76),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u96 (R u88 Z1216 88) 96),(R Z5019 u76 76),(R u96 (R u88 Z1216 88) 96),(R u96 (R u88 Z1216 88) 96)⟩,⟨Z2145,Z6016,Z2145,Z2145⟩,⟨(R u127 Z3057 127),Z7267,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u88 (R u70 Z382 70) 88),Z4392,(R u88 (R u70 Z382 70) 88),(R u88 (R u70 Z382 70) 88)⟩,⟨(R u20 Z1408 20),(R Z5165 u106 106),(R u20 Z1408 20),(R u20 Z1408 20)⟩,⟨Z2329,Z6584,Z2329,Z2329⟩,⟨(R u127 Z3258 127),(R Z7638 u94 94),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4684,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1765,Z5429,Z1765,Z1765⟩,⟨(R u113 Z2537 113),Z6823,(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3540⟩,⟨⟨(R Z914 u84 84),Z4870,(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1920,Z5762,Z1920,Z1920⟩,⟨Z2796,(R (R Z7125 u94 94) u116 116),Z2796,Z2796⟩,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3878,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u20 Z979 20),(R Z4915 u76 76),(R u20 Z979 20),(R u20 Z979 20)⟩,⟨(R u70 Z1969 70),(R Z5797 u106 106),(R u70 Z1969 70),(R u70 Z1969 70)⟩,⟨Z2855,(R Z7177 u94 94),Z2855,Z2855⟩⟩,⟨⟨(R u1 Z206 1),Z4160,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1286,(R Z5045 u76 76),Z1286,Z1286⟩,⟨Z2225,Z6228,Z2225,Z2225⟩,⟨(R Z3122 u116 116),(R Z7332 u94 94),(R Z3122 u116 116),(R Z3122 u116 116)⟩⟩,⟨⟨Z472,Z4482,Z472,Z472⟩,⟨(R (R Z1495 u94 94) u95 95),(R (R Z5333 u86 86) u106 106),(R (R Z1495 u94 94) u95 95),(R (R Z1495 u94 94) u95 95)⟩,⟨(R u48 Z2360 48),Z6735,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3326,(R Z7691 u94 94),Z3326,Z3326⟩⟩,⟨⟨(R u15 Z727 15),Z4754,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1818,Z5548,Z1818,Z1818⟩,⟨(R u49 Z2606 49),Z6861,(R u49 Z2606 49),(R u49 Z2606 49)⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3996,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1070 u86 86),(R Z4963 u76 76),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u48 (R u40 Z2038 40) 48),Z5831,(R u48 (R u40 Z2038 40) 48),(R u48 (R u40 Z2038 40) 48)⟩,⟨(R u122 (R u113 Z2947 113) 122),(R Z7216 u94 94),(R u122 (R u113 Z2947 113) 122),(R u122 (R u113 Z2947 113) 122)⟩⟩,⟨⟨(R u70 Z284 70),(R Z4278 u86 86),(R u70 Z284 70),(R u70 Z284 70)⟩,⟨(R u122 Z1323 122),(R Z5083 u86 86),(R u122 Z1323 122),(R u122 Z1323 122)⟩,⟨Z2252,Z6416,Z2252,Z2252⟩,⟨Z3177,(R Z7389 u116 116),Z3177,Z3177⟩⟩,⟨⟨(R u15 Z531 15),Z4568,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5379 u86 86),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R Z2398 u112 112),Z6756,(R Z2398 u112 112),(R Z2398 u112 112)⟩,⟨Z3454,(R (R Z7730 u94 94) u116 116),Z3454,Z3454⟩⟩,⟨⟨(R (R u79 Z757 79) u95 95),(R Z4796 u86 86),(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨(R u40 Z1836 40),Z5579,(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨(R u49 Z2707 49),Z7049,(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3703⟩⟩,⟨⟨⟨Z88,(R Z4052 u76 76),Z88,Z88⟩,⟨(R Z1150 u24 24),(R Z4990 u76 76),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2108,Z5960,Z2108,Z2108⟩,⟨(R u122 (R Z3015 u106 106) 122),(R Z7242 u94 94),(R u122 (R Z3015 u106 106) 122),(R u122 (R Z3015 u106 106) 122)⟩⟩,⟨⟨(R u79 Z328 79),Z4340,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1381,Z5149,Z1381,Z1381⟩,⟨(R (R (R Z2294 u76 76) u106 106) u112 112),(R Z6504 u94 94),(R (R (R Z2294 u76 76) u106 106) u112 112),(R (R (R Z2294 u76 76) u106 106) u112 112)⟩,⟨(R u63 Z3237 63),Z7466,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z589,Z4638,Z589,Z589⟩,⟨Z1734,(R (R Z5400 u86 86) u106 106),Z1734,Z1734⟩,⟨(R u113 Z2525 113),(R Z6782 u94 94),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3515,Z7833,Z3515,Z3515⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4841,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1892,(R Z5673 u106 106),Z1892,Z1892⟩,⟨Z2773,Z7110,Z2773,Z2773⟩,Z3762⟩⟩,⟨⟨⟨Z141,(R Z4098 u76 76),Z141,Z141⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R Z5023 u76 76),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨Z2154,Z6108,Z2154,Z2154⟩,⟨Z3068,Z7278,Z3068,Z3068⟩⟩,⟨⟨Z406,Z4414,Z406,Z406⟩,⟨(R u96 Z1421 96),(R Z5172 u106 106),(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨Z2341,Z6612,Z2341,Z2341⟩,⟨(R u63 Z3266 63),Z7643,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4733 u76 76),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1786,Z5470,Z1786,Z1786⟩,⟨Z2541,Z6827,Z2541,Z2541⟩,Z3557⟩,⟨⟨(R u20 Z924 20),(R Z4876 u106 106),(R u20 Z924 20),(R u20 Z924 20)⟩,⟨(R u40 Z1925 40),Z5767,(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R Z2803 u86 86),Z7133,(R Z2803 u86 86),(R Z2803 u86 86)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3883,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u20 Z986 20),(R Z4920 u76 76),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R u40 Z1978 40),Z5804,(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R u40 Z2873 40),Z7182,(R u40 Z2873 40),(R u40 Z2873 40)⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),Z4170,(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨Z1290,(R Z5054 u76 76),Z1290,Z1290⟩,⟨Z2237,(R Z6252 u94 94),Z2237,Z2237⟩,⟨(R u63 Z3138 63),(R Z7340 u116 116),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨Z484,Z4492,Z484,Z484⟩,⟨Z1505,(R Z5338 u86 86),Z1505,Z1505⟩,⟨(R u48 Z2364 48),Z6742,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3394,(R Z7695 u94 94),Z3394,Z3394⟩⟩,⟨⟨(R u15 Z738 15),Z4763,(R u15 Z738 15),(R u15 Z738 15)⟩,⟨Z1822,Z5554,Z1822,Z1822⟩,⟨(R u113 Z2634 113),(R Z6875 u116 116),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3635⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4012,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1075,(R Z4971 u76 76),Z1075,Z1075⟩,⟨(R u40 Z2042 40),(R Z5840 u106 106),(R u40 Z2042 40),(R u40 Z2042 40)⟩,⟨(R u113 Z2956 113),(R Z7227 u94 94),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R (R u70 Z294 70) u86 86),(R Z4294 u86 86),(R (R u70 Z294 70) u86 86),(R (R u70 Z294 70) u86 86)⟩,⟨(R u122 Z1334 122),Z5093,(R u122 Z1334 122),(R u122 Z1334 122)⟩,⟨Z2256,Z6436,Z2256,Z2256⟩,⟨(R Z3200 u58 58),(R Z7423 u94 94),(R Z3200 u58 58),(R Z3200 u58 58)⟩⟩,⟨⟨(R u79 Z556 79),Z4584,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u96 (R u88 Z1650 88) 96),(R (R Z5383 u86 86) u106 106),(R u96 (R u88 Z1650 88) 96),(R u96 (R u88 Z1650 88) 96)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6762,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3460,(R Z7745 u116 116),Z3460,Z3460⟩⟩,⟨⟨(R u48 (R u15 Z762 15) 48),(R Z4806 u106 106),(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨Z1848,Z5588,Z1848,Z1848⟩,⟨(R u113 Z2731 113),(R Z7057 u94 94),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3718⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4064 u76 76),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u88 Z1156 88),(R Z4996 u76 76),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R Z2133 u106 106),Z5980,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u63 Z3024 63),(R Z7246 u94 94),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z340 79),Z4358,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R Z1392 u95 95),Z5156,(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2302,(R (R Z6524 u94 94) u116 116),Z2302,Z2302⟩,⟨(R u127 Z3248 127),(R Z7486 u116 116),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4649 u106 106),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1750,(R Z5406 u86 86),Z1750,Z1750⟩,⟨(R u113 Z2529 113),Z6791,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3527,(R Z7843 u116 116),Z3527,Z3527⟩⟩,⟨⟨(R u20 Z875 20),Z4860,(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z1900,Z5753,Z1900,Z1900⟩,⟨Z2778,(R Z7115 u116 116),Z2778,Z2778⟩,Z3773⟩⟩,⟨⟨⟨(R u20 Z160 20),(R Z4118 u76 76),(R u20 Z160 20),(R u20 Z160 20)⟩,⟨Z1242,(R Z5028 u76 76),Z1242,Z1242⟩,⟨Z2189,(R Z6160 u116 116),Z2189,Z2189⟩,⟨(R Z3093 u58 58),(R Z7284 u116 116),(R Z3093 u58 58),(R Z3093 u58 58)⟩⟩,⟨⟨(R u65 Z434 65),Z4424,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R Z1444 u76 76) u84 84),Z5184,(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨Z2345,Z6656,Z2345,Z2345⟩,⟨(R u63 (R u48 Z3272 48) 63),Z7650,(R u63 (R u48 Z3272 48) 63),(R u63 (R u48 Z3272 48) 63)⟩⟩,⟨⟨(R Z693 u6 6),(R Z4738 u76 76),(R Z693 u6 6),(R Z693 u6 6)⟩,⟨Z1796,(R Z5489 u106 106),Z1796,Z1796⟩,⟨(R u49 Z2547 49),(R Z6834 u94 94),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3572⟩,⟨⟨Z960,Z4882,Z960,Z960⟩,⟨Z1930,(R Z5772 u106 106),Z1930,Z1930⟩,⟨(R u63 Z2814 63),Z7158,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3915,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1025,(R (R Z4943 u76 76) u86 86),Z1025,Z1025⟩,⟨Z2022,Z5814,Z2022,Z2022⟩,⟨(R (R Z2906 u104 104) u116 116),Z7186,(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩,⟨⟨(R u65 Z232 65),Z4182,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1296,(R Z5074 u86 86),Z1296,Z1296⟩,⟨Z2242,Z6272,Z2242,Z2242⟩,⟨(R u127 Z3153 127),(R (R Z7350 u94 94) u116 116),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z4510,(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨Z1509,(R Z5349 u86 86),Z1509,Z1509⟩,⟨Z2368,Z6746,Z2368,Z2368⟩,⟨Z3418,(R Z7718 u94 94),Z3418,Z3418⟩⟩,⟨⟨(R u79 Z744 79),(R Z4786 u86 86),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1828,Z5564,Z1828,Z1828⟩,⟨(R u20 Z2654 20),Z7037,(R u20 Z2654 20),(R u20 Z2654 20)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4024 u106 106),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1094,(R Z4976 u76 76),Z1094,Z1094⟩,⟨(R u48 (R u40 Z2048 40) 48),(R Z5846 u106 106),(R u48 (R u40 Z2048 40) 48),(R u48 (R u40 Z2048 40) 48)⟩,⟨(R u122 Z2998 122),Z7232,(R u122 Z2998 122),(R u122 Z2998 122)⟩⟩,⟨⟨(R (R u70 Z298 70) u86 86),(R Z4308 u86 86),(R (R u70 Z298 70) u86 86),(R (R u70 Z298 70) u86 86)⟩,⟨Z1363,(R Z5108 u106 106),Z1363,Z1363⟩,⟨(R u48 Z2260 48),Z6460,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R u122 Z3209 122),(R Z7434 u94 94),(R u122 Z3209 122),(R u122 Z3209 122)⟩⟩,⟨⟨Z569,(R Z4594 u106 106),Z569,Z569⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5388 u86 86),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2509 49),(R Z6768 u94 94),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3467,Z7759,Z3467,Z3467⟩⟩,⟨⟨(R u79 Z786 79),Z4817,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z1866 u104 104),(R Z5618 u106 106),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u113 Z2739 113),Z7070,(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4076 u76 76),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u88 Z1162 88),(R Z5013 u76 76),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2138,Z5996,Z2138,Z2138⟩,⟨(R u127 Z3049 127),Z7253,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z346 79),Z4370,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1397,Z5160,Z1397,Z1397⟩,⟨(R Z2318 u47 47),Z6552,(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨(R u127 Z3253 127),(R Z7584 u94 94),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4662 u106 106),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1760 u106 106),(R Z5416 u86 86),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u113 Z2533 113),(R Z6815 u116 116),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3534⟩,⟨⟨(R u20 Z879 20),Z4866,(R u20 Z879 20),(R u20 Z879 20)⟩,⟨Z1911,Z5758,Z1911,Z1911⟩,⟨Z2787,(R Z7120 u94 94),Z2787,Z2787⟩,Z3811⟩⟩,⟨⟨⟨Z180,Z4134,Z180,Z180⟩,⟨Z1260,(R Z5034 u76 76),Z1260,Z1260⟩,⟨(R Z2211 u47 47),(R Z6192 u94 94),(R Z2211 u47 47),(R Z2211 u47 47)⟩,⟨(R Z3097 u58 58),(R Z7290 u116 116),(R Z3097 u58 58),(R Z3097 u58 58)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4444 u106 106),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1465,Z5192,Z1465,Z1465⟩,⟨(R u48 Z2350 48),(R Z6680 u116 116),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R u127 Z3295 127),(R Z7675 u116 116),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R Z697 u6 6),(R Z4743 u76 76),(R Z697 u6 6),(R Z697 u6 6)⟩,⟨Z1800,Z5506,Z1800,Z1800⟩,⟨(R u113 Z2573 113),Z6839,(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3578⟩,⟨⟨(R Z965 u84 84),(R Z4888 u106 106),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R u40 Z1938 40),Z5786,(R u40 Z1938 40),(R u40 Z1938 40)⟩,⟨(R u127 Z2837 127),(R Z7164 u116 116),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3875,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u20 Z973 20),(R (R Z4905 u76 76) u86 86),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R u70 Z1959 70),Z5794,(R u70 Z1959 70),(R u70 Z1959 70)⟩,⟨(R u127 Z2849 127),Z7173,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z4150,(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1282,(R (R Z5040 u76 76) u106 106),Z1282,Z1282⟩,⟨Z2219,Z6216,Z2219,Z2219⟩,⟨(R u122 Z3110 122),(R Z7321 u94 94),(R u122 Z3110 122),(R u122 Z3110 122)⟩⟩,⟨⟨Z455,Z4466,Z455,Z455⟩,⟨Z1492,(R Z5330 u86 86),Z1492,Z1492⟩,⟨Z2356,Z6731,Z2356,Z2356⟩,⟨Z3320,Z7683,Z3320,Z3320⟩⟩,⟨⟨(R u70 Z715 70),(R Z4749 u76 76),(R u70 Z715 70),(R u70 Z715 70)⟩,⟨Z1814,Z5543,Z1814,Z1814⟩,⟨Z2594,Z6851,Z2594,Z2594⟩,Z3594⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3990,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1046,(R (R Z4950 u76 76) u86 86),Z1046,Z1046⟩,⟨Z2029,(R Z5822 u106 106),Z2029,Z2029⟩,⟨(R u122 (R u113 Z2940 113) 122),Z7198,(R u122 (R u113 Z2940 113) 122),(R u122 (R u113 Z2940 113) 122)⟩⟩,⟨⟨(R u70 Z275 70),(R Z4266 u86 86),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R Z1310 u58 58),(R Z5080 u86 86),(R Z1310 u58 58),(R Z1310 u58 58)⟩,⟨(R u48 Z2248 48),(R Z6340 u116 116),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R u127 Z3165 127),(R Z7374 u116 116),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z512,(R Z4562 u106 106),Z512,Z512⟩,⟨Z1520,(R Z5373 u86 86),Z1520,Z1520⟩,⟨(R (R Z2395 u106 106) u112 112),(R Z6753 u94 94),(R (R Z2395 u106 106) u112 112),(R (R Z2395 u106 106) u112 112)⟩,⟨Z3437,(R Z7725 u94 94),Z3437,Z3437⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4792 u86 86) u106 106),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1833,Z5574,Z1833,Z1833⟩,⟨Z2668,Z7043,Z2668,Z2668⟩,Z3665⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4044,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1129,(R Z4985 u76 76),Z1129,Z1129⟩,⟨Z2084,Z5862,Z2084,Z2084⟩,⟨(R u122 (R Z3012 u106 106) 122),(R Z7238 u94 94),(R u122 (R Z3012 u106 106) 122),(R u122 (R Z3012 u106 106) 122)⟩⟩,⟨⟨(R u15 Z315 15),Z4322,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1371,Z5130,Z1371,Z1371⟩,⟨(R (R (R Z2290 u76 76) u106 106) u112 112),(R Z6484 u116 116),(R (R (R Z2290 u76 76) u106 106) u112 112),(R (R (R Z2290 u76 76) u106 106) u112 112)⟩,⟨(R Z3227 u94 94),Z7448,(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨Z585,(R Z4624 u106 106),Z585,Z585⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5396 u86 86),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2518 49),(R Z6776 u116 116),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3498,(R Z7788 u116 116),Z3498,Z3498⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4823,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1871,Z5664,Z1871,Z1871⟩,⟨Z2767,(R Z7107 u94 94),Z2767,Z2767⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4092 u76 76),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u96 (R u88 Z1217 88) 96),(R Z5020 u76 76),(R u96 (R u88 Z1217 88) 96),(R u96 (R u88 Z1217 88) 96)⟩,⟨Z2147,(R Z6020 u116 116),Z2147,Z2147⟩,⟨(R u127 Z3061 127),Z7268,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u88 (R u70 Z391 70) 88),Z4398,(R u88 (R u70 Z391 70) 88),(R u88 (R u70 Z391 70) 88)⟩,⟨(R u20 Z1409 20),Z5167,(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨Z2338,Z6588,Z2338,Z2338⟩,⟨(R u127 Z3260 127),(R Z7639 u94 94),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4700,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1782,(R Z5436 u106 106),Z1782,Z1782⟩,⟨(R u113 Z2538 113),Z6824,(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3542⟩,⟨⟨(R Z915 u86 86),Z4871,(R Z915 u86 86),(R Z915 u86 86)⟩,⟨Z1922,Z5763,Z1922,Z1922⟩,⟨Z2800,(R Z7126 u94 94),Z2800,Z2800⟩,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3879,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u20 Z980 20),(R Z4916 u76 76),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R u70 Z1970 70),(R Z5799 u106 106),(R u70 Z1970 70),(R u70 Z1970 70)⟩,⟨Z2859,Z7178,Z2859,Z2859⟩⟩,⟨⟨(R u1 Z207 1),(R Z4162 u106 106),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1287,(R Z5046 u76 76),Z1287,Z1287⟩,⟨Z2229,Z6236,Z2229,Z2229⟩,⟨Z3124,Z7333,Z3124,Z3124⟩⟩,⟨⟨Z475,(R Z4486 u106 106),Z475,Z475⟩,⟨(R (R Z1496 u94 94) u95 95),(R Z5334 u86 86),(R (R Z1496 u94 94) u95 95),(R (R Z1496 u94 94) u95 95)⟩,⟨(R u48 Z2361 48),Z6736,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3327,(R Z7692 u94 94),Z3327,Z3327⟩⟩,⟨⟨(R u15 Z731 15),Z4759,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u40 Z1819 40),Z5549,(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R u49 Z2610 49),Z6869,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3998,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1071 u86 86),(R Z4966 u76 76),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u48 (R u40 Z2039 40) 48),Z5835,(R u48 (R u40 Z2039 40) 48),(R u48 (R u40 Z2039 40) 48)⟩,⟨(R u113 Z2952 113),Z7217,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u70 Z286 70),(R Z4282 u86 86),(R u70 Z286 70),(R u70 Z286 70)⟩,⟨(R u122 Z1324 122),(R Z5085 u86 86),(R u122 Z1324 122),(R u122 Z1324 122)⟩,⟨(R u48 Z2253 48),Z6420,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3197,Z7390,Z3197,Z3197⟩⟩,⟨⟨(R u79 Z550 79),Z4578,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5380 u86 86),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R (R Z2400 u106 106) u112 112),Z6759,(R (R Z2400 u106 106) u112 112),(R (R Z2400 u106 106) u112 112)⟩,⟨Z3455,Z7736,Z3455,Z3455⟩⟩,⟨⟨Z758,(R Z4797 u86 86),Z758,Z758⟩,⟨(R u40 Z1837 40),Z5584,(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨(R u49 Z2713 49),(R Z7050 u116 116),(R u49 Z2713 49),(R u49 Z2713 49)⟩,Z3708⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4058 u76 76) u86 86),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1151 u24 24),(R Z4992 u76 76),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2121,Z5964,Z2121,Z2121⟩,⟨(R u122 (R Z3016 u106 106) 122),(R Z7243 u94 94),(R u122 (R Z3016 u106 106) 122),(R u122 (R Z3016 u106 106) 122)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4342 u106 106),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R Z1388 u95 95),Z5152,(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z2295,(R Z6512 u94 94),Z2295,Z2295⟩,⟨(R u63 Z3238 63),Z7479,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z590,Z4640,Z590,Z590⟩,⟨Z1735,(R (R Z5401 u86 86) u106 106),Z1735,Z1735⟩,⟨(R u113 Z2526 113),Z6783,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3517,Z7835,Z3517,Z3517⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4842 u106 106),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1894,(R Z5690 u106 106),Z1894,Z1894⟩,⟨Z2774,Z7112,Z2774,Z2774⟩,Z3763⟩⟩,⟨⟨⟨(R u20 Z149 20),(R Z4100 u76 76),(R u20 Z149 20),(R u20 Z149 20)⟩,⟨Z1235,(R Z5024 u76 76),Z1235,Z1235⟩,⟨(R Z2157 u58 58),Z6124,(R Z2157 u58 58),(R Z2157 u58 58)⟩,⟨Z3071,Z7279,Z3071,Z3071⟩⟩,⟨⟨(R u1 Z414 1),Z4416,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1424,(R Z5173 u106 106),Z1424,Z1424⟩,⟨Z2342,Z6616,Z2342,Z2342⟩,⟨(R u63 (R u48 Z3267 48) 63),Z7647,(R u63 (R u48 Z3267 48) 63),(R u63 (R u48 Z3267 48) 63)⟩⟩,⟨⟨Z669,(R (R Z4735 u76 76) u86 86),Z669,Z669⟩,⟨Z1787,(R Z5474 u106 106),Z1787,Z1787⟩,⟨(R u49 Z2542 49),(R Z6829 u94 94),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3559⟩,⟨⟨(R u20 Z925 20),Z4877,(R u20 Z925 20),(R u20 Z925 20)⟩,⟨(R u40 Z1926 40),(R Z5768 u106 106),(R u40 Z1926 40),(R u40 Z1926 40)⟩,⟨(R Z2804 u86 86),(R Z7134 u116 116),(R Z2804 u86 86),(R Z2804 u86 86)⟩,Z3831⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3885,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u20 Z990 20),(R (R Z4938 u76 76) u86 86),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R u40 Z1980 40),Z5805,(R u40 Z1980 40),(R u40 Z1980 40)⟩,⟨(R Z2881 u24 24),Z7183,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),Z4172,(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,⟨Z1291,(R Z5055 u76 76),Z1291,Z1291⟩,⟨Z2238,Z6256,Z2238,Z2238⟩,⟨(R u63 Z3140 63),Z7341,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z491,Z4496,Z491,Z491⟩,⟨Z1506,(R Z5339 u86 86),Z1506,Z1506⟩,⟨Z2365,Z6743,Z2365,Z2365⟩,⟨Z3395,(R (R Z7702 u94 94) u116 116),Z3395,Z3395⟩⟩,⟨⟨(R (R u15 Z741 15) u47 47),Z4765,(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨(R u40 Z1824 40),Z5556,(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R u113 Z2635 113),Z6876,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3637⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4016,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1081,(R (R Z4972 u76 76) u106 106),Z1081,Z1081⟩,⟨(R u48 (R u40 Z2044 40) 48),(R Z5841 u106 106),(R u48 (R u40 Z2044 40) 48),(R u48 (R u40 Z2044 40) 48)⟩,⟨(R u113 Z2958 113),Z7228,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u70 Z295 70),(R Z4296 u86 86),(R u70 Z295 70),(R u70 Z295 70)⟩,⟨(R Z1335 u94 94),Z5094,(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨Z2257,(R Z6440 u116 116),Z2257,Z2257⟩,⟨Z3201,Z7426,Z3201,Z3201⟩⟩,⟨⟨(R u79 Z557 79),Z4586,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u96 (R (R Z1655 u94 94) u95 95) 96),(R Z5384 u86 86),(R u96 (R (R Z1655 u94 94) u95 95) 96),(R u96 (R (R Z1655 u94 94) u95 95) 96)⟩,⟨(R u48 (R u40 Z2465 40) 48),Z6764,(R u48 (R u40 Z2465 40) 48),(R u48 (R u40 Z2465 40) 48)⟩,⟨Z3462,Z7754,Z3462,Z3462⟩⟩,⟨⟨(R u15 Z763 15),Z4813,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1853,Z5595,Z1853,Z1853⟩,⟨(R u113 Z2732 113),Z7058,(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3719⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4066 u76 76),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u88 Z1158 88),(R Z4999 u76 76),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R Z2134 u106 106),Z5984,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u63 Z3025 63),Z7249,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z341 79),Z4360,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R Z1393 u95 95),Z5157,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2312,Z6536,Z2312,Z2312⟩,⟨(R u127 Z3249 127),(R Z7567 u94 94),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4652 u106 106),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1751,(R Z5409 u86 86),Z1751,Z1751⟩,⟨(R u113 Z2530 113),Z6806,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3528,Z7844,Z3528,Z3528⟩⟩,⟨⟨(R u20 Z876 20),(R Z4861 u106 106),(R u20 Z876 20),(R u20 Z876 20)⟩,⟨Z1901,(R Z5754 u106 106),Z1901,Z1901⟩,⟨Z2779,Z7116,Z2779,Z2779⟩,Z3793⟩⟩,⟨⟨⟨(R u20 Z161 20),(R Z4126 u86 86),(R u20 Z161 20),(R u20 Z161 20)⟩,⟨Z1247,(R (R Z5029 u76 76) u106 106),Z1247,Z1247⟩,⟨Z2191,Z6172,Z2191,Z2191⟩,⟨(R Z3094 u58 58),Z7285,(R Z3094 u58 58),(R Z3094 u58 58)⟩⟩,⟨⟨(R u65 Z437 65),Z4432,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1447,Z5186,Z1447,Z1447⟩,⟨Z2347,Z6660,Z2347,Z2347⟩,⟨(R u127 Z3291 127),Z7655,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z694,(R Z4739 u76 76),Z694,Z694⟩,⟨Z1797,(R Z5491 u106 106),Z1797,Z1797⟩,⟨(R u49 Z2548 49),(R Z6835 u94 94),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3574⟩,⟨⟨Z962,(R Z4883 u106 106),Z962,Z962⟩,⟨Z1932,Z5776,Z1932,Z1932⟩,⟨(R u63 Z2815 63),Z7159,(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z3976 u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1031,(R (R Z4944 u76 76) u86 86),Z1031,Z1031⟩,⟨(R Z2024 u104 104),Z5815,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2912,Z7190,Z2912,Z2912⟩⟩,⟨⟨(R u65 Z233 65),Z4188,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1299,(R Z5075 u86 86),Z1299,Z1299⟩,⟨(R u48 Z2243 48),Z6276,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R u127 Z3154 127),(R Z7351 u94 94),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),Z4554,(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨Z1510,(R Z5350 u86 86),Z1510,Z1510⟩,⟨Z2382,Z6748,Z2382,Z2382⟩,⟨Z3420,(R Z7719 u94 94),Z3420,Z3420⟩⟩,⟨⟨(R u79 Z746 79),(R Z4787 u86 86),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u40 Z1829 40),(R Z5566 u106 106),(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨Z2664,Z7038,Z2664,Z2664⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4028,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1097 u6 6) u24 24),(R Z4977 u76 76),(R (R Z1097 u6 6) u24 24),(R (R Z1097 u6 6) u24 24)⟩,⟨(R u40 Z2049 40),(R Z5850 u106 106),(R u40 Z2049 40),(R u40 Z2049 40)⟩,⟨(R u122 Z3002 122),Z7233,(R u122 Z3002 122),(R u122 Z3002 122)⟩⟩,⟨⟨(R (R u70 Z299 70) u86 86),(R Z4310 u86 86),(R (R u70 Z299 70) u86 86),(R (R u70 Z299 70) u86 86)⟩,⟨Z1364,Z5112,Z1364,Z1364⟩,⟨(R u48 Z2261 48),Z6464,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3211,(R Z7439 u94 94),Z3211,Z3211⟩⟩,⟨⟨Z576,Z4604,Z576,Z576⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5390 u86 86) u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2510 49),Z6769,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3488,(R Z7760 u116 116),Z3488,Z3488⟩⟩,⟨⟨(R u96 (R u79 Z787 79) 96),Z4818,(R u96 (R u79 Z787 79) 96),(R u96 (R u79 Z787 79) 96)⟩,⟨(R (R Z1867 u104 104) u116 116),(R Z5635 u106 106),(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R u113 Z2743 113),(R Z7071 u94 94),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4082 u76 76),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1168,(R (R Z5014 u76 76) u106 106),Z1168,Z1168⟩,⟨Z2140,Z6000,Z2140,Z2140⟩,⟨(R u127 Z3050 127),(R Z7254 u116 116),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z349,Z4374,Z349,Z349⟩,⟨(R u20 Z1402 20),Z5162,(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨(R Z2319 u47 47),(R Z6560 u116 116),(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨(R u127 Z3254 127),(R (R Z7585 u94 94) u116 116),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4664 u106 106),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1761,(R Z5417 u86 86),Z1761,Z1761⟩,⟨(R u113 Z2534 113),(R Z6818 u94 94),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3536⟩,⟨⟨Z889,Z4867,Z889,Z889⟩,⟨Z1913,Z5759,Z1913,Z1913⟩,⟨Z2790,(R Z7122 u94 94),Z2790,Z2790⟩,Z3813⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z4138,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1262,(R Z5035 u76 76),Z1262,Z1262⟩,⟨(R Z2212 u47 47),Z6196,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u122 Z3100 122),(R Z7296 u94 94),(R u122 Z3100 122),(R u122 Z3100 122)⟩⟩,⟨⟨(R u65 Z447 65),Z4448,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1470,(R Z5318 u86 86),Z1470,Z1470⟩,⟨(R u48 Z2351 48),Z6684,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R u127 (R u96 Z3297 96) 127),Z7676,(R u127 (R u96 Z3297 96) 127),(R u127 (R u96 Z3297 96) 127)⟩⟩,⟨⟨(R u70 Z702 70),(R (R Z4744 u76 76) u106 106),(R u70 Z702 70),(R u70 Z702 70)⟩,⟨Z1808,Z5511,Z1808,Z1808⟩,⟨(R u113 Z2574 113),Z6842,(R u113 Z2574 113),(R u113 Z2574 113)⟩,Z3579⟩,⟨⟨(R Z966 u84 84),Z4892,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1941,Z5787,Z1941,Z1941⟩,⟨(R u127 Z2840 127),Z7165,(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3866⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29585 ok29585)
