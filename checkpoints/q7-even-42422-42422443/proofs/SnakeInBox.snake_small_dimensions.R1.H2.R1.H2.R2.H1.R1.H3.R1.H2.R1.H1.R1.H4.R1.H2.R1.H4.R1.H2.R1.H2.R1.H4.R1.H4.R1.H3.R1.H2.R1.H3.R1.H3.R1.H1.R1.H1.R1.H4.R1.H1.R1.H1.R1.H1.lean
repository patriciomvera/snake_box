import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1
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
private def s36977 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195173) (lf 76970377838604) (lf 57349)) (node (lf 1826977) (lf 963877534855512118) (lf 129755928952906) (lf 1826977)) (node (lf 118760746303624) (lf 105564793733166) (lf 118760746303624) (lf 118760746303624)) (node (lf 7986798631) (lf 12818907144) (lf 7986798631) (lf 7986798631))) (node (node (lf 9740205143287027277830) (lf 3227987) (lf 115458653700116) (lf 9740205143287027277830)) (node (lf 837765199679471754) (lf 864770297587499024) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 102157552558725185994768402) (lf 13825114190) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16040714415) (lf 118760074313764) (lf 16040714415) (lf 16040714415))) (node (node (lf 11745222795) (lf 3408255) (lf 97867675353126) (lf 11745222795)) (node (lf 7852171285) (lf 12080021528) (lf 7852171285) (lf 7852171285)) (node (lf 66526426882073) (lf 8043681235024925491252) (lf 66526426882073) (lf 66526426882073)) (node (lf 16577650871) (lf 12818645060) (lf 16577650871) (lf 16577650871))) (node (node (lf 14429642899) (lf 1116999920441557020) (lf 13556596796) (lf 14429642899)) (node (lf 532543) (lf 1117005965339246616) (lf 532543) (lf 532543)) (node (lf 15101304989) (lf 981890277923520576) (lf 15101304989) (lf 15101304989)) (node (lf 2023663) (lf 81372987424776) (lf 2023663) (lf 2023663)))) (node (node (node (lf 1597573) (lf 3506479) (lf 7969903243938975268876) (lf 1597573)) (node (lf 4362346521) (lf 1116999922857476160) (lf 14764802140) (lf 4362346521)) (node (lf 113813212455051) (lf 117659824472116) (lf 113813212455051) (lf 113813212455051)) (node (lf 13282196226605860044872) (lf 1004411577950584844) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 80396297311661228071944203) (lf 3244381) (lf 1098959680724336660) (lf 80396297311661228071944203)) (node (lf 96218744414351) (lf 105562780467216) (lf 96218744414351) (lf 96218744414351)) (node (lf 64327672045651) (lf 136354475212896) (lf 64327672045651) (lf 64327672045651)) (node (lf 7852679219) (lf 1062972118746890278) (lf 7852679219) (lf 7852679219))) (node (node (lf 9731940489) (lf 918841536031588368) (lf 134151559610406) (lf 9731940489)) (node (lf 30239992635415) (lf 927837185984806936) (lf 30239992635415) (lf 30239992635415)) (node (lf 136903762043081) (lf 8855419039062914973748) (lf 136903762043081) (lf 136903762043081)) (node (lf 1153058410315284696) (lf 1062972120894373958) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 1946378251) (lf 13691543628) (lf 134148204068924) (lf 1946378251)) (node (lf 1663171) (lf 105563585773596) (lf 1663171) (lf 1663171)) (node (lf 12987084341976450662432) (lf 927851480038883400) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 17249018097) (lf 891787497708158984) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 1409392645) (lf 3440961) (lf 801722100888141844) (lf 1409392645)) (node (lf 1368227) (lf 1117004870861127756) (lf 1368227) (lf 1368227)) (node (lf 59929625468997) (lf 109963645616186) (lf 59929625468997) (lf 59929625468997)) (node (lf 15772246187) (lf 1004393986301149204) (lf 15772246187) (lf 15772246187))) (node (node (lf 42333143932933) (lf 3178857) (lf 118753161871396) (lf 42333143932933)) (node (lf 92484965266054652776169490) (lf 7896017190651223769104) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 102762974726248130400632852) (lf 7527172397661583638574) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 9224480056519836713138) (lf 12819251250) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 14161240211) (lf 107215269134360) (lf 8117540263416377835562) (lf 14161240211)) (node (lf 8120623129) (lf 864791188308672536) (lf 8120623129) (lf 8120623129)) (node (lf 121510733439131) (lf 918834385179476022) (lf 121510733439131) (lf 121510733439131)) (node (lf 16846119099) (lf 14496292952) (lf 16846119099) (lf 16846119099))) (node (node (lf 33537051025421) (lf 16107724912) (lf 15838576708) (lf 33537051025421)) (node (lf 98531217821732469624815622) (lf 8855247889082935050268) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 106994141370981130044981282) (lf 9150593979034708475980) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3211529) (lf 891787499989942280) (lf 3211529) (lf 3211529)))) (node (node (node (lf 10134560903) (lf 3424585) (lf 7969795161945964691476) (lf 10134560903)) (node (lf 15503646887) (lf 981902379597906006) (lf 15503646887) (lf 15503646887)) (node (lf 12322920488879339945998) (lf 136352327729216) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 1080994218402152652) (lf 105015306240036) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 918820095555379338) (lf 3539313) (lf 14496235556) (lf 918820095555379338)) (node (lf 8929061901273685835922) (lf 8265123208911926280208) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 135804116066455) (lf 9150404814656219037748) (lf 135804116066455) (lf 135804116066455)) (node (lf 16443547829) (lf 122610311200828) (lf 16443547829) (lf 16443547829))) (node (node (lf 99516339626131) (lf 10940022812) (lf 129754318340146) (lf 99516339626131)) (node (lf 94905178124558541550665754) (lf 981890277923356696) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 51133398229021) (lf 9150566947541339553850) (lf 51133398229021) (lf 51133398229021)) (node (lf 1056879) (lf 1062972121699680338) (lf 1056879) (lf 1056879))) (node (node (lf 8117288054694580748428) (lf 918841538447507508) (lf 1099008059235991620) (lf 8117288054694580748428)) (node (lf 48933166964805) (lf 9150503880653881835548) (lf 48933166964805) (lf 48933166964805)) (node (lf 1876069) (lf 9150666047623862812768) (lf 1876069) (lf 1876069)) (node (lf 3277077) (lf 8707836055084459556872) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 548869) (lf 3326245) (lf 1062926485121630220) (lf 548869)) (node (lf 1826971) (lf 1116992774085738550) (lf 8117540281008563880010) (lf 1826971)) (node (lf 50033081294923) (lf 11677630510) (lf 50033081294923) (lf 50033081294923)) (node (lf 16577781959) (lf 990896930509520904) (lf 16577781959) (lf 16577781959))) (node (node (lf 13490004103) (lf 3424597) (lf 129752305074196) (lf 13490004103)) (node (lf 8633913991695749628042) (lf 1008885487810838544) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 120410953375891) (lf 14362001492) (lf 120410953375891) (lf 120410953375891)) (node (lf 70926084186217) (lf 129755190755364) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 13892968591) (lf 3539327) (lf 972868784883204134) (lf 13892968591)) (node (lf 64324987297813) (lf 13422362648) (lf 64324987297813) (lf 64324987297813)) (node (lf 66526426865737) (lf 7896125296833490157620) (lf 66526426865737) (lf 66526426865737)) (node (lf 8121147497) (lf 909835989198389318) (lf 8121147497) (lf 8121147497))) (node (node (lf 963870385950048390) (lf 12080930868) (lf 14496235580) (lf 963870385950048390)) (node (lf 1581247) (lf 131948912214040) (lf 1581247) (lf 1581247)) (node (lf 778331) (lf 8855401031261475225664) (lf 778331) (lf 778331)) (node (lf 1958079) (lf 8707529810309797806088) (lf 1958079) (lf 1958079)))) (node (node (node (lf 1597575) (lf 3227955) (lf 118756651761676) (lf 1597575)) (node (lf 6510092321) (lf 109964249694280) (lf 16375513192) (lf 6510092321)) (node (lf 8634058124478226456770) (lf 136351522422836) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 7315742795) (lf 14966423564) (lf 7315742795) (lf 7315742795))) (node (node (lf 13624254603) (lf 3408225) (lf 909820588183601188) (lf 13624254603)) (node (lf 1433745) (lf 9664364560) (lf 1433745) (lf 1433745)) (node (lf 64327135158293) (lf 810743596075876398) (lf 64327135158293) (lf 64327135158293)) (node (lf 8255332403) (lf 891817740988891178) (lf 8255332403) (lf 8255332403))) (node (node (lf 1204243) (lf 981891930814890000) (lf 11408998442) (lf 1204243)) (node (lf 135801968418967) (lf 819754091852234776) (lf 135801968418967) (lf 135801968418967)) (node (lf 136354476007638) (lf 7379562420672666271798) (lf 136354476007638) (lf 136354476007638)) (node (lf 2056315) (lf 14966931530) (lf 2056315) (lf 2056315))) (node (node (lf 6107389979) (lf 688163) (lf 990900775847247940) (lf 6107389979)) (node (lf 46734143692805) (lf 10469670940) (lf 46734143692805) (lf 46734143692805)) (node (lf 1013431976714764448) (lf 1117002666804412488) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 17248952513) (lf 891787497708224520) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 4630683653) (lf 3547567) (lf 972858889278357524) (lf 4630683653)) (node (lf 1315106070263537698) (lf 1008919579315667022) (lf 1315106070263537698) (lf 1315106070263537698)) (node (lf 130306960629963) (lf 119859250413626) (lf 130306960629963) (lf 130306960629963)) (node (lf 1639371844329750628) (lf 891817739512496148) (lf 1639371844329750628) (lf 1639371844329750628))) (node (node (lf 9887797112474035109892) (lf 3539307) (lf 111055641018404) (lf 9887797112474035109892)) (node (lf 102816619602099) (lf 7084369458605781860368) (lf 102816619602099) (lf 102816619602099)) (node (lf 103366625961301253300994070) (lf 8043708253324154880046) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 13724918087124272316500) (lf 105015306682418) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 46730922074131) (lf 113254932439064) (lf 972875381952970802) (lf 46730922074131)) (node (lf 8120705049) (lf 100061195714584) (lf 8120705049) (lf 8120705049)) (node (lf 138003407855771) (lf 963870381587464246) (lf 138003407855771) (lf 138003407855771)) (node (lf 17248985325) (lf 1564776) (lf 17248985325) (lf 17248985325))) (node (node (lf 51131384569869) (lf 878300895061114926) (lf 115455700910148) (lf 51131384569869)) (node (lf 113812943986823) (lf 837755298235498524) (lf 113812943986823) (lf 113812943986823)) (node (lf 1876163) (lf 8855446074954330406990) (lf 1876163) (lf 1876163)) (node (lf 3522827) (lf 115457848393736) (lf 3522827) (lf 3522827)))) (node (node (node (lf 13355835527) (lf 3244363) (lf 1098959680723976212) (lf 13355835527)) (node (lf 1360008) (lf 1008926174237950042) (lf 1360008) (lf 1360008)) (node (lf 1071978770998051014) (lf 117661166649416) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 7584211023) (lf 14965768228) (lf 7584211023) (lf 7584211023))) (node (node (lf 1140973579) (lf 3195253) (lf 16375513124) (lf 1140973579)) (node (lf 3557187605) (lf 819740897712504856) (lf 3557187605) (lf 3557187605)) (node (lf 9076798002144061472918) (lf 7379562419573154644020) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 8121147447) (lf 108864469516356) (lf 8121147447) (lf 8121147447))) (node (node (lf 98966516703378) (lf 878300893853155356) (lf 108856349327420) (lf 98966516703378)) (node (lf 855786745484361882) (lf 109956800512024) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 51132995575837) (lf 900825484228100160) (lf 51132995575837) (lf 51132995575837)) (node (lf 974959) (lf 1099000919121363032) (lf 974959) (lf 974959))) (node (node (lf 990879889489035404) (lf 963877534721294388) (lf 120959567364166) (lf 990879889489035404)) (node (lf 48933166964745) (lf 981870486714220572) (lf 48933166964745) (lf 48933166964745)) (node (lf 7047258149) (lf 1004379691844468744) (lf 7047258149) (lf 7047258149)) (node (lf 3424537) (lf 81373255860236) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 155659) (lf 3309863) (lf 972854491232108556) (lf 155659)) (node (lf 1564815) (lf 918841538850160698) (lf 120960372670546) (lf 1564815)) (node (lf 58829174300683) (lf 136351119769646) (lf 58829174300683) (lf 58829174300683)) (node (lf 66528037642343) (lf 1062972116733624328) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 900799099506311300) (lf 3211609) (lf 945837292588253204) (lf 900799099506311300)) (node (lf 11142112669538808283150) (lf 6641530507245635469328) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 1089988771729391762) (lf 16643981396) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 1657395039200723052) (lf 1004400584578973734) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 1224988445433233416) (lf 878287698908119056) (lf 945847186716393510) (lf 1224988445433233416)) (node (lf 134152566751380) (lf 14362001432) (lf 134152566751380) (lf 134152566751380)) (node (lf 53332287234073) (lf 8043708256622689763380) (lf 53332287234073) (lf 53332287234073)) (node (lf 8121131097) (lf 13288333382) (lf 8121131097) (lf 8121131097))) (node (node (lf 18143619751945) (lf 13087719478) (lf 16375513148) (lf 18143619751945)) (node (lf 1581121) (lf 1008926169741606936) (lf 1581121) (lf 1581121)) (node (lf 1827035) (lf 9150666030031676768320) (lf 1827035) (lf 1827035)) (node (lf 8658034753) (lf 945830694041714696) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 1335443) (lf 3359035) (lf 134149814779916) (lf 1335443)) (node (lf 12953329809) (lf 1117002671837872200) (lf 990907373722501202) (lf 12953329809)) (node (lf 8634058124478159274122) (lf 112162400469046) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040960235) (lf 1004423672578670604) (lf 16040960235) (lf 16040960235))) (node (node (lf 13624369291) (lf 3514795) (lf 97861098684452) (lf 13624369291)) (node (lf 1974465) (lf 131951059927056) (lf 1974465) (lf 1974465)) (node (lf 64327403610181) (lf 7600878309163263246382) (lf 64327403610181) (lf 64327403610181)) (node (lf 16846332147) (lf 14966669354) (lf 16846332147) (lf 16846332147))) (node (node (lf 5570453523) (lf 107212852920344) (lf 111062083518506) (lf 5570453523)) (node (lf 1107989974220161174) (lf 918833285130780696) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1794139) (lf 7896071254737473241142) (lf 1794139) (lf 1794139)) (node (lf 2056435) (lf 1062960575552520266) (lf 2056435) (lf 2056435))) (node (node (lf 14698127515) (lf 14362632278) (lf 945866977925742660) (lf 14698127515)) (node (lf 97926681079912863791333380) (lf 131951865233436) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 843877) (lf 9150666034429723279432) (lf 843877) (lf 843877)) (node (lf 3195139) (lf 990866690986770440) (lf 3195139) (lf 3195139)))) (node (node (node (lf 10000375941) (lf 3260741) (lf 91269397528596) (lf 10000375941)) (node (lf 1368103) (lf 119857706909780) (lf 1368103) (lf 1368103)) (node (lf 129757137707210) (lf 109964048269376) (lf 129757137707210) (lf 129757137707210)) (node (lf 1639371844329701452) (lf 14966489108) (lf 1639371844329701452) (lf 1639371844329701452))) (node (node (lf 112710479093899) (lf 3309933) (lf 120952453627940) (lf 112710479093899)) (node (lf 133603213615283) (lf 9150449830861283524624) (lf 133603213615283) (lf 133603213615283)) (node (lf 135804250415315) (lf 7084369478396991160372) (lf 135804250415315) (lf 135804250415315)) (node (lf 13724904574675183108148) (lf 1098983324385181746) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 46732801155093) (lf 13086916632) (lf 945853783786160178) (lf 46732801155093)) (node (lf 1405189058732654616) (lf 927843783054671896) (lf 1405189058732654616) (lf 1405189058732654616)) (node (lf 9224371956933029609626) (lf 8265123229802647207990) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1153058959936815324) (lf 15838576735) (lf 1153058959936815324) (lf 1153058959936815324))) (node (node (lf 86322065875085) (lf 918841538044854318) (lf 118754235842628) (lf 86322065875085)) (node (lf 118211393151111) (lf 8265006121918684200988) (lf 118211393151111) (lf 118211393151111)) (node (lf 1892547) (lf 1008926169741606996) (lf 1892547) (lf 1892547)) (node (lf 3293453) (lf 129751499767816) (lf 3293453) (lf 3293453)))) (node (node (node (lf 7305658333200028598407) (lf 3359055) (lf 972858889278619668) (lf 7305658333200028598407)) (node (lf 10994520702000933650442) (lf 1080987068958376032) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 8781650092016033906830) (lf 136352864600136) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16175194347) (lf 122608834625572) (lf 16175194347) (lf 16175194347))) (node (node (lf 3154239499) (lf 3252619) (lf 990910671452045348) (lf 3154239499)) (node (lf 29140480991253) (lf 918820090991050776) (lf 29140480991253) (lf 29140480991253)) (node (lf 48934106603593) (lf 7896071253637961613364) (lf 48934106603593) (lf 48934106603593)) (node (lf 16712130803) (lf 557119) (lf 16712130803) (lf 16712130803))) (node (node (lf 1237015) (lf 927848736091652124) (lf 118753161936956) (lf 1237015)) (node (lf 9224227823600260169882) (lf 112155823800344) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 123709890977997) (lf 918839882737614912) (lf 123709890977997) (lf 123709890977997)) (node (lf 2105591) (lf 1099008066416705644) (lf 2105591) (lf 2105591))) (node (node (lf 221199) (lf 1080971125033140276) (lf 972886378143219782) (lf 221199)) (node (lf 57729259970569) (lf 8265123215508996046876) (lf 57729259970569) (lf 57729259970569)) (node (lf 7852564549) (lf 1004393985495842824) (lf 7852564549) (lf 7852564549)) (node (lf 3490077) (lf 909804095509135372) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1106053) (lf 3244331) (lf 1098955282677530636) (lf 1106053)) (node (lf 2214830097) (lf 1008913531397734458) (lf 120960775323736) (lf 2214830097)) (node (lf 99740291233316286277107722) (lf 109963242962996) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 66528037642313) (lf 105012755988492) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 2885804043) (lf 3473755) (lf 9002983966861419020308) (lf 2885804043)) (node (lf 11745452175) (lf 95667175669776) (lf 11745452175) (lf 11745452175)) (node (lf 48933972369477) (lf 123159932829786) (lf 48933972369477) (lf 48933972369477)) (node (lf 17248952557) (lf 11140849702) (lf 17248952557) (lf 17248952557))) (node (node (lf 79724190736521) (lf 878300893047848976) (lf 7969885243834116915238) (lf 79724190736521)) (node (lf 3691405351) (lf 16643981336) (lf 3691405351) (lf 3691405351)) (node (lf 103971162662587912732344344) (lf 1008905279020630068) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 136905775554777) (lf 1004421477447696454) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 5972893705) (lf 13087801408) (lf 990910671452045372) (lf 5972893705)) (node (lf 581699) (lf 95667980976156) (lf 581699) (lf 581699)) (node (lf 12987084341976450695256) (lf 8043699260418551283784) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 2105593) (lf 93467615510536) (lf 2105593) (lf 2105593)))) (node (node (node (lf 872488965) (lf 3244349) (lf 8707836057283482812428) (lf 872488965)) (node (lf 303139) (lf 981896882039767116) (lf 9003002018643323879512) (lf 303139)) (node (lf 42336231399437) (lf 123157516910646) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040943819) (lf 1098983321835044876) (lf 16040943819) (lf 16040943819))) (node (node (lf 15944059559947) (lf 3228003) (lf 4563894308) (lf 15944059559947)) (node (lf 1466419) (lf 7379508356586416799760) (lf 1466419) (lf 1466419)) (node (lf 51132995510293) (lf 7600896323561772761134) (lf 51132995510293) (lf 51132995510293)) (node (lf 16577880243) (lf 97862910771250) (lf 16577880243) (lf 16577880243))) (node (node (lf 14161191059) (lf 100066497314840) (lf 120957688315946) (lf 14161191059)) (node (lf 3691421721) (lf 981883680853491736) (lf 3691421721) (lf 3691421721)) (node (lf 104576584825608357357961242) (lf 9150449851752004452406) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16846315739) (lf 14094426194) (lf 16846315739) (lf 16846315739))) (node (node (lf 14698111115) (lf 15033720928) (lf 14093533252) (lf 14698111115)) (node (lf 47834058006599) (lf 7084360458003596869660) (lf 47834058006599) (lf 47834058006599)) (node (lf 942183) (lf 8265105227498765598796) (lf 942183) (lf 942183)) (node (lf 3318163) (lf 108860778528776) (lf 3318163) (lf 3318163)))) (node (node (node (lf 2617319431) (lf 3211591) (lf 7969759133148945661972) (lf 2617319431)) (node (lf 12282355879) (lf 131954482479188) (lf 12282355879) (lf 12282355879)) (node (lf 1062970472097464460) (lf 117660629778496) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 16175177957) (lf 1062954525352886292) (lf 16175177957) (lf 16175177957))) (node (node (lf 112710479093893) (lf 3441009) (lf 13288128548) (lf 112710479093893)) (node (lf 6863008549520194945170) (lf 8043708236831480463376) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 135804250415255) (lf 7896026217641687826484) (lf 135804250415255) (lf 135804250415255)) (node (lf 16443662517) (lf 108858027065404) (lf 16443662517) (lf 16443662517))) (node (node (lf 83418980840616371656237074) (lf 123158389325848) (lf 108863597101106) (lf 83418980840616371656237074)) (node (lf 67624059232307) (lf 900825483422728216) (lf 67624059232307) (lf 67624059232307)) (node (lf 53332555817037) (lf 8265006138411358617658) (lf 53332555817037) (lf 53332555817037)) (node (lf 137455329968348) (lf 16376389748) (lf 137455329968348) (lf 137455329968348))) (node (node (lf 121506840682645) (lf 981891932828155950) (lf 1062970465587003460) (lf 121506840682645)) (node (lf 8486430125394151096454) (lf 9150485866255372320796) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1925283) (lf 1117015860944044116) (lf 1925283) (lf 1925283)) (node (lf 3440913) (lf 945830695518486536) (lf 3440913) (lf 3440913)))) (node (node (node (lf 40133852274697) (lf 3490127) (lf 108861583835156) (lf 40133852274697)) (node (lf 102816082649227) (lf 9663873040) (lf 102816082649227) (lf 102816082649227)) (node (lf 47834460741651) (lf 119860458373196) (lf 47834460741651) (lf 47834460741651)) (node (lf 16040943823) (lf 778276) (lf 16040943823) (lf 16040943823))) (node (node (lf 9731956875) (lf 3219847) (lf 129749620686884) (lf 9731956875)) (node (lf 4094074901) (lf 1008892084880637976) (lf 4094074901) (lf 4094074901)) (node (lf 66526963769431) (lf 9150449850652492824628) (lf 66526963769431) (lf 66526963769431)) (node (lf 16577880279) (lf 115461539381316) (lf 16577880279) (lf 16577880279))) (node (node (lf 5838675991) (lf 981874339434151964) (lf 134148203774012) (lf 5838675991)) (node (lf 35738221977629) (lf 1117004865827602456) (lf 35738221977629) (lf 35738221977629)) (node (lf 121510733389981) (lf 927847081992372288) (lf 121510733389981) (lf 121510733389981)) (node (lf 2056439) (lf 666607514057605128) (lf 2056439) (lf 2056439))) (node (node (lf 1319067) (lf 900827140072210486) (lf 115462277578826) (lf 1319067)) (node (lf 119310502125705) (lf 9150666010240467468316) (lf 119310502125705) (lf 119310502125705)) (node (lf 16376496357) (lf 105012487815176) (lf 16376496357) (lf 16376496357)) (node (lf 3473695) (lf 91268860657676) (lf 3473695) (lf 3473695)))))) (node (node (node (node (node (lf 90117) (lf 3227941) (lf 909804095509331980) (lf 90117)) (node (lf 1269911) (lf 981891933365026870) (lf 134153975529546) (lf 1269911)) (node (lf 118760746303624) (lf 109962840309806) (lf 118760746303624) (lf 118760746303624)) (node (lf 6912794663) (lf 9127583752) (lf 6912794663) (lf 6912794663))) (node (node (lf 9740205143287027277828) (lf 3277139) (lf 118757188632596) (lf 9740205143287027277828)) (node (lf 1053944579064422562) (lf 918813493921251344) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 102158438020455122562727954) (lf 119860592590926) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 8855513644349823500462) (lf 120959097602084) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 13892706443) (lf 3441023) (lf 91264028999718) (lf 13892706443)) (node (lf 33538661720085) (lf 12214255640) (lf 33538661720085) (lf 33538661720085)) (node (lf 53332287332425) (lf 8265042163909842763828) (lf 53332287332425) (lf 53332287332425)) (node (lf 9150697582724241866934) (lf 129757338239044) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 12282159239) (lf 11678277678) (lf 972888576092618812) (lf 12282159239)) (node (lf 516155) (lf 117653516222488) (lf 516155) (lf 516155)) (node (lf 14832738461) (lf 1008911876090396736) (lf 14832738461) (lf 14832738461)) (node (lf 2023647) (lf 7748299118475156291592) (lf 2023647) (lf 2023647)))) (node (node (node (lf 1138823) (lf 3522863) (lf 8117477196528920117260) (lf 1138823)) (node (lf 6509830169) (lf 918844286085726280) (lf 129757136912476) (lf 6509830169)) (node (lf 129207314784459) (lf 119858847760436) (lf 129207314784459) (lf 129207314784459)) (node (lf 13282196226605860028488) (lf 1004413776973873164) (lf 13282196226605860028488) (lf 13282196226605860028488))) (node (node (lf 9597722763) (lf 3277149) (lf 91263491948580) (lf 9597722763)) (node (lf 131403384971407) (lf 109960827043856) (lf 131403384971407) (lf 131403384971407)) (node (lf 51132995624981) (lf 136355548954736) (lf 51132995624981) (lf 51132995624981)) (node (lf 7986896979) (lf 1099000915765919782) (lf 7986896979) (lf 7986896979))) (node (node (lf 10805715085) (lf 927848735286345744) (lf 9002956955159259398182) (lf 10805715085)) (node (lf 65424633258023) (lf 95663149137944) (lf 65424633258023) (lf 65424633258023)) (node (lf 136904298930377) (lf 8855446060660679245876) (lf 136904298930377) (lf 136904298930377)) (node (lf 136905708437720) (lf 1098987173548294214) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 3959660571) (lf 13691805772) (lf 909835981346619460) (lf 3959660571)) (node (lf 1728707) (lf 109961632350236) (lf 1728707) (lf 1728707)) (node (lf 141302345474265) (lf 963880277192114248) (lf 141302345474265) (lf 141302345474265)) (node (lf 17249018081) (lf 9127297032) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 2483134469) (lf 3473729) (lf 81368424153108) (lf 2483134469)) (node (lf 1400995) (lf 113262784577614) (lf 1400995) (lf 1400995)) (node (lf 51132458639373) (lf 112162668904506) (lf 51132458639373) (lf 51132458639373)) (node (lf 9224444023324234301610) (lf 122605479100436) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 9887580933094851559428) (lf 3211625) (lf 120952453562404) (lf 9887580933094851559428)) (node (lf 92487031319406406334308386) (lf 8043591143241168617488) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 102762974726248130400518164) (lf 7600959373956556062766) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 2007157) (lf 11946156082) (lf 2007157) (lf 2007157))) (node (node (lf 14161436819) (lf 109964249595928) (lf 97861098766386) (lf 14161436819)) (node (lf 4362510361) (lf 900819985864507416) (lf 4362510361) (lf 4362510361)) (node (lf 138003542139083) (lf 8265060179407863906358) (lf 138003542139083) (lf 138003542139083)) (node (lf 16846332141) (lf 14967046232) (lf 16846332141) (lf 16846332141))) (node (node (lf 33537050976269) (lf 16644333688) (lf 16375513156) (lf 33537050976269)) (node (lf 98531217821735768159698950) (lf 7084369465202851627036) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1892581) (lf 9150666036628746534988) (lf 1892581) (lf 1892581)) (node (lf 3227913) (lf 8707754990291166740488) (lf 3227913) (lf 3227913)))) (node (node (node (lf 11208302727) (lf 3457353) (lf 81368424349716) (lf 11208302727)) (node (lf 15503515783) (lf 1008923977362178134) (lf 15503515783) (lf 15503515783)) (node (lf 12322920488879339913230) (lf 112163608428616) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 1957999) (lf 97862910623780) (lf 1957999) (lf 1957999))) (node (node (lf 918820095354028164) (lf 3424627) (lf 14764703780) (lf 918820095354028164)) (node (lf 1482805) (lf 10469212184) (lf 1482805) (lf 1482805)) (node (lf 9076798002144061571270) (lf 7084387492795500675124) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1117027414004498612) (lf 12818645052) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 99516339626117) (lf 10469531676) (lf 134152364916786) (lf 99516339626117)) (node (lf 102816351084699) (lf 1008911876090232856) (lf 102816351084699) (lf 102816351084699)) (node (lf 53332555767885) (lf 9150593969139103825978) (lf 53332555767885) (lf 53332555767885)) (node (lf 1056863) (lf 1098993770618060882) (lf 1056863) (lf 1056863))) (node (node (lf 990879889489084564) (lf 927848737702264884) (lf 111063962566726) (lf 990879889489084564)) (node (lf 57729259987013) (lf 927827290783072284) (lf 57729259987013) (lf 57729259987013)) (node (lf 7315726437) (lf 122606687084582) (lf 7315726437) (lf 7315726437)) (node (lf 3293461) (lf 990866691792273416) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 90119) (lf 3162407) (lf 1098955282677465100) (lf 90119)) (node (lf 1237135) (lf 1116999922186387510) (lf 8707836091368343273546) (lf 1237135)) (node (lf 58829174317131) (lf 119858445107246) (lf 58829174317131) (lf 58829174317131)) (node (lf 16577781927) (lf 105012488110088) (lf 16577781927) (lf 16577781927))) (node (node (lf 9731907717) (lf 3359063) (lf 134150351650836) (lf 9731907717)) (node (lf 1433647) (lf 1080943082922508304) (lf 1433647) (lf 1433647)) (node (lf 133605361344659) (lf 14630469716) (lf 133605361344659) (lf 133605361344659)) (node (lf 13577380161132323242088) (lf 129757338239012) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 7600842263877932630150) (lf 1335363) (lf 990883183661121574) (lf 7600842263877932630150)) (node (lf 134702322573461) (lf 13690830872) (lf 134702322573461) (lf 134702322573461)) (node (lf 48933972287513) (lf 8043699249423435006004) (lf 48933972287513) (lf 48933972287513)) (node (lf 8658034805) (lf 909835982755938374) (lf 8658034805) (lf 8658034805))) (node (node (lf 13745439023113) (lf 12080144436) (lf 14764703804) (lf 13745439023113)) (node (lf 1564859) (lf 136347495596056) (lf 1564859) (lf 1564859)) (node (lf 778327) (lf 8265123235300205346880) (lf 778327) (lf 778327)) (node (lf 9445859000902036996286) (lf 9002677715489687502856) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 1204363) (lf 3309875) (lf 120955675049996) (lf 1204363)) (node (lf 10805813393) (lf 963880284506996808) (lf 134156257230956) (lf 10805813393)) (node (lf 8043708269824413548682) (lf 102266795671606) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7315742763) (lf 945860934504169484) (lf 7315742763) (lf 7315742763))) (node (node (lf 11476787339) (lf 3440993) (lf 11408850980) (lf 11476787339)) (node (lf 1974447) (lf 117657408552976) (lf 1974447) (lf 1974447)) (node (lf 51133264076869) (lf 8043591159733843034158) (lf 51133264076869) (lf 51133264076869)) (node (lf 7718199347) (lf 891806191083634730) (lf 7718199347) (lf 7718199347))) (node (node (lf 3422724115) (lf 1008913528579162128) (lf 11409063978) (lf 3422724115)) (node (lf 135801968320663) (lf 837768490630152216) (lf 135801968320663) (lf 135801968320663)) (node (lf 136354006221000) (lf 7527136373262611120182) (lf 136354006221000) (lf 136354006221000)) (node (lf 8255332411) (lf 1004418179181199434) (lf 8255332411) (lf 8255332411))) (node (node (lf 10537361555) (lf 1335380) (lf 108858631045188) (lf 10537361555)) (node (lf 55531042086981) (lf 117658213859356) (lf 55531042086981) (lf 55531042086981)) (node (lf 9445746397716005191840) (lf 8265105225299742343240) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 17248821441) (lf 9127362568) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 4630814725) (lf 3178821) (lf 990873288056274964) (lf 4630814725)) (node (lf 1315106069256880132) (lf 1080977173353726030) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 121509793849485) (lf 123157785346106) (lf 121509793849485) (lf 121509793849485)) (node (lf 13429734148749317144652) (lf 1004411578487455764) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 9887797112474236461060) (lf 3178861) (lf 557092) (lf 9887797112474236461060)) (node (lf 100617462112403) (lf 9150404794865009737744) (lf 100617462112403) (lf 100617462112403)) (node (lf 103367511432038939215151126) (lf 1116988373153251374) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 13724918087124272316468) (lf 97863514972210) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 29139004465171) (lf 113254932701208) (lf 1062947375842558002) (lf 29139004465171)) (node (lf 1405158271735988248) (lf 1008906378532012056) (lf 1405158271735988248) (lf 1405158271735988248)) (node (lf 9224371956933029675210) (lf 981884780365381686) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 17248985309) (lf 852063) (lf 17248985309) (lf 17248985309))) (node (node (lf 85837127537679366701088780) (lf 878301994572759086) (lf 1062964968028782660) (lf 85837127537679366701088780)) (node (lf 127008023060679) (lf 9150422815860589019164) (lf 127008023060679) (lf 127008023060679)) (node (lf 1876131) (lf 981902372551442516) (lf 1876131) (lf 1876131)) (node (lf 3178765) (lf 118756383326216) (lf 3178765) (lf 3178765)))) (node (node (node (lf 11208417415) (lf 3260747) (lf 891794094777991188) (lf 11208417415)) (node (lf 1400875) (lf 1008926176385433690) (lf 1400875) (lf 1400875)) (node (lf 999912930287337614) (lf 119860189937736) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 7584210991) (lf 12818350116) (lf 7584210991) (lf 7584210991))) (node (node (lf 1140973575) (lf 3277173) (lf 972892974139195428) (lf 1140973575)) (node (lf 7852171315) (lf 837755296490422296) (lf 7852171315) (lf 7852171315)) (node (lf 9076798001593970114710) (lf 7527136372163099492404) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 7986896983) (lf 122608834625604) (lf 7986896983) (lf 7986896983))) (node (node (lf 98966046916740) (lf 878301993364799516) (lf 111055641018428) (lf 98966046916740)) (node (lf 1126004372998078634) (lf 963880277192015896) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 12839366271999406669900) (lf 8265042170506912530496) (lf 12839366271999406669900) (lf 12839366271999406669900)) (node (lf 909407) (lf 120959097700444) (lf 909407) (lf 909407))) (node (node (lf 270359) (lf 981883680853491747) (lf 13288407110) (lf 270359)) (node (lf 57729259986953) (lf 1008892084881096732) (lf 57729259986953) (lf 57729259986953)) (node (lf 7852630117) (lf 666607518017028104) (lf 7852630117) (lf 7852630117)) (node (lf 3375389) (lf 7969660049559096819724) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 548875) (lf 3326247) (lf 990868890010025996) (lf 548875)) (node (lf 8191210140627507527822) (lf 927848738104918074) (lf 14093713490) (lf 8191210140627507527822)) (node (lf 99740291233317385855918146) (lf 100067638165556) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 62129454243913) (lf 1098983321566609416) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 1138699) (lf 3277145) (lf 9002956945263654748180) (lf 1138699)) (node (lf 11142328850567594852366) (lf 7084252365015470014480) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1089990970752647314) (lf 123159664394326) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 1657395039200723048) (lf 122606687125542) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 1224996691971784716) (lf 10939924496) (lf 972868784883269670) (lf 1224996691971784716)) (node (lf 134152566751380) (lf 14630469656) (lf 134152566751380) (lf 134152566751380)) (node (lf 66526963769369) (lf 8855364995867386429492) (lf 66526963769369) (lf 66526963769369)) (node (lf 8658034793) (lf 14966898758) (lf 8658034793) (lf 8658034793))) (node (node (lf 1677893641) (lf 12483584058) (lf 972892974139195452) (lf 1677893641)) (node (lf 11806492703664705601568) (lf 1080987063388209176) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1827031) (lf 7600977402648716738632) (lf 1827031) (lf 1827031)) (node (lf 8657969249) (lf 972852292208590856) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 1597587) (lf 3391803) (lf 7969939272735994298380) (lf 1597587)) (node (lf 15100813457) (lf 927853686511222860) (lf 9003002015344788996178) (lf 15100813457)) (node (lf 1679437) (lf 113261912113206) (lf 1679437) (lf 1679437)) (node (lf 16846266603) (lf 105012756545548) (lf 16846266603) (lf 16846266603))) (node (node (lf 13624500363) (lf 3539297) (lf 11945787428) (lf 13624500363)) (node (lf 1974417) (lf 136349106503696) (lf 1974417) (lf 1974417)) (node (lf 48933972254741) (lf 819750795330633774) (lf 48933972254741) (lf 48933972254741)) (node (lf 16443662547) (lf 105014769811498) (lf 16443662547) (lf 16443662547))) (node (node (lf 10134659219) (lf 1335320) (lf 8117477213021594533930) (lf 10134659219)) (node (lf 1107989974220062870) (lf 927840484519739416) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 51133398278219) (lf 8043645207327418089526) (lf 51133398278219) (lf 51133398278219)) (node (lf 2056427) (lf 1062972121162809418) (lf 2056427) (lf 2056427))) (node (node (lf 12550627475) (lf 14362894422) (lf 972888576092618820) (lf 12550627475)) (node (lf 97926681115941660810297348) (lf 136349911810076) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 876645) (lf 963882476215369804) (lf 876645) (lf 876645)) (node (lf 3219847) (lf 74773770567688) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1105927) (lf 3293509) (lf 7748380189865518874644) (lf 1105927)) (node (lf 10847144912193109418018) (lf 119859854393428) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 120960038027404) (lf 112163071557696) (lf 120960038027404) (lf 120960038027404)) (node (lf 16175177963) (lf 990873288258060308) (lf 16175177963) (lf 16175177963))) (node (node (lf 86321394720901) (lf 3342701) (lf 6979878948) (lf 86321394720901)) (node (lf 102816619585683) (lf 7527172381168909221904) (lf 102816619585683) (lf 102816619585683)) (node (lf 119311441748119) (lf 7379517383576880857140) (lf 119311441748119) (lf 119311441748119)) (node (lf 13724918087123332661300) (lf 1099000916571226162) (lf 13724918087123332661300) (lf 13724918087123332661300))) (node (node (lf 46732801187861) (lf 117658683621400) (lf 972875381953036338) (lf 46732801187861)) (node (lf 1531963) (lf 102260219002904) (lf 1531963) (lf 1531963)) (node (lf 9224371956382669815962) (lf 9150593966940080570422) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 140754267570412) (lf 15839518828) (lf 140754267570412) (lf 140754267570412))) (node (node (lf 121506572230805) (lf 927848737299611694) (lf 1062968266563715140) (lf 121506572230805)) (node (lf 127007486173319) (lf 9150449837458353291292) (lf 127007486173319) (lf 127007486173319)) (node (lf 1892515) (lf 1080983764853276756) (lf 1892515) (lf 1892515)) (node (lf 3326221) (lf 134149546344456) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1122313) (lf 3408207) (lf 990873288056537108) (lf 1122313)) (node (lf 10994736881380318601250) (lf 1117015865977405536) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 1728595) (lf 113263388508236) (lf 1728595) (lf 1728595)) (node (lf 16175194343) (lf 111063492804644) (lf 16175194343) (lf 16175194343))) (node (node (lf 5301723147) (lf 3424633) (lf 118754235842596) (lf 5301723147)) (node (lf 64324987412517) (lf 927827290380009496) (lf 64324987412517) (lf 64324987412517)) (node (lf 66526426882133) (lf 8043645206227906461748) (lf 66526426882133) (lf 66526426882133)) (node (lf 16712130791) (lf 1564740) (lf 16712130791) (lf 16712130791))) (node (node (lf 1677910035) (lf 89620667334684) (lf 120952453627964) (lf 1677910035)) (node (lf 35738222026805) (lf 963882476215304216) (lf 35738222026805) (lf 35738222026805)) (node (lf 15101305051) (lf 8043699256020504772672) (lf 15101305051) (lf 15101305051)) (node (lf 2105583) (lf 630578719186059272) (lf 2105583) (lf 2105583))) (node (node (lf 188431) (lf 878304194132918326) (lf 8707836089169320017990) (lf 188431)) (node (lf 57730333745161) (lf 9150566931048665137180) (lf 57730333745161) (lf 57730333745161)) (node (lf 7852564517) (lf 860280996443275272) (lf 7852564517) (lf 7852564517)) (node (lf 3522845) (lf 9395535884) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1138821) (lf 3309867) (lf 108861046964236) (lf 1138821)) (node (lf 4362346525) (lf 1080971125435793466) (lf 14496366680) (lf 4362346525)) (node (lf 99740291233317385788735498) (lf 112162266251316) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 13282196226605860044900) (lf 122604942032908) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 5033287691) (lf 3490139) (lf 990873288862040084) (lf 5033287691)) (node (lf 16040452267) (lf 98965710602256) (lf 16040452267) (lf 16040452267)) (node (lf 64327403610195) (lf 131956025983066) (lf 64327403610195) (lf 64327403610195)) (node (lf 140753663541484) (lf 14966636582) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 9731956877) (lf 878301992559493136) (lf 118758396592166) (lf 9731956877)) (node (lf 7986405427) (lf 810743593928343576) (lf 7986405427) (lf 7986405427)) (node (lf 103972048137830297449857048) (lf 1080962874132299828) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 141303956283609) (lf 990900782491205702) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 84628054144109948558278664) (lf 13423108168) (lf 118754235842620) (lf 84628054144109948558278664)) (node (lf 614467) (lf 98966515908636) (lf 614467) (lf 614467)) (node (lf 12986944728738600517664) (lf 8265060189303468556360) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 2105585) (lf 97865662087176) (lf 2105585) (lf 2105585)))) (node (node (node (lf 1409359877) (lf 3277117) (lf 9002983962463372509196) (lf 1409359877)) (node (lf 319523) (lf 1008918479804039244) (lf 1062968266563846232) (lf 319523)) (node (lf 59929625469003) (lf 131953610063926) (lf 59929625469003) (lf 59929625469003)) (node (lf 16040943787) (lf 1099000914021089292) (lf 16040943787) (lf 16040943787))) (node (node (lf 42332338626571) (lf 3260771) (lf 108856349261860) (lf 42332338626571)) (node (lf 32439284441139) (lf 7527082309176361648144) (lf 32439284441139) (lf 32439284441139)) (node (lf 64327672045589) (lf 864786791604420654) (lf 64327672045589) (lf 64327672045589)) (node (lf 16846315731) (lf 122607492431922) (lf 16846315731) (lf 16846315731))) (node (node (lf 12013723795) (lf 107214597963800) (lf 11409358890) (lf 12013723795)) (node (lf 8120623157) (lf 1008905279020367896) (lf 8120623157) (lf 8120623157)) (node (lf 104576584825608357357895706) (lf 7527172402059630149686) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16846315707) (lf 14093639762) (lf 16846315707) (lf 16846315707))) (node (node (lf 14698373275) (lf 15033172035) (lf 14496235588) (lf 14698373275)) (node (lf 98531217821735768226848834) (lf 7379508363183486566428) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 843843) (lf 9150548943038434689100) (lf 843843) (lf 843843)) (node (lf 3350935) (lf 7748524298456525225992) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4764803079) (lf 3227975) (lf 801722102096216084) (lf 4764803079)) (node (lf 11745419399) (lf 136350381572180) (lf 11745419399) (lf 11745419399)) (node (lf 129757137707148) (lf 119859653066816) (lf 129757137707148) (lf 129757137707148)) (node (lf 132507057823949) (lf 1099000914557960212) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 702640716170477700) (lf 3457393) (lf 13556596772) (lf 702640716170477700)) (node (lf 8929061901273753084066) (lf 8265069165716397735952) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 135804116164807) (lf 8043600170231632674868) (lf 135804116164807) (lf 135804116164807)) (node (lf 16712114405) (lf 1564732) (lf 16712114405) (lf 16712114405))) (node (node (lf 83418980840614172431630340) (lf 136350381572120) (lf 111062620389426) (lf 83418980840614172431630340)) (node (lf 33539064422427) (lf 918839882200645656) (lf 33539064422427) (lf 33539064422427)) (node (lf 53332555816989) (lf 7527172404258653405242) (lf 53332555816989) (lf 53332555816989)) (node (lf 140753864851676) (lf 1004421478253002834) (lf 140753864851676) (lf 140753864851676))) (node (node (lf 121506840682637) (lf 1008913530592428078) (lf 1098999263142838340) (lf 121506840682637)) (node (lf 8486466154191170060422) (lf 918820091528314908) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1990851) (lf 9150593984532266614870) (lf 1990851) (lf 1990851)) (node (lf 3457297) (lf 9002956938666584981512) (lf 3457297) (lf 3457297)))) (node (node (node (lf 9739988966106397196292) (lf 3539279) (lf 891794097059708948) (lf 9739988966106397196292)) (node (lf 129205167055019) (lf 783705503086870544) (lf 129205167055019) (lf 129205167055019)) (node (lf 63228026200147) (lf 123158993305676) (lf 63228026200147) (lf 63228026200147)) (node (lf 16040943791) (lf 1826852) (lf 16040943791) (lf 16040943791))) (node (node (lf 9731956871) (lf 3416479) (lf 134148204068900) (lf 9731956871)) (node (lf 7852236853) (lf 1080949679992307736) (lf 7852236853) (lf 7852236853)) (node (lf 53332287348761) (lf 7527172400960118521908) (lf 53332287348761) (lf 53332287348761)) (node (lf 16577880247) (lf 122609640030276) (lf 16577880247) (lf 16577880247))) (node (node (lf 3691175955) (lf 1008895937198424092) (lf 13288128572) (lf 3691175955)) (node (lf 11658630518499585720348) (lf 113255335444504) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 14832853149) (lf 8265069192104676802624) (lf 14832853149) (lf 14832853149)) (node (lf 2056431) (lf 6567707497755597504520) (lf 2056431) (lf 2056431))) (node (node (lf 1319063) (lf 918841538581725238) (lf 118760812511306) (lf 1319063)) (node (lf 14497161414) (lf 98967723868206) (lf 14497161414) (lf 14497161414)) (node (lf 1892455) (lf 891817738707189768) (lf 1892455) (lf 1892455)) (node (lf 3490079) (lf 93467883945996) (lf 3490079) (lf 3490079)))))) (node (node (node (node (node (lf 155653) (lf 3260709) (lf 9395732492) (lf 155653)) (node (lf 1269903) (lf 1008913531129298998) (lf 7969939306820854759498) (lf 1269903)) (node (lf 14497161352) (lf 112161863598126) (lf 14497161352) (lf 14497161352)) (node (lf 16040911047) (lf 14966390792) (lf 16040911047) (lf 16040911047))) (node (node (lf 9731907719) (lf 3293523) (lf 120956211920916) (lf 9731907719)) (node (lf 1053937981793255562) (lf 927820693310210064) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 102158438020456222074355730) (lf 131955220676686) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 1974385) (lf 122610311200804) (lf 1974385) (lf 1974385))) (node (node (lf 11745222791) (lf 3473791) (lf 11140562982) (lf 11745222791)) (node (lf 64325524299813) (lf 12482723864) (lf 64325524299813) (lf 64325524299813)) (node (lf 66526963769429) (lf 7600977391653600460852) (lf 66526963769429) (lf 66526963769429)) (node (lf 2039929) (lf 134153237332036) (lf 2039929) (lf 2039929))) (node (node (lf 14429642887) (lf 13087653934) (lf 1062960569982206012) (lf 14429642887)) (node (lf 516151) (lf 119852807913496) (lf 516151) (lf 516151)) (node (lf 1008927827197264028) (lf 1116998268757901376) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 2023615) (lf 8117233999950018412552) (lf 2023615) (lf 2023615)))) (node (node (node (lf 1204359) (lf 3162419) (lf 8707773006888699510796) (lf 1204359)) (node (lf 4362346513) (lf 918844288233209928) (lf 134155183489116) (lf 4362346513)) (node (lf 120410282221707) (lf 123157382692916) (lf 120410282221707) (lf 120410282221707)) (node (lf 1925227) (lf 12818939916) (lf 1925227) (lf 1925227))) (node (node (lf 10403029131) (lf 3318163) (lf 11140382756) (lf 10403029131)) (node (lf 8781505959233624260750) (lf 112159850332176) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 64327135158341) (lf 7527082325669036064814) (lf 64327135158341) (lf 64327135158341)) (node (lf 7986896947) (lf 105014769516586) (lf 7986896947) (lf 7986896947))) (node (node (lf 10805715081) (lf 107212048072720) (lf 972868785957175334) (lf 10805715081)) (node (lf 100617327796375) (lf 1080959575597105176) (lf 100617327796375) (lf 100617327796375)) (node (lf 1117015867454570696) (lf 7527109351664846848054) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 140754200477912) (lf 1099000917913403462) (lf 140754200477912) (lf 140754200477912))) (node (node (lf 6107144219) (lf 13825761358) (lf 13288128580) (lf 6107144219)) (node (lf 46734412161093) (lf 112160655638556) (lf 46734412161093) (lf 46734412161093)) (node (lf 123709890961569) (lf 981894675970031688) (lf 123709890961569) (lf 123709890961569)) (node (lf 17249018049) (lf 972852292208787464) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 4630618117) (lf 3506497) (lf 9932406804) (lf 4630618117)) (node (lf 1466531) (lf 963883583041880142) (lf 1466531) (lf 1466531)) (node (lf 59928551661581) (lf 113262180548666) (lf 59928551661581) (lf 59928551661581)) (node (lf 1941613) (lf 105013293121556) (lf 1941613) (lf 1941613))) (node (node (lf 9887797105876965343236) (lf 3309929) (lf 129749620326436) (lf 9887797105876965343236)) (node (lf 92487031301390908245950482) (lf 8264952072126085890064) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1761367) (lf 9150485876150976970798) (lf 1761367) (lf 1761367)) (node (lf 66528306159701) (lf 945860937054306354) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 7748434236364146507923) (lf 112161125400600) (lf 11945869362) (lf 7748434236364146507923)) (node (lf 8120705077) (lf 918834384642424856) (lf 8120705077) (lf 8120705077)) (node (lf 121510733373595) (lf 8265069186607118663734) (lf 121510733373595) (lf 121510733373595)) (node (lf 16846332125) (lf 14764728412) (lf 16846332125) (lf 16846332125))) (node (node (lf 51129237020685) (lf 16643981379) (lf 972892974139195460) (lf 51129237020685)) (node (lf 118211393167559) (lf 819740899725983772) (lf 118211393167559) (lf 118211393167559)) (node (lf 1925349) (lf 981897974504915022) (lf 1925349) (lf 1925349)) (node (lf 3293449) (lf 111059801817096) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13355786375) (lf 3490121) (lf 9932603412) (lf 13355786375)) (node (lf 8486322024707295297670) (lf 1080981571400237142) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 131405532717255) (lf 113263120072776) (lf 131405532717255) (lf 131405532717255)) (node (lf 7584211051) (lf 122607492284452) (lf 7584211051) (lf 7584211051))) (node (node (lf 918820095555379332) (lf 3539315) (lf 852004) (lf 918820095555379332)) (node (lf 4094074931) (lf 783712100156669976) (lf 4094074931) (lf 4094074931)) (node (lf 8191327264458147414166) (lf 837768492375031860) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2023543) (lf 129757338239036) (lf 2023543) (lf 2023543))) (node (node (lf 810733704834072708) (lf 13087506460) (lf 8117513246216660074546) (lf 810733704834072708)) (node (lf 138001260109995) (lf 1080969471201902616) (lf 138001260109995) (lf 138001260109995)) (node (lf 53332555767837) (lf 9150666026733141884986) (lf 53332555767837) (lf 53332555767837)) (node (lf 1007735) (lf 1099000918718709842) (lf 1007735) (lf 1007735))) (node (node (lf 990879889489084556) (lf 98966985932852) (lf 115462009143366) (lf 990879889489084556)) (node (lf 40136939708425) (lf 9150512887853136592924) (lf 40136939708425) (lf 40136939708425)) (node (lf 7852597349) (lf 122608834625599) (lf 7852597349) (lf 7852597349)) (node (lf 3326229) (lf 1062924286098735112) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 155655) (lf 3211559) (lf 909804095509397516) (lf 155655)) (node (lf 1564823) (lf 864793393975787578) (lf 8707854105766852788298) (lf 1564823)) (node (lf 58829979639883) (lf 123156980039726) (lf 58829979639883) (lf 58829979639883)) (node (lf 15503777959) (lf 74773770788872) (lf 15503777959) (lf 15503777959))) (node (node (lf 13490004101) (lf 3408215) (lf 7969939277134040809492) (lf 13490004101)) (node (lf 25841409253391) (lf 1116971880478343184) (lf 25841409253391) (lf 25841409253391)) (node (lf 1089990970954113218) (lf 15033172052) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 13577380161132323242088) (lf 134153237332004) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 1187857) (lf 107214597963811) (lf 1062940778772791334) (lf 1187857)) (node (lf 12148162708) (lf 13825064984) (lf 12148162708) (lf 12148162708)) (node (lf 66526426865689) (lf 8265060178308352278580) (lf 66526426865689) (lf 66526426865689)) (node (lf 66528306077785) (lf 1004413780866187334) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 1677910037) (lf 13087703092) (lf 852028) (lf 1677910037)) (node (lf 1564855) (lf 1008923970718318616) (lf 1564855) (lf 1564855)) (node (lf 778319) (lf 8855446067257749012544) (lf 778319) (lf 778319)) (node (lf 8658034801) (lf 801715503818375176) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 1335435) (lf 3211577) (lf 9396092940) (lf 1335435)) (node (lf 12953329821) (lf 981894683016511560) (lf 8117540285406610391122) (lf 12953329821)) (node (lf 8634004080183119200394) (lf 105565330604086) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7181262891) (lf 1004418175020449804) (lf 7181262891) (lf 7181262891))) (node (node (lf 13624270987) (lf 3473761) (lf 972870983906312228) (lf 13624270987)) (node (lf 16174669969) (lf 119856431841296) (lf 16174669969) (lf 16174669969)) (node (lf 64327672078421) (lf 8264952088618760306734) (lf 64327672078421) (lf 64327672078421)) (node (lf 111830139851395719213236274) (lf 12819185706) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 5570207763) (lf 1080971122617221136) (lf 990885382684442666) (lf 5570207763)) (node (lf 855784546461073558) (lf 864790088797028376) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1117015867454570696) (lf 7600923349557583544374) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 8255266875) (lf 1004421477716131914) (lf 8255266875) (lf 8255266875))) (node (node (lf 10537361547) (lf 688195) (lf 1062958370958917700) (lf 10537361547)) (node (lf 46734412128261) (lf 119857237147676) (lf 46734412128261) (lf 46734412128261)) (node (lf 1153045214564941984) (lf 9150548940839411433544) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3162371) (lf 945830694041976840) (lf 3162371) (lf 3162371)))) (node (node (node (lf 9463472261) (lf 3195205) (lf 1098959680723779604) (lf 9463472261)) (node (lf 10773348927598900822020) (lf 1117005970372755534) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 130305886871693) (lf 131953878499386) (lf 130305886871693) (lf 130305886871693)) (node (lf 1639371844329750604) (lf 12819005460) (lf 1639371844329750604) (lf 1639371844329750604))) (node (node (lf 86321394720907) (lf 3195245) (lf 115454224400420) (lf 86321394720907)) (node (lf 133602945179827) (lf 864770298930003984) (lf 133602945179827) (lf 133602945179827)) (node (lf 103367511432038939215052822) (lf 9150593962542034059310) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 13724918087124272185396) (lf 1062954527366152242) (lf 13724918087124272185396) (lf 13724918087124272185396))) (node (node (lf 29139004497941) (lf 113262784528408) (lf 1098976173398392882) (lf 29139004497941)) (node (lf 1405189058732671028) (lf 1080963973643681816) (lf 1405189058732671028) (lf 1405189058732671028)) (node (lf 8191345281055680184474) (lf 1008906378532257846) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 17248919773) (lf 1826920) (lf 17248919773) (lf 17248919773))) (node (node (lf 85837127663781805736280084) (lf 878304193596047406) (lf 1098993765584617540) (lf 85837127663781805736280084)) (node (lf 118210990497927) (lf 864776895999770652) (lf 118210990497927) (lf 118210990497927)) (node (lf 1925351) (lf 1008923970718318676) (lf 1925351) (lf 1925351)) (node (lf 3195149) (lf 120955406614536) (lf 3195149) (lf 3195149)))) (node (node (node (lf 13355901063) (lf 3293515) (lf 9932668948) (lf 13355901063)) (node (lf 58827831894059) (lf 1080983770423492698) (lf 58827831894059) (lf 58827831894059)) (node (lf 1071978770998050958) (lf 123158724870216) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 7449960527) (lf 14965833764) (lf 7449960527) (lf 7449960527))) (node (node (lf 3154255887) (lf 3309941) (lf 990907372917112868) (lf 3154255887)) (node (lf 33538661834789) (lf 864776894657298456) (lf 33538661834789) (lf 33538661834789)) (node (lf 1777753) (lf 7600923348458071916596) (lf 1777753) (lf 1777753)) (node (lf 7986896951) (lf 111063492804676) (lf 7986896951) (lf 7986896951))) (node (node (lf 810733704834072708) (lf 900827138327379996) (lf 557116) (lf 810733704834072708)) (node (lf 1126004372998078618) (lf 1008916274136809496) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 105180088500219139439820828) (lf 8855337980866691924032) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 115457138689183988937637950) (lf 129755190755432) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 270351) (lf 981891933230809140) (lf 129755660517446) (lf 270351)) (node (lf 57730333745221) (lf 1080949679992766492) (lf 57730333745221) (lf 57730333745221)) (node (lf 7315693637) (lf 105012487553032) (lf 7315693637) (lf 7315693637)) (node (lf 3391773) (lf 76969840771084) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 548883) (lf 3162411) (lf 76972793823244) (lf 548883)) (node (lf 1318945) (lf 963877535123947578) (lf 129756465823826) (lf 1318945)) (node (lf 99739700883462732043010058) (lf 102266661453876) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 66527500755017) (lf 860268902083624972) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 2885787659) (lf 3359067) (lf 8117540251321749930004) (lf 2885787659)) (node (lf 11142328850567594819598) (lf 702640712344371216) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 8929206034056095482002) (lf 131955757547606) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1657395039200706664) (lf 1004413778718703654) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 1224996691971784712) (lf 13087408144) (lf 1098969576328691750) (lf 1224996691971784712)) (node (lf 16376045716) (lf 15033171992) (lf 16376045716) (lf 16376045716)) (node (lf 66526426767385) (lf 963869282075836468) (lf 66526426767385) (lf 66526426767385)) (node (lf 8121032793) (lf 945864786217418822) (lf 8121032793) (lf 8121032793))) (node (node (lf 5972893717) (lf 13087752250) (lf 1062964968028782652) (lf 5972893717)) (node (lf 140750441922720) (lf 1117015860944044056) (lf 140750441922720) (lf 140750441922720)) (node (lf 1827023) (lf 918844280784126024) (lf 1827023) (lf 1827023)) (node (lf 8657969217) (lf 1098953083654012936) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 7158066364012550996100) (lf 3506491) (lf 9002956940865608237068) (lf 7158066364012550996100)) (node (lf 15101075617) (lf 112163272949836) (lf 1098993765584797778) (lf 15101075617)) (node (lf 51132458688581) (lf 12214501430) (lf 51132458688581) (lf 51132458688581)) (node (lf 15906726091) (lf 122604942589964) (lf 15906726091) (lf 15906726091))) (node (node (lf 7453250302387237781643) (lf 3162467) (lf 972875381952888868) (lf 7453250302387237781643)) (node (lf 16174817425) (lf 6641611572038928285712) (lf 16174817425) (lf 16174817425)) (node (lf 64327403610133) (lf 8264961095818015064110) (lf 64327403610133) (lf 64327403610133)) (node (lf 16443662515) (lf 122607492366386) (lf 16443662515) (lf 16443662515))) (node (node (lf 10403094675) (lf 1597464) (lf 115460130095146) (lf 10403094675)) (node (lf 9076653868811560468630) (lf 98961684070424) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 67626072629275) (lf 8265006136212335362102) (lf 67626072629275) (lf 67626072629275)) (node (lf 2056411) (lf 1098989372571549770) (lf 2056411) (lf 2056411))) (node (node (lf 14698111123) (lf 14631067738) (lf 990902974870536260) (lf 14698111123)) (node (lf 97926681115943859833552900) (lf 6641611578635998052380) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 942181) (lf 981896874993287244) (lf 942181) (lf 942181)) (node (lf 3285391) (lf 1062924286098440200) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1006706695) (lf 3342661) (lf 9002758786880050085908) (lf 1006706695)) (node (lf 10847144907794593103878) (lf 123156241842260) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 129756131049612) (lf 113262583201856) (lf 129756131049612) (lf 129756131049612)) (node (lf 132507057873101) (lf 105013293416468) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 112709673787525) (lf 3285391) (lf 129749620391972) (lf 112709673787525)) (node (lf 133603213631667) (lf 9150485859658302554128) (lf 133603213631667) (lf 133603213631667)) (node (lf 135804250415303) (lf 7527091336166825705524) (lf 135804250415303) (lf 135804250415303)) (node (lf 16712114419) (lf 12818350140) (lf 16712114419) (lf 16712114419))) (node (node (lf 83417800140907063963435012) (lf 117660831105048) (lf 990889780730953778) (lf 83417800140907063963435012)) (node (lf 33539064487979) (lf 981886979388424216) (lf 33539064487979) (lf 33539064487979)) (node (lf 1810525) (lf 9150666024534118629430) (lf 1810525) (lf 1810525)) (node (lf 140754267570396) (lf 16376127604) (lf 140754267570396) (lf 140754267570396))) (node (node (lf 121506572230797) (lf 107214061338670) (lf 1098997064119550020) (lf 121506572230797)) (node (lf 8486466157489772093634) (lf 7527172387765978988572) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1990891) (lf 1117012562409111636) (lf 1990891) (lf 1990891)) (node (lf 3375377) (lf 7969939270536971042824) (lf 3375377) (lf 3375377)))) (node (node (node (lf 13745036271623) (lf 3440975) (lf 81370840334356) (lf 13745036271623)) (node (lf 10994736874783047434250) (lf 1117024662070427760) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 50033618231379) (lf 13690896460) (lf 50033618231379) (lf 50033618231379)) (node (lf 16175194319) (lf 122609103093796) (lf 16175194319) (lf 16175194319))) (node (node (lf 5301723143) (lf 3449251) (lf 1062968266563715108) (lf 5301723143)) (node (lf 64324987412501) (lf 85767544340504) (lf 64324987412501) (lf 64324987412501)) (node (lf 48934106603545) (lf 8265006135112823734324) (lf 48934106603545) (lf 48934106603545)) (node (lf 16712130775) (lf 778308) (lf 16712130775) (lf 16712130775))) (node (node (lf 1677910023) (lf 107212853379100) (lf 6979878972) (lf 1677910023)) (node (lf 35738222026781) (lf 981896874993221656) (lf 35738222026781) (lf 35738222026781)) (node (lf 123709890977949) (lf 8265060184905422045248) (lf 123709890977949) (lf 123709890977949)) (node (lf 2105567) (lf 76974940848136) (lf 2105567) (lf 2105567))) (node (node (lf 778255) (lf 864791194952532022) (lf 990900776652734534) (lf 778255)) (node (lf 12101460469257547055112) (lf 8855446047466539712540) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 6778560549) (lf 860285394489851912) (lf 6778560549) (lf 6778560549)) (node (lf 3359007) (lf 1062926485121433612) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1204357) (lf 3359023) (lf 8707754992490189996044) (lf 1204357)) (node (lf 6509830173) (lf 918839888039215168) (lf 129756868477016) (lf 6509830173)) (node (lf 120410416455883) (lf 113261777895476) (lf 120410416455883) (lf 120410416455883)) (node (lf 13282160193960349040712) (lf 1004393985764278284) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 2885902347) (lf 3539291) (lf 9003001981259928535060) (lf 2885902347)) (node (lf 11745419407) (lf 100065222246416) (lf 11745419407) (lf 11745419407)) (node (lf 48933972369429) (lf 136354072559706) (lf 48933972369429) (lf 48933972369429)) (node (lf 1990771) (lf 1004418176765280294) (lf 1990771) (lf 1990771))) (node (node (lf 9731956873) (lf 878304191582781456) (lf 11140923430) (lf 9731956873)) (node (lf 3691307031) (lf 819750793317302296) (lf 3691307031) (lf 3691307031)) (node (lf 123709622509769) (lf 8043744285419708792884) (lf 123709622509769) (lf 123709622509769)) (node (lf 1153058410315284696) (lf 990900776048754758) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 1269787) (lf 13422362691) (lf 1062968266563715132) (lf 1269787)) (node (lf 680003) (lf 100066027552796) (lf 680003) (lf 680003)) (node (lf 106390194929471084095537184) (lf 8855355999663247949896) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 2105569) (lf 9002812823478508863496) (lf 2105569) (lf 2105569)))) (node (node (node (lf 2483101701) (lf 3350935) (lf 8707854071681992327180) (lf 2483101701)) (node (lf 352291) (lf 1080976073842098252) (lf 352291) (lf 352291)) (node (lf 51132458688525) (lf 136351656640566) (lf 51132458688525) (lf 51132458688525)) (node (lf 16846250187) (lf 105013292859412) (lf 16846250187) (lf 16846250187))) (node (node (lf 15944059559941) (lf 3309923) (lf 491556) (lf 15944059559941)) (node (lf 63225610018867) (lf 7600869285471334072336) (lf 63225610018867) (lf 63225610018867)) (node (lf 64327135043605) (lf 8855301942174068244526) (lf 64327135043605) (lf 64327135043605)) (node (lf 16846315699) (lf 891817741525762098) (lf 16846315699) (lf 16846315699))) (node (node (lf 14161207443) (lf 107214866432024) (lf 129753781469226) (lf 14161207443)) (node (lf 4362526745) (lf 1080962874132037656) (lf 4362526745) (lf 4362526745)) (node (lf 121510733439179) (lf 8265042165009354391606) (lf 121510733439179) (lf 121510733439179)) (node (lf 16846250203) (lf 14966997074) (lf 16846250203) (lf 16846250203))) (node (node (lf 8043618171440365453450) (lf 15033983072) (lf 14764703812) (lf 8043618171440365453450)) (node (lf 98530627489893313900199942) (lf 810733700471226396) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 843811) (lf 8265123241897275113548) (lf 843811) (lf 843811)) (node (lf 3482023) (lf 7969885227341442498568) (lf 3482023) (lf 3482023)))) (node (node (node (lf 4765048839) (lf 3293511) (lf 97866467393556) (lf 4765048839)) (node (lf 15503581351) (lf 136352529055828) (lf 15503581351) (lf 15503581351)) (node (lf 1695823) (lf 123158187999296) (lf 1695823) (lf 1695823)) (node (lf 16175177933) (lf 122606686879780) (lf 16175177933) (lf 16175177933))) (node (node (lf 7526974222789667537028) (lf 3482023) (lf 1062960569982205988) (lf 7526974222789667537028)) (node (lf 8929043885775664726162) (lf 981863889644453904) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 118211661586583) (lf 8264961099116549947444) (lf 118211661586583) (lf 118211661586583)) (node (lf 16712114357) (lf 778300) (lf 16712114357) (lf 16712114357))) (node (node (lf 83418980840616371454885892) (lf 136352529055768) (lf 118759201898546) (lf 83418980840616371454885892)) (node (lf 67624059232299) (lf 927847081589604376) (lf 67624059232299) (lf 67624059232299)) (node (lf 51133398294605) (lf 9150503897146556252218) (lf 51133398294605) (lf 51133398294605)) (node (lf 1056891) (lf 1004423677276291154) (lf 1056891) (lf 1056891))) (node (node (lf 121506572181645) (lf 1080971124630487086) (lf 129749620686916) (lf 121506572181645)) (node (lf 8486466157489704943750) (lf 8043699236229295472668) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1990819) (lf 8855446081551400173658) (lf 1990819) (lf 1990819)) (node (lf 3490065) (lf 8117540244724680163336) (lf 3490065) (lf 3490065)))) (node (node (node (lf 9740205138888510980100) (lf 3162451) (lf 111060607123476) (lf 9740205138888510980100)) (node (lf 129204361715851) (lf 810727101253746704) (lf 129204361715851) (lf 129204361715851)) (node (lf 63228026183699) (lf 131955086458956) (lf 63228026183699) (lf 63228026183699)) (node (lf 16040911055) (lf 115461539381284) (lf 16040911055) (lf 16040911055))) (node (node (lf 11745239183) (lf 3359103) (lf 93469628776486) (lf 11745239183)) (node (lf 3557072917) (lf 1116978477548142616) (lf 3557072917) (lf 3557072917)) (node (lf 66526426882121) (lf 7600959377255090946100) (lf 66526426882121) (lf 66526426882121)) (node (lf 16577781975) (lf 122610042732612) (lf 16577781975) (lf 16577781975))) (node (node (lf 5838921751) (lf 1008913529384468508) (lf 972886377069330492) (lf 5838921751)) (node (lf 1423172670715281460) (lf 1008919572671741976) (lf 1423172670715281460) (lf 1423172670715281460)) (node (lf 15101305037) (lf 8855365002464456196160) (lf 15101305037) (lf 15101305037)) (node (lf 2056415) (lf 666607516205088776) (lf 2056415) (lf 2056415))) (node (node (lf 1319055) (lf 927848737836482614) (lf 120959835799626) (lf 1319055)) (node (lf 118760746303624) (lf 100067235512366) (lf 118760746303624) (lf 118760746303624)) (node (lf 7047274567) (lf 1004411577682149384) (lf 7047274567) (lf 7047274567)) (node (lf 3522847) (lf 801717703512834060) (lf 3522847) (lf 3522847)))))) (node (node (node (node (node (lf 286725) (lf 3309861) (lf 972854491232043020) (lf 286725)) (node (lf 1564827) (lf 1080971125167358006) (lf 8117513259410799607882) (lf 1564827)) (node (lf 1663051) (lf 113261375242286) (lf 1663051) (lf 1663051)) (node (lf 16040911015) (lf 945860934235734024) (lf 16040911015) (lf 16040911015))) (node (node (lf 110510650499207) (lf 3391829) (lf 9932963860) (lf 110510650499207)) (node (lf 1053944578863022218) (lf 79170474541072) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 133605361377491) (lf 136353267253326) (lf 133605361377491) (lf 133605361377491)) (node (lf 62129856946281) (lf 12818645028) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 13892706439) (lf 3506559) (lf 945847186716327974) (lf 13892706439)) (node (lf 64325524299797) (lf 12885426200) (lf 64325524299797) (lf 64325524299797)) (node (lf 53332287332377) (lf 918833285667848244) (lf 53332287332377) (lf 53332287332377)) (node (lf 8121147509) (lf 134155384815684) (lf 8121147509) (lf 8121147509))) (node (node (lf 14429905047) (lf 12080021539) (lf 14093533244) (lf 14429905047)) (node (lf 516143) (lf 123151745450008) (lf 516143) (lf 516143)) (node (lf 794719) (lf 8265105220901695832128) (lf 794719) (lf 794719)) (node (lf 1958111) (lf 666607518621007880) (lf 1958111) (lf 1958111)))) (node (node (node (lf 1335431) (lf 3195187) (lf 115458116829196) (lf 1335431)) (node (lf 6509830161) (lf 927851487487967304) (lf 15838576744) (lf 6509830161)) (node (lf 129206509461643) (lf 131953475846196) (lf 129206509461643) (lf 129206509461643)) (node (lf 8255283307) (lf 9396019212) (lf 8255283307) (lf 8255283307))) (node (node (lf 11476770955) (lf 3375457) (lf 972868784883023908) (lf 11476770955)) (node (lf 1581231) (lf 113259361976336) (lf 1581231) (lf 1581231)) (node (lf 46734814781461) (lf 7600869301964008489006) (lf 46734814781461) (lf 46734814781461)) (node (lf 8255332435) (lf 122606955561002) (lf 8255332435) (lf 8255332435))) (node (node (lf 720655664502898824) (lf 963877532305375248) (lf 97867943788586) (lf 720655664502898824)) (node (lf 135801968418983) (lf 1116988373152940056) (lf 135801968418983) (lf 135801968418983)) (node (lf 123159866687688) (lf 8264979114614571089974) (lf 123159866687688) (lf 123159866687688)) (node (lf 140754200461528) (lf 13556768842) (lf 140754200461528) (lf 140754200461528))) (node (node (lf 3959644179) (lf 13826023502) (lf 972886377069330500) (lf 3959644179)) (node (lf 55531042054213) (lf 113260167282716) (lf 55531042054213) (lf 55531042054213)) (node (lf 1153045214564942040) (lf 1008916274136907848) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 17248952545) (lf 74773770502152) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 2483200005) (lf 3522881) (lf 945837291111481364) (lf 2483200005)) (node (lf 1315079680977813508) (lf 981897981551394894) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 59929625468941) (lf 12482936890) (lf 59929625468941) (lf 59929625468941)) (node (lf 62129722712141) (lf 81370236354580) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 9887797112474236461066) (lf 3342697) (lf 134148203708452) (lf 9887797112474236461066)) (node (lf 92487031319405306755432466) (lf 8855247882485865283600) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 48934106587207) (lf 7896134300734210031662) (lf 48934106587207) (lf 48934106587207)) (node (lf 66528305913909) (lf 990896933328093234) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1220629) (lf 112163272884248) (lf 945853783786094642) (lf 1220629)) (node (lf 8120606745) (lf 927841584031383576) (lf 8120606745) (lf 8120606745)) (node (lf 138003407855819) (lf 9150512902146787754038) (lf 138003407855819) (lf 138003407855819)) (node (lf 16846266589) (lf 14967079004) (lf 16846266589) (lf 16846266589))) (node (node (lf 51131384569877) (lf 16644595832) (lf 990907372917112900) (lf 51131384569877)) (node (lf 127007486189767) (lf 9150404801462079504412) (lf 127007486189767) (lf 127007486189767)) (node (lf 1990885) (lf 8855419053356566134862) (lf 1990885) (lf 1990885)) (node (lf 3326217) (lf 7969903241739952013320) (lf 3326217) (lf 3326217)))) (node (node (node (lf 11208351879) (lf 3162443) (lf 972858889278554132) (lf 11208351879)) (node (lf 1368201) (lf 1117010368419266646) (lf 1368201) (lf 1368201)) (node (lf 113813078204559) (lf 13422461000) (lf 113813078204559) (lf 113813078204559)) (node (lf 7584211047) (lf 12818284580) (lf 7584211047) (lf 7584211047))) (node (node (lf 1171471) (lf 3178869) (lf 15838576676) (lf 1171471)) (node (lf 3557187621) (lf 810733698323546136) (lf 3557187621) (lf 3557187621)) (node (lf 9076798002144061571222) (lf 8043618184630142189620) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8121147479) (lf 134155384815676) (lf 8121147479) (lf 8121147479))) (node (node (lf 85771907383428) (lf 878297595318222876) (lf 8117540267814424346674) (lf 85771907383428)) (node (lf 138001260109979) (lf 1116998268757737496) (lf 138001260109979) (lf 138001260109979)) (node (lf 53332555702301) (lf 7527172407557188288576) (lf 53332555702301) (lf 53332555702301)) (node (lf 1007727) (lf 1062972122102333528) (lf 1007727) (lf 1007727))) (node (node (lf 990878240020267148) (lf 107214463991860) (lf 118760544075846) (lf 990878240020267148)) (node (lf 57730333745223) (lf 963856087936303132) (lf 57730333745223) (lf 57730333745223)) (node (lf 7047258181) (lf 860264503768612872) (lf 7047258181) (lf 7047258181)) (node (lf 3375385) (lf 7453151215494289850380) (lf 3375385) (lf 3375385))))) (node (node (node (node (lf 286727) (lf 3227943) (lf 9395798028) (lf 286727)) (node (lf 1826967) (lf 900827140340645946) (lf 118761349382226) (lf 1826967)) (node (lf 50033081278475) (lf 131953073193006) (lf 50033081278475) (lf 50033081278475)) (node (lf 1108016365720617126) (lf 1062954524547579912) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 13490069641) (lf 3424599) (lf 8117513229723985657876) (lf 13490069641)) (node (lf 61026049810471) (lf 85771570872336) (lf 61026049810471) (lf 61026049810471)) (node (lf 981902380672499858) (lf 16107044948) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 1657386792662171752) (lf 134155384815652) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 9346855575561) (lf 107212047581200) (lf 11140628518) (lf 9346855575561)) (node (lf 16376045746) (lf 688152) (lf 16376045746) (lf 16376045746)) (node (lf 66526963769417) (lf 8855355988668131672116) (lf 66526963769417) (lf 66526963769417)) (node (lf 8121131113) (lf 13289119814) (lf 8121131113) (lf 8121131113))) (node (node (lf 1677910025) (lf 12215148598) (lf 15838576700) (lf 1677910025)) (node (lf 1564847) (lf 1117010363385823256) (lf 1564847) (lf 1564847)) (node (lf 1843423) (lf 9150593972437638709312) (lf 1843423) (lf 1843423)) (node (lf 8658034785) (lf 9127100424) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 1597579) (lf 3277113) (lf 129751768203276) (lf 1597579)) (node (lf 15100813469) (lf 1008916280780783688) (lf 9002984000946279481426) (lf 15100813469)) (node (lf 8634058123378647646346) (lf 109963377180726) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 109412288176133265261412394) (lf 1004421473555382284) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 11476885643) (lf 3490145) (lf 97860561813540) (lf 11476885643)) (node (lf 1581201) (lf 123154966773776) (lf 1581201) (lf 1581201)) (node (lf 51133264076821) (lf 7084369475098456277038) (lf 51133264076821) (lf 51133264076821)) (node (lf 16577896691) (lf 11409285162) (lf 16577896691) (lf 16577896691))) (node (node (lf 5570256915) (lf 1116999919636250640) (lf 108863060230186) (lf 5570256915)) (node (lf 1107989974220161190) (lf 900818886352863256) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 136354476007624) (lf 864791189650931766) (lf 136354476007624) (lf 136354476007624)) (node (lf 8255135803) (lf 111063493050442) (lf 8255135803) (lf 8255135803))) (node (node (lf 12550643867) (lf 1597524) (lf 13556596804) (lf 12550643867)) (node (lf 97926681115943860034904130) (lf 123155772080156) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1153045214564909216) (lf 9150593976835685220424) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3187075) (lf 972852292208853000) (lf 3187075) (lf 3187075)))) (node (node (node (lf 10000343173) (lf 3227973) (lf 747678906567671828) (lf 10000343173)) (node (lf 10773348927598900822020) (lf 117660831105108) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 130306960629901) (lf 136351925076026) (lf 130306960629901) (lf 130306960629901)) (node (lf 1639370194860933196) (lf 9932890132) (lf 1639370194860933196) (lf 1639370194860933196))) (node (node (lf 112709673787531) (lf 3244397) (lf 118753161936932) (lf 112709673787531)) (node (lf 102816485367955) (lf 8265006115321614434320) (lf 102816485367955) (lf 102816485367955)) (node (lf 119311441748167) (lf 6863008549512073887796) (lf 119311441748167) (lf 119311441748167)) (node (lf 112434528969722038816768052) (lf 1062972119552196658) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 46731190542357) (lf 10939432984) (lf 11945934898) (lf 46731190542357)) (node (lf 1405189058061565976) (lf 1116992771199516696) (lf 1405189058061565976) (lf 1405189058061565976)) (node (lf 9224371956933029675162) (lf 1116992771199762486) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16443613405) (lf 15839256684) (lf 16443613405) (lf 16443613405))) (node (node (lf 85837127663781805736280076) (lf 900827139535339566) (lf 990910671452045380) (lf 85837127663781805736280076)) (node (lf 127008023109831) (lf 8043645193033766928412) (lf 127008023109831) (lf 127008023109831)) (node (lf 1990887) (lf 1117010363385823316) (lf 1990887) (lf 1990887)) (node (lf 3244301) (lf 9127657480) (lf 3244301) (lf 3244301)))) (node (node (node (lf 13356032135) (lf 3342667) (lf 945837291111743508) (lf 13356032135)) (node (lf 58827831861259) (lf 1117012567442522202) (lf 58827831861259) (lf 58827831861259)) (node (lf 1071978770998018190) (lf 131954818023496) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 7449731119) (lf 108864469516324) (lf 7449731119) (lf 7449731119))) (node (node (lf 5301739535) (lf 3342709) (lf 1098993765584617508) (lf 5301739535)) (node (lf 33538661834773) (lf 900805692213133336) (lf 33538661834773) (lf 33538661834773)) (node (lf 53332287348821) (lf 864790090139303988) (lf 53332287348821) (lf 53332287348821)) (node (lf 7986667575) (lf 122609103093828) (lf 7986667575) (lf 7986667575))) (node (node (lf 98966516703364) (lf 918841536836894748) (lf 115454224400444) (lf 98966516703364)) (node (lf 1126004372998013082) (lf 1117002666804314136) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 12839352759550854397980) (lf 9150485886046581620800) (lf 12839352759550854397980) (lf 12839352759550854397980)) (node (lf 2105595) (lf 1099008064269221996) (lf 2105595) (lf 2105595))) (node (node (lf 778273) (lf 1008913530995081268) (lf 134153707094086) (lf 778273)) (node (lf 48933166948361) (lf 1116978477548601372) (lf 48933166948361) (lf 48933166948361)) (node (lf 7315693605) (lf 747672311309844488) (lf 7315693605) (lf 7315693605)) (node (lf 3473693) (lf 76970377641996) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195179) (lf 1062926485121695756) (lf 77978150488493595035746308)) (node (lf 2214830105) (lf 981886984287633466) (lf 134154512400466) (lf 2214830105)) (node (lf 99740291179273090748661770) (lf 105565196386356) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 66528037642341) (lf 1004384090159480844) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 5033271307) (lf 3391835) (lf 8707836061681529323540) (lf 5033271307)) (node (lf 11745452199) (lf 8264843985735028801552) (lf 11745452199) (lf 11745452199)) (node (lf 51133264076883) (lf 136353804124246) (lf 51133264076883) (lf 51133264076883)) (node (lf 16175194349) (lf 12819152934) (lf 16175194349) (lf 16175194349))) (node (node (lf 1224996691971768328) (lf 878297594512916496) (lf 108862791794726) (lf 1224996691971768328)) (node (lf 1499191) (lf 16107044888) (lf 1499191) (lf 1499191)) (node (lf 103972048137830297584173128) (lf 981883680853753908) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 113643749955258445950943320) (lf 1004418178912763974) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 2214797321) (lf 12886237248) (lf 1098993765584617532) (lf 2214797321)) (node (lf 565315) (lf 1117024657037197336) (lf 565315) (lf 565315)) (node (lf 1843297) (lf 7896125307828606435400) (lf 1843297) (lf 1843297)) (node (lf 8657838145) (lf 7748380183268449107976) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 1089541) (lf 3178813) (lf 8117540246923703418892) (lf 1089541)) (node (lf 1008911880453062800) (lf 963882483530252364) (lf 990910672257384536) (lf 1008911880453062800)) (node (lf 59928551710789) (lf 119858981978166) (lf 59928551710789) (lf 59928551710789)) (node (lf 15906726059) (lf 1062972117002059788) (lf 15906726059) (lf 15906726059))) (node (node (lf 1155085) (lf 3195235) (lf 1098976173398310948) (lf 1155085)) (node (lf 131954281660560) (lf 7084360451406527102992) (lf 131954281660560) (lf 131954281660560)) (node (lf 64327672045637) (lf 9150404811357684154414) (lf 64327672045637) (lf 64327672045637)) (node (lf 16577880275) (lf 105015306387506) (lf 16577880275) (lf 16577880275))) (node (node (lf 12013707411) (lf 107214061027352) (lf 118758665027626) (lf 12013707411)) (node (lf 4362526773) (lf 963869282075574296) (lf 4362526773) (lf 4362526773)) (node (lf 104575551798932480008470554) (lf 8855301946572114755638) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 2056379) (lf 1099000918181838922) (lf 2056379) (lf 2056379))) (node (node (lf 12550627467) (lf 14631329882) (lf 1062960569982206020) (lf 12550627467)) (node (lf 1630279) (lf 6715425576528734748700) (lf 1630279) (lf 1630279)) (node (lf 876647) (lf 1008918473160163404) (lf 876647) (lf 876647)) (node (lf 3293443) (lf 1098953083654275080) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1543577607) (lf 3162439) (lf 93468420816916) (lf 1543577607)) (node (lf 10847144912192639614982) (lf 123158389325908) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1062970472097464460) (lf 12885590080) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 15906726093) (lf 81370840555540) (lf 15906726093) (lf 15906726093))) (node (node (lf 112710479126669) (lf 3375473) (lf 134148203773988) (lf 112710479126669)) (node (lf 133602945163411) (lf 9150503874056812068880) (lf 133602945163411) (lf 133602945163411)) (node (lf 119311441649815) (lf 819754093865517108) (lf 119311441649815) (lf 119311441649815)) (node (lf 136905641320629) (lf 108864469516348) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 83418980732527781374738436) (lf 119859854393368) (lf 1062947375842623538) (lf 83418980732527781374738436)) (node (lf 33539064487963) (lf 1008908577555300376) (lf 33539064487963) (lf 33539064487963)) (node (lf 53332555817045) (lf 864793388674187322) (lf 53332555817045) (lf 53332555817045)) (node (lf 140754267504860) (lf 16375513183) (lf 140754267504860) (lf 140754267504860))) (node (node (lf 88521223348365) (lf 963877534318641198) (lf 120953259130948) (lf 88521223348365)) (node (lf 7896134315035445444742) (lf 900805693018800156) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1925315) (lf 1080987063388209236) (lf 1925315) (lf 1925315)) (node (lf 3408145) (lf 8117513223126915891208) (lf 3408145) (lf 3408145)))) (node (node (node (lf 13745036271621) (lf 3457359) (lf 1098959680724041748) (lf 13745036271621)) (node (lf 10994736881380117200906) (lf 702640708586242064) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 63227757764691) (lf 117661435084876) (lf 63227757764691) (lf 63227757764691)) (node (lf 16175194287) (lf 1564708) (lf 16175194287) (lf 16175194287))) (node (node (lf 5301985295) (lf 3187075) (lf 1098997064119549988) (lf 5301985295)) (node (lf 4094074917) (lf 981870486713761816) (lf 4094074917) (lf 4094074917)) (node (lf 53332287348809) (lf 8855301945472603127860) (lf 53332287348809) (lf 53332287348809)) (node (lf 16712130743) (lf 1826884) (lf 16712130743) (lf 16712130743))) (node (node (lf 3691192343) (lf 963877533110681628) (lf 129749620391996) (lf 3691192343)) (node (lf 33539064504349) (lf 1008918473160097816) (lf 33539064504349) (lf 33539064504349)) (node (lf 14832853197) (lf 9150503900445091135552) (lf 14832853197) (lf 14832853197)) (node (lf 2105535) (lf 8707493781512778776584) (lf 2105535) (lf 2105535))) (node (node (lf 86441664369572614215221262) (lf 878307492667850806) (lf 1062958370959196230) (lf 86441664369572614215221262)) (node (lf 12101532535098123534344) (lf 9150593952646429409308) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 16443613413) (lf 801715506838388744) (lf 16443613413) (lf 16443613413)) (node (lf 3408159) (lf 747674507984289804) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1335429) (lf 3457327) (lf 111060070252556) (lf 1335429)) (node (lf 2214797329) (lf 1116998271643877440) (lf 134154915053656) (lf 2214797329)) (node (lf 129206509478091) (lf 12080283700) (lf 129206509478091) (lf 129206509478091)) (node (lf 13282196222757368004680) (lf 122604942295052) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 5033517067) (lf 3178845) (lf 1062930883168501780) (lf 5033517067)) (node (lf 16040452263) (lf 102264245534736) (lf 16040452263) (lf 16040452263)) (node (lf 51132995625029) (lf 131956428636256) (lf 51132995625029) (lf 51132995625029)) (node (lf 7852679251) (lf 1004421475300212774) (lf 7852679251) (lf 7852679251))) (node (node (lf 88520417976457) (lf 900827137522073616) (lf 129753513033766) (lf 88520417976457)) (node (lf 7986405415) (lf 864786790262095896) (lf 7986405415) (lf 7986405415)) (node (lf 136904298930391) (lf 8265123228703135580212) (lf 136904298930391) (lf 136904298930391)) (node (lf 140754200477940) (lf 108864469794886) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 1946378259) (lf 13423370312) (lf 1098997064119550012) (lf 1946378259)) (node (lf 1630403) (lf 102265050841116) (lf 1630403) (lf 1630403)) (node (lf 12987084341976450695200) (lf 9150503904843137646664) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2105537) (lf 74771354583048) (lf 2105537) (lf 2105537)))) (node (node (node (lf 4630585349) (lf 3375425) (lf 1062926485121990668) (lf 4630585349)) (node (lf 417827) (lf 1117004868713644108) (lf 417827) (lf 417827)) (node (lf 59928551710733) (lf 105565599039546) (lf 59928551710733) (lf 59928551710733)) (node (lf 16846250155) (lf 122605478903828) (lf 16846250155) (lf 16846250155))) (node (node (lf 42333143965709) (lf 3342691) (lf 115454224334884) (lf 42333143965709)) (node (lf 63225878454323) (lf 810727103401459728) (lf 63225878454323) (lf 63225878454323)) (node (lf 102762089264516544363790356) (lf 9150449847353957941294) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16309182643) (lf 891810589130145842) (lf 16309182643) (lf 16309182643))) (node (node (lf 12013756563) (lf 105564055535640) (lf 8117513241818613563434) (lf 12013756563)) (node (lf 8120705079) (lf 1116991671687872536) (lf 8120705079) (lf 8120705079)) (node (lf 138003542139091) (lf 9150485880549023481910) (lf 138003542139091) (lf 138003542139091)) (node (lf 16846250171) (lf 14497079384) (lf 16846250171) (lf 16846250171))) (node (node (lf 1286173) (lf 16107462768) (lf 852036) (lf 1286173)) (node (lf 98531217785703672605851654) (lf 8264952078723155656732) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 942187) (lf 9150566957436944203852) (lf 942187) (lf 942187)) (node (lf 3383707) (lf 8117459179931387346952) (lf 3383707) (lf 3383707)))) (node (node (node (lf 9597689991) (lf 3342663) (lf 7748434233061047418900) (lf 9597689991)) (node (lf 12282290311) (lf 981902377450422358) (lf 12282290311) (lf 12282290311)) (node (lf 12322920488879339946054) (lf 131954281152576) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 15906676941) (lf 105014769303588) (lf 15906676941) (lf 15906676941))) (node (node (lf 918813498284261508) (lf 3506545) (lf 14093533220) (lf 918813498284261508)) (node (lf 8929061900174174208146) (lf 1008885487811330064) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 135804116164759) (lf 8855256909476329340980) (lf 135804116164759) (lf 135804116164759)) (node (lf 136905641205941) (lf 122609640030268) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 83418980840616371656237060) (lf 10469269532) (lf 11946229810) (lf 83418980840616371656237060)) (node (lf 67623924949035) (lf 105558753935384) (lf 67623924949035) (lf 67623924949035)) (node (lf 51133398294557) (lf 1008908577555513402) (lf 51133398294557) (lf 51133398294557)) (node (lf 1056887) (lf 1062964973599031378) (lf 1056887) (lf 1056887))) (node (node (lf 720662262378037388) (lf 900827139937992756) (lf 134148204068932) (lf 720662262378037388)) (node (lf 1646665) (lf 8265060165114212745244) (lf 1646665) (lf 1646665)) (node (lf 8929278100447367282850) (lf 9150666044325327929434) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3522833) (lf 972852293282758664) (lf 3522833) (lf 3522833)))) (node (node (node (lf 9740205143286557491204) (lf 3195219) (lf 7969903248337021779988) (lf 9740205143286557491204)) (node (lf 129205167022219) (lf 819734300642705424) (lf 129205167022219) (lf 129205167022219)) (node (lf 102158438020456222141603906) (lf 136353133035596) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16040911023) (lf 122609640030244) (lf 16040911023) (lf 16040911023))) (node (node (lf 13892722831) (lf 3383707) (lf 801731997163995174) (lf 13892722831)) (node (lf 7852171301) (lf 11677319192) (lf 7852171301) (lf 7852171301)) (node (lf 48934106505241) (lf 900818887158333492) (lf 48934106505241) (lf 48934106505241)) (node (lf 16577781943) (lf 120952655151172) (lf 16577781943) (lf 16577781943))) (node (node (lf 12282159251) (lf 1080971123422527516) (lf 108858631045180) (lf 12282159251)) (node (lf 1423171021246464028) (lf 1080977167783411736) (lf 1423171021246464028) (lf 1423171021246464028)) (node (lf 123709890863261) (lf 9150512907644345892928) (lf 123709890863261) (lf 123709890863261)) (node (lf 2056383) (lf 7305577260705321746440) (lf 2056383) (lf 2056383))) (node (node (lf 1564833) (lf 107214598209590) (lf 13556842570) (lf 1564833)) (node (lf 13490503816) (lf 102266258800686) (lf 13490503816) (lf 13490503816)) (node (lf 7047274535) (lf 909832137216704520) (lf 7047274535) (lf 7047274535)) (node (lf 3178789) (lf 97865930522636) (lf 3178789) (lf 3178789)))))))
set_option maxRecDepth 524288 in
private def p36977 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x313e6278bb2a0ab415489184a72229396e72d8f65094e3c1a834d069232e129c8bc44918286124299fc5870f2e167495f8392a67b069423a8536989f31841ba8c4ea677014493e436d87160db299cc13909254cde2c9858f0a514cd6170803504f206dc1b753338b22164c24653318c16181c3c542c5847e0b1264ecc9708ea3272997c3a3027212427eec73706d93f567ea8fd7093a3f727eac4af09463f52876d0ed208e127c82550ed8972129c876529f8c5608f494f52b78f364ada996c79f07294cae1d18490a65317f402d861f00fe49c646287c5914a1f12925c7850f06492a40ed27110394c9e0768294a64b08ac2c1932086df0e2c1b7532387161cdc1b75321835e079298fc64101660a1a81ec5e70c3d09c611e809504e1409633f867b0bbd408e11e809504ed16be3d385aea027404c8e883eb234d404e1f883e523e136ae28a8daa99f3140427d84ff1b5d33866708cf9202610dc81e4cf999c233e421a9016a01b0fc42f383b299f310ec670d025204611048064b3f96822cfc67c8cd10692338267cc33d068233e259fcb41167e2ca419f8b2ca63b1de43b7872490db0e6c316886d262d476621e843923b14c6e0229314a6330e2c35886b506d54c5e11e809f04ed4c562f683b490a7229442947e3914a1f8a989c8550fcb20f43f2531182a60732987c5050b3911b62c780ff08d922e61c487ab046a0e5240cc7ab0b591f6e3cf87568ddb089c3c985870cd60e1c0768353114e22b447f88dd0fea207447e87db11b64c3414a8113022a1a44349826b0bfe016404a80390c56178c13b881b1032229447887b71172203c00b85c104ae05ec37681f70eda0674394836ea61b19ac1c380ed05254c2e2c387930b3d4c262f5864ea60f17bc315823d012a4a7413a9305a4d61ffa981d2db0f321e2a980c39f0b2a164c1ee52fb8f564bea97fc2a5015a042421652fd813e09d2412c8f710494bee2c782350b5d4be607f8126a5ef1b542ef52f5828612523e0c7c110994bce27784fb16e14bc601f83b085af00d492a82d706614bbe8dd844520514bb6054842aa5d706c40d6842a891312246e252e98b26495c01a81ab04254b9e47f881ca5cb07fc1088126a5c7161c2cf81cb25c322a43f6c8fb0fd94b7e3c985870cd2118c34992dda4e221c296dc7330e62177a96cc55b18f1039631c868281c3038400d80e4a5af02a421652d5a5a6470496491aea5a74b4c21c8437205d4b4e9008445203d4b467d58fd1086e3f12967c1f102254b3639a857b0ead4b2e0d2853aa59310fc21b900ea4eb16540849274a58f02a421752c59f563f442228f74a5874b0c8e08443205d4b0e2208447201d4b068159223088a46f295fc845115f22c445752bd80a2202c01a52bb8e5e06a41b052b987161cfc95bc6710f154ad635f814305b907a635785df0de61b8a0f3c1e703f207a294fc5c1253e193a959c2f5097a04ac0ae424d8bd20932958c60300ba0f02957c24b255b01f4955c8010f8323e43e052a984721ffc42588c1049a0ecc363861e8e4f1cdc3c547238e4e1dc439152a783ba038a952c8cf10054a8e223864ea5431ebc425529f919623dc45a529d8472010c127529b8c52192a94cc04d0242037a94bc62b0c954a561d8864f2527213c467c8f1119d4a4618286d08f73214c3dc928f900e092a3dac7b511d61b42946c701030e0cc2433c86711ee212a945c1dd02cd4a262f88049097a0ed2943c4a9025a0572942c5f30612093a941c701030e139a940c21d03ee16743fa88ff114d1f8640288d50fc149fe43388f70f9505be39a854e82d305bc00e8168a4fb029c06d52798b1e16ba328c3a124f1193632885b30c9949ee314843b0c9d49e632080b3085949de0538297050949b60b2802b1016048c06d480b826a04cc10944e189c21c0a003c5ff000e187c936880aa4eb1a04236526383ba1d623adc5950d0211c23acc7590ede1d6a927c2450616493a409c59508d91eee3dd881290bb229442e4815a4c62052939c76d0d2623f4938c8ff11ad49be47b886690af1c3c30f47af8f5e215a003c007000217fc12a526d91ee2302854c62b0c5242a2935c8f7102949a6015816c91071ed4441400980120004933c5fd077d230e30f87b38f66230a364c61f0b721b2242cc7b310b121b620b886d10354996327886724c723dc465480d91f22032930c13702d921b63dc886ca4bf203447c8816a4bb23dc4054829905223c440c525b915a496646e87daa4af06040c28034a4ab060c0bf80349a731cd40d8854e8f7f03b408a439387020e4a3dec66b0f26162407682270b3e229c45687bf0f7a22543ed88db0a76044c21f8690969f0214045803496832d3c69c834706762d0269ccb4f1a720ce45b34b4f868a0cdc1a18b4ea4a7141c28284ef171d312692983731892312c2ab8c46a4a7315c62d855718b949462208fcca49f04dc35a82dc9b8307ec10181e49b772de46e084fb1b7549360d681b1085d45ae222916aa497074c0ec8212a493090401485d104c949160fe820503c93ef61f183f107da3ef2125c2390495431e12085cf05aa099285bd0b7218d45368a682e505ee42ca8a6d14505ce42f2863d245218e0b9c8a650b785f60b9417b90b6a48f11d451b524585d60bfc85752438a6628e2920c06700d6084a91fc05102d948f624c84ab211d) (ReplayFast.packedGroup 6 0x496408a538791b61a4a9c2c0a901c54b860e792e10b3d4e0e39a8550a70319a41dc846291c3211c470537fa6ee16829bec3b907ed4dee23a8538a6f3167c9bbc8af11bd4dd697b8114a69b21c43ea53478cde0a523f7d2590fdd4d0e4418850a68310e4865533da6e64cd692d8114a653214c3fc53279176229a98dc7b7114d4c5602f806104254c3e00b87f8a5ff07dc45f52fd82261a4497bc7df11c1170646a85c0a5e319d434d52e381de0452965c1430d7e0b7a960c019004a05b2376c38b0dd94ade1229334a55317c4954526d80a249b216bc38d05ad4ace2fb92f6a503161c9405295872e4a52364c5e50d911ef62ac87bc83d71b9c0f552af8a0a4d1a951c3eb26514a4610e92e2a50b0e8497f5277807a4aba933d111268147662c4933ca01b1e3c98749098be64a42483c5eb2545241696192c0920716249a64901887e476247fc445263523f601f900c91f71ccc95b486d813e21b247cc241268523de1c393269033163c40c48f5872e4c52478c39725e123ae31692fc91cb162496548dd8732499a458c0472509093611c824c914b0124959489b848649da160c23f0581091e11c824685270e1c1494273847a09ca13bc23d04ed09d611e827488370e6c20d4849844a1efa2cfc5870b3d0eee1cc83ba87830e641e042578476095a129c23b04a5095611d8254852b0e1c14a4291870e0a4220bc39b082d092611c8248849f08e412742c7847e0b1a161c23f05850ec61cb83b0875f0e5c1d743b5872e0ed21dec39907790efe1cc83be87870e641e1447f873a11fa242c39d090912061ce84808a6f162429b453b8b1214ea230c58d08c11f2642487c88143212405048479092211a411c84910451f7e42487de83ef22c40fb47f191621fc243cc8b110f12196458889a8fbb22c43ee483d91622192404c83d10111f4e41e87d28f8f20f43e34017914a005a3e8c8a50fa12216452888491b7237446d487791ba21da431c8dd10c5207e46e881e916f23d445b488991ea2222447c8f5111d218647a8860912f23ec44b488791f6221a419c8fb106522ee47f88ba8f6f23fc3db489591fe2252445c8ff111521c647f8870906323fc41848d591aa23aa451c8d51145224e46a88929077235441d482f91aa20ba450c8f1114121a64788868907323c441c47cf91e21f3a448c8f9112120b647c882c8ffb23dc3fe47ad91ee1eb243ec8f710f91db6482876c91c724243b648c992021db245fc9070ed922f6481876c917723f43b646ad91ca1ab245bc8e30d5918be464862e8b8322ec2e048b5916e17023fec8b50b811fee45f85c08ff322f42e041f78ff607da3fac7f903ed1f263fe81f68f6f1fd40fb40a18f92028200bc7b7002d1ec63d880168f5b1eb400b436187060d8229cc5890a71132e2c584ca8993162c26444cd8b16133222fc58d08bd118e2c68462882b0e6c20a441987361062209c39b0825120e1ce84828b3b161c2ce45998b0e16622cdc5870b3548f6259923ca6d3090c9b453638b224d8a9adc22926b543b61c590ec82df16440b745af8b1e16ba996c38926593f761c58fdca64b035c992533987464ce29b9c22726154c5e3169316a5d70e8497552ed87424bb297ac6bf25e94b1e1d092c6a5130e5c94453718bde4a7295dc38325754b5e1d092d6a5630e649584d398af634e2152c38f054911c62ca84708503090c140428584860a12141c2430505152e2c8854a88630e84218442b874210aa214c3a1085111ae2ca846a88d31654234446f8b2a11ba197c38d065d0cce1c68332866b0e3419a448d874612321b8c38b06e10dae1c5836a86d30e2c1b4426584820992143c243050d0b6612282d885bb091416e449587461252247c3a3091d0f6e1cf83da89d7164c27544e98b2613a2273c59309cd0cb61c6832c86630e3419842e1848a0b8216dc24505b50b7e12282de8513090c14443dd873e0f721ecc39f07b10f561cf83d487af0e7c1eb442d874210b2217c3a1085d124e1d1849289c7164c27144e58b2613921cac389072916ae2c785aa8aa716442a9454f8b22153a2a6c5910a9915462c88550a49b0e8492645a98b1e16a22d3c58f0b4d16b62c785aca6c30e7c9b0533387464cca98fc243263d4a0e2c99282a56b091495a528d871a4a329b7c8ab0fd323d43f447f78fee07da9b6c04907654dae0338212a0ab214c476504fa09e41529b4c29901560a129b3c7e311d9182e305871ea6cb194c32c85dea6c706e40b7536180de18341ee535f848a1cdc39882e0820b04140808034a6bb4b849a243b3872e0eca9adc5870f2e16729acc7970a0e15940a7934525c24d4a888d111093612d4258906ea6af0dd49aa5111a22212a42529070a223423425e91c4a0a71cd42bd875489230e8c248504fa09e414c25e9110a09f12a4252904ea6ab159499f535384360dd40d181cca6a312a48e3534f897a12a48e441eb8f1e162c9a68475112a225c47f88fb114e223498781eb09951fce42487f2a67f08a499f534d83521cbc23a8538a1db1cdc1b550d1a1da433482184a321a116862c385a0a697143428284f317194d2633986710bbd4d1e2c3878f261e1c5c45588f391ea23ca9a2c587043a15942ce5343852e0a0a9a0d07723aa12748e65197a13a476c2539232a2471dc43bc8750a22b0e5c024815b26260eca248c6bf0921)) (q (ReplayFast.packedGroup 6 0xe2442a884d0f8e1ecc03e861d021a1a1415b53e9807a3d3c2228437049623762fe83eb00b61ffc40388010f5e1f143d988dd00fe01f430e821f01de1a1c9f4553987160e3ca9bc64101660a22798c5fd07321ebc3fe88dd0c5a18ac22e842d1e6154d69fa861ca92718ac3fe4dbb9b7636e4a498b729b7713146dd84f90a022ddaa99c5e927ee09323dac7b5100954c62f982f3049d54be955824aaa5b163407b81f6aa5721643d84a7f94fe0cfc5404885910a201aa94c017100d549e1c6838f2a4b18340378264a9cf011c17e819329cd548e31a92c6a4f717bc12792a524f55486048951f80460372a8ec809049d546e4048248a84b50940e65519833201faa8bc0972a2b201c3e880c8aa2717f41dd55118a7a4b1aa87c4cf2a1b01941ed4419813e18b420c550b900a23543654caf871a0e3c1c48b1f995e0d0458f550987160e34a83c1430d7e0b82a82c8cf0c9d540e4678648aa031f3c06254ff8006001413b8829058d53f66c883411a6d53ee46b8692a9f30e2c1c794e8a9ef318419e8c3ca9eb0e2c1c793e490571a8409594f5058a20ac41287e311ce056c1a486cea9eb0cfc19e936782b64d9c36754f38d6a0b6aa78c095019153be1aa94ed8c56408a3e7c7cf100553ae0ee923ea9d3029c14054e782b61f8412654e587d617f402d83c0a9c7011c0ad94e18fc2093aa6fc3e30bfa40f2a6ec69b29b70e3c1c482b6a9b3133c99754d7809e535609c816aa9a70e341c48cd399a62cbc19e8ce8a9a3093c36794cf91aa2012a66c6a10d9d532e3599338a99319ac34854a78a02529a9c9c795044a4e4a903c4750812157490353fd8d7a4ff2a63c047048d531605f8219039d530e3d3939ca7ff03dc9ff5465844e03bca3285a0a983035c11581e4a97f00f42f982ff297b01fc955824ea97706ec3a0854ea9731e8c39054b781f203ec01a54b58f4652c2a18c79d2861206611a8818a96710248fe54b1845e16aaa57c23324f152b63cb94a8a957089ca1154a9844e1682a53c1790dce132a419c8331191529640487faa94717d41d954a1a4aa00d41658330a93f19a434852bd814e090c95e4dab8a0214346e64cf999f22e545b684fd171933e667c8dab1bb552766508c6d0a2a2c52a4bd48d1716140c5b75495a92a525a7f5c1c703923faaa4dc187042552562889494a933061c2755497a92e36b42898b6aa92f13e427d8b6ea92b143c27b8b8ea41b338448091b5088a4832a49c5131b75482e0a0813d042540e690590390872474aa48c1e5264206b4143548f8a22141c6d4548d8a1e14145b4548b961e15945715489871606bc1095487835e0dba211c1b108461542a42c2590549520e19e8b94a8830a1433c9440a9031a04084846ea8ff0b8ca2f90b6a8fb029ca3d544ba8960ec2a3dc63705094e461149390a8f31cbc9da5477835e3f72a3ac6b50dc551ce0d2855f262151c692d8112a83f1e4c113941ea8df5044089546d809a036a98dc58709f605e498d85a0a8d7016412b5469809e0242a33c17f06595196230946390ee22b2a30c2bb2575517e09b82d8a8bb061c274545b843e507a2a6c3a307421532a2ac41d28a94f8e9f18874a8b31f2443d5457a69a0452a2ac76f0ee615441028812a8a701642ff930ea8a3014406d544f834a14e2a26c0c527871f4c42a481b84ee016400b881a8297052c9e1544b8c3e51263d9884c810f079c92281e5010e049aa23c50726b54f9e11793e6810f013c0439418a88b02cc1425443809e4c5401a54418c82204a9d2c735274950fe1548284a87b04dca1dc04f02d550e62e285d50dc550de44788aaa7d34fa423054338e6e50caa1ac22d265950ce135836ea86315f42d6542f83f20e52a16c14f039550ae44b88a8a85308bc2bf93e6a84f0e4c0e794258fe22112a11c0ef022550869e983b2a83f19a407792fca83b222c45385a0a83706ac0d68b4ea5d3034c9745419835606b401a541783620792a0ad05303c6504e359932ea82349643fa540f84a20cca439c89710e550360d793228f7b06a439787bca8171dc43bc8756a8131f4c46954078f3a501639b8756a8071be43c5540188124ffe3378460a7fb1ae43c553fb8cde0a4a9fcc22d26414fde30f93f58f6620029f9c845115e16829f8c04501911cfe39f836ea7df1cd42b98756a7db03b433592fca7d7068c1ba81cea7d34d3408953e78f4e16b29f2c6370505218e43188aca7c7223c26653b18f3a4ec29f0c07902291f363d987cca7bf08a49c6537fa6fe1a429dec66b27794f763d988cca7b7101c23053bd8f2a4ef29ecc79d0afa4e729ebc7e90fb14f5612793d3901221529e8c0790a22045c9e7d25b0b414f3697387d4a7971cbc204853aa793495419953c781ee118a9e2c7410aa54f0e0cf81cca71719a49c553c181de118c1f58692a77f014406e539387264e4c08953bda72e238434853bb912a1faa9dcc7ed0fed4ede0e787ef8fde044a9dac1a90a754ece169832c86e30a141b853b1845e16042d653af845e15fc2d653ad836215429d5c66908c14ea630683daa74f081409353a5883a15429d1c5ef27434dc49cfd2a50c9d4e7611985aca73706ec3a08550a7330f1423546958f0213a2347c6950ec21a3a9cbc21b272b1e541c953938fba21129c8c79707254e3e4578820a71b1e5c1c992bf0b3d4e2e0778460a713) (q (ReplayFast.packedGroup 6 0x3a343a78e8304ce37b401f88fd11e212ac2b1849f29be39147408e7d06820d24359932f1a52147469a4197857a39ac6fa8e872a4e39bc1f181971c7a012420888550fca1f1c2058e8309723a0c71e838b071a0e3c22e82650b9e399c0e3826f02b9117671e95271cde018c7048dec88170af420582bd0c8e39ac6fa80a11d0e00241ddd527077639ba0cbc2bd0c8e39ac6fa80a11d0e0024a938e6f032e3a0c3a7845c832f549c737819708bb3a341ddc70f29bd065e31795271cde0f8c2fe8645071a0e2433688550f8e099c6f6805b077e537c30e8e4500fa1c4c33483410692065c0778d2b08864bf2004d5271cde3a1c1f188c1118a1ebc42984111c7a0eec741866d1d1a12dc1d983af008a002421a8e1908ba39cc396c63525ad19b6a938e6f071a0e3c92482410bee18bc1d983b1093e10d42218e7d1ce6386435981390c6a02a402885df006a014c707462f807e54f21ddd5271cde3a1c1f188c510a6104471e88c10776102e3a78e8c87771ebca938e6f07c617f41cb877f040e0e341c783bb11fa0ecc1d78ded0002011400480630782386413284c50b9e383c387932f1ce6154c2048dd487771ebc1cb84a51cfa542409c8e61047e1a843fe83bb076200dc022928b1c310eeea938e6f071a0e3c31782650b9e4cbc99c84c50a7a0eec2058e728c5f18940298023077e1174205842d1ce5104602483b3097a12e4746874f1d0509be094812b05c23982050c7052a4e39bc74386450eee1e1438f86d72a7a0f8c2fe8397007e016c95194df032623044628e3d0f5e20943e2885306160efc1e0807d0762398473380ef098a08fc9978e7d0d5604c43fe82c70f5a19b413784110e5a0d5c05d80a10c5d382e29e848c8c8f0af43238df52a4e099c7378e6b1d0e0f8c1ff94d28c8f191c7054e598eee1e1438f4dff809637fc1274e4580b601fa705c777071a1e141c4871f167d338e3878e12999f1c3c6144b2b808e064ca5e46478d860af46fa8e450c8e333c6718b2b29ea3aca595cb2b1dc5338e025838d0712093c40087b31c16537a667c6c30c8e37d4a9394f51d52549c76b8b2b87160e341c4835519c6333c19e8b2a9c8b549c7748f010ff617f41c68389007a0fac12788010f66187c705c705167d37d6171954d1bea39ac75b82ed1da937d6171954d1bea39841728e669beb0b8c17f82e70c8d215e00c802502d5191eaa695271da2551c764804b04960f8c2fb88071002214c3d983b329be1c1437186b30e9e3b1424f8ec6857b0af432382ff1ced191e15e95270c8e3ba47808e6b0bfa099c6fc83eb007a093c40087b310ad1b169fa861a8c8f0af43628f0f1bea191c744804b049e1c3c6ffc8010f66537a323cdf50c8e39da6fad5271e3e3a1c7b682671c160f949f48e33088a4dc49e988f08d8b0af47a495270d8a39bc75e804b2a123c5434f84a50f6a093a362c3e31bea54243628e891ebe012c25288dda842093a362d50907c617f41cb838b071a0e3c3238e7d0d3e129436282650b9a173c170802b026e0a2471e8e5f009208f4315932907651b161f1839707160e341c780530046009403182e11bda175447e82891096397c11e8f308c8f012c11c83e30bfa0e5c12792a9100e200442987b307660ec4a6f861d0d8a191c3fe42bdaa4e0e2c1c682bd1e9254fcaa482e31bea37fc012806305c21ad47828f231c263a347b7803f11ba093a6ffd54905c637d4a93838b071a0e3c13285cf05c204dc6ff8ee91cd639141248047100e1f141338df91c13016c0c9807e9bff0e2c1c6838f04ca173c17081372a120b8ca938e591bfe39bc78a8e091c9139667448f5f1cb23826025824d094e50826ffc38b071a0e3c13285cf05c204dc01581290bf61734a8482e31bfe39f471e84a7222a064ca9e4dff872e08e4025824d0ffe201c40088dd0f5e214c3d9954107660ec430e8dff0c8e10b470487fd08ba11dc1dd4df5aa4e3adc75e8e611d9a012c6fa824caa93549caa395492a9a3984766804b049637d646e82671be955361c5838d071e552e16d82d90b9e0094132554987160e3478294f31d6d551e1c5838d1d7a53cc791553faa4e54e6a9c8ee907d61feaa9cd5271a4b0f8c1f88d24857b549c15e8f011e3e3a1c7b6804b04ce382c1f293e91c6611143dc88f0a7d3549c78f83e500964fa4797843711e2215440482e7049d4fa6a938f1f07ca016c025838d071e4fa412580190ffe09943d78e0ea7d302a4a938f1f07ca016c025824b100e1f14429807d00fe23c408681930882037472a81dd1ed5383e2e685fb25ae11741df4df3812a031215ed3e92a7e0af43fdc2671bf10af615e82671c1d0af615e8dff2a721fec3158df28ff70af46ff87fb0d3a1aac7044dff84ce37faa9dc7b30c3938260259527071a0e3c1338dfb1c0e0f8c125880710a60ec422084451c1254ec6f347fb80960e5caa1823f0ff62024173824c857b012c1cb9543047e10dc3149541057a1fecaa2c8090495550ea93838d071e17ec2fe826500c637eaaa0c4370096549c127880710a60ec41f18d2584ce37ea15ec38b071a0afc15e8d249be7099c6f9553fa7d254f61338deca7d34fa4787d5271e1d4fa69f48e76aa7714f40548493085e00942e6826491bb00fc1f5880710a623c4222843711b94fa6779953b07d64fa4478553b807a17f41f5805b071e) (ReplayFast.packedGroup 6 0x4e424755398e0a14a2a93c3a325e9548e42687b329fe388638293369c3b38849b08e1caa43012c70d551b8b221654a88c635085137a62c9859507be0fc41f18de91c42542603283d6a9ff179c2c9859529be38849b08e1d0bfe187c1ef83f107ae01946f44e23886a110c71154b18f3a1604a5854e18e8206ec1b74e4d8bda39329d4c06f275153763d087248e4f1e6c39354d3a8921872a5ec3ed0bce3492a4cd20b26554e9e0fc93a69f1b017412a4f7b9ef60bcc17a8f789ef73dec1848f8ca51f1f44947545f8f021a6aa13c305049d4fa639a854a91db14cc6da46d18fc623b436853d58c6e1982994c29728f54c162f4824aa55318d421652a58c8210ba945d3f50495031604b843f01894a1e29792650f421e2a932c52f0dea149a924d39f04953dbe2ff805904a93db6179905c882f025c3148416877f17f41f5805b077d3d8e39b87529ebf17fca354f358bfa0fac30f47b1901a1ec220bc43f082d3cc6315824b260a408a791c44507613c7e3bc87711e2b1b843a94f0f816202cc1b74f058e025262780c02308593be604b8629087e499420b4839849e0dfc41c88029ddb04c417682c71d8a093a774c30b28e93b5e1278257101a200276ac6b31da314f499c4ecd8f2e167a764c5f51d8f012c1274ec5904a1ffa75ec21b284d3ade35086d09d6717d402593d49d5353840ae44838262120a752c5f50096092a74bc7b90769120e35584829c5738ac76d4e87aa5a22fa72ac4370c52193a715ce7702b60c347154e3980220b1a715cec100120e341768319182538561aa8c149c27112ca884e018a7a39cc2494de7888223d23fdc0510f7704e40b347b58f7621520adc15b1ced09be0c983f12229056e15e950907160e34700826f1de6012c70987fb1c56385409684a70f6a38e435a82e105fa0074012824f100e1f8c429815b0766064c1ef80911bcd1ed6779826f1c02384c3fd8e152a1238ac02587b48ff71fec72a4e07803a00ac06f47fbaa121fec2538f388ff7012ca8487fb0612093c40387e310a64a241d9843307be3a1c0df928702be064c7038e8d809a0244744c02301bd1fee02587fb05fa093c40387e310a605741da81bf1d0f10cc0704e81809a5482739c01d00560372726c3b51c674a4c3254e1384de3934004810d1de6012c700950905fa093c40388050fc61f1446a8e731c663a0470984a70242381a709c0090096043417e824f100e1f1473988530fc6384c1da47fb82521fea709c43305fa012c090950907160e347038e13025a1ad40ae82e1037e3a0e00e802b01c53a06a8484bd0242381c096869f02b61b3c1c683891cfb0d041a48d2e8f6b0c24127869f09521ed2739c059032601ea137ce011e020e341c5945f05c6012c13788efaa3a23ba58ec33f06922c72484c25104d109be1c6826f0d3a493c7398f5512123b6a739c38d249e542479c84a51ea939be02c807e9c0354241c5838d1de6012c700924f04de517c34e82e3049a201446a8f391eaa39ae252870f0d9d38067008e4c9ccf094403982689c033bcc02595091cce093440288d51c0212f479c8e5f8d3e1b42700ce251c0253e47564e0180960934a848f39100e214c3f18397001217fc1c5838d025a129c0ae83b511fa06fc2198e5f05c2007401580dd0242380272fc69d0d6a397a733c38b071a0b8c18482db0d6a3d5272fc397001208ec3ff880710fa1ff442984830c5618b41da85311ede3cd421995229c931134a9149078c56241a71ec3f107613866952864a9c1f55144694d258e2a187a004cef31c1e39dc7a485e9049639dc7a485e9001210cc74b9527100e214c69283b09c1f3a5c1338e77007a3802704c19502b537ee1aa94fe9bf31e243bb94dc9beb17f430e4ded8d664caa671c33d153932be69483411add1fee096838b071a542417086b51ec519b617f824e8c8f00fc42a884d0f8e1ecc03f83412079102e1a083491859002600482bd857a17a42f38e6a857b3c042fa8e86801300247a440a18dba1c7a004ce970012191c15e8df50142102c1cb804b049e201c40088530f6619b447e84a50d86549c3fd85fd1e2a542418747fb87e21c3c81e466d857a37d4004804b049e20043d9838d071e550c336806304ca170c2e687fb0d0a1982336c6c32a4e37ec6718dfe88173a5c336840b049d19b674b95271dd217f440087b30cda1fee387861a8cdb20043d98e972a4e3ba42fe838d071e1a14387861f07d637e403183bb04c918be18a826f061d028674b95272a723a5c00482bd1bea028422ed51b118d028674b952701423ba42fe861d1d2e002415e8df51e0a17dc34286470db21d3c33095271dd20e6411c877f0716081c1c6838f0b9a18d431b82651dda15447528053004a018c04f849305c237e41248ef91d6e00f43ff841182621eb2205c03d0ff5028674b80090c8e0af46fa95270096093c403880510a620ec1d983b101423c8ca7a8ea908163924185874f1d7a3b5c78d83550ad20dfa205c4b90e9e3c6a050c5fd014218721ddc5c30b9a1982050ce97057a37d40048dff0bfa012c12788070f8a1ffc3d786450142099c700426f87160e340cbc13705c102863c6805b1c8a01f41df866901420d2465740a1a992207447b40098c8e0af46fa9527071a0e247358e871cde0e5c1f180a10012065c42f87af0f8e212c2088e3d0776)))) (q (q (ReplayFast.packedGroup 6 0x13bc5c5426f8bfe17f42d88df12a82372c6fe8de91c9623a409684a704dd392e2c985951d3a4d8478b4de99bd239426e5cdf12a8217f471d8f171bd2372c74a8e4b0b62163c2c988e91eb2201c4298e7107653d6672585b1049e397274ac4a711d1392e0238e5c9be337a46e58df11c3b17f47894df18bfe16c42fd85930b2216549b083d5260238ec7488df107be0094095819311d24454253848f1d3937f62c985951bfa4d846f84de98bfe17f40a38e5d01ea38742c785931ea6149c1ef8de91c963a5402588e89d2b0f7c2d8824f100e214c47485b10b2216541d88433086e4bb474a4f538eea163c2c987830e3e14a270ec5930b2a3872799c13700a205aa72ec5930b2a3972795ce5101ea3d342c8953d1e5639fc70d8e490e9e39d47368e850bce10d424f83af109621f42418f331cc93cde05382849e673944927955501ea386c3be820f04121e0c199836f0c6e226a76fd53d05ee3b7a795cde91ca203d4799805105c605ac09b8eb585ce0bdc75a48ed893e10d44764de99e9a17a4728953d01ea164477b804b1bd2093c724880710a60ec41d9874f1e56127c7a34f2b9eba10d47954f339bd2387a790c5910b2a02a42184f199d620eba786c3e707c63bf2777c23d0bc6524a767c31904a53aee015801b02cd03d607a8e7a9d63512481e4e6b80724a8a708c69f0d9d03d670880f51ea5392e2c985950bfe17f47864e3d80b249da07ace3d01e91f4e42a87d31be538f67a68e3d088a3bda71ec62b0bd2193c02185e91c1d03d607a954d1d61384607a951b0866010c7a685e91c2221547354e118086392c7a640f59ca203d47088f4d0bc63ca4314843f273e39ec7a68e111c7a178c1254ea187e223c271ec0431cf5384670880431d1538467a68e1110aa202475d4e119d4238447998f4d1d1617a478184391c793a867998f4d1d421ffc75dd3051d153a86777925d104a3c647a6820f0f06099c74583331d423aec92785ff04ae0c647674f199dde54f47b0820f0f0600341338e8b06663a8475d924f1d9e0b9c355831905893bbe04b839b1ddd3c3679093611d413bbe171953d1ec23d342c985951dde0c2c7458ecf0472010caac81310d561ffc3d68825058a0c6475093611e42016c1338e109ddf3d343ba87831ee21c7c3878f712a7a3d8499b8f670936324275dcf4d0eea1e0c7b8871f0e1e0bfc614464787e2191a753c6e9117532762ff861c81eb03d47288c9d1cf53a4e31b82869cd739ac77b4c9daa7a1d3c64e4e6b87620fc41f183ed1e26381471d8f429c9717a4aa24c9d80863d342f48c9d1c963c1a64ec0431e9a17a464e8e4b8f72392a64ecf4d0bd208e464e8eef1df623a475d839b02621aac17995590ffe20943fe82c7058a189431683531d4e23e418c8e929c9739ac7258f2b094a3cda725cf4d0eea163c2c987830872392c1d8871d1ce30f7c2934e6baa9e3ca272ec5ff0bfa39749b08e70993b39ec3a78f4d0bd2010c125880511aa201c42995410eea1e0c38f8c9d1c963cac79b869f05fe39aa725c4391e1a0ec4ab08e4a993b17a42c985911e0e3bec34f82ff0e1e32743674f0d88720fb41d84e4b9dfa3cb47b48f5b094a553a720d3c307613756a08811488fb1eb423e87fc81eb03d47284dcb8b2616542ff85fd1c824d847254bef97de3752645cf1917df37642ad8bee81eb54f479e8c8b1e8e03d42508f5881eb322c7a38f290a6603d43ba87830b221c7c6ea40f59e8e322c794953d1c42163c2c9859101ea3da47b284971b9503d67a6870d1eb6128407a4e958b2616542ff85fd1d2a4d847864f25a8b2118271dc5930b2a38ea775c0ef044e4f3c08a48e98b2616542ff85fd1d264d8477548c3918623a278cc5911ba93a7e2c985951d3e4d8478c4dcb8a66374427c8dca9d47164c2ca8ea326c23c92ab1c13705bd55862c7859307be14b2aafc58f0b22157c2b28dbcaabb4ddc34840f58a66163c2c88dd10b26372c7a184fb01e9322e7948f472666322c2998f3c991702dc10082090b22322c0f28bac99171644645858f0b22159464c555b8086092aaacc5e92539120e2998482aaaf0d5498b55558d6a04dc18582deaaa755542c785932aa6373aaaac58f0b2636aaaa9c4fb1bb136ae2898daaaaa30194980554f88720ed2aa6c5910b2a552605986410861551e35a82deaa87008c06d40f58b1e16445c884ef170903ce07980f50f594fee2c7859127f555062c985912a4d54fe01184309d2f012c74b552388860ed2a90c13702d554761988333059a53fe13085dea7f72e145c3855b15e94e1e07b93fa9c770fe4a844e35843a38bc2cf4891a626055a28cc51911222132718c79326e638be9bb86929c474e1c4214e17aa5e020a6f4ce352a3a38bc38a951d1c5e385ca908e3b1c6a37a42f394ff118a214c1d784332a36388c3a78e30aa431264a9e8e2c9c7754747178e351c7612c43868de90bce53fc46288532a420eca70bce352a3a385c0248de90bce38bc25983b3109a1ecca7f87151c5d547671a8de90bce547470b80492a82548aa8ed51d2a7e080410481690e9e0792a9fd53d1c5a38d46f485e70b1e164c71d9521094a0ecca9f884caa7b164c2c8953caa3b5484a8e5523aa460ecaa8ec2e31c6a179c99b870529fe231ca8e8e1aaa8312f42538e3b1c5a4cce3599332aa7f1ecca9c94feaa7b) (q (ReplayFast.packedGroup 6 0x32e0a88ba8818f032c00180c6a8bb00fc03e87c111e1432622592d6a00722b446d868a9fe3400c21b90009fdf3fc4864843f1fdd3fc622284371fe1516686584451fe5402621c9008a8ab029c06f544780460242a0ec04d01bd504611581dea80301941ec53eb827e0b729e8d4d307614f3e09587e4a79702bc1424e71807a39c2776c6ab1dd94d2e999949890570c04415531b84464c6a94ac21f27a10b5e2ed82d6a50b17b494a4483893e120a5c7c557171d23762f388dc9bff179c6ff4b2b85fa2caa0f5c4f903d53d661c792849cff12c47ac4e759cfe39d24aac21d12a92e569a58b949c13089c70453c3824251b22dec4f90b7923a602388e8a7830114aa7447b8bce11ea393c38b0e4d4e962ff94bca73f0114a914e558bda39529c6c3872a594c06289948ea5eb03dca0051ef83524f2a8ecc2272719458e2af91d8a01b161c8064f678bea3d9a751c1831d453dc601e93049edb15a4aaf44238af2108a7b4c577274923fe1cb88fe91fb0e5c47e48eb847a23aa458c239116134e62c88d389ecf012c1d84f658bfa17fc88b4ea18bce3a827b0c62b04e93d761f784b307653d662f883ef07653cae29e842e9e43155ca2340878456021a78bc421020611aa763c5e71d8d3c36380945c9e0f15d49f34efb8b3e518c2314ee58362153a770c22f0b51121e39c84869dbf01b41eb44878362121c2bc854e9da718141ec4ea980d2084a751c25f06650bbe177906105da4122177c30305de42d20f0c16b03c13a7e11580fb04253a7674e8e9f1cfe0fac8df4e9f9cea3eaa74ece9d1cea3ea274ece7f23493a6e1f190d89d2b47bc1f192289d233e647ba8fd1260e3e3a745c5ff04a93a1674282f10612458a742cf6d211539fe1f883e523d539d67e783e31f7139c6a97807a9cdb4ff416f4e5d8b2a03fc1094e5b84820e7c30692da92ab156c2ce495392a625542ef456f843608941108a76890710d429984830ade22844404e4b8a0e159484a4e2d9c5a392c677814d16bd392e0a9814f165938b65768bb902a22f326edc4750abe423a5cad253172a494c27a8dda9c53190405985830af610ba710c66901de211442187dd10f2236c9e081149c3b19e42ef4e1b8ae21074a2a85ad03f207f42a8877b10253826076947126e537f6077866908c537a60588545085d379605382869bc71e6438e4dcb8e6e0b241b682030659347611580d725f1333e1168394971f13bc481942b0b352dee10d93ea93d70cfca4147e58d420b122dec78f04465074a53447b87c64db2007c5bd076e003c23d8e512a7a3a6c3f2826708011f963c187750e4a3c347a185930e2a36b42638f3c88f711ec1338e9a88f72dec00785bd1e1a0edc2c78593080211ec3f28da309f6369a3f2c00f1e8511ee00785bd076e10045bd8f0d16d111de09694e28783011c754400f9dee0f0400780f50b7a0f8c2f38b7b009204b41d988550fca20244748e691c360be423b40f581ea38a223bc1c302b90f0600793331c5a03d402085bd07c6179c5bd83b310aa20240208476801f16f41f185e72666003c1e08b7b00920ecc42a880908ef23a473f43c18bce163c2c98e512a7a39fc76f8b8e801f16f41f1800f07823cac745847705ee3b921e0c00f009216f41f185e716f60ecc42888a310aa20243f2859113d6392423d874f05fa0f024f5c5bd07c6179c0248b7b0766215440488e91d150f0673a8e85078214cc21a856e88f704b40ae824f0e9e0f0223bc3e30bce163c2c98f2b171e3a2a1e0ce85038e39a2007c5bd001e39ec1f185e700ae012c1d9884d0f66388430f400f8b7a2dec24f8e510782003c23b847b05ee3b8223dc2e300a207749308eb488ef0b8c0288e8503ba39a40b682e5026e39921e0c04b1d0a4cdc0ee86dd02d1003e24f83e30bce0e6402b85911b96378c3d784770ffa003c11c823f0782399423a830b13d511de2f385930b2211dc23d86ab1a3a0c2c6678e649bc7163c2c887ff1096093c1d88e85086637c26e5c5e70c4a18a47908e75199f38846ff4b7b96f60bf4667933316f617a42de858f0b263bdc25984a7171e3d6a667cb7b028e164c2c88dcb1e0e0c242548efb07464bd478387750f060c4c38f8cce9b972dec2f481470b7a163c2c98591097a12cc72d8f6907464bd476982f1171f54e46ff4b7b96f62e3c78384b51ea63bf25c7c4bd09663d4c7b44b7b96f64ccc73f4b7b894e39b2474c2fd049d16f62ca85931d364d8478945bb8bd20bf4a73800d165509bea9a824e82af04b424e8e0881e712a436740578bf617fc2fe80571bfa554470e405780ae2e3c27687750f061c940cc87151715015e2fe85ff04de083c2c987830b2a378c75180571ca239741738e1d26c20ccc9278e9080af064c2fe85ff1bc63a8c74f88e907e200fc6e585b10b7616f42c785910b2a4ccc99b8e4b0e0a129c09683b3170e2dec5c2884b10aa213407987e50f8e1ecc0ab807f0c4606942ad80570f264a026f1c26f05fe39726e5c5930b2a37949b08de2971f17f42ff8b8f1d464ccc7388e4a971f17f42ff849b096a372c725426f8bfa17fc1378e9f171e392c6f48e71893223a26f4c5ff0bfa09bc74f87150f061dd43928de89be307742c24de9aaa62e2a46ec04b07da23725c7cb8f1b9754f47284b8f84de17f42ff8e9f032a1e0c3ba87250e2a163c5ca8593171e) (ReplayFast.packedGroup 6 0x58061d096012cbf03fc235486d86aa21b2a4ac3872c91479e7e591e700b6525293bc05b24ed53f65a6833f16c935566aa94fca92b3f2c90e90e1210617bc5954f939f263f1c7f08faf0bde5252b2ec06b2c59596e114821d04462bb2b2ccea329413e967d283ed07e63e7a7d2d17507de3e9a6d1d19b22e20fc47d24b6b8a1a14046d144f396d22dac2798b6eacaf157c6c556559f9646ec1f8921aaca7064c84156519e1a33e2ab3d56719ed593e30283d4ac7b170cb1e538d82f24e32b26c1bd1cb9592e83e9089086e41b2a4ac4371f3933e6a4a8cf885af3a8c16b55d389c6574ab24c6e72be544662ff9118ac8f2d8c10b8bd0ac8b0d241a28b2eac87179ca2e5641868a34fab1fd1fb2376483c4769218ac7b17143414d61834a068c6b0563b8bda5172b00c5d12c0158b63c4877b0f0e1dccb1656398c7210b2b1bc6191fc647d68fa83e523ad58d63c487872c6702940518212a0271b9c1dc9013099958c631d8284ac5f02bc1095377a6ee565ab16d33104c958ae0e880e2970713e45c1562985923f74b13c2030661589600c802301c54c069808dd90a1636bab11c0512c43038c0158166ac3f144c2868d8293eb57e44fa561d82e20cd2993c587264e2552b0dc55b034a4a02a22c63b288958660308188ac2f05340a88bc493ef1dec3b98753089e1d524a0c941068227dab0ac07907e9140e2838503161121864cf899b0bbd0fd61dc81790a164f1c43a87e910c2223c0cd83f5094e1322b09c3b90b42518c9e35611804e0f62a75c13729d5583ea708584ac1b03b4603560b8b021d5ab04c5cf0baa1a0aaf9c58d23de1cbcaf95607868630a2b02c3a3073e3c144d955ffabfe2e6c1ba8c14abff0de41b98b9eabbf06bcaff53cb86d64f2c1b655d1836e0a12743c1770dd23a1aac3d5d11632561c65055d1aba2577c64656038f121dec3c387730f0257e419994a1266258062eb8682abff1deca4395f703bd57f60d18377262157ee29194aeabf30904122832eabef18ec79b55f58ef61dcc3a954a78a1a529c2608887111957ce44b88c8abe31e243c381d302c652dc10955ef8c62198270ec67d1c3957b67c78193208957ae1d291baabd315940a7859b26df4dbc0cd5185961e13c45885009a30a40248bb55e7804200bc07155e58f121e1c40581668a1314246388b190a163242284c5090a2a143463345099612142458755e184b25782af1c05102cd5786166832ea9ef314419e8c2e89c70e8c1cf84e28817102ca7b55dfaba2561c5874935926624d42ef49c79386271c2ef49bd937226f42ef55dd83aa038aaedc2cd06615766aec84fd09e23242aeccc890a12325aaebc51119194f8e07793e2abab032c5808b0f02a62b8aae9d25709d1574628685051629573e0d88492830313a40c084e2ab9b02ac14255cba656154aae4d21b23760f8c8f34873a3de21cc97a4c6b98c6310463291ef18d5571e07b93e382fa0ee437793e2ab8b57141a48345160157165838347182d0f0609683c0ab87222426155c18af64eb2adfc78f0b4156f605f8ba2ab7730a41a08c12821700ac012810aab730b2494655b7a2760fc489555b5830e0cd2ad9c235286156c60be84ca9a37346cad88bc09a3705340a78d1aab6305445f640cbab62032c5cd55b1829a053c60f55af99420d0461c4f7b976e053c66b4e859d0a43a482282f52165375e7bd8dd6ab5b40b43879030ab573dd481683f1201d56a63b987810e3d569eaa88f8ca7c74f8c231537d88ea132a6aac349067a355241ece9b21c91a2e1158e5c83c31e3430c84fd0d1620f49be41818302124a0d6c02b035a0782897d12f07c644aa74ace9523853a6e74d90caab3f14540bc959eab4b0b247ee55a3899e154a2a5c5510a9606d499554d3829e534aad0c5671b85567e1dc959d8dce1332acdc7930b4156662ae8d8aab2f1e4c2cc50038c32400aacac5730aa1564e9b083fea02707cc2314fbda0263ef2ac8cf8f21960fc487250038a1e400aac7c5fd2a65563602583b4ab17202c0c455898a22144c6b750038f26400c2d055878a0e144c6484e17807a385aac2c3c50d05560e09f8212aaff03fcabf558186860cf4609557f814a02a472e956108d555f6600834915fd55ee0dd81b3092555e60c38332aaef147c3925575804a024241ec83d11bd3dde01e80431eed55ce28894a8aae33f948ee83e523ed55be19e8c3a9f3b012c7ce5503aa06200a7c6c6031f1955b60fd9278a51f44ac89783e51f313e763dc8f669be7010c9478df2818f010c94780c69ef73dec7c582f11f393c563bd87731e2955ae0d98b4eaad355a46148cdf06822cf2ab4d569068e0cec5a655699aaa0ce45cb556796ca0d1c6c850dda1aa3fd421c90dcaacb018427545bd88ea16f27efcb671b1e141c6c24f958f82020a6ebcf7b1f292e266eb8b930a0a2e226ebc5130a1a375a7decfdf1f7a3ebaab0c06d09ae0f6aa4bd301292d557e3bd87730afa1d42aacc6e902ee4bfaaa1c78f0446144c2d047b58032550a23dc7b508f5554e21b88f0aaa3204442e92b0aa9f0f8486c54478036511aaa6cc7106923142aa2cc910692315aaa0c33f160554e63b987810dbe1c7a431c8630b4154d61dc84ccaa5b04dc16e552387d60fc48d653278e5e4c9aa69c1a32521526601580daa92716f4610548fa4161252a41c2590665))) (q (ReplayFast.packedGroup 6 0x9a205ac2cd27b20aa41599601018e0abc322877b0ee6198c3c080b50456035c2c194c10eaa491409386dd011e506c504893f068227d205ac2cd0cbe4f6415482b32c02031c15786310c8a198c3c0895b2c5253fca8e95f92d120a0c0fd820b2d0a01cc133808b011e4b8405a968f0842282467c81e12cb61e3c9bf8cbd1ada3624b098d7c83c336346b58d8703c235ea6c7c34117850b46ae882d1048a38725b3d68d1b1d0b4616895d092b70b349ec82a9056618c4b47895b011e2e0a5afc50516bd256eb4782cd27b20acc06382af0c8a198c4ad8a0996ce36446c782232b125a424add68f059a4f6415980c7055e1914331968d2cb6256c6aa90032b090b3631882b30cc21b84a9c80c705520abc50493b1059a023c297930126d635dc6b795eb1b094c06980949716c5282631882b30cc254e406382a9055e191433193f31412023c32286310cc62e0c504ca0918c23174b2d878f26fe317a9f9d3f30c620acc33086e1055258f4119966f2c6a4be29f9c63105661984a9c82a9018e0abcb37967a94134fcc5048aed16c608744ad56918f264dfab46cb63068234d2b37c12505520accb1e80ff0dc259bab3dc2692c5a01bc1ff8e9d195e2d62ac2c3411a51392e0a78e4aa7e72d9cac48d8e9413144c28a8d6a92b72d948018b589273085ca1642cd84561dec3b985c30b92172c370831504d21d54187816103a657c41928ad0818f0b3411582b305520abc318877b0ee61e04b0080c701ae160c32f94c1248a370409387552a3a506c36e89391412256a49cc349067e24e2063c2a905665804166822b2b0a18c432282e3021a1dec3b986610b9658f4a9c86e10eaa0c5418781dd02c257c497c8b4f00c2099c04785c30f0214bc063957919f20f6c9b5902924364384ae48f65008654ca063c52f0b8e06fc3bd866305c23c3c9f98d53292e031a9f9d67b044208a44f58b4a816b5474b2c820301694afe1148ecd8f2e168495f939097f3113c09342cd8f0218c415482b32c022fe432f93f3011e5a2416695852d1e5a44b468eccad271e243bd87870ee6574416882450bbe4cc413456919aa65a3e3b9878101415a362768403241a2e546e7cdcf09f62e2ab45c5ff2a6559ce36e8720a7e71e041598ecd09da0b34ac282af0c8a1dcc33187251bc2210c46d94972ce53b3616682af2b0a2f9415987730f023b3438f968b1bc21e5c9f9568b8ee61e0438f8ca0ad0f0dd46264ecd97ca1e0436e8de1108a22bc7668ca0859b1e0431882a9056658045fc865f059a023cb439689aa3a57e4b42948cad0f0d24aa05681971259f61a48b4a97131c144f54b8387fe101490685288d1b2e0c5c342cd8f220abcac28be5056619143318781059a0e4c1a4967b2cfa58a4b4142cd8e0a0acc3c895850c8a198c42188db0d1a2114457870505661e44157958517ca2fe432f82a92c0218c43c096812bf253fc296951d03f6082cb42812717120b3470e95090b4257241a48b6cad0b033c06a9254aa3b57e4a8e54ffabf2061cabc95db29fd5a063318645056656141578be52cf70d2419f967aaba343b4ae88fdcab431e441a49680a91b07ec105812697f318c415986612a72561415786450cc61e045f2948d17f23782766c7970b412fe642188db1d9a59cc3cb86912b422fe26f0cbe52d0a58a46279391272a3782b42c40b16313b364228843115e236c7669673a7d63782a46d58505520acc31886612c7a54e4a46808f2ce55236ac282b30c621984322948c97130cc419781fb04ce049a346cb89292e4c04346861916d952363c882af17ca1b84a9c82b30ef61dcc33187810eaa15541a4833f062a59ec0a396292cfa5a0c1c98845291a5a02b41c375160959f6577967d15f15a0645787f10b3a2d5c9a98af8acff12c446e567da0062beab3dcb431696400c5a6567387fe598c2025635862a09a41878051064a58d4071548da93a144ca46558585660aa4318823327b21984b1e86e101fe4ec4b37958525f159be04595e506295616b118314a7d71e543484bf3873e0ff25f2d65b0442086c57c4bc7978e0cf457e4be1aad60b825e5c22104362bf20e7c8650fe2073c5f28bcb17c247bc5f941cf9ac2073a970c08b2cdd354e4f58d529ac713b4b394bf797ee2dec6b14a0b94162572906c6052b0946de1b793eb06d5338611392e0920333849068901088e110c8db52e1817e159c9705679abb23ef2b3bd2cb1e0959d602e8256a75b15d49d65673aba633e2b2ec04d01b9589e2ae95f2ac2f11d48464a938442085c549536ba43e1c3c90d4ce9aad600d2568c7890f0e59749b58264959733a45ac4ab78286124a546cab7151a2b441a38a80951b0d0c1a28a8c956f30a455b834914f92b26164962706d929fe026809087a30f4453f834906822b221e8cad1151a0cf4565407187a201c2a97d52f00fd4c06a4b93010a2a14346d3551f8032547a674c34719d13deeb0b8f7aaca7594c7e546c1859a1b02063d1bb205247ec87084390bea031ab38c3e31be92886576833f15d1287e4a0833f1275282e510833d1415282650f833d141159be92a87890f0e1e0419a966f042555ae3c487870276560a431c1b72ad50fde43183f6acdf091409f8b4eacdb174c2ec8682ac030e7cb00566ba00e460cb34c43922e1599e26783feaccb18141ee5663878a14a2b30c6b505b9) (q (ReplayFast.packedGroup 6 0x46c09180d5173e14bc1ff85292cda579429783cd006a55ac1864b9f81f2046c05a877b0ee60f14235844b0ead2e261ba8a18947f1b842fc41cf839e3142279d5d909e528865f28dde9417102c58340f9816a03e43b9877b0f0f1b743a942cd8f2a388c9cb41cf97460dd4620418183463af207cc2b30552580415982a9030208140fe820b01fe046cb3680f9248a077c0b095f081f31dec0c08205055203e4b18836f05660abc05a8787039e314c5d082cd0ad2159c6c142cd98be1dec3b9866318ba31843c787530d86561c6c741cf8302047407f8205041603e407d81cf14160b34b3283fc859b02d41668a1d8ef61dcc3ab42cd8f0206041058a0b09d20edc157878717ca081407c80ff0ef60aa4b18836f0566039c3318555143a561c16691e71a61287650e8795175e3bec5d34a1da0064f7c5fa4a0b8f0e0604102820b01f203ec07f811d02362fdc0e74787830208140fe820b01f203ec07f811d0236073c3bd82a92c620dbc159963901ce0abc05a8773295e14742d695950f0e4b546294941868234b2419c40b2a822c623c3c5550f0209a4128962d06620ae41c086630f0e2e946c48c73188631e463b8c7d18fe163495d872f0dce1e5441947878f0e086c4a08a0b272e211441f886525ce0a546038c0b23de2ffa505cbe1190a313464a8b17181e20d40d1938c9283479c627478787022ec43ca8ba7173e2eb45d596491765073e1578ed3039e14bc5048fbd1ad5073e76982a905665824b1c877b0ee61e04a5795950a5613ac249801d2c0636b20c0c2b305520abc05a87890ef61e1c3b98781039e099c042808b011e04840928a21141657d49668b890eae3c542978a090db228fc5e3894102c2074c109818903021814a0084651c3a2d5450e4a3fabf20cbca0d830b03bd2506afa86d91e2a1dcc3bd8757259a1e243c38781178e05840e9821303120604302940108ca38745aa8941147d2d5697790389417282c980852f1ad9282e2978a092bca282c8c48b55189d31ae6c48ba494171dec3b987812c521d4c3ab8f15061a1b642c2824529c238743288a0a9443073c092808f0116099c05a87730f0231aca5795e50a5655e45108bc69acb35945e94be199364aec6264bc78ef61dcc3a9830d0db22f82510c781039e099c05a808f0ee652bc2959579024a022c63595e502420abc3bd830d048a55ac4318b4f06de02cc50592d51aee2d6c1a08d2a94174b544a08c7e85a328845e342cd855e0acc2aa8781141621145f28d31267e2ebc58a8c8d029e56820e7c1cf05a202d43bd87730ea61d5c78a86d9059a08ac093822b05660aa43c4878701a603340ee81d504263e74b3692570a520ff403696649f3b38746f0c24506192e26aef830b28ed0b363bd8773016a1d4c3618757039e0acc15482af0b0a2e241668de112b73f7cb0f895a9bc3318462f878d18a615543318d8f9bbe2e846c78c5d18ae2c1c2ce937f029e22ac22295c29bbf596cb234d8f9742317462b8c3f29a62c1a166c2a90ef61dcc05a8757039e16145c48555055e0b34ac38d30859b073cac382cc929f36ac4a74d8986ea310a166c1cf016a0aa416687730ef61d5c2c28b8916a934ce814921d226e43842f78df296ab2d548f39188859b0b340e782d117ef0abc1548773016a1dec3ab85550b0a2e242768d31274e2fda698cc4f267e32825fbc77b0ee63c543ab858517121554276852916aa2fdc8f3933f2d012fde3bd878129fe18e4ad183fe97131e04a7096292c62008c6d642cd8ef61dcc05a8757039e16142aa82d105660aa415780b7024657dca7084050f0213b429482cd1bc2313c422933f0fe22fda166c4ed16aa479c3c887890f0e4cfc75e8b89033a526c61c41cf85a20acc15482af016a1dcc11994af0a3a31ac09385ad0ae6073c6c485550ef61dcc33187531e2a1b6470e8c61059a317c6298c5b0f1a300461f8c59292a3152166cc610ef61dcc3a986c30f0258a46b28b07068234cc6978d3108ea0b326b2cd8f15d92f2e905848e96ab0d2457141cf9b12155405b96230ef61dcc33187531e2a1b6470e8f9d061a0ae45aa8bcb189e073c41a8845272a377c95d8d6496ab1e44970908f1d7a06940d1834916a94b8684791e786925a0a847c7910702423c5d28ba7175a59245d5508f86922baa801d68717613e76b1287812c5236b6b1682689b2335545cb4a21869228826c4c01f005a038a168c2d116d628241578d891ad536362aa87569b130b445b5852f2ca935f6acd86191c5d35ee30c869296d708cc09344f389e62dac6d484f51b5931ae3bd87732c150b4615982a9055e02d43c4877b0f0e1dcc09195f705a235ecb36852f141235f406980cd281a4b343ab855503aa084c92b92552c9e59e46288d8926b6229c44a8c6a9b1334f45c48dae9afb5894b118ed31d3a282429791e69af735ec37086d9018e38726bdc0b52be935b66308c5118be186490d4a0b97ca37843c8839293d727acb3e8d5285a30aa409182af016a1dcc9d894af0b5a15ccb1295f50dc20b447698e9d1ad50b4633c82d1141535aeaa68b0894171e2433c867d258e55fc23580e32ac20074b26493f927e282a65ed08f094a41ca5afc05b2c85287e2f48df29413525ca4e49f58bea3e724adcb5f16c5250619f8349168924fe50f834912810b360a794a683c304dc0b340c78482) (ReplayFast.packedGroup 6 0xec2316c6970f15106e1fc950e813f16342c4809f0c5a106ab5cc79d295d5ade0908e8cad6b1e742d356b38cea5ac63d0869aad5f1bd438e56ad81524a62b55c12114fe5aa60128166ad4f2024a4b56a587f251a2b51c0a900a2037ab50c44d2d3f02a406f569d809e1eea20ac58d0b121052b4dc5890b0e15aab4cc5890b161a7c23f569782423a02b4ac11f1cb95a4e0548034a687029c01a48f58b12162c252869f11ea4d0c23f568d8f5e0ef2b44c12101b9104e2c685890c52104aa89c58d0b16544a20ac09708295a1e9a1967cad0307142b6567d8b12162c0968480913f49bc44f567b827200d2b3cc7a725e14c3e028930eacdf1aac242530f83ba4c3ab36c3410c3d069e935809d04ee069c3d656658d560b12b2dc71507e6188aa1bc8091ee1191e2ff80591096191c92e946a899b566ca1b84ccac9b17ac324447781ee11dab24c5731031591e36a86db1c39590e1c686f70f154a9605992a4ac3f01bcb0f563b8dea1c7ab1ac7a70cea16b40fe846eac5b007c01680dea483490413250b1a1620c24179905aac3f18341ec56118dfa13a2858d04305ea42c2b05d3fd05b553462f994d08d6f1aec35b878aac071be43c586bb09d52a0e10b82191505580635886af0f154d1e07b9346abf71bcc37885deabe31e64af5d2650e3d567631b8de4a4ff1e9466740c5818a49fc20b450182f21404ace55a3856e042434095a2abcb1e7c05055e18f2652a2479c3c529011c5e3c694a9115622b447988db0e2e1da434955df8daa378aaedcd390bba00c4995408389ba01b41ed40818106000404048a58be2229435086d0abb31e8c29185a6abaf058c06c81e6ab8718d421855c187aa593c661c6090f152366334866b198513f627e88d8ab6f090415255a3a4ea4c7c15255a180d20f5aaa0c66b1af5404e11283929c4308943ca8e21072520763358691103a0a526bdc78d1af511de33793ff08ee0a5246cc6690f1a186434988d911be223c80951d7aa82421a3f0c047049e1f840aa51c9a3ae128c8e4501390f2404aab2d56508d15656359848cab13315c60f8373188d400e80191deab0b174cb0855798cd223829c9c0ef2725266e4cd899f006955ae35a82e0a7c719a49f1556587b601a44094ed786860cf476b555d8c7a10a26bec78d1af955369c393ff08ef21e4410400f801e3d320afc5f5094e11da0acc15f000a0562a94d529048d38d63c98e34a2a304b40959150aa8341b41f19078a4130e7c9044bcf8aca155c5e754d3897a358a7aec03b1eb907ae2ab81ea981717d460547fb83ba1fea549c21f1525529e37d95daa93b1becaf053c78cde4f1a73fc03f1cfd526e01e824ca92f17bcaad54958f4657eaa22c7352b815086380957888471cf4211447d873a11f2792c58d1e494fce0329564a6df1d3c18a52098c0a177a6ecc78f0b39373e8e79037087248223e9c7d3076136ae111936e972b0774b11468d972a1a346e78dd88d1b36ac346538d809a4c3a9c2cb0f2bae319a9bfd21d25de287a9bccb0f191a13ec644536389de141c588530f88964e12980ca6514da11d452c52e18c7210a2635cc6b18a54ab695691a507ce46fa956c3ed07c247aa91ad1bb088640a28f9c0651da5479e81491fb087246ea50fd0e1205244dc50f921aa30b499c88884b30932424a88acd83179a156c6c050f9a63e114a877d3390af61eea850c60508ca5002847c56b209b2284427501f886a407a81cc5610ace3742801d235094e42825afd00316be4132801c4a5097a411a7efc049009641127edc23325f13ede3c9955d2b2d3e963c993790d213e7616490ec9f2b461427f850b19112f962f483eb00b62f927c9c4452509368e7d28da291c323849ca4f8bac7a57ba78ac6dd0a5d238647093ea9c47400c62f4ddf86aa3bb26d6d3632551363e118932c9adb01749874d639d9217d402594209a6717c487d4d31825a129c88a4d2d9d924f4c7b34ce9862a07841874c0b8bda179c87c4bf78bd217bc2fa91dc97eb439c21b90da975b2eb47be8f83094a3e2a5d6cbad097a129c7ed4bad9f6e12a47d64b5f894e43ba5a3c4eb0a512ade86690430952435a3c3c6e10f0d296e3bd87730ea63c543c3c6d9269106061ba8180837b19e4963965e81f356dc7cc40e59f4646341f8916c816b06f405a80f908b60aa415980e52c02049408e808f016a03e43c38bf727b228240458085037a10cc08685832bca0c345af8d33016611524a7cb95129d039615982a9037a02d407c878701ca296a1fec33f168d03961fe80e508a9296e07c878717ee4f6450482a9037a02d407c87870866043422a94451a6503963028bad01c906f607c80d5019e035c05a878727b210cc086878105520acc090811b024658045fb8bf50482181cb2c8ad12c5a5794029802500de100cae98d632cf22adc51f8a5b0c72039420e969303792fde3b987812ce52fd6090826897cb00f4956824e97c311940724a5b9f26296cb1d8bc7832641c252dcbc70bde17b4867494f929e296a5e3cf931706385c8674b8391e200fc7ca4b5f848a33a255bd1d323e648ec5af8fe08f0f02d43bd87730f0e2e0a365c69f0d951afe35f8ab6975b119422a4b8381f24f645c1808f0a5d2e7e2f7824e970703e405a93d90a5e2e7c15482b3170618e422a4b9f85520acc07c93d90a5e580429480d7019e))))) (q (q (q (ReplayFast.packedGroup 6 0x5e9e1cf83a12cbd5e961d083a32d9146162769184af47089c08957a18f421c7aa38c22728e2167abcfc66b1f495e761cf83a12ef55e6e04783feaf3315ccbc4542d844e3e929dcc66125a9255e4ab93c51279286610c8a491432256452b858d01de0e0c0d19799277250b2bccc39f074605dc0bc9797940a3c145315795946e5c74bc9cf0513f5249e48d8f05124d5e46aa1890e9c5f38bc2cc4a75af2229cc3c98a74af231e343c78a70af1f10dc8fe578d854e2662bc5c96b1e0a25dabc4c3a107464fa2bc3c6692d213e0e4ba8f8312d9527e37a84e2a75750a401780210742036c22945758aea153296ec0ef087211149d592dd293d35f62878d7caf0b148cb9e57838dea147c27157818d020e7c1d0810908e15dfe10181fb03c548c691884a721355df61cf83a10cea11c291cd22d239e129491c4f8392620f7c01480211222024403c8f831fae3ec42538f849faf128c24f8f7c9f070e8c7c18fd709723eb22a6c1b10a9946a61f591a8aef719d42345771873e0e8407680ef2ee15dde28984fb2eee297437a8a4eaef30e7c1d1817702f25dcabbbc4ed09f6138c527475b82121d6abbac2c92de541562f89054aee727fc7828a4eaee3290c3ad89d4aedf0aac142576daa8e4b2c09f816e835706ac0b081e2a1bb1aec2464fef9fde4372bb5d0e905ee4642bb4c5f70cc1151e3c585472e495d9e3a687470f155d962248812aec71b7c391576186665d7e30487012a190fde3c986190a1e0fdabaed1bb243e12f48415217a116129c90b575b8ab2159c2b18be8aeb31e642938724aeaf182437a950caeab19d48f957538c6218cc3c557518bea1ee2ba7c2ff05ee467a5b2c7990e492d365a68b65067a0ce467b50eba19e43ac2539048ae9b0bf42598d62ae971acc24950d58f021dcc39244278206109a5fbcbf7181643542f190d2aa771b5436d85de8f73012c3dc50f3900216dca9d47b98f720eca81dd0f30e1e43da69bc7a52e192d9659e833716c9337e3cf8f62969b337c5a683431a6d40ce83b84ad20e51f3e3e79033094a40eaba4c285050218fc1b657478c121bd41ee5343848601941cf804d26855d160058274ae875bfc816472d889a1cb2ba0c5e70bfe4f42b9fc5ed075d5cf63ce857d0b4d5cee21b921cae6f5cdc8fd57398d665aeab9bc439205138e61aa8e3904ed109e2138812ae6b4b2c9465733843a156c2cf55bf844e56fa162c6a105d60b12adac7012b693ac61f88eb11d415cc629e86beae5f0f14b6255198bfe349245ac1991c891fe602c951888f3016c2fe839d0072178c11e80950c5622d43fc8859002e11e4a72572d8c1a4a34132572b888a453aaded5bd15455ca631e8543085d5c9e059864105095c9635b8492aabb150caae57238d6614f4249572188ea1d9ca2753ed843202fc9f6567786ea4e5a40ac64f102a4c5aa77d6772519383e707944ca857025c0e4843d0191500e1c6838910654f6e25b939e908753bc176926b0ffe4dc222bc84510f219a407793db01de211442187dd11b6044ca4f80b70c8a115a44cc593280521de9fe82e083db102439781a923de50ac44c81ed10ee11829b3c69f025a4d9ab8fc80b02d5509e2f99426aaff08cc054846d0ee61e2433e957f295d59ee027967a822304440f68116ae3b0e140bb87c8910f1674261888711515c6e2ac84092855515e11280ef28ae37f2a15c59f285614eab8cc7370fb55c5e96e92f4ae2b06c4a22857b259a078c0f29713889a5a8ab17c281015658bab88c0ed0cd623dc9e68114ae1f1b74391570d8dee1c922d0c5110b415c2e33587931c5e5782b84c53f09195c06b809030928f1afc7824945928e251401a570784ce50825bcd7072c0e2de2b83c34506922cc2b82c7010a55599609896649d8b04c47629664ae0717a41245341a682436ab80d1c3088a48aab7fd1bf088a489ab7ec635085d34ae5ad8d2b067233aaac5d58b0425570e22995c308b5282e35f94cb061d20ce4198a0a9a67179c6995035888a439a3e7c499096240d2061c043049e1f3c06156fba3765be690f84a5241d5bde6298c7f2deb0d2458555b7848656daac1c38d02fe560cb79c6f706615bc6165832c8f6350640ef42558f620952b77c5ef1c32525ab76c33d162d5bae6188c53067e31fa419c39110655ba60908a7eadcf08841128a88ab8f19bcae3544d8c56193a162c5ff0632187c460925d104a095c00682c49adb08ec6b648f1a89a23c282ac4a52782415472f48ef8be623bc72f54738bd23dc49fa8f349e6751dc0d793211e66078aa27c55f289d1d7e2af94732776240a3aec0ed28dd14e63af875d08ea132c29c888d912e2232b72c38f0cfe1e2ab71c67f056d5b8632e869aad9f15cc0b741b983725b3ab49c04d2d255b7e3cd869aa09b41342b647398e725aec2a856dda51a1afc94145a9846616a2772c6b10d663b92b6cc1bb278a1244b6c56db83765b663a0836cadaf211c1c956d5872a0adab69c67d079e11bab5dc3a10bee5aeab68d6010d661abc10684e6ad9f06d401a56cd817e3af2b65c46908d61e0410584eaad931cd42a953c583764f1239ec20508d51ce639c873d0bbd5b1e2f984a1060a397ab62c0ff08dd5b0e3c0846509d55b0600f803102cd3cae267853d1e56175424656bf827215dc24756bd914615b2b5dc6350bbd543e022841510ce) (ReplayFast.packedGroup 6 0x1a449da843f0226087c4ac447d8e5e1624bc08a750706103c271839f074215642cc88af08fa29cc45f447d8dce1ba452087bd124d11e61c1840f09c60e7c1d083a314a629ac4ec84e51252158c2c3859901da5c2c33582271c12229c4568fa525ce22ec92c843f088a0a4c3958115234611e48d841ed94ea138c23e978d284a19a40f68a5314d627644948563044e51947048fa5016e4b2223eca7509c63ac40f68a5314d629b449485630b3208a4a3288ad1f4a496423e549fa6ae2662a12ca7114da5eb44ee53abaf4e291ca4f9425275619a433789dca75729d49d544e5873e0e8c37386e909c9527e2c68a750706103c271839f074628d451d8a3d2f7a28e40f585570e5e28dc7539596a84b5e9c523858d14ea0e0c207839f07465e34a128a35147628f4bde8a3903d608a42ab872f146e4034753cf05114e3a9c4fd5425af1a5e9c5238a751d624eae4db81eda75615640f653ab8706103c533962714ad3ac63b3866914e229b411481a92e35291e53a8383081e138c5218a491496291c2c381eb0aae1cbc53185990dd222bc45f866b13a612fe19f978c88fb10fca55440f8bb617242eb85d1138d1036114855727d652ac0778dfd28ca38c408a85fd081a103c2f1803907d6016c30f92a31d6223040c9847d097d4cd6a6193aaa4f30e8c8405243817e403a903c4a520614816229802f00424ec49ec80da9fc702fc8154fbf87420e8c9034fb19f623efc1f18fe2a36727e403c891a92ab1e3c4aa49cd87060e1c4e6517d81de03b44b8978112cd454e4fc8619140d444e1139334a0ff19ac6be4b898cde584a533c39f07461b9c374979694c3162c2c48a60945303bc0768a2892af0e841d1895694c70e7c1d189fd1e0a2912493c39f0746249a280c3bf0a0129061cf83a313963c144eb495d873e0e8c37386e92f15154e271816c89cb29847828a0289c713b427184e489e312748e344e589ca13b42ed85c90bae174483f84f112a6298c2a994b514cd154e27889770bae17442e485db12a6139401980210746293c0b3814f247a41cc287c49720dd139652084f10aa5138e1cf83a309ca07ec271877124f20fec2874943971225f2287c50f09da527c4ae89428aa741fc531857d0aa5299e533850d149d154e2a984ed2962579a414c6ab105141fe2cb85db0b92175c2e8907f149e141c4a94a738cc611a252ec0e72ee128c61dc93c6945f19a43358a2994925e044ed455389e2154a4c0c0ef01da5eea278c9811452250c2788950945313d427f8a28930313b48d3495d945e144c5184553a226257452e84ed293e154a4aec4ed1302444a2a9c55312b214144ae4a5d92a229742898a5694bb13b4a4f8a5c8a1f13b4a4f850f0a221454539450f89da527c4ac850f12b9444e52784ed0bb617242eb85d112a6142c8d38a2aa13325f42c18a3aa0ff41fc52b84fb12a141fe27784f512b13f9ebc089d494df50948094a4d817e3822520ca4109da527c1cf83a309ca138c4ae81fb0ee2293493c8a72949b141cbbb4a419482144c2828950948329044ac850d14ad2906276898189c61dc41cf83a3125f55b42724553873e13b41d184e504160e84271878108e2080c3bc85530ee2527c01980210a1a141c5378a4d14e652c42be94af02ce2604520892f029e02fc2048fe6a04308243c550118dee0cba413c3192cca209c4069674905304c41aa82c710524c5a74bd17d07c6466a0b6c16d073e5722242c58b0b121212427c395127d1ee611c85ef0c525294127454d8bea3a5a0b6c84f02da1ee490c854d0bb617242eb85d1136e4ec42ac89bc8f73444c4c6901102da077442790e107421ee4181909920e241fc21b874f212d1ee60b68555109e1ee48b85011909e0e848f3416da042213c21990e122262fcc019802f004205b4bdc89e714524264808808f01b9426618283032131408642783a12042373c3a78b54a04310cc5f9802f00425a22808c3a12cd5373e6e79021236610f4808484fa1c2444c8a9884f240a0e8c8c99171006600840b69067094e26ba902c3a3232645c42c19199093e26ba427d1711ece213c46783a3232648148cf84a5146948161d191930742460c8b88e55233a1d3c8cc97892485454e889898d240a438488982ed060627d4010915324c241c2902d0e1222600cc01083a12cd248148d98f6710aa2024764830302d641fab34c03300420e8c8e28f6710aa2024764830302d64232902d0e12226481417b858313c148162a692050a6626da902c9f5239d47468e8920ea227444c17190e107420e8c6b18ec9100e214c7b38433240a5cdcaf39219241e07748e8c4a72105469e1cf83faa227433c88985e923a1444e1718bf3234e099c88951a7873e469c30185db0b92175c2e882490ffe20048e8893524ba1eccb3696748f730e841d190c12306464c8cc85f52cd207743dc84a720cd408621a844320415f0631484370c952fce1cf8fbd17e5191e3238ea0af7f1bdca6e4bf397e6267aaa9c5ed2aa53f1e7d78fc7086e3f82902c3a1074610d424f9204af7b19ac33497bb93a25e045195669acd2401ab39c7992ce559d63019674af730e8c88891d52f6f4264253922eaf6b1de43a957b3934e03dc4c257b18bb617242eb85d1073e0e8c0b8818d09d6254abd7c2b113315eb62ac8872af575ea4017858301ae570abd4c5772f11)) (q (ReplayFast.packedGroup 6 0x1fce535840914911ef61a0840e8b33166421985c90bae0e849dc4599886600bc01080df01ba10cc01785d72bce2654a1f940c8aa703744ca447d873e0e8c50a8f0513e511e63bc8754855b0dd41c940dd88f20ab406e97890aaa5e6427185db0b92175c2e882af13320dd499f89bc88f303741d18d3912c90ab606e97890aaa5e940ce83a31a725e641c1840f09c60ab44be89110f1e089c2ce88b322fa24c42c3839f07464c6cb8e978a855b00bc06e97a900425e940ce97990706103c271803300520ab423c8a3b12421e3c10e9345130222cc4a28587073e0e8c98d979488f30374bc485552f4a0814bcc8353081e11e43c78a752efa11f223cc0dd2f4a07e423c932d133111f649580bf143111e61ba80dd2f4a0674bcc89150bb617242eb85d119c226f2156c0dd2f121554bd28205033a5e641c1840f09c6295c49297710f1e4a04bbc895083db103c1a089fe839b0e7c1d186192c6e3ecc24f8fd881bb26dc0f6879d005e00841cf83a127620ad40e688190b5a4e744cc81fd01ba11ac156847912ea25c42ae94b288f320642b084791fc6249223cc999081e176c2e485d70ba216641a489531f7e2532156c40f006600a40178021069225120e6c1ed056a268c23e89b707420e8c0e697812f1a0e441568a4b0b32102498091f8855b07344d7855503da0ad49d889b7005e00841d082ad01ba4b543a78965081e5e343c8821b06ea11e44228392839b261423e855503da4ec44db81cd12fe5e744398970839b26bc23e855503da26dc0d485890706103c45c89990f22086c1ba85532f3a16643de8a4523de19bc07b889d2be61f243f986e52f6207323dec79112065b5c44e4599873e0e8c782893e8aa726641ba879103520e7c1d085532cbe21cc525455393325b34496447d8aaa07b415a93b1136e103c1cf83a10f1a11f42cc85530cc619a42348a428b33103c1cf83a30b31154e51a872f0b120e0c0178021073e0e8445f88bb2be6219446b8a43276a5e04b2f89d501ba4b24a64447d881e1e342aa81ed056a4ec44db872f0b120e0c1cf83a1074611f44b7895d0aa622fcaf9886512e2240cb6589768aa70e7c1d086630cd211a44b8447d8d0a07b415a93b1136e103c2e485d7074211f4bc695e72772154a3b6d00f240e409a2a9c78d0aaa0ad40d4872f0b120e0c0198029005e00841cf83a107465ef44e8855310ca240c51b8f052d9625144fd8a33042e3a1a2a9c78d073e0e8cbde88bf0dce1ba4bc98a3688fb103c3c6855503da0ad49d889b7035200bc01083a104360dd423e80dd0aa64b543a78479108a4e5223cc3750e5e0e8c23c4553843615540198029005e0084490855314dd11f61ba855503da0ad40198029005e008423e9397108a1fc49a98553829e251223ec39f0742597c2aa89b7081e11f405b8b7b0fd622548f789030ed911f61ba8555136e1cbc1d083a325aa1d3c9cb884508f31fc44329353289e051c2549068856b0e842be920483db26dc23e81ed056a5ebc2a984e326b6229c44a87bd23de5e7423c47bd881e0e7c1d18a3503d628dc782833f13f5154e2ab8559146911e62078a4303d61db215ac1ed081e11e432e843303520d4c1d0845108aa155484c8583016e0ad43c889431d790ad61d0865d08a2160c22a802f0042266415a80da88f326bc32e83a108f2160c22844798aae103c0f5878f2f3a1cbc2c48383073e0e8c23c895d12e225dc782896b067e5e344b3866f1176229c8068223126111e6271847926ae5e3223cc4e3081e07acbce8553293e0874207878f03521cbc2c483830f7a0ad423c47bd89c6103c4aa88b3043a06a42c487bd13a62904077971d126d1ef6207878f0706138c1cf83a301da586c0b887bd14c619bc99386e5168d1ef62718955116608743c781a90b120e0c374971d264e19bc4a644799246245c49380f70cde556448741ed881e0e7c1d083a314ea07b423c8a5914e229b40f58a651e0a281c3de833f2f1a277433796cb14951ef61cf83a303d629947828a070dd21cbc2c385570706138c1d09327117625fc453900d044e5b2cbd5892c88f326dc23c847c897f11d4ad8447d8bb617242eb85d1137911e653a840f08f211f4bd384bf0cd219ac52189d303d65e343b6c33f14c512fe25f89ae8b331b9c3749772897f29d423c847d0e5e16241c1840f09c60e7c1d181eb0aae166445388bb0dd212fc30c84e522a63c1451544e5873e5e6a25fc4e31c5d11f639785890706103c49281eb124e1ba423e88bb114e5e4223ec6690cd6248cbc0891688f306a439785890706103c27182272bc2229c23c86e7171e11f223cc4e32bc2229c2c4840f073e0e8c23c8a4f1e0a27fc374847d917619a43358fe7148511e627195e1114e16242ab847908fa1ba445d86690cd62914bc089d688fb138caf088a7097e22ec3848e3088f3138caf088b3114e089c1cf83a308f212fc45d86e509d605c43e480ed01de11f225fc6690cd611f65319781148111e627195e1114e1ba445d86690cd612fc1cf83a107465b2c4e941ed94ea0e0c207839f07464eac0f68a35147628f4bde8a39124207ac2c385570e5e4dcc7538a3683db103c1cf83a1074607b4523847914b229c453681eb2d96299223cc1ed148e5e0453a8383081e11e42c4872f08fa299c52b89db145e24ac3b688c90aba03b492c88db112e) (q (ReplayFast.packedGroup 6 0x3742ed803304b20aac0f69011040607ec16f8117073e248c1dc8fb8822f05e42c5978d04420e0427184cb022e1f643f4819b028e13943db81a92f4a26da272c0dd0746297436e8bac822f5e34110978109c6045408b80ef016e292c272819b0fd221044559677295a45f4514858103c9139605b80ef2f02051c0ef917d029e290a265d78d04425e0427187e70faa20fc0cd8115022e051c07780b7149659dc0ef917c881b5e3411083812f02138c014802101222fcc1cf83a3141e27e448f8a271e0a16340778a2b081a1392148c4e3005200840488bf301ce0e7c1d189cd05223c141d584cb141e247c4e78a2b081a087c076858b09cb05e46ea44cb873e00a401080911d39132642493cd11ed11c64168800881f1dec3aa440d8352068c516896d0aea149a1d5c02f00520084019891500f2266a1d4c7a50f420ada1d3c35b27290ad634f84a529a10a4648a8985043e039c1488999132205dc01485d104ca00cc2ed82e10042024415a8079133d0ad606e87a5139a333c4ca80ed12ca068c15a8def1ba90ad607683191bee3752148c0e7139a0cf44f991b31236272c15a8849039b088406e84e30faa496445694ad140a5e0c500858b02f21edc0d481a3140615d44b540e787420e8c9e281cd067a039c1488a030756246c20689cb074e28143cb83a9236627e4ab983ada4b621221d4c3a307424f14501858904420e0406e84e313fe3c8445588a7111e4b9c8d38521140205e423a87b7099606743b48470874f03741d38523234d0e9e0e6833d05220374bc18a0107560eb407383a307424f14501840d005217441328021073e27e404889ff08ea3e5c7dd8fad00ba180c1d483a71dae3e42206d78113fa10341558a06881b246c48680dd0e0a138c3ca8669081e2814a5494651156229c4568409111221c492c88db081a27fa207c91b0cd21e542c4822107020374bc18a0102f20eb4a2b811507721f544fc88710f6e154c23086e50a6a22ea1d6c0dd09c601cc8d9852317e50eae0e6833d05220e8c1d093c514060d4c07382a913960eac1598a0687575e9c4fe822101ba138c1d58a052f06525450089f902f20ee49c08875111e0eb426443abab36229c9738871268e4e1c9e393ff2cea497c98b4291839a0d0c148840f12325e9c48c82a913c60e7c1d18f0513d2246411084e313920eac4f78797171213944ef43ab9232037437b855313be0e7c1d18f0513d2278c1dc83a1278a27b49ec89e10812478a1b8c3b920f10a4606e80e7039a0d0c11082910756043406e86f709c600a401082ab13e21e541b88073012204542a9925913de22b4a54437184b209a2148c29101ba1bdc07381cd068658a41b845538f46148c3924371873e0e8c782822101ba27244f4866f06e21e5c3ca89ef13e25efc29189df2c2a279a1b8c0dd070208841d183a1278a0e7c7828a610cde27a40bc837113da138c2a981a512d216649c38821115e52a44f7822f0b023cca2ccc26b2819154e337822107021fd440f8471a8660a4a1b8c19d04061fd40f6881f04a20a52148c0e7039a0d0c1b883a1073e103c4e489e30e7a0e7c1d18f0513d205e41d093c514c20374238820b03da09441d183a1278a27b4110838109c60a4441088af03ee06944b4979d13e257849d889ee852350cc148447187420e7c235440f81ba1bdcb14437181ba5e0420740e7839a0d0c19e80dd01ce5e041b880ef13fa103e1d589e286e3073419e834301ce0dc4154891a875b11d44ff4371839a0cf41a180e701ba0dc41d5c2c904b240421b8c1cd067a0d0c07382a91231039e1d080dd073e0ad437b80e72c52272448c80f72cbe278a073c0e701ba00bc2eb839f074203b407789c913a65dd4164820308e21dec1b842b5873e0e844e580ed01ee246cb2f89fc83db1bdc19940dd881e03742a98349039b26643cf978d0e6e00bc2eb839503f20a141b7416d84620e5206ec951039a05b406e847512ad07360f6840f0bb6172401785d70ba20e7c1d181cc83db037449e416d81ba24f420785db0b9200bc2eb85d1073e0e8c0b681cd92a63c1449d833f127e5e343cf884f03f20a14991416d898a05b429484e30746483a0b6c16d006600a40178021039a0ad44a241cd873e0e8c1d5879d03da073428e892e83db0e7c1d183ab1e0a05b420793d903d907361cf83a307563c140b6840f039a15f40f6c34113f507360b681cd056a28920e6c029004202441d6816d01ba00cc2e481cd266a284451a89210b3201e40b385bd1fae053c7c241cd875600a40108091075a0e7c1d18f052f32103c01985c903da07342cc81670b7a053c3de8a6d125a157c03c8f848f7b0e7c30c9637093e41d20e6c0dd081e286c0e6891c875b0ad41d641cd80f207322dec0330042059c7c145998e6e1e742c09477045e06bc3aa8ee903c50eb69d883ac87570ad49d883ab075b05b44b78a35006600a40178021128a059c0a79278875705b451a924702da03741d083a314224f1451c416d82da26bc06e85c907420e8c8d791f90b320eac1d684a7240641f4774915b21b63bb48c0459987420e8c8d784a523f105b60b697990b3210244db45998b325e744d3416d82da03741d183a1278a26520b6c59901ba5e740b6894d0812255a0b6c40f0b325e743f989af0f7a05b420485bd14c505b6271839f0746280c782852902d9) (ReplayFast.packedGroup 6 0x36c4c789b5064219744d080bf0fcd0c8e4cb828f043209b412282412b6a0c8c2ed835f0b1626c22edc9b102f224ca191c245048643b42ee803106450d7e22b80ed070e091412087b7107e404c3c8901113850c8e0ce81a310c2285a190c79d27dd0aee22b810d11190a3e14782bb06ea265a15dc245048643b4147884f14190a3e45c826d84da091412190ed0bb6213c3b4899684db26e42c38961043a091412190ed1326068c4458457070e090413690a3215e0a3c1468321137e1e4c191898f0f7a0aea190c245048643b44c990af06be115c12090a3051a0a3c190898f103a161c22b8387048a09043cb9391108a20fc0fb880d11750c8622b828d051e161c1c3890284db26e44b0821d048a090c87689930346222c13683211215243610e930a9217090488243218b0e115c1c385dd0b9617642e9828d0642263c15789972722211448581f68643115c14682af0577091412095b51362161c22b83870bba172c2ec85d3132e4e4442281f702f224d2136c9b912c20874122824321da264c0d1888b08ae09b4016801f1226036c15d868506421ee47fe80bf13421974b77914a8f73115c147891301da161c1c3835f0f72263c481c3230f2e207615889968f73161c22b8387048a0904ada89b10562265c3cb93910c0220fc3dc89c286431a1400f802d01b6244c4b082411fee02fc4d0865d2dde443215dc457122603b44dc8587043a091412190ed1326068c136828b048226fc15b87930f7a33844c783211206207487f85ef05764e82481c7bd131e1e7c3c984570cd603b42c38245048643b44c983870bba172c2ec85d30646240c485c1771269240e3c985870f6e07dc45388d7106a4dcc34883610aaa191439487568643115c0768387048a09047fb8ffd064251ba445c88b08ae0abc158891312c226e44df930d0cd61e4c41092e7115e235c9b997330d2215544da864511d71cd43ed488b848a090c876888b132d232622b888d85160ada445c84f225121262c5858914bd15fe117857f105b1e8c2d6480d8dca58723dcc6e711751a963558dfb1dd9180612282412021176e4c4899306ee258222bc98308ae0aa4489445788ae260c153899688af23244c189030bb62124113879727be4e4476684ed08ae26922edc9830c0203bc2ed4601909226922edc98311922234481866906e61e5c1c082270b0e091412082431216176c87e912721560d5c1ac880d03ee51bc97f8f2511be010c30086a50f7220b2406c245048205c4190832d131d176e44683731306232448189890722222c33487970bb62124122802d0bb209041218355220242cc40688eb22b61184a32843110f61f7c4868f590af252ac15280b7248924363b990530dba561a406c81724d620343ff8f8d049217a496f4903855626fa446c88d1305115e42288790fba15549c98e212af2115c9718dfd088e01cc1db84031445223644689929193176c4dc432386be0c8419192fe917f1e6cb70489da1660ba48224891913a29a4448897a913b22744bc855712e522762ad856514a122462af8a548bb7260c15485da911722344cb884f92c20dd44c945db8f3a260c42793af1116176a446c24504860da41b582050ef656da445c01f005a036c42485dd006215f4a18973d03f2147499596cf2b85218699596ce8bb72124ac285dd0b9617642e985db1d3a2182427c98313420aac4274875844a55e2427c2a9109217642e586612c5a00b421692d49093042434095b690832234481482d8cd24faa3f9c2b30cc11fa639a87548ed309143b447e79fee0c647fe47bd848a0904197832d0ee20eaa3b4c30d286a5b0239ec67b05491bbe3bc8771285e0db21dcc3b910e2222c23187692a69176e00f802701210eb61d694ac8baf00849d380d32831174634096388587095c2dc82c28b93133c9d445bd86da0da431f8f368b331c6438d878a8aeb077405493be8a6b16dc71944e38bfe17a430f44bf809212fa265c6f30c1d12fe44883b28937444493391852f6d0e9e3018d6c874700fc94243a18962126c8e3439f895a12ac24b91cc852340148c581c520c907362978f0c822f045c7cf83eb22e9045e1f283e31f4d039e2f883b281bb11d484040338dde12fa017c66b2e2e4faa014c5652bf9008601085db0b92175c2e889348043045c01082b31381008608b80dd039a52540198029005e00844cd81170552045cbd389a7022e0734bd380e701ba0abc4cc97830b1a08841c08995130a5ecc4d98179270221ec41188470f920e9c9c341cd822e07341578999067a26420e6c1cd09c60a445f9839f07463c1429341cd839a0a4608b812109960acc14893d90b92175c1d0866125aa268a148c0dd0b92175c1d082910cc2114c3cc874f09cb58ec29387228997023c08b429187424b5422a89a2822f045c13380e701ba176c019829113320cf44c8901105be037423ec6f701410a4608b826701ba1e94148840d83da0eae0fd83948523039c01985db05c20a444c8833913190a4606e87a50066008466781670dba0c4a08bc117039b0e7c1ff40a18f32028208bc0e705225e3419e83ab2f1a08841c09781073e0e8c08b8927081a11f45318f0503991036b028a00822f1034bc69781022e247450982ab0772515c50d4117881a5e3411083812f02045c4fe891b039b03bc0e68114822f5e0401480210122)))) (q (q (ReplayFast.packedGroup 6 0x25bc2c885951e523bdc79e8533093e37146e9941f15b925be22382090aaa08040f2877d0eea1d5c22681e32a7a163c2c88f291dee3cf4299849f1ba123b619e8d42888f163c2238c7b12de111c2c8943511da25f44bd84470b220d0c5ba855716e125f6223859112f925fe5bc8d7716b60d1c67548ed8aaa080410488ed03c525f66b985571ae125ee68585571a0d25e69798b730a0e36ca4bbc5550efa1dd43aa48ed888e15543be87750b1e164c2c885950eae1d54a9e95110dba36ec99b8efd1eb623b4796496f888e16444b78975a5b22f742ab8bda92e717542e38660888f111c79484351ded111ea8d844692e3006474444478b22165497689711e06111c70f49718882110c71b496f8b1e16444b78beb17be15745f8496f8b1e16447b680c11b6d25b6282934492d7124c35987310ea91bbe1c5858f0f3a1cdc492465b8ae64e721d5c6ef15920cc43b783aa8c5b1a6431646558caa196c2ef49698cae197c48d49678dbe1b5c2ef4965826e0c2c0b5495d8602064c9b3495983761d04a70836d2e4e4ad49e2495787b63a724aac7cb29e1254e84a923d20e525463c9869291af03b449b48cb812209a22cfc22701da1e4c2c3866b10f621c441187df114e235c9868295022a044caf0859f29921a4c02c8039088e18ac2f183f30c9e232c468926b24ba1f143e894ed1ebe01fca7881a32e39253e2b38a4c8f571eac9d7494da6f24d8c58a84f5192510962bc80d1084a114a4a2c06d1d51250e0dd8741297612441b6493f835e078a49ec22d0f3e06c469c857b282924ee0838034926f089c99e4935a86a0ada498c0a52c5524bea5d90c9278924b6a77961f284124ae17b8248925308e4a944927843e01e4311d3751af51886aa896748b63188c2d88620924b18146614841908200ca010c0212a75248e010967a8e73008439c492180425a4a0dcc02103711ec601087b0923f0084974491d8042506248dc0212bf5246601093c8922f0084b23478780421e1a48ac02114b5244e010968492230084a8e490f804253fa431c02110c5242e010941a92070084b2c48c980423872043c021010d223601094b691170084a50486180424af2427c021204921260109442906b00849b2481d80424d22406c021256d1f9e01093028f7b008495941e9804207a23dcc02125b51e5e01092548ed3008492b476180422d3a01ac0210069177e01085de8a9f153cae144ad840e4082201c52908050a3e283828e8053087401443a1895a0e82397c0ff2ec9168611185a08dd301bcb96466f8872543a2eec5932da116062f4866c835317740d4453b8d765c2224ac043284d109e2f893da87eb17d4699435f8bd223a21adc7a5072908a611496e6864705fcb7842d78de2577a168c679084d0416010828b08ae041215dc66f07e90a3e10b95e8837b06f4b62428d87220b420d4c6fb05ad0316359934a818315a481c40318c0e2b4200fc031051a007c06093b1137226841588997092a4f7a060c0310182244c15d853b03520d7c113828d048a09041219129228a1ee488240c1856600c615d828d003e115c1c385dd0b9617642e9828f064600c41ad8997137e263c3358795018a26e42c39391107e20c42c094c1036226d439794611176262437480c08b0326fc1468323132e03144dc9391108a22bc11489a1261612562b189aa86b7007c2c0855506460a344cb93df137100c600f828d0bba091401885cb048256d4300835b0ec212543b4858103ba37843718529129e419c24d914921820bc44f247698bb2172c147801f06b6035c3308241048a502c1974761abb6007a1adc01f051e08ac1ad857b282d0d6e00f824504820d6c2c18dc106590d6e12282412b6a2124300828f003e0c8c11582bb051a115c1c385cb0bb219844cb89bf1362270c4da89a10cd61e54373872f0ec222ec2c0883f272226e2191c2af051d0a36191801f051a035c2c1835b0c8a116a1adc01f06460a342c194c101ae1da40d889b527b226e43c984570cd61a4446f8865048a090c87689930e5e007c2c184531356101c2ab93b4851b26842ec85cb0ed21a143308245048643b44c98323021a007c22b8387005a09049d889b90b0e1e4c3cb835b06aa44048b090b3051a17bcb958fff25323e6c02c8e711c7a088c98d85a1136222ccada971d131d1e5e4d085d90b961da43428661048644f43cb8ffb088a44aa3cbc2450486449c85582ed131217642e587690d0a198489e85ef048243f400f93b11372115c3358323021a177401685d325323e6402c8e711c7a088c6be80c18182271a3b4c9bf05660c8a3b0c43303ca493448045db81fe204a191c2bb06460dcc4c4893301820d244e1453b8f36007c32e92cd13690c8e191899686bf007ca1489b886470ac4147c01f286a2322136d3b10a5103169d8801e8183091436e830e803f258400f8913051e007c1368245048643b44cb884f0436091412190ed1326068c9ec89a108ae172c2ec82b30cc226fc1908795272a26d4422872f0ac2219429d8ebd23de030406293bc851f0abc489801f84da22e4122824321da264c00f8997051e06942c48457043203b41c383230f6e07dc1af883f104220d44c7901325761d8418c88f6864709141208323131e56d42ed432382ee24ca15dc245048643b44c9401f86460aec147810d04da09140168241003e) (q (ReplayFast.packedGroup 6 0x99248fc0cd123d38ee3218c8a9c6f1e944e640e39356038a719c65f0cae322a5c4c023171138be00783dc8df324941ed86f91069387e35b932a9c3b19740704e05ae6a4a0a6fdc4d50a5127463d289d09be3003c1ed49a39016268a6f7c54b091937862f487e09bab322c3234dbb92f236da1ebc00f07ad36ce7f091d307e248ea6d5c7991341364627696509ae336046b885591b0535fe25c89d69aef275c25e919692ef33d44bb8b629adb18cc39dc73b0bbd355644c86fd0bbd351eaf5852e9a870f2c30749d993b236ba69ec223150134ce01095a899e348ac387922694cf299c7c481951fc133ae80c870f2029338635b8cd992fa4caa661c4b3096a12bc8ed4cbd924a0f6265bccb720ea3e1c1f2907a996f32dc1f883e31efd32de7be83eb20d5322e37f86fb0bbd15460dc855097e713549b0463d8c7a191a5eecdab0b412f6e80d900f07c640b25e5c6370bbd2e3e17f8dfe971300ac0c444ef8bfa13ba5bdd0cf209212e48784b799a520cec6b74b75a84214b25b9cb7323421c448cd4b738e1e1c548cf4b27996e0cf45934b6d808a28ea5a7cb4f22ea0f9c8b44b4f87c20fb48bf4b47a2da46341f1917a8da31b440ae4ad1a25e44ea564d5712a463ed41f18fc295231cc42ef4a4d92361c7a08bc117149a45a2543c8132c3e3a7253ac16111190b1638785e5058929ce32892d494e329743bc80a094db029c2de828094d702c49544a69814a036a533c1990326425a532c2510012266419389c90bbd298e05295dc94c3133cb648584948b29148b64a5f84a2002410987971345297636e8a5b8f321d4a52cc20514af07f40f14a558ef21dbc38f4a5383b607541094a5186024112527c189042529368bf83f11f41292e3878a498b024fd42d84a478bfa28ea522d18b086a4602521c91b0fcd29063a489a6947b09944d181af2c4928ee2f393d0947326ac06f4a379016099251ad4dd0e4617dc48d4a33826e00d2517c1230236084a516ca2d145e29f40a98a76945f053c0a88a90945b2a1c55f814d152928ae102820b028928a65818aff16122c34ae38b1084ff0b4c13f8034944f1da42754a2582760622180c2fd060243a2511c12d21bd286ea8a824694333554a7e8d90942f35fc19e8d46942b1e9c2964a1399e22cdc19e8cd89423266416e4a0f8c7a10c22a4c549095920563158814941b025c07a4a0785fa0b9c82e4a0585e245720dbc1b7036706cc01a4a03816210ba500c19520d927fe95695c8933f267cb1249fdae4e53824fdc88d024d27e6a7086be93e70abc54d43ab85920eaa4f8c79d0afa16aa4f7c5f52b1927b608282a493d30a5cb93406b80d6019c10949e7840a4bac926867908dd27961f88d6293c70494109436386c6084a4f0d4210921277e2f8936c93bb0bd49e749db83a2084a4eccd3d06822db24ebc9d713b2424c25b906e93b3127c250907693af32f484e49d58e6e1d524e9c0af0425274637b871e939f0c24a6949cd8dea148439249458bde0922007c00f1289249600789248c5b003c3164599801e16624e5c00f2c15272600797528a8f003c2a349c7801e5c924e0c00f2ecd26fe007958a937b003cb8f49b9801e58ba43bc00f10ed26de00796e4936b003cac149b3801e2f2a4d8c00f2c0526be0078e6c9357003cb1946b7801e1ada4d3c00f2c01269600795c09347003c92049a1801e590a4cfc00f1d3d1c9e00787269337003c9434999801e4ff24c4c00f29112186007886092fb003c9054849801e212247dc00f2629230e00788fa9017003c99847e7801e1f9a3c5c00f25711e0e007880a8eeb003c9364647801e1e2a109c00f0425165600786b7291d164e48d87208b2349d4a20458f801e09043a187490cae4cc42ef44ef8bca230c36740578f46147cb57400f89de3d0c99b870500ae3d3471d8f131dee003c6ff8e7a89df163c2c9868d09da26221d7d2a1075d08060e180c281eb4dc4021950080af381407a80571ea503d63c1877500ae1c842c7859312f9015e02b814709de080407a44ef8866191c77b405789de16447a18e7b001e4cdc7a68e510e0a015c2ca45918b1e164c1ef85271e8513be27681990b1e164c3c1868d2ce613ba100c2011e8e163c2c88df0932b1ecc6fa42c78d560b1a277c00f0b1e164c59a8b3b09de2cda4c9c69f1ddd26362e786e288f711ecb3a47c1807a528c3e0898c932311144fa498f89320fbcba8498d807a39ba107c02b050d003e007820f131d26060279260841f264c007c00f13021e0c1078251066626344c8899385fe0bdc7734991931a263e74782fb1cd126369278eb51cca0b947344983868239124c0c98105fa0bdc72149819c7e0be4734497b863259923bec5f505fa1df24bbc3391a69059602781648d4b0d54352496f898e4ac2452c5f305e63ada3beceb32b19082617a88a4840325dc00782510f06083c199820112de08242c785930a52260436e877d02d20ce47bd8e50840326044c4898312de08243ba858f040216444bd49898eea1e0c39249859d9217d49e9958c930725bc104858f191526064b7820927f525f63468f4292f70d241ca91148c8f3d34323800e92df25dc9998f3d093e3bda3bec2090b1e164468c8d170ab62ef22cac0472a65111e00d802b02d508262aa82010412078ca9e844703ca02dca60877d0eea1d5c322844d0cba) (ReplayFast.packedGroup 6 0x29c8d3c29b2c61468e3358e34a34323242ed519f8dea537287bc66b2d2103f607e95cca12b04fc1b7508dae9e430417d90f692a73e8416f450f919211a20d9c36b06da09e40d94007800e5a2a278d23d09e212bc28744f1a47a13c44a95071a0e2423424f90949cdb39b46615159a2b2453c1f1915e8a87116c22a8543141d407e1f690e48ae315c422a4621898e18827dcd0df094e41126c5c04d04ce27b25afc69b25e258e255bcb5f156d361e2f4826f8bfe09ba21ecfb9203e10f2082c1050e7935668de8d2d21c505de0bb8d48818303045f54d359a6a362c6c388411ab136ee5d781a318952dde86f84a521d12bc60a9815115e125e66dd89791b7213d45bb519b8e921d0c6ea5197a54a49d280fc443203d14de0d28536a30b0f1c20f85de9fef080c7fb517fa4ea4d8219ac6f7066938ee3c08e3aa2fb251c29447698ed2139c1fc84ea9f4304ec7d0517ba5060fe47824d7f8ce6183a6bbc7850eee1c924ebcd7713ae12ec6bf47bd8e86202c3de51758f465c328b5c4ff2b8d456eadd8b00a2a717a49fb824aa29718f421445498a92271a789d6610d6a04fc09d8f1305b5451631e842ea25f432c81a8ff2a0ef41dc87051298f321c7a893cb6919fe05345eb51118f7a1c8a7b5c79f1ed54416b0489a68c7b18e431e448f8a7a123a21ed00f087a46ba880d1c313ea43a287ec4e30bd24a2a834d1bf20d247fa867d5092a1a19f42ed50c98692581a16bc2d7109e2f9a84ec01f0fcd42663c085db2e8d424e09c8164a0f71b6c3f3507793ea46ea4d8c38d0dee272234ac695136140e681c9726a0e71e64526506f8f321d526eac38d1ba941ae8c5902b03864212834c439205940de81b81c32129418e05a89c0a0bb1e349f65039a9021942819c1af1f2d1c763bc876f0e39409695296db2a6d40868419029038646227c1c49f245d2f9e3cc8f8295eb2fac5f384fb15e940668e78d2d21e1404e464846ea01b17dc3a489c90cc13fde0fd81de84ff090c13f458f8cbe163a100c303040122d61f488b492bb12a44ae47b1803e1ec2270c60909c13fc62f7944c841312f4104490f8e02243a0bfc17f276527563cf89d48cb71e7432d496d8f1e25b27f3c04b2945195600f86548aeb112c2ba4fe3811a02247f0c01f00693f6632c86531faf007c2ef480b84a2202a537c21914dd095611d825491e300fc47841a7847a069a71ac5671c691d7e1bb875e810f007c043488babf2222a48ac01f122929ce2198a729f874bbc90e4e6d895639b2661cfc3198640ca7e1d1cf23aa12ec838497d803e25f2736c4b11cd915162a284549f7f26148dd4eb79d6e43826c4c6b51b113eee19895f90f2d3a1e743824106593ee68fe902b087246f26bfc4a31afe47327d6c32d066609146454919abf2246266ec3471b092de61a2834317152dbe1a18b6e96cf2de419b964093d727ac5b3497792ee337459d83371695337619e834319b92d0e669833706862d0a476c8ed16ed3e9e19e8d4c8e4300843904fa1827e084a7cfc01f11190bc635a836c85df0bbc83390c105e24522737d235243125f640e8e6e8ec3022c3b0876912fa13aa506c43f14193e5e05782889aef465c6bb935113ad271e4be89c693873f348de83f12441265e37a8b64926724cc4e18349132d3e46ae28b192c0e318241ac6590f3620d43dc88989f132c54650834918b93e1e7e6819321093a7e3cd82510012090474f4f859efe37026aacd550c8d3626359814496e7373c63f8c53174a36245b94f839236164c3a186469eff033406980349eb730946149493160131a60c2891e89ef31a427b8f5b162929d600f8a750629140e9c28503162a142c6364f7b859257427b6d5b9189d3dae39a86469eb713dc27f8c929eb305840b180349623530406b93a689ef31a427b851116213d4e8c79005088a45b2634cb0918da13ec6344f4d9916183a7a3d503049d3d0e338867312ce56a2405c009101537c64928df09e7b1dbc3bd869a9e673e7c0c990629e5f0fac7c74a7582c629d2527c01f03ca079c027891c937f00ac0588a4e8baf24744df41e3803e175c0f14335871a1e5c01a8213027e0cd2796cb8904253ca61fc84ca9c5f00ac9544dbda74e4b9497c8e2e9b6f1e0c0b34a4f91f6293a5efc9751b7a36dc2af8bde92eb5d6c4ba491392265232792c3ed1e9126c64d896110bbd3c8637e860e9a871bf46a14f1ba6823fca245c48b02dd3c4e1c582129e1b007c01087529e131dc4a2f41cd839a14b2781c7832bc51516218854508b506e605881b908613bf68f691c107c6489a4aec03b12b93bde17f8d629dcf15142c24ed781aa00d2766d4210a553adeaa790ca874f0e641d34eb58c7e191a759cc291662144c6864ea99d523fc2758c281171226e2754c43f22d53a9e9468b3e9d3f098469f4e8f823e2dbc5a1833f16b13a2635e830e9a7f194c32c87b91ba932be37a8188823f32bc19e83491a7d046608f811894a32944180c30105fe422a54bc21f152d3a1e64583308ae3116c2b895489cf7144c68c4e7189b6191a737c6430bbd046608c87830ec139b6661909c926301444984e698326057a732c193211139463c087730e411e2e38089028e771e2c39d44e98f0a08342744e3b8ef238ea721c70f238538fe7b584351e5d38f678d84351e111be63cd86f90c8d182e305871f0dee))) (q (ReplayFast.packedGroup 6 0x4f366028c7b18fa490633592552d21280e5018b892df932b665693bf02d10d9e340810906cd32b69e688b9195939ee31b93e52b9a4904ae84cad94a24f349df8645054e4cb46568e7b042a309c87b8bfaa4ab088c92a4eb385ba0b6c09f93229cf730a4656878f1d6639ec2898ae7167a4fb458d53d184d24f3e12c82b6a79b29449e35267abfe305a5c6c79d0ae61fa2151c2a32b99280e50192672df91aee35d8b8d1a314f260288e0702d54f1e9dc8c28a77f50d47c8455d982a308460d8c1f1846157460953bd84b22cfa9dccb010692305a9dacd23167d1d6e1e2875a9a470964a104c7998f2348c59a534b9602309c612934b18394eceb3a91a4a75f099cac953ab894a397a9d0c8f30a514cce3b89332a7233a1c59f5385aed60bec17f90bca70330a4914d36b0e221c549144e439c8646fa9bcc26504d14dd66458910946f28dc134518784c20cca5dccbb906922b9a8c0ccf706922cf256ec3ff0a67549413444a1a31646448c09187094214cc56e421184221e24409536d878e19f42345367878e11a26c1d4872c1d34d669a8d82a6cb204c235867d07b5435e464881294af295c02080471fe5295e82280431fd10a4652b82909d2f2d3c74b9170a1a74a248eb4bdf803a55d21facbdf07ea435c2f290d28a93134c26885489e33179c78c493b927611ba9b1c38b05b13efe7df90e0a47348e4870535b8d420bcc82e5357a17a07247f953538c0a543282ed50b0491332649d892108d5331e00f8e7312410f5e72e83d699731e749ce4bb797722b9c19e8bb6996341b484383f11f0121066588cb9199221046634e7b98522b142898a7c94af071c0e48fe893cf11bc4f38a569a4739ec6144d0d9fd210e483e45d782c6175a656cc29195a2efc6918d0d20ba2b12738c6b71ce145fe8bf83fe97e347548fc4975a20a1b8a060c97517e203029a8ccef1aae0ddc5e64fcf899e12426e9c4cf26c1371610281fd03bd2b766e28add1b0221d46e944adacaa12b41f683f31f5512b68df83ef1f9d0d9e1b384ad042547168e286469277040c49d406780ce11ba91cd751237548ce91491c307e23f4a909c2272f0d477e23781032df9103e3b9840e914b533c45244798ee211e26d6cdad2a21476e1e78f209c5f12349958e2f0a9547560ec81d30425471e3a389c1124a1a0a8e2c80b0d0539c699c853f1ce220a28dac5f3225b542c1274fc5a3fe0fc47e250dda37e484c2529228872f0e5c1ce91b89f072cd46bac34919dd35ce90c921f096e46ea5abc7b90ea91af635e94868ac72d5c2b185571ae50d9e109836712a52fb65f68bcd152a21d45f14d1f8e6a43725efc3f50be617a48ef4b91878a0ffa2aec55d108120a635b932e8743455489691c7105246d21cfc39f07412e3668b85591a0d0e7e1cf8b8d096e47125c6c39f1f06475235dcd1f1a16155c68640c192ea03045ef4369a9c21afc1b443a1a4720e848ed849924650da61b583690d7655ea5abd5991ae92d2e5a58b9116ae21045c64bf197be15742b48bf0a69f484491284a523794d2e11197869a3f158c2ae8d1ea6931afca7092ca8ebb0e1c3ae5341817e044299ec35306f9407e80f90caa66f44ac8a791af105246e299ac0451fe54cce3bc87810f0a3552792cef31e4a3cfa501c6351405471625091c493f327e4a835331a55210f2676cc2916660d24676528583ae28e261ed2850c95041e0838339068e30f2730c2e505ee3982801d003269e42442529074841f18fc1b2820f10ed4c9e3cd8f3d0ea54c5655780bf175d108e21184870bbd4c0e3dc8752a487003c10980ab0069359e1d292429a7734ec6b3833f1b3d274e05589d2a6033bcc6968e76a5e748fc975c01d29314ba6ade8c62a5cb1bd4abb495d8e1e17944ae4e7d89aa480a6c2d215094e42226a7d027094e3fa2694cc53069231fa669cb0f1cfa353c19e8d8496b313442a34b4399a62d0c5ac83391a514b7e393801f0ce219cc69952db878e0f3c29352d995c60cf45ce4ce399c629e2964cb0b257b314c19e8c3091db23b46ba5293a5262c5295cd72708a54ade00f92b39e865ac2956d2e32c1a0452949cc5d067a30e2671cce315413ad6a7b8b0880e306140384e89899e593a726d16d230210dc8c74e199d12065a5b7c62b1c312b2e565964516de30a26b7c4451c99041e5818b1906762c02038c10700e13596a7c8eb51bc90a361468d6495972b2c6b74e4d808a3932945c62b1c994a1e1588832a50b4a4c1d8527995422acc1a48a78a4db598c9545267815a084a92fca410e8624947ec4a25974202fc550454588aa3c3c2a2836e86c728941b14a3baa8a2c3a29ac3b10a6a28ea92bc21915114956113821d14ed38662f78e19049d493635b848c832f0c3c0cb8314a48f01bc48c4c79985214142868b3a974b540c1254471954a31dc5d28c7918ea306c62182190ebd0d461a88471049d137e26f8cd8a48b07740704edfac3e3b7a920cfa105b948f622780e0a46b0fcc7d4522f8c565bba13ec27d054915262a48212a417322c1994edfa8420f5476f86090665481e9ea95ef0549481634081090549283e0548a0e820b09ec08252038c8e249438151f980325aa28f7cc8b065d474e4f09506826b578c75d8135026628bca2846d39f420b82366c6d30b6a1b323bac11b0ee947362fb89730dc546cea1a8168a363) (q (ReplayFast.packedGroup 6 0x1e742be865f16ad072e10c80bf03953fae2c1875880fb01f49388f3497a31e3c5e84f9f8c7e0a127cdcc8f0c3232420f2c22b03ca05840b18f9e9bc73e6c8af83f1229d2f865f08feb206d2f868339007038a46625e8c79319451c7600f8de30e3a25a452d48e18cd623824dcc9b920592f3e1ec851d07b92e2e5e78bd0941b12d45c549b9a1ca283491346058c0a2f82036c06d031126267fb89b91fee262261fd5ff187e499a892c5292cce14ba66cc4d319b1180e2fe860322494a0e92e926d8bfe095a934c9c10b0a1344b644f9f9f3e4752754c2f71d5145ce3ce8752a2ab24941ed4bf597ea432a1d0d17322aa0b941d04a0d941a47fa4a3c9472519495e0378268a49b1d0c3a492029daf090403780349123224476b80c0982f499c60f8c2517364d5460b498d8b862632921cc9f0c3232825e8d65717a1490699984ea902b10dc40a523997460de462851e988aa4b5460d51db887a318a61fcc3f06ee2e82804d3a9054a4814b274ea99d5240228e3d3a904d134f61dd8b5696c731dc63f8c6318fa13f46394229845234f2567c22916c6087c56750ef842e495a84ac60907b92d8e1148d3d16c5423681790890386463a6a1c6731a8528e607081db14713d3632c86531e9a285a717ce2f1b5909be1fa826e9a7b089c69e4c239de6358c73b4a65803e00d453280da94234d8c5084c15983a306c5fd8c2310e63052827c0e100a24a12823c0ed01ee2a9a7cbd2eb2bc509be55b900304de413a37fc6ff136d281e00c8025079115be2b78aec913b281c44e43fd87fa2d727c1c9c923893dae010891b136d3cb640582648513126482340ab85123e5c0558f2c9e1b48a49c28c289dc32ee46144a2b854a28ac4f64e6d815a404a22ec5e908ba187a6b9c2670809153e75d854e9ae347a47e690e328e64882532c91d0289285e1c68a64933f267c4b849419282285a69fd47f14a1331ea8f8cc689e313b4278448b836a122a65fc67d23b531e63d192e484fb0e247b54101820209f2151c63b054528ce1228a329797090c5e54b738e462dca5eece6d2eb92a1e1ef8a8694c314745304a3d871628f25bdc219276d29963cd8d3e83c708ac0f14a5f8a222f7251bc24114bd1ce61228a648d4b0bb435246678bee1ce22b1c7991e1913862b18d708943199433387fc890f27549f24425894228dc24384e11dc21092270cce9011a1012212c1d9062a0c3c09b84a116f6282c21284e096f728dc0ec84a108660e7cac382e31f7d121e2508a3703b210cc1ef848725f650d40b48a5118f22dec7df4487894228dc0ec84872e7a35cc63c8cbf00a229426b9d08d185235cc7c14487856e128451b81d92e7a10cc84a8c790d1a32fc52890b711e6348c00d81692b86121ca9650959ae642347df506b8a262b8a661c8d50d992dee5bd8d2d198532fe63c8a512a4242da51bc1d90afa12840ec843307be561c83b491194a254b485b44a183b2197c51b879d0afa1d5423c943103f6195c25089110e624f324a0c34912812c9e5938cbe87930f2449d4a3783b2128484a906b054e0c5418781370712195c32f879f21de1d1c2948ce923f2243c0278a36a1df4cb40fd879f071227542078479122221da84ad43520d5286e0218a1aa0d714a415b8d2310651af68b68d2d2179128635e88b9094132b648e81e489431af428e81d90c8a007c2be94310cbe103c3ce8b8d276207f40ff8755249a05a439b87b913ae5624656844d26ce1282656c453263e0adc4b5c25d05491af64b586bd02d12f06a41820b29091af6a1a81d90d7a25ac06880510b0611e400f82b7167e1e5ca4146bd83b2160ca1a8dc108f21af459f948325711af6a1a86bd0c8a50342948b3f09da53bc1e2934a8d7b076435e896a977f09644f646bd8b06370423c90b7026e0adca41947f0d7a09e47f1932904d12ed600d926893ef0b7484a82da92d7007c0ec8cad177e14a4a1a8389054e29445da92eb13ee197c23c879f265a3dac3aa896b03f61ee4275860d1a852ed6a1a84ed0c8a2ed4148c29120d52efe5288cad03b211242948bbf09da19149a54bbfa7320f140fe84690ee60e525dacbbf178249045da4cad8a524ed415b46bd826e1af23b4d28d0a511af6a9686bd05b118be11787b089c33f8c20241d9a7b61da427081d919d232b2270c04f080907663b483df27620764ac38d73247107663b490ef27b607642bd81d30e8e1d34656816102c625cc00f862f061e065ca068637254a0fec202806524862034105818909c24e648e350efa7b625cc656816321de4ec43b483df25061a34b7d92388ed31da445c926ca79b1cdc0cb526d8ed214749368b8d27b64ec475d96fd195a33a402793faa4db1da49ed93b1195a33a402793d08ed34f6c656926d009e1da4a1a8ce88ed349b49ed804f003e4f3423c93f50f7614a475d8768a7eb4f3423c926d07f24f6c0278cad12e605842948fe327ea4fdc99c84eb1b8251549f5830ea7ef511439a8f0f032d4fd669182b6a79b25cc9ed926d009e43bc294917b106549b69fa932d03f20a9c9fb93db12e60ffca6c93fd01c213b432293cd24da10f29fec58524da5b229fdcadd22fe09a2936cebb24d94fdea1a93f5a7a220ca9f7c0bf15514fb631b95d127c94fae70380e1281a0b828cbd197240939f63a687471cfa27029edc31519594f4e0ca81991f01) (ReplayFast.packedGroup 6 0x417e02896aa9a4b0fcc2dc85b51a4930863ca837c82bb071c25c804902ba4c4c1da4c139832307454d8c13184e4f8c6104289851243aa82dc28905fa0b9c82d849920bd2b7e56f93df15990a8e23482a308d5464614b8268a25b48847e690e313ca46f287dc08f08093ac68c6870f23212e767d086d3173a0c944d54db78bae36da1b1c01f1d622e240db83632e912f9e86a8be6a19b085c10d8b06870b0e141c08c2ca0f7551c528412f985230940978c20a0d706dc99140298a0e4d740144f1f9e3e322a821c5df109e0402794c77b1e524c725c4cb8913a503ce34f80f29fdf077409a4f5b975e200c1274f03862a0786187805103ba0782319c5f70c661662775c9ff280212b2548d1df2a2118ce3198a909d53003403a87e09cd30c0c8c44e5f8056006c13c89ec9987330c42849df897a277a374c6e92751395617e8e68995f0d7c0c98cae9af7070c0644d7587de358a257c4af038e056266ec04305fe189c2df93a28cdb17cc01e866c995f4aac04048ef80760c244774c69aebe0cba5f0d58116012ece2f483eb00b627823bac77525e52ec637b912893c704744f14baf919e51325d5c5e30c3a4f7494b4ba985664a120f4c6470b3250e40f44ba7812e3954a0493f0974b13b4b6e868c97474e3c9864b79961e2e8c5bc8cdc974735d461447bd8f321ef48394ba19d523fba5cec03504be0b824f3c9e725ad2e6e3b897b4973301644f04ae38bde2e920c4ce0703112a3e36e852a84b7096c15b49f3856e0a7413449a5803e213c15b499399b2084a4b1cbdf2875258652a875092bf007c6348dc091cf1e043c4840f201a287246dcedf1e09217602195172ab5189e2f982ff225913362bd87350f3e1d521d3c8e71cbd04be42e8c270e0a3e4458082a717f619ac1c381790dce131428982230f1e165c2c395431eb6133445388ad25ce22ec92c88db13e61a9c335838704465324076970b261a0454bd182950c4e4c6c2f1809500ee04bc1d3485d85624ee2407d3ef18e91f366148b01184e30645fd846315351f2ea8691c68f7f1c5438890fa8f5b15a42b38c8c8e4b0c9c13246d1a6560e7a24ec1e717c20322144c49d09660a2224ed0cd093a410a349c39d132519de0d2937a8ce70944004824120f519c64d08cae8a03077478140c981922b8a1dcc6530cb24dd20bdc8ad03e64e22095c6a102561b42064c671056219cc54780c9175e2ea4283822312c6257c5d887932bc2229c45688b325ce496446d8677054e2e641dc866b299223dcb85930d0bc63d7c0bd862b101e1404a82467781922ebc3398a8f1752141caf088ad11b6496445392e711661e4c4b1895f054e2e6433594c92e160d040bd4673855e19c65d0867117664b641a1847d1735032645c8ba101920d245d986dd06862e6a064ceeb0f46032452a89a125b21a4a231c0ed0cd6249a1dcc7bf173103263318463174603245d983b917620acc33a8677151e2e9c5cc8ae300f2087c97187d90faa223c97383412b3e23dc5ce8bab04a250821dccae307722a3c0648bb30cc6118c5d18d7b11be1f7403c821f124e4b8c0768672877303245d987ad15c50dc607792e307721f52064c7730f021c9457187cb0cf22e9cb4780c9175e118c5d187890ef61dcc28f8bab134a0dc23e5d68f0f9a19f45d387730f121dec4928ae301922ebc2318ba30f96147c5d58371819605a41b847cb95c6118c3e58ba28f9b56a44b080208f97032c0b48ba90a16420a064c59701922b8a231cae301921f2c231467186922e82231cbb30f022b8c2a980c9975e03243388bb281932ebc064885d1761032628987cd151e578445680c924b2118ca5546718ce22ea2775cbb30f970d24349c8b917410326571821f174e1a045cc80ed0cea2ec433183490a26550c5d0970b114e22b430892e724b24c3447b97a3022a140404a803900b203243e5925d0682095a231d06b044e1a4c971803901de1e3c33195bf28ca229c04b92e710e2118c57183491742140406487cb24ba0d043319675054e23dc5cc4693a4b222b4aa18ae28ce31a4c3388bb08d27141c3828693151e1f361598bb10f9a141c5d447cd8446198cb4886450f5a2ecc1578ba1068629c45cd47ad86920abc5d0469384461e4c331896312be5784b4888a7115a22cc973887124b2236c34985e302f62e643408ba71dd651946fe94ab00ee10fc04b8f350f9a03220bdc5e30446161c1c380ed11ee4c34bd1811500b217fc3158039012a01e430f88c124ba1eb40d3946b02f61f22339cb990d022e9a338c9610ce219cc42e8bb300421e04bd0485d86920ac45d045018a020ac45d8450195c60d041538b990a020abc5474501aa8622b492c822301da045403a97a3173a236c453887125ce22ac44785130f1e5324335970b087e118414a861104a2095ca1088111756217428053558c6a5da29a5c1dd0ee94b9631582769c83011472093f08e431e644b486570e414a169428c5ea0bb17cc82e5285856647c6b768c3a944f1bd45134fbfa3765be47df516b98664ffc5fe515bab5e2c52083c10722b5335619e834319a9457e62a8c51180230b48b58c58887747048d7843b23794466220978e92eb58f44ba49e1807a54ba26bc9e113f101b626b806ca0cf160c0f34067aa4a019c13246038c0644648f84fc187de3f0241accbf10693f061f08fc0a06f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x39b62ef87b913921d5a1d3c5ef10fa0e9a734d1ff086e46fa28dc597032a146a397c57b0d7d04660ad81188c0318043974e61803e41aa016c02d208508fe1ce823e9c7f056c7f74d858bda5f026bbc5e72ce119de2af86768df7056c82746c18df61b021e4c0270791083e3b7820e89bf07ec26f4acf811e433a430c15b10c108a656785970451353e10e90ee999318dc9b441018cf6040207ec2b301f9330602880db13b7075c0ad89da8eeb056c3ba45358bc614d216bc38f05ad32b60268cc896b32d6470f4c3d8bda30f25fcc4451b09247e2228d4e8d2b08ac48f44e989d21a521e4c0190791274e00f8cac922717cc9ad48e58f36497a107c77b041d218e00f930289bf082c26f413582b604d2278c4f120e106ce00f81b28fd717dc8cd4767914e4b9c45983870f920a540b8940e8e5f1bdc481471d81de069420481cb0fd621c444a84610ece23922bcc42f1cda10a2243c2170432086c5404231a1ca3cbc86c40fd81fa274cb5c40fd8462363c4e98cc101fa1c8c4318085090e1d1c3a685790e5e02d478645798e46023ca7a8637048632f414289ff016a3754747448781fa218c0908d768463274c6608231050b1c8c786423193a6171c07e808f0c6e218c2198cc105c608c411580d7292215e4bb1831514124ce47df423181fa33040458ce881fb18dc4e982a901fa4f944318f7b19821c746c7883281fb0aa431b8285005603f4489886313a6330412193ed05ba38fc1188bf9090d38fe2e78721167d244e43182430cbe244c31b824305520a149f293ed004600ac71f920a90c7363c73082431dc6218c7344ee38c6e0aa41414e6993a6330473083bb0e46023c15482672e4e39a44ff8eeb2a1a176ca1080b5167d39a656595a51d1d39864e98cc10c6e0eec20284ad26d2398409393a704621c8c13482a9265223e401182652b4a2b2a730c2a928f9274e15489d29c7b58945e74d95ab3a43e24e9c9d3011e365471e4e3fa18e177c13082dc9b2b274c31b8285015e330401594f50f322ec4b1d961913c5274e6ca89d30c6e0a140118e3f07764de271fd72728fa114a71ec52f13a632e26cac9d319723304a3e89d327ca275431b8285015e56945d8826904c25c9c6ca865f087a25fa6cac6370486177c16a876893a751f431b95cd1982274c14293ed015e38f45b593e505aa00acb93838d1b2a38fc1ff874d0e8e18dc12189250bbe197c2c28a612b9538fea3e86372b9a33044e9828527da02bc71e8b6b0e9a351a71ec38d011e278c0c38329225214aa4e9c63729ea0a144e98b890466149c0478adc93a753d431b828500564fb4b9385551b2a13b466082430c8a38f44e090630cc60b742e7960912e640dcb2f806d13a608c44bb8fb7169938f6057874d0c6e090c3c086fd09b21a0c4e9823324d1365631b8243045653d4154947d20660a149f295cd2822084c00d802328ee4c842239063059213646db4cc1998217dc9ea81210e9e35de15492b8998335dc2fb94f527aa29046604d778bee4f54a7a829b27da1ad4660c58f04d12f5615796f696e722e42944ad38f323dac8394a4f855e0ac43cf8d9d15a622e46678d9b054e4ba45278e091981293e527943517a9293e45c8d9b0aca3652477c2f71a591a0e32f87b91aa9174e3188682895300f40238f8088d3420c73490e087ef12a447743d3a5d240a2108c21121ca179c86542118bd217d48df41038cfa11a440981fd0206182410883d326da19f423483cf0c125d621e9c7a30c8e1c7c3a285ac820749d46bb867d1026040c0fe8469079e18241e985db26da08442e985cf0b9a170c1fb8a4f14fe1152527c67d24ea176c40981fd149e4cb415b4a4f8b8617342e785d30cfa49d4234821126da176c1e98609079e204c0fe81031aee19741fbc073076e4a641fb86610562270471e87270a4a33e45278b7287ef4b541fb82b119f22a941d6cc53180a0eb463d43f7954a31fc6318c7b18fa089c1fb4e3da33649326fcd469062935de33e85db102649d40fe8d770b5e4bec15b4d778cfa11a41e7936d0a55350e02681212d4123c61f885e711e1308e38992dc8ff30fcca8c92710ff12d9e38a8199254523c6a2e800b11e1229603282b314fd20d60cc89e08f130134b4f478580b654aca72477f94fe3a0402f806114a51dde00f883480cf202c0334739a2a20552333c4a71309177614880c889cf4a3439c94208847079c0644411a7524814ad09008847f08fc2084389a6c20cba15ec183065908369359744840f502c50e87e682d71dc43bc878103d1056e0b58f5502b6081c77984a50ff63ce20adce7702d63d5405b815b1d823bcc02588a52a61081e0b5877f0eee1d520ffc1dd247905ae0b583df071a002412881ff071209a404794db057a3cfc6bb85af08460b8c4f5820724a6308a103c08f29b6007c0048251041a1e243bb82070f0a17746a184e729961fec3338df888470e341c48b3e857b0024128816b04d2023ca6d868507be0e3492783f91de639dc6fc804b2e260af41718e6127923b8c2199740857b0af473b8ef31d924c0440084330f66491471f96711c7905ae00482510f121e140288b671e7e09a4090905f003e2f7ca6d809102d601944b8860f2852149c29793f30dbe108ca654b678012094413484ed1e4a2d9c21996b696cf4c041c683891aee2d9a792c4ed1e49) (ReplayFast.packedGroup 6 0x3c9c25b809f113e15aa0f7c76b0b1207bc0fa87630b0e4ec4a228ddd25fa2b82095c59106123d5c31a872d1c92350cb8996a1089a198401b897301c217842bd84cd037e4ec415b920504b24fac18a86c91dfe42c47238eb9097604aa364cf570e8220ac3648e5704123b2a415cf570b0e375c6f58df7105633d2364c3f111fa214442688d50f661c3c3644741896e12f4729460b87c6544a2c8ce791dea3d2c1848eaf1eae012c2c8860b1e4e027c43788090b01182e1598e49089a3c1c07045918566161c55780b7055607d40f781130faa4b9c77a86990d0a012c7ab8f4b0bca1dac2c382ff0e1e1b146ff85ff1e223a6447b806f0c163332184d47d05563d5c32280b701fa1d0456c80a70c6e3bd49b485911a865c4c7018e4f097a39e47a5830913c92b663b5858d03de07d43b1858715b64bf46e44741a8fa03f405b86450ed616342c481ef03ea1d8c7de8e25089a49d43a08ad925fa371a7dec2ab28f938969d88e248e8356743a080fd27364eb491e4f238bda3c8a1dec58d0b16016c1f283bc882710dc20944178b1a105cb53886e85870c6417382c2833701e475993d703353e9e341910e99973d3c8944cbb991618b2659ce69244d2816a4082b68d8b1c3c362858087d31decb94881285130a2482d82e7140a41821f3cfbd07ce0fb47e043e799660fa41f38fb2996748d48d54be9880e4e6a5a4cbe916920cdc59a4c35986a0cf45874ca99a66290a5f4c34317d12e1e7d38b869647332c5918cbb06860cf4654847d1965332e65d8b230692332a863c6470e6a3e6a65dc2af055232ea84ec51d295d41c6504849ca0d717bc924460fa816183c7365063853e0ada827c01f12d2028266bc2b712d719fc4b54be9867a335a1b0d2bb06c2068c5f4504397820ada820c1032a1a5dea341cff9088a447a004c0090d053cbe0048f2e9473002451c4e6d801239b251ac00914691b4e00486d286c700241b1416b801205aa345c0090d1536de0048db6971300245c449bf801226fa5cec00917392f9e0048be6840f0024103477780121dda3bfc0090efd40f6004934a8a03002428041e9801207a24f1c00913c518ce004863292bf00244af44a9801212a20f2c00903c940ee004915492eb00244ba4f8380123e0a66cc00919b10d9e0048366940700245014e7d801239f2055c009015539ee0048e7a87af00241eb454980121522414c0091051175e00485d697e300245f8503380124712738c0091ce1403600491d496b300245ac48e580122392529c00914a5083e004820e89bf002426f50098012480a70fc0091c3d254e00489529fdf00248a24fa180123e8234ac0090d2918f6004863c9fab002484e4fbf8012418a7cdc00922953dee00491049e9f002480649c78012271a3b0c0090ec135560048d549be300246f840e38012038a37cc0090df132f60048cbc934700244d14a4180122902521c009148501ae004806a933f00244cf4a2f801228ba2cac0090b29163e004858e924b0024492462d801218b22ccc0090b31272e00489ca939300244e445478012151a4e0c009138126f600489bc90ef002443b4899801222627a4c0092d2926ce00489b2935f00244d749ab801226aa35bc0090d6d269e00489a69cbb002472e499b8012266a4ccc00913312126004884891f7002447d48c38012230a3f3c0090fcd1e0e00487828c8f002432342138012084a670c00919c132b6739951f003e3a041fc8cac932700244c9400f801207447ac81d7001d13c627881931fa93bce58c8619162d122e01594390dc6122c2184edb9f36319a707c5ef1c1d3ace10f93e08e7f3acc876427f84fe1cfa760c3ed2e993ab69e996529ae348946b8870f24411cee3bc873a9cef0024a6e86332f41341e0b4906496b7086c5ad4b458db21b842ef4b3196620cdc5a24cd599aa34aa5b8ca5129e62272578c1bf1a0e2dc45788b309a0f05340a78d0685a700741698fba818b002426780c4897f04a425f4e59a30a435a41bc4b10966422a25fc1bf097d16ce41b883b24d6201412482470b66000c13b48398606011c41c4e2581fa03824abc3df12ad0bb6176929c9adb4464900843524450a8ea409727054530ae1df94fa8e4f1c9c6b242f187ca49da057c637003e4ca430688f9015e177c6b682f097030d0c6284a93a47230624a0c2f705ca0be4820438187020e1c65d48e1901e0322469d171233a264486047bf8f7e40ea2b7c70f2115121e40288d501e5025e04b862928a50ff64a083fd17010e3e2438a930add0e3603294688717133c292415b8bce512a004c15b29ea0e2c1c680092806396436e94f284430884470400980120e2c1c68edb1d5a3b0418c83551855056e0ad8f4f07160e3c46986250c560a0c75648d39de601147a48e2511a620249828e769c4b3bcc7a485e7088a193a0adc15b1c4938ae35994d882b7056c7154f558e8a1d2c4054a358bee28d440e85989e7f133c6f64f2b8e1e3cd20c8c4cf1e55062e0c8818b25fd13e627c8dd8902b17b440a46cf876621343d9885111aa1b3c2dc903c9e57123c0158f2a9e730fc4ba0417782f205da531d00f038645b21f5c8190a5d01f61f5805b00f928e65318a2f1471262695296db263d12a66e28988807712a4822803b1f1d13de50486f509ed3cbe06681d10f2e28ba792c66b05293b8e2fe83e70c3d)) (q (ReplayFast.packedGroup 6 0xef60fa80830d664cbc02880050b1a02a40538965135613743fd8ebf1e3a3aac785843510d9061611787ba80d307d40288069030a075c3dd406983ea007c09c8051000a028c01a80691e2106160fa80830d664cbc0c283bd0406029466043bd83ea020c359932f000a161c10984dd0ff63c742558c8c830b04e402887bb003e07440eb8f7f111a0614109420984123d2a1dac09f28d1082673c83ed0b16161c79d84991fce214444987150a2d04ae2f3803f076650dc42a40059e963bd400285fd0c161ebc46094bc800b3d0400281f501063bd479d812b0b8a17dc7a88f4b1cf20f8c305885b0f5e21a442584131ece3c9c2208e131e8904ae77a872d0412380c1da87af1096216c43481f5009a105c20a80051e763bd41db858d0b12161c21b812b1b4e36846d2865b276232b2095c0830d6607d40958f510e9e3d1400f843509723c9c72780a9255204e4464893a8257020c35981f5082604aa104cf4b1dea0ef4104885e882f0ed43d7884b1dea1cb420b43b5876a3bd220bc433086e3bd220ac0051e763bd41ef84151e96182c42d87af10d2212c20b8433086d105e1ef8083086e11fc7a2874f1ea2104c20b8f2688ff023c0fa84350f123c9a21bcf671cf1105e04186b303ea382c70984d10e9618f220ac3b707fd04ae793844101523d1429e812b1c15001677a8005093e129c20b841503dd105e72783c383ea020c7618f45061653aa002c00510961ebc1da40058b1a16242c584152cfa07bc240847f000a003409485b50b720ecc1e183e307ca217c4048e0d1c9e020ca1d82e306163b24731441590fe21641dac60b1e950e9e253967c860f17dc3a48657124a177a17ad31518f50bb637a871b0a8e13aa0face271dea0e9c7a88445010607d472782ed1d8604dc1858e791e9627d41f8943b1c050bb671383a71ea20c1c0418ef50bda1634176812902623cecb918ef91e4d0bb671383a71ea20c1c04181f51c9e3b7477a85ed1cf20bb43ff82f510fa0ed476a8f3a876b16242c5966e874f0ed4183cedd074e3d1477a83071c4e16242c381c9092a15b21d3cedd1e8a389c0e48ef5093e3cec2558f4103ea393c04186b329b23c44183872d1cf23bd4713858d0b1617d47b38e411096002cb4641f59c4e3bd402285890b0e105c7a8844503ea3d1425c84cd1bcd07d677a84171ea217b404183a71e761acc713858d0b123d2c0fa8f11086e3d0425983ed082a3c9cb918e0b0a7a12241e28da4886f105c7a88f4b03ea3c4404183a71e76389c77a84450bda1acc2c585871e7e133c0a08e0b0a763c9c22a866f1b720f7c2d185a51be107d67138ef5008a0f8c0fa44179e963bd471385890b0e179c1da83071e8a12e40e2904d273d0ed63a78082874f389c77a8083094e59f4441885111fe3d443a78ef5094e59f444088a11c4e16242c383072d023d1217acf27082e39e2104c8091ee239e20f7c6ab026212120dec3ed0bce0eca095c4d10e963fba04fc06100be276a041c12b1eae389c17a8083013e3cec77a84bd03dd027e2528ef481073bd417a8f57013e3d442f5812b1c4e162473c804b074e3cec04183b5109649bc2098f2708961b3a041c3a71e7610dc793853d1c26175499c8e4f139e22c41ef880710a6020c10484371e4e384c2ea84331c01020e21b8f271c261734219853d25da06f407f819101063d045298e7f0976380a1d3d699074e0c1476e4209837e077472782090e5e3b0a25dc433086e3c9c0908cc685eb027c7a88f4505ea3bd4220969b092b228c42889ef1cf10bd67ab84b71de90bce314906a82573d5c0958f4509763bd2095cf57013e3d443648f3b02563d0473c8ef5088a0bd472781390d9a3c9cb98848f1d86133c1798f110e5a34b217ac6c91e7617ac05b8589088a4a2425e84951096214429e9731104a235476182f513ba53341a08b84825739e477a84b1008a17ac22283b510aa202405b84ed0b223c9c3648f3b26e20bcc09546c98d923bd2366c58d0d991b2602286c88d9f14f46da46cd8bd63be2364c44511e915ae3878cdc83eb07d479145418a82264a073c6b710524ce4268853f0c8d027e77a80e71eae17c404f8415096e3d142b58e4f01ce027c7ab85f1082a129433786c91e761b3c36684cf2d7d1cb61f18f4a8d9f3d5c2f880e7013e10542528f3b0cde10e42c386cf12e64ce45c68c7a8d9f1a6434b8e710d9b3d2c1f18f10813f027c71346c981ce027c7ab85919c4e3bd47a085f109621052073c0e71e4d15ae073809f092a3d5a266c851038a5af224ace271e4e3bd42f884bd0829039e04f8f571c4e3bd431a8f4b09763d14224874d1dba039c252856b1e7625cc29e86b70cea10a2073c449008a039c78884cd100a125473c456b897a12947278ed11e7513362c585871106224cb4c8f3b03223d0438683ed0a2d12ee2c48587084e110c25b908e882b10e420a886727810c262f886ce860f389c7a284431de9039e1f180e703eb4a84a89412bae623b0a04fc09f02561134724872d0b16161c77a865b191a324c63d8121074a2e44636409f9e4e3bd47ab809f096e129425e8f451e7607be3fd8e4e813f0c24757809f10d6228c44188d51eae5a6479d81ef1e8a1fec76e8e4f060e1b343878f4a83df16242c384350ad504ae2c88309016e19147ab85890b0e04ac77a81ef01c248f42198eaf1e8a) (q (ReplayFast.packedGroup 6 0x98e2c182451e3e0c9c194810114a60a64084842b1c7508b65d2852916aa5bda0d7c6b50ee606b411640d78e9e1d243a185f70062191c31695ef01ae079c0d786b52aaa04cc9fc9325056d06be0d780210e861d24018874f055217dc32380b50c5a57bca60801f121634744ba41af8e861d24018862d035e1d0c3a480310c8e17dc01081330db20a9c8a693c681af1d0c3a480310c8e18b42fb95ef0042035c06880d904c650d47dd82b702661b6459f42638d6a08b609981af999e0ada018c031045a1d3c0d7802126aa10f4a1a96f6845b008400f8e3303c750d441941af80621abc00f874f0042078c0eb81d100a206bc08d8a2f01ae3cbc4af83bb0e0506be0f182a1299639240d7801f0bee1d3c01093b1037e098c32b8e332666493c294822c84c7078c15094cb1c9206bc01885f70e9e00849d881bf27aa1beca069555045a1364294422da41e48648fd91bb090645720f1c2a1045a078c21b81e30e9e296415087810e9208ac4e341e384c60abc13181210e9e078c01282a10f02033406985f7006208b49ea940d035e1d2401093b105ca0b8c4d7914c85cb0094724801f0e921d3c9e3830d10ee1e2c294963e84c700c411685f727aa1d3cbbf8a590d5e1d240108ccf056e481c12c82630dc508b63a78a59054200c43578781003e17dc3a486571c66163c06b80d92666177c172822d127e1b4c6f28a2b2da908b632b85f7003e4ccc35780211c661d0c18393b1045a14a44ff83fb1d1d0b96a93859528ee08b46f28cd685431abc3c0801f0e9e511469c96bb0c6a182437e941303ce11344f3426d82361a52131c6fb27d60c320d7c0212762561a018c6af0f02007c2fb865311ca4ccc00f86530cba0acc2fb87430e921d3c010826d07f606bc2798030835f007ca2297151c5e07f480940318af25654b1f40218db600843a1801f0062194c48d862c8063008400f87430e9e1b5436d86dd0f324ec40df80310c8e07a44d09435132e1bcc48d896917965aec312940d13ee5114aca81af04c60e844bc8a452b1212648b2913f05ca3852131c6bb09c2312419b82630956125c8b742639a8235342ac8d4a835f06bc35d8c49232645c48c18483229106be8cc91cf21e248dc91691672282179c35240318042007c3a786d50db61b740998917126a08acaf780d7298200c40d895c2835b007c40e4189ad8a2812099c28b08ae213a018c01b0359008636a86db0dba1e6400f80210e6e5034018871903d24b7c42791a72bee24d4223822b095100c63cc8021280a160ca0694770e6e1b7401880a703b64a648d38647134209a43798f13054228f2018c02128ee1b74a0687370062493c22391a71b5500c601081af28221e64a06801f0db62d9486a891b04f61a6c49a40218f324b349d880210062419c09986dd132e2d9437b94f3129a0bbc2ae41338f321b7436d86d5286a008401881e70e8a007c0f4884f103a0adca08890b274d00c60188021286a1e64966813308b61b7422387991fde24041d3413380421b6c00f80310dba111ca1a8799259a1b542aa85830e8a3fbc3238917109e0e9c5d08c1480630084a1a86dd27621bd438c940b0b0625347e183a68043007c36d8799004207743ab820703a21b7401882671e5204ca018c1d700a21b7408c826904ba26f408d8934804300841338021006250d400f86db023227cc15b93cf20c6096c12e82070ce6160c52986f5031100c636a86dd0456046c4a982a90b120aa406680d304561c641318fbb143a075401845898f322d9498e940b0dee07544d14263803e1b6c36e87990e3207a43f3874504c6078a010c2690b12048436a86db0b1600842c18a1d14b20a9408c89348043007c0108121286a4a64051811919ad162e090801f0b9a1ccc103858325321e24080897d1269162600f86db29d2379414b80a70b9a081c13485832531161e5aa921d205247ec5d391ba8adb04b43f04005800a1d9a0c5c0050315151e002875c8a3300149394517800a5c7226ec0051179133600287f6897700143fa41f7800a07da24ac0050f6d122600287c8890b00144714481800a22ea23fc503139a253221bce072e9510d636c86e11191105e3cc8960882b0184a344413884a14ba1e1c187276211e40508528877b295483743a798362c2c0fac34318a504ce42b804f2876024409989e283df05a49d894351d4e14a20c2c4ed0e462822095c34114f1046604187a1003e1b5436d881d0d35020e00f806980d21b543298743146901a652a862d0de21bcc7ec4005800a3c4408c8e791e963bd41f8818500d23cec24f812a80d301a47a08ef5010638ac79f8e4f025212e4a7341859e9604640348f411dea0fc473c85e903ea020c0c28f3b099e38ac79f84911c9e04a444e8193195e34b43f0810d086606fc7394185830a393c1e182e71d9222140f7413d85fa064c09684a329c5046670180691e8207d40268f4b1dea00140418f111cf20fe403281191c9e0d7c3ff887d074e3cec2678f3f2a1204f40a08f49012104660fa9469003e417c0668118841318d4b50844d0fe50616253968711f901a60348f4b032a01a477a84b30092162c2c383ed0a3206f2034cef509da00140fa808304121acc7278051265e01a40c2841313560ef426e8ed8882707d404186b3265e007c09c8051006a215c0c287fb0f7616ac00787712ba5) (ReplayFast.packedGroup 6 0x764974402f8e9e0acc4b995a913821bd43cc87471342363c07e81b1055200bca4a858529c225340cb8d3f182d00be15981b1019243345d489c10e9e191475a84f704662e345018f9508da28a48af833d18622ff4619802f186d13de27b929321ee30045fe833d15fd1aee832894124cd1aae37b8f4f17611a5637695e08d1716fc8da46559a36341a2f5cbfb184a2a6cb858c268b8355f460845b599f6340467e8bbb081215848fe41418282573a2d7d08524223f34910895d2449169e5cd91288b2b28bc739409b80aa026c49444e18e861d244d3830689bf35cc26f85af046a07ec00f86530cb201a4905883289bf5ae4b5a973d090a1c8c1e144858f3a1d3c2d343c38e9e07621dcc0cf014e028c66b439d81da04549a693fe87133fa4836844521110cb62f7885c8657208c24243258e861d2432342cf8b2a16d457742bd80a21e0c76b4279990e2c341a48c5483cb089410f8b0682c74a341ee8609071100ce0b180210066007c89480691e1100ce0b1802103ca2ec489486f1036224d40198197281a51dc167827903a73f8c8c8403383a6058c0d893b1286a08a401091290de21b9439184ed14aa1e64b1d8bb112ee2d343c9906f0aaa1674455888f057a2d240198343066e2c0a019ca1300662ca466d82d182f24df2019c33d00662ce215ec91114263344677803319e5074e0b180210f32414a0d8c163004244a43788a550f3258ec0e982bd0af634e4a2281b1082e137c3458e2e857b058c3cc8021176244a4378822b05520b4419281e5011e031c39184ed2b522954b1d81d3286a4ec415e8a070b150c96a068e7b1ec50af64bb82bd0d76138462492be857b2d3415e864517350b46154822b02c6008439184ed2b5229543cc963b1762074ca1a93b114ba414c837864501fa280c2aa940d0bb62ea415ec2bd1f6e23b469a8b8716960cf46a28cb51aa221cc69342bd8cd619a44208b2283cb058c010872300421e649d88d4683a7058c0e986570042197c0f1c01f20e5074e2c181630042105a0c1c01f0cba38cc9e7891882c7078c0b194351f22160ca1a801f2bae00c4751891d111653040688dc103ce529c1988333230e0c2c9e786551fd5058e0b1801f03c650d49d893bf030615ec5d281d3056e4f3c691949d0a52079415e86e10e8a1d2c06c802d0d923d6418642bda86a0adca4e857b1a4612349e78b9b2bea2f0471482e32236487490f920f23f617ac314921f0d3e0e7411d921b245217fc2e086ca83cb060c9df943502c6074c0f182b7293a15ec691848d276214a49e78dcb174a035c1dd86ab2b4646ec90f9229241e3bac2528da883a7060c9df801f03c61e6c0e981e50e8e194c32c8dd483cb4efc0e996de830750d40f18031277e058c00f93b103060adc3cd81d30d2a191c5d2873103ca035c74f83b904d23704bbf83c31416350cb1f41e58062007c3ac80d90dc20cbc1308e6c83a71a5c48a418380623a8c15588e7030500c6a05803108f1060ea418bc103f6082c6e088612efd058ea1a8f9103c6060c06b81d302c63efc19586fc82c7007c11581ab08f23a8c7bf81e702c6274a0e9c18301ae078c19181d308f21b3419941d38306078c06b8fbf061e0ca453a924b26dd060e00f81e327621b3c2bd8ba503064a3429481df03a60cbc15e832d1e3e3fdc7ac82b3291a3f0c168808f16c5077e0ea80d3019a1e5c51741d383c61b3c05a830f061a1d143a581d30c8e0cac0f2418383c61b3c00f80b505961b4c0c181df064a1bf437fc7450e96191a37ec31514ea40320efc1e3003e1b3c16586d3276250d42bd8ba5284214a490e92ef2ded060e0f1822b03060b245cd955503be1ec404593a6830703ec0c18213010a4e9a369c1d501a603347bf8797133d1b3e00f822b03561d64a0586d92c521b3419983312aaa079c52c80d317391b3600f81831f091b2612f82bc8d5f2c9c58e8b1e8d57035c21246958f361cd482992cd0062191a1b8c179043e01e41b8467b8cbe195c654466f8cf619fc14584571a65182e45c84130f4a351a2f6d1f928d116d60a78153165d16560a781511775018602f806117e116469bb89508b1b008c923458b9342162679682688b0f30645c08b0887e70fcc1f783ed1fc90fce8ee83f31f6915763bc86f520751566a23841528d2017c660412b956604ac54e43b5876a3a0226cc44121c510ee6b6843a89532c246388341185d125e028825f030e4a344d58a3289070b9c7628944886f029ca3643a78fda13321d0c9e304d10bbe482897e85cb135480442a195fa2bb41a28ae6805b1bfc0164263a42a439c84491c11caa3f4206cc0d90dc200849df41afa5aa25fa06cc6b5048a036440e96de81b303643a581ae81b30084a1a80d91dd2079a116d25b2bc1036611680d901a2502c010824504c6240c4194263804251d2116c22d281a5c64053929923220ada116d40b0d6a5554bbf822d014e5154140801d052e0ccc170422d943a502c35a943520864faa0d7c0d7259a06bc01087451dd2191ca1a82b704c63714150822d290a20ca116c021286a0adc131858301ae4ec4714829705ca1c0411642e58d6a0b8400e802b004a0a1c2e6870311961d6c53996ea854300843a28647048a035c9d881bf281a09ec71493330d1a14a42c342638d6a008437187450b06035c703897104c64fac406804d2321)))) (q (q (ReplayFast.packedGroup 6 0x134431647e5934e5aea3e4c1cd15651ede0e68a9a850f0a6c14387330c8d172e29184de875b0eb42e547b180b652fa3d0c51d09bd17760f385dc8f2300ac05389ec8ed70bf417b9064813f013421b809f053106262f38188850718dc9e582828ecf00bc65c46738ce644a23b1d3b3221d1d6e07695e10eb6229a3aec7d50eb74b9c4848f24868b559c8648b3d068a2e5a3a0c3f123791cbe9a7912c8e5b34ac66a8b308e072bf41a18bd2874718a41d146fd8bea0bc2379c6db1ed51b4e369804b0086403a378c6f31afd1b4e99a90ca8d9f1e644b486468d9b245cad446af88a6061422a468f804205a2338c169045626f2313c6b31bdd182e2fe815a87b30f6429083dc8c071bdc48c45d983920322298c32704d110662988418884303fc751808b04ce5c1c48c842126c9172e63e82b3154915763cc93a90aba19ccb1d459381424994b8744f78f221e3462f4423828e15540e2842289cb325c58c8ab309e631c41b88c868533007c99d80a703a2075c519803514da0a643c1448784ce4432235c5fd22a511760ca8a0c8893121c458400d904a497418c87e5001a49b204bc0390bc6025a208c2ff0e1e563a201c70f06110f4e6e984cf2a4a382c93a43d18976207c14942b59e2e520406b87490e9e197c32b801f140a56cc99681fb03fa11bc23590130cfa34cc21a844d2e7205a415a96c30a5241c215ad6d501ae05a40fc81fb1b123f8c1ff425f8bb2172c33040278032009c012962513f5058e15782a702c6181c2e94163854e099c0b1952504be170c2e285f70cbe0994011842d15ba50d40708e9d149e4ba478d90692b5a40c480d8b8f201d097e15381632a4a50d413382410f3e097c996810703fa0ad41e88743134e202cb5d8a8709510f463cf89d50eaa4e1470c87cc8743269c2c742b5856a0eec0708d3d26aa18cc1f391da84bf0a9c0b1826704bd0ad632b8969064a293212fd52507fd058e133879f04be09840b185c509ce099c0e1826104be058c31a86570f3e26c41ee82b504ce22e420142b5a86a038445c84f30a5a373c5b141638ba650d412087eb13a2058c3dc865f084a0384b0f82b482c709043f589d1286a1e7c32383271c66058c07083ff056b50d474e92e92b5a31c2146c04b056906261f69519289206f2083c033005e48f40e181850e9a1d3c083818925d20a34ad4872301ce1db4633428d9d1e0ac445c82a7149e56b45ec8ad5198a36bc4a78db0831300cc017874d0e8e1d3c2f68e9d124a06242568833117214ba0c4d63b23f251a44ab41078e9a1d3c0c488b909ca070c08341cd817e0322083d36f020d0626019802f247a070c0c2801f031201a414696eb1d1e0f446b38cd28313070c3a6874f031258ec0e64189805e0adc019923d03861d343a783a10e0a56a4894872309da4dbc5288b4314ae06248c88bdf2eae284474a883d22b21a843134189856e10440c48c1287431d3c0e6c315167d070e00f8747038619643298cba838700bc0e693d1038600bc3a783a1084a37e40308314839b070c1718185005e1d3c1d08425006622e499681fb07a6099cbb081cd1b22180c4ff922921c2117490d43d3884a22e491e852f141212b41e941c3830a00bc3a783a1084a00cc91e844911724cb40fd8593270a05a461495ad1d6213dc06481c31961164e1339761039a3c32224c02f0e9e0e842128033030a19144bf8acb151a11240398bdf02ca294461491811772186434792f72681112601793d087431d3c5d842fb8056397c16f42d58d2e285a0c2c67105aa197c32b8747003e1d340c28dd51c6615f43a785270b263a8c81d89ff05f60a9c099949d15950bee16a801f030a38cc224865d005e1d343a382b7265a07ec0fe833326ca3e0a16ac65f0cae1d1c00f874d030a37542bb865d005e1d3c4a39421251a061c904906304b20b549ba920d0c1638120c2c44f089215f42bb865d0cbe195c017801f0e9a1d3c1d086710c16164c0c292292376462490f91fb20520bec6149055241e1afc18746718cba197c32b802f003e1d343a78a4d08490e8632f8657003e1d3c8398832805f1d343a78009074200bc2be8d46805f0e8433889c10012363c017852b0e0220ca338cd8f0e9e56a405a8f9087431d3c39183a08adf064c58043a1ad720e8415980090e9a27240d88d8f01fa1d3c2b7870119f20acc0d89189243e48a417d8c4f1f3a30a21d0c009056606c46c7874f0ce2197cb5c83a11f7e3c321d0c0fd0ade1c0467c8f0d061e0434194832704d20e840908de923ce287a338c2b30362363c00f86610afa19c4645856f855215ba338c0091b1e1d343a38fbf15962cfc4ff84ad1d462494b8383da8013002487d456f94420acc2aa8645143227acbcf86ae801315bc04782b3003e1d343a3874f0ce2195c32f907307fe14a4492800905524832338c56f011e0ffc33893a70d9a00bc29446cd856606c426a8a6113820aa43024671811e0ffc6c7874d0e9e19c4b1d84d51f7e3e42338c2b303623a0cb1287470ade1d343a785292b5244a484c86710c6a37a4517456f811e0f7c15981b11b1e04343a6874f0afa52545c6909d04661b342e185c7091a0ffc6de96231e0629445bc8c29175a400c55b8caf0add1b363a6909d0afa023c15981b1003e1fcc2e685d50c6a46841ff82331c7a36f2167c2cf224d1b260478b9089ef) (q (ReplayFast.packedGroup 6 0x90c8d38f9f0e3a166418a45399d3a048429c456387fa155c32d842a8aaf3a7409083f507fa15c42198539821a13e21face9d0242043407e83f509ff10cc27cc83d04222b446f98bda87eb3a741fe89ff055e11d43828121055220f407e82b3021a0eec7c5825f0c6613fc0178e9507ea18d421e84f889ff27fc157847505660f7c27f8661005e1e6465c85f72bd513fe00f84331d3a048415482b307fa174c15784750e0a20f407e810d148617842fb8e9509f30bfc5688df3201e40b4246cdff20350ff615983df2d8a1e043b9867d07fa041c9ce83c92b523d3c00f867a87fb5b141ef89ff1d3a099c33e8679055e0ff43bd856288eb3a744ff83df04ce0ff6766883287975c1cb7543c987be14bc4ff422b90522c2a0d5c19705b5021e14f95248013021c047865f0cae0024063896920e632a4192860704d1002600482af035500260048087011e2c420d5d0fb001232e429484ed1442021c32b865f0c8a007c115840f2e5e06acbcd83cb0bbe1ee41e486c102d211d21e4c2b307fa27acbc38a188457002465c8529010e195c32f801f0e861d2424686e30d6a3a9a043c0870566023c202874f07fe17dc3a18f4f2bde166465c8dfa810f023c20282b304be021c52a95a90776023c1ff8799011e08ac1e482a90b1508ae3fa83d8810f021c0048cb90a521b2404781b102d208ac6d693e9018216ba115c009197206ae0479124810f0abc0048cb90a525bdc04380c90f5a462c910922510661c3c7b64087811e08ac04381ab10b60ffa246c0b51aaa14a223ac9d716f10cbeaea906485a3007c5ab4231ac3e09a2014c02918fa07ac0df8c8f06e22ac40708861046231bc1d2900e84630b4458b832f18be08c42a986f72add0e9e0f581bf00520dc4558886101c22c5c6478c7d18de0e9403c8f7286e32c5c1978c5f0686309c1978ba908fa0b42197c8b9046300a463e81eb191e15a40df8c9f09fe0abc64f802918fa07ac6478569162e053c1188c9509ea085c0df8ab110c2166c45488ad0fda496496781ca85a300a463e81eb191e15a458b814f042e08c464a8ca30692317c1688c9f09f20d1c4548341184e1fb461d83ab189a068c0e58d8f15610b46651886d162d07ae01980c88053323c1688371193e00a43828b170462007c1a483470a52317c613879f03d624f439a80c90caa1d543ab8e4b18761b642c78e3306160cba0f5cb17005208c464a834918be1c141b8852905a2327c27d8c9b03d611d42ab8c4d245a56544ea42d18462325401486e7162e0dc464f84fb044615542bb8dd9191e326c455888f05a100a61188c95162e0dc464f84fb02f2328c2bf87a50f5603240148c4d074e15542bb8c8f1936069429c93451156229c44788950ced0e9e39b80c9162e08c464a87550dba1b5464780cb02d2250c2468ddb193500a665187ab019215fc3d28231192a2c5c1b88c9f09f605e40d18029074e309c36e8867191e14e464d85770fd10e9e3d580c903460e0c2bf8231192a2c5c1b88c9f044605e41bb82af054e2ac46078c8f01da15941d3931080531eac0648b1706e2327c3578c270052323a357cca30f5603240d183830afe1e941188c95162e0dc464f84fb044605e46c7835b0dba2ac40fc88670b3a4a0445588a701de223c44a8c851ed21abc64d48678aaa156c3aa873519351eaea1a857f80660dc464f80c909fe159464744ff98be08c464a8b1709f621a499f437186e231bc58b97852b6621ac65143718462325458b817909fe15fc06493d90f3a15f4ad98ab118be0dc464283431c36309c2d68c9b191e07ec0d2814f0abe14e453788671c4515fe58b857f19460d243d58c5e8d5f19dc64746739cb2404a118cb17006603241188c270ce61abc43795e518bd21be613886f193e323c9ac833d189a56e461d486f984e1b7402b46af8d5e327c651886d917221ae1a48c5e8d5f328c3398231184e03246478565029e25b445388a9112a1fb41a48c5f0f3e0d0461d83ab2842363c1ca8c4d156207e40d181cb127231f435782a719361cd42bb8f691f061f6a357c0b70756363c6268ab128f2218420386ae8ce71c0437a8c3b0cab0d04651423185c608c438086f52ad108c619c8c3b284209841a18c5f068e328c3cf82e3003e099c4cb89d1139a19cc48b8c6f0caa236c74482f7046121a662f882b184e388c43495a523e121a61018b1710cf0d2419e8ca32eea30ea430c1cd18f9217e3db8c1a9037439c69691c08ecb10cc070843c85270a9c604428f91ee206c14941f3851e07cc49b46778cee1d94168485b879a3dfa42cc8d3200d213e199883290833a8c44547278f361c9a415c379019120a663e8aa518c630142318c7e90471c3c87446f38f321bca175c68f28710036175800c884702dc211432d887e0cb21d0c74907410b4627a82d086e313fc1b8476f8bde4a5a39dc76f0e751e4601f8f388bcb1794795458d80361e4206cc0d701b106c615981b0803300642c6481f842e2d6a169c02b05a51f9e10587e6879300941e4481d973657d43ac80e70a5213ac3a985f91cb51e167bd85de8e3b36dc4de439987321e122b0c5610e3902b605689be90170f7c77547f7803e40da3fac06524ad1fce17189108a93152467047e783f63362268c6990d2e1adc24984d11c3d14fe29f909b20ea127c848453fa39212e491844d18a7e) (ReplayFast.packedGroup 6 0x13ec98d819b0342068c13b861f0f66205a2b8cd4906723452206c0ed115e1f74af0819902290b4e33587a505a505e658787a50052346419c8d4d054e3024335817905a723dc128840c82f334645f58b0f067235341538c0901da0e1c37b8dcd02f220840fb81a3034a357c6e882d313a237b44fe93c48ad350d455488b9161e0e3c01485691a320ce46a68e3728420a9c6d38251181201e4b884569a86a03241538c09286a05a455488b9161e1e940148c1f029a41941bb89a9135a311c23f869482f7089c2d0817b14bd158e28e85a88aaf041c3aa4539aa7204ca287c77b08ca3c0465e44ff889a038227cc349162512ee3da8a7e8937035c070448d906e5d7223ad1bf221e3dbc7d54449836e0dba1fec5ff02b50fd674b94011b450fae26f852308490f8e032903a8797035c20743c9844a1e5497e438f9a9e495454b434d8e861bca176c7411f990aee490845085372c2c58a91a315fd09d624d8b78828b0b2c0a2406180c251a2138c11524b212ea105c5c50baa18d428740b1841e520413a80b107be082c0839634841727fc0568e9d07be083ca4082750cea11bcbbd820b17be09c2058ce9d04ce083ca4082750cea11bc10580b11e125ac442742719336149c29782ed14a9083e10782ab041e02c406d80ad13fe3a741ef82712e4e511ca3d91a714e61154b58869b07962852138c20f04e202c40568e9d071e036c3698ad1107a0aec342801f00e60a6c27c8b6f255a3bf43ea869710e222fc6398c05146231dc03483ca85373a7441e80ad0576084412487ff24ba0c7c13380b1003e07343db829b0f923d0c95b86f11cee1bdc671429b944a10cc19f8763074a2382138ce9d107a0f7c056820f04ce1a1406d81bf053650a478393e7288e10ac18f82110da609c442e92d520d21d3c1468e94853706fc1ef8e9d13fe02b441e82bb04ce02c406d84ed063e2b4410880950186286c1a6822928d2008c030829b120908a60398ff704524ab492c88ad0b363e240f69292869b15549619447053710cc998420f841e09d605880ad056d09c68ff91e307c646ba107ce9d04ce20f4138828b0162036c05689ff1d3a0f7c14d82bb04ea0844369824f0ffe49741a691eb222e3d94745825300a60c5c18c946922b2083c18a8599106509d64ff8271053620f4145821104ea0f2438283f523ae23a417e87ff07d649747c691eb1eca094c18b831922b2083c95a859923ca112474a43f5815a007c4ff84ed1d3a0f7ca34804f29aa008c15d8603144e304a13ac0db0da6084441e80ad1d3a0f7c13a83f512c6475a1fac0b111d20bf43ff8c2924ba0d348f591170c32185467b833f04a50d367c6911d07c6443a18fc0db17b509d606d80ad13fe3a741ef87050a3e1e8c5ef82bb2876387c12783eb23ae1ffc92e8f8d234a406c8f284a7078226140df87b684e30f7c13889ff04ea348c2954275816220ca138c3df015a3a745ef827523ae09c437b866f178109d600f9469009e018c02f89ed12d61cf4ad48967287509c641e82bb0e0a0f7c0568e9d17be0a2c023826704ea1e8c41e87050516036c568821107d6093c3ff926b24ba3e348f5901b1eca09c41298353063219bc43b915884eb3a74133883d057602c406d80ad13fe13b41148ad104220fac12787ff100249ac92e87b31f1a47ac80d8f65260e025430d929304ea1994b4840b181620aec41e40b187be02b474e8bdf01621e94382839101b60c7c133883d04221b4c1278805105e0d3418b83eb06324564b3095a914210fae88e910f1bfe445a18fc0b107be27fc18f836306290c7e3d28ccf015a3a741ef85ec816302b44ff8e9d07be02c4a34806107d502c615382b1015a27fc1ef91d7063e02c43e6836391723c52058c211107a475c474880710a60c7c0588335862a30a2058ce9523ae036c1ef8e432b5a02c438784bd273e5d0c0839220863f0bf441e40db87be3a740569447009a00cc06d428d9eca1b12092d2c128d103d6b818ec9298e41d2058ce9521a6390a056c9ff1d3a0f7c090811d024a0fd405680b108aa03d412180b30a4e49943b040f5821a3a7409084ff016302c41fa8e9d07fa02b477e812107921c144ff883d17ee1b4c07a89052e864b54539955d085658e456885990a7a092c74a87ff100e0bfc429831f051a1a4c2fe91a4863f46e481383a511fd03d674e8121015a1b4c1fa8bf7107a0f2438282bb049e200c46780f51d2a1b4c41e8efd0d164c2207ac10d1d3a048405684f901620f244ff87190486049408e808b010a0aa41338761066a0d8a058c3f51d3a02b477e812107921c140868093107a02c407a82bb85ee2d1a07ad2d501ea26e4246900e81630f7c74e883d0472048415983fd015a1b4c1fa8bf704ce0abc15480931dfa04344ff84ed080e02c432889e315a213e4014824b0c564b0cba18fa70c261a1c34487ff24d609d413b83870a4e50842699293072e565c3fe88a70e5621c4240831f22d502b61fa8e9d07fa0494157855708ea31e43d1939d0ac60aecaae80ad13420c8497042bb8ac63a741fe82af08ea1e8c63c883d0aae099c09081250552021404583f500e64b54585853917121bdc808871f12ca2d1c31782f718d6032416482171a0a329460f82bb1a11158e74e82af08ea31e44ff855704ce048409282a9010a022c1fa811d0c06158c96a872d0a72))) (q (ReplayFast.packedGroup 6 0x204c48d97470bee46940588411238501ee001912b0c6e090c03d86f3238501ee001912b052e432c17f86c3221e1c148df8003225603f43cc91290eaa00cc91e86d32d1611ac13483df2ead00568e191c122da432c18285f3185246d4365830f0b7e46e483586bf25aa14f44824003a2da09ac86582f70006470c2f991bf1c865c0c82e8913100216e434f914f0f66187c8dc83df01621afc26b934913f22e3419385c9014228248dd401180121092001c00323820044807801500ab432c17b91bf2e06201441d874f06fe07248de40158022000c8e0835306aa453caaa80138e9e1772008c00323821d0c00190cb23820bdc00891bf2e061ffc93585f704d6004c1498051041204d48d794872aae1852009c0032196470417b80b7002200548df97031f561d3c8de88070fc617dc1358bb3234a004c83680511c56082409a9337290e555200ad0cb1f5600f48df970310021ecc40387c50ffe084411c91bb080a12b438a81991a4a596c4ce883501020d4425080550791004e865803d04220bdc09e81c7095e46e40aa91bb02523cfa008c0032382432c17b91bf2e061ffc93581211a8646bcaab9317229e0d4caaa906d01ae032491e81c72379000e865862b002a00447d5916d0026048417b91bf2e0616cc3ff926b04ee000c049906b06fe10cc0df965c8027005486585ef201e1b4c7984011a2da432c00a803d0bde092c3ff926b262e034431582730cd609dc04c80930026002c402883b104a49743d7807b01e2403c0288ef105ee3084008914f026e03cc09d85b904ae443c23b82951dae4b9c61591a48277432c01e85ef04961ffc92e805104721ff48df926d0bfa443c76b91a481e704dc86582f7007a17bc125880510760c5c92791c301e60b741be869d067e46d2008c2f704ee0264008800b04e638e416082c306361aa4195829481e7432c17b803d0bde092c402883b11aa0dfc0df813a81e3432c01e80150bde3cc2068d0cb007a02763158ae280f7005431590cb0bde41b402380d11f560bf4149824f0ffe201c402880324d61f8c3e2882f119e53b413b827300160044078809d165601ec0aa82190a8e044c3ea87dd25ce237c32495411e4a0c741a740d1a19641b402380150c5617bc17e824f0ffe49aca768277262e403c0058011235e46fc8b6812120da03440df81c70c0e331a068d0cb20da011c17e824f100a20ec3ff925d0fc20dec317833d24da443a00ad0cb0bde0d4c28c801501a203cc8dc83152595055e1fc876281e7432c8e1906d1162201446a82ff01e5034600a91c321960bfc28c83530c5617bc11c8ef1026e0344a8382e1072e1a748b6835d128a41743ff8803119e1064b2640d18a3208048078051002a470c86582ff06a618ac32281572ac606a493080a903ba034421d8c1a82af470c86582ff128a200c467880511aa0144122864522da4c2409d81dd237a10ecb6380a923721e2c25a413ba2da01448e190cb03c21eec8de96c723710056865851906a655548368047237e1ad4100900f05fa0d7c403880510061f8c41788cf22da00540df83751fe210cc0ac91b902ae46ec15c834b062e0b8409d813f0b290ae683690cb06be20043d987ff24ba0a4c31781210ca23a020acd55520da46fc865835f100a20bc17e9507062e474c317834a802b14641a9955520da46fc865835f100e1f8c17e85ef002a05641e0862f23a646e200ac51906a6555483691bf0402403c86585ef0c660054251856d237900568df90cb0a320d4caaa906d05fa18ac023857f0d0e1a242f7916d06ba0d7c402882f0ffe1b0c15c8ef12372541c8e983170c5e1f841a780150e12184426e88b71ddd15b683690cb06be20043d988070fc61ffc92e82fd008e055c2b691bb05260484133877f0ca3443c1ef83f909c60d043b14633a19614641a9955520da46fc1af8803119e10cc7f84519a29e0d548b6441989421462100d0cb012a10648e183530bde45b41aa914f2aaa41b41008d7b021a0362317c26705251066317914f2196010c05b862b0bde191477882ff049e4c1c3ff8805100649bc46a88cf120e46f48b6835d2c9a19ac28c86cb083246e228cc7070e161c3c28c462fa196210c8b64419ae621afc8d792d5083103ce72180f28c3700bc91e4615aaaa453a303c44b237911ae8d291bf016211aa301d38b28c64dca2f6c01f086a138415a45e18e4648a485b8c28896b504c248830e891b5d7424691c3096a41b22e9c28b1d210cde5db85d315da0cdc57445d386860ce45e142a19dc20a841a387028ba3175435886b5279516be2e88604853717043358f891c6a34a414d45a9854e3e422d0d10922061264883457f8bde3d1a2b8d17d05c115a665c852e89f7129c7e4447f854e30fa206d2511fa10b4e7328fd085273eac0c9906c83431dac696419b8da20e7c09c8bdc82f33d4c9638e4c82ef22e46468aa9005222e4a1a80c902ee0a4c3d28793161e0e1c076847f191226b44d495e12636068c3768c4682ef00a45878aa902ee1bd471b82a7181205e4276967282f303b4af088ad24b23acc6334177955222e45879435071e00a42b4817902ee2ef457a95e1114e4b9c19c8bc5054e0b4c6044177917250d4587838f155215a40bc95d500520a4c3c98b0f0e0a0e1c33580ed081a208446f88f7261a0b4c348895102ee18ac2f185ff0ae2) (q (ReplayFast.packedGroup 6 0x1d3c073813d16ee43741469121270a361a09ec21100060ecc42a8809270a3b2409e410b81461b4c0b78003048a066c15986850e9e29441148433021605049b7885e8283406c8168ff3082240c2085c16f0e9e028c3698003048a29440858d63027b439420190e88217294412182670d2e0ac434c82ab01461b4c0b7855509da0914159868504de1adc26881410fce04f40858213045e0802051c16f0486000c12282b30d0a020c227941d0e9e48f40ed81ff0146294415883151fbe1a6434b826716f21524137416f80660acc70e82b10d321a5c32e86d3000609140cd868502de10f458581f5045334b411490e4848b066c0584243848a090a123cfb123ea0fc48d4424583363a720b7ca6b2a224aa40b7802b16b1090e0cd83ff01060ac474786971d3e09a2114cd2d148e4362104cea5048e5c0c0219014840308a467141e187f2191c26a83e28337080433a819b04d23a7c0f0419b840219d432c819b003e01941fc86f900d2396c3bb852a8403066c3cd82b3003e0804134806507f201a4b528cbd1dbe542415887470e86133c4eb8cd28403066c32c8bf31cb618b20cdc0330412197415980e10d2e0f7c00f879b00d223940cd83c71fb21adc4cc830f216e30a442f87bf19d61f3c6b1419b8d2e23943cd82010cba0acc9b0826900ca0f742e786091382431c0cd876518e9082632e8201275207dc34c869704d21f2c82083e30b9e18246a1931d138223940cd84f31cde31d2100c2012842467c94342018556007c30682d52a4907dea84826883c30aaca9241a993de3d9c1f690291fd214ac25384cf204d062e25c877c82f70a7c7c1417592d25d620b9d7272275005e0b98175002d05660d181f682af0fc40014155a46612f4658413da8421244a33932a8277000c7f990e728b223c209bc0b1220227d487290d90e1e182a098c10d0102385c3e3904521d221544ef412d91e24392094d02f258a4b5448284330092051c60583df07663d7448f902903220ffa079d13d088a3fea078c0450fa503467c883391b5630b2057cc2506862c52053c03f076502862a08492813f1e5427b8c60813701e40bd4099855e05da03dc131058d011e090809e802b178c873400380aa47048658047201e0844001912b22da00548368a63065a02848d7401580aa470486580470da6005403d914f013246bc96a82f2813301548e090cb008e403ca4b87ff24ba46fc001912b2e4e27a4145910f0bfe3b3a03dc0d100aa47048658047201e525c3ff925d000644ac927830b026e0c5c8f4972713d202cc8c882a90ec63f8c1c6401581a201548e090cb008e403ca4b880511aa1b4c10891c31c86005423586cb12261c8c8dc8fcf229d011e0688003225646fc86580471f56526c3ff925d0132190486580552382011c7d5803d235e01ec93d91bc80f702bc8b680552196000c8958047237e3eaca4d87ff24ba026431f807b237610142568c1914ba142203dc003225646c402390cb237e3eaca4d87ff24ba026431f874b0c8e01548e091af0c52029c21985cd1c7e41b403d93b101c25894086846d17ca2f3c8d2407b800644ac8d88047219646fc7d5949b0ffe497404c863f0b321b941cd8055238200f403d86870d1244948dc812d013603c40868be50a5213548d240f1a19646fca4d88051076201c3f1803d1de203840df80d906fe1ce48a7835706b2062a057c0552196000c8958047237e3eaca4d87ff24ba026431f91c314b645cc0578e3f20da0fdc89291b8815f46ec2028a08814f432c02a91c1008e46fc7d5949b1006233c108864e8133000c8958f3711360262023c0032256029c02a91c1237e090c8658121009a10dca0e809f037e41b40238b9f0ffe49748b680af08a207540ed88fb006a04a46f0826714fe443c1ef8a012d160d040ab91ba815f432c10880032256028698f8353107101ee03d802881330a2c23a407b80aa3c24342800322560aacb93807b23621c9a03dc055238246bc31490cb201e4b54b774055a37e000c8958243219618dc03d809901e2028472187150bee46ec0578267221e015434286970d3218b46ea89a705ca02c40688d8680ab02bc0508e430bee000c89580fd27aa45b406b874f086e3654807835300a902be001912b015e46449f240af800644ac8c8826901a203cc40387c51f56028472185f701e217440578bcb234a02c41ff8261130630ba050c0f1013201ec8658003225602840688c2908d604ec8c8826905060b24a92413ba1960284068807b185246fc0788003225603f4133910f1b965a2c1ef813b288e51ea09dc2a7106503c6001912b01fa432c01e804701e103ce8df90cb000644ac07e821111d2093ca4d80f1a0da1b4c04f8faa81a3034486540a1a37e432c001912b0c6e03f4ace93e51d2623e43699191221e0284068c2f722d90286b4583df288d026603d80032256432c04c91c31c860bfc61480d12b3a0282068c365061d028686591bf0132470c17f86d3049a201c3e8900f000644ac10880a10e8e197c39a91bd22da4a94a1591ae8143028436980d127aa1d1c39b8d9481a3090c34282ab0d8a4f942fd873a81431cdcace40998ef61de4192407b800644ac04c807b0e86295204cc781234e1a5c8d895a91e9e02cc3a7845280f746fc86580032256332431b80fd048601ec1d4947d28f65c9c32386d30046) (ReplayFast.packedGroup 6 0x55541a992e52e4e3fea0dcd00f1eea40a41f78ff303665d44255874f205501ee80786d31fe6047c03d902903ea406c1f081c91fd212cc7f388550f8e06e47228f74839307d40e4828b00f607d480d826720523fe480783e11fe63e34ad38811098a131c42990271fce504c258903083eb01ec814900f1fe617d436981b91eea0fbcba68fe903ea12c42558499206240ac8138ed524ea40b420287f92c3e3fe20fad00f20523fcc7ba83ef2e9a3fa408f8d750f823bdc1738ff920623ffc12c924e837301ec814902d037207be1338ff88373403c7f9871507da1b4cb4582f7200906ce80783ef1fe65d444fa898f096212cc9698905204e40c476a8fe882db0f943d8407b80f61c14145900f1fe617d4369811f02da406c81694df254623047ba925d04ce3e347fc416d80f60a2c15481b91eea115c8078ff30bea047c81695ab04d24644037860d04b20a7c7fd83d924ea05b4817862b1ee2278410687fe82db18347f9900f0c6a290c2e385f720623bdc25b876d07a640aa03dc16d05160aa40dc82a7205a56ac134919104b23fec74781291fd22d0480795ab205a3dd47f985f50da6093c4f287ff104a01ec81895ad0eda06cc09c84cf2056123c8bf407b9c56493c8138fff00f60d5480241299eea403c7f985f505fa23a42dd8d2d100e12f425c8853206240ac3a781288373403c7f985f5023e099c03296a5205a3fe47f482fd11d217fc0af87ff204e49742678253063206e20b6c28b054e05b40edc0b11ad50726816901b1fe6047c5d98f7482db406c8078ff3205a0ffc133808d1ff23e3492e87ff06be3b1c7f482e32a4207ba08fc16d201e3fcc36985f5068e093c40388530336047c814419b8a2a14347f3411f823e066c8078ff30bea1b4c0b68347049e201441d87ff104a0d241a082671eea064c7f481c907fe38ac81396651ffe555499e9004839340b40b68347201e3fcc7ba81931fd217d4369824f0ffe20943d783410e0a14bc29584c529ca406c2e4961f204e3f6cb328fff01b206a61858168823f40b48078ff30bea1b4c0b68347049e201c42987ff24ba0d043828ff904d249b4b3a805320360fe40d4811f1fce18640fa82b10051047e807816d0e0a0e94297852b284222e408f41a987f21c147b381a90c325a9429582b3055e508450c419bab5a05b20bbc74f26aa10f20b6c1772052066c8168ff3201e1b4c2f3816d049620043d9811d02ee40a40b6819b201e40b4a6f901b03923fa417e81da83eb14aca108cd283b732440e7c6dd183d072603283f9009e51a413382af12ca315c6348c34823b403c8168ff310021ecca6f901b00ca0fe440388530ffe20941338ff909c60e940e4804f28d238ac08e902712ca19c47ff82e312f507261fc902d201e3fa40d484b9094e1c6c81590270836133c29d8924833740b40b6817720523fcc006d00f206217c402582ff0b0237fc3ff8805203623541fc819b0b92133c7fc800d037312447ff416d82ee40a47ba819302da3fa20d9c2ff096e0c220b6d02d1eea3fcc807900505ee27946ff901b036640ac25b849f02da40c20d9d02d201e56ac7ba8ff3200a0bdc01f968b1ff237fc80d806f2a6617ec2db89e511de10cc00f85f50366409c3b6874f25aa06e4614830b1ffe1a947768ffb06a64644a9b41b98e321c6c1ec863d08ce11944b38599088e0fa20d9c433003e38ac7e794d903220c3c2ea85c725a61ef4614419ba062409c3b68e1082ef06647ba81951fd2403c3698ff3009e099c8168ff907da0624b45849905c65354813416f9fd20c0c802416d9c56409a0a0c0bf284504f610d82ac82170e1c1e840e78066073a041c6752dbd004e07380a30106195c00f874301ae1d3c3a48067016204f415a8013006e042c3c285fb056e20641b1852f02d20b3c001870502b6421a085cad30a5614bc6aa85ad026607ec359924080271d243a780d7016204f408587b523f2004a09eccb902da3c540b482cf15264192085c657003e1d0c3a48067056a02440858ad312d240cc134410b8cae019c00f87430e9e1d242958d550a5e20642d681fb24821acc4d240e78106195c05183ff011202340338009056a0f7c00f874301ae1d24073810b0bbe2d143c286b50366453423f86bc8217019c15a8657003e1d0c06b874f0216114c0dc85dd0f76153a085c98d0e86007c06b874f089a4bac09a843714d251b42a893230b9e019c1dc830d103215c2073c00300120f7c32b801f0e86035c3a780670e0a1b74569867b0a4205a42fd8fdf0bba0adc0ad844d02ee189c29f40a381060fec06b80c90162007c32b8be70e9e035c07380a30fd63a3a073d6b51b1e282490c91890392071c8148f972105028e00f8067159602d4b718b448107007c06b874f00ce31d406480832d6a0fec051820b0cc1028e03386450162364c5278d9d1b3619a440f85651f49020e06b80c9003e1d0c3a7874900ce02c4af783bb0b3207a40418a4f0a56139c69d408385c602c4004849b000634b49ab8d5880d302fc15040678cba1a64034808303365dec33a8a910336520400f820b0cea196439a8dd500cd01a60cd80830cea007c7a6819b0cea11bc0fe932d003e01a441940838106028c00f86530d2e1fac94340a381461c8c914824503360fec63840a38486000c122819b0d0a08440b780a30da6042c34b869904ce))))) (q (q (q (ReplayFast.packedGroup 6 0xb8c4a28803119e011c2e081e500930e747338476808f019c00692270d0a101c659929a8087019c3d3869b2cf23c2400f8f430aa631e42c3964f041d005600f806718ba3e2495980ae801b0aac021806100060034752880710a60acc03380150092036c34280831006233c6c2804701e6110402584331c0e0274001913122723e6407c9723014e129c89a40f39d4a200c46789f50ede03e206dc79b00e6000c342800d1d4a20043d982b100ce0054159869b25e2198c0798c0718aa2a9c2648c9d07be5d5406d40f380ce1a6c33180030d0a003475288010f6635dc0418803119e361403980b7002a0acc22f887b0fbe044454c954d08ee1dbc64e843307be3a32024c003008e003404182b30d0a3a9440188cf009203cc4fa876f07be03e42ac905681e7000c03382b30866110421d96a3210901260018685010600340258047056601242199245013a415a024c003001a3a9440188cf0106019c00a82b30d0a27d4024876f01f2112c3c44049a5361dbc898404780ce3c2402188c31e6d010e0068043000500360338047225e000c023800b001a3e3c01c80830d0a0fc461e85b716d9011e0418067002a1a1408e8049208a05b402390ab000603cc0b7929682db0124822816d01e6000a0b6cf8f01061a1432688d110a63a84001406180ce4c9a024c00302da0474342804902e610cc0304173809a0474041806705661a143c4945517ea42a461e416d8006019c0b6843317ea02a43cd8b5e82db1a1408e8147007614d4041406184ce018208ed59101b60f7c45240f38106019c1598bf50aea1362041c06721ce000c0338685010648741f6871501e616c2041c11d00860acc041826900ca0fe453f408380ce020c1f882671fa1020e08e804b00ce1a14041922b19e2292208ec06723da439c02180b7063e00543428df501e7231c4048ea48107019c873804302da0fe40419089006604d2041c0671fa2439c02180150566051c17e8b2b195e098c7548f3f037e4baa021c00d05561a140058043088a5bbc4c886290c563f14b9380f88087010c0068067244e42247e883f1023a0bf4844800b1ac634b45fc84b308664b4c48281912439010e02185f5001a0aac0338685001609a40418991244e48ac08e816d080a38ac90a955b13ea1ffc40092d324d61eccb93861d01e616dc8118353231e55543529160823b0474005416d80ce0ac4b0f96b31ad5020e03383df0162020cb0f40438d86019c784800d001609a4bd0804307be12b4058961f2cf214ba021c04300ce1a144c88a4b244d04762fa80670d0a556c4c88801244e26548f64061ae82429200ac5e9002900360018067001a0aac342800b023a018487292272dde18a4315817323fd0186006811d00ce0f7c05897550d361e9cb58806500160114159868507da018487390e12d4a41140b6928b21561a146b786250566511cbb7416d894e149426790de80c33a9440188cf001a04742a683ed00ce0f7c05897550d361ea43d396b1181601cc1558685075a116c22a972700c24a5c297913680c3019c159921d00c2149484484cf094e485208ec06707be02c4baa869b0f525ac460582b3001610cc1d29035088a4b4cb7f890507da487403081910712485417e83c1017e49e2006c0670d0a002c0068003181640d4b7f8ea510021ecc64e82671f4d0036155800b023a019c342800d21ca489cb7786292e4e47fa006c16d0bd2010c98288031002233c3d98c9d0c3a16dc325800c82db439c2f1816d02df23343d98c9d023d05b6873929b2e4e436a08ec0670d0a002c0b6804321ca0474855416d82da42ac89e913b0bd24c1487996ee82db0474872922f244d047608e90e71756057e2ff811f84ce429208ec5e92ab6200c40088cf0f664a5c64e800d84ce447a005d02d00f6019c7f9900f1d4a20043d99005001a40c41598685023e35dc79e901b05ee002c032811d07be0fb4baa90290b321a6cb5287a71fd2057c1c59026823b002c03d86851fe6403c75288010f6617d408e400b80f6019c006903100163dd208ecc9d03dd002e0d990290556002a006cff305fe00347ba900f1fe604744f2902c823b00347ba86c300f61a147f9811f201e12c43b6902904d205b4336901b100217243d983df205a56b42d8400d801a40a47f9900f05fe59fc816400d8d86003203dd00f1fe617d4369811d20620bfc12788010f662014417807b023e40b4ad6967f29be0d3c814901b062e14cc006cff3205a56b400641298a1e078208ec1b9023a10cc0bb411d805204a403d900f1fe617d4369811f023a0adc816839113ea02c430c83ed00ca0d4481496a502dd06e608f807b005206e422d8433023a155457f8a791c1215f458a411d805204a48078ff30bea1b4c08f808f161240b41f686192052092c08e854c837304a408f900f205a06e496989050392023c584874507da02c47799029214216620e4c02903724b0c03d811f056e2bfc53c8e0911722c520dcc11f161504a603d81b90017403cad5902d1eea3fcc2fa86d3023e2ecc125975113ea2e644f0901b0ffe3fe4005926b0252172437490271caa127c7f4902b2aaa1d3c1a9902f25a64b944f48ffa82533fcc08f900f2b563dd42fa8b991ff240b45d9901b2a4a0c5c369824b0ffe49ac4f0800b13ea5d440948fe91c56409c24f902b0e9e40bc96984831ffe) (q (ReplayFast.packedGroup 6 0x2403d8443086600d40138081010a0eec12f8973005e3f3421e81992d7635c473794d90e5d00d601382b3001201ec0408003010a01ac7648035100e214c03e81931fa64a2421392c5005e3e1a03ec08501020acc004807b004e000c0358ec9100e214c01a908b084e3e1c658806b0566002403d80810006264401780ca80d7020404295ec806b021413480811d5a009c1548003006a064c04583df015a03ec2e484330cce3f2201ac0850012009c159807b0102000c65889911a5a032c21993551a19009e0408027032600d43b59044806b0b8c0b74027810a3e3c17b8fa28013021400480351f1e009c17182fd207a3e02013c027006a022c1ef80851f1e048c08d80090102000c4c2850b0a023f2c7c080c50161009e042803501160024017812305520abc21992d1003202a4419972903621e640138588806b002415482af0102000c159810d032600fc01a8e3f208a17d403580a908965ca412582f1100a41e446a86050322420403e93ab21161664205808f016a3e4203ec2e306860342035c0810326002471f907d005e032c314964b208a000c01f906a806b002404080851c7e3ab2004c08504d2048c08d82a9055e02040018085021a090410880d30116064c01f800907fe35ac38280a500fa01443c1803500a601aca2e8433126101f6086908700fa41e2052c1230552034c157808500120ffc6b5882d0102033406780a9014a4e0c09a80c11f0d0026120812302360aa4a92800900a21e0c79781668013035400480810552034c0458193000602147c39045019611040d040d580de0aa4a9280d30482048c08d82af010202146b593a92c3e1ba441689b5030e09b424b89ab1cba3e1c2c98891176206ecbb640d38246046c1ef80ad01f61ba406780d501c503160408003010a064c7c7877d097a129c7e98fc90d6603143f384cf040a0f5a053c389097a5c02040c08504d20aa41088003021a06c406980e51d0603ec04580810f8e215405381351612385c09883ff080a3cfc7dc40fb815a0064a9240e58246046c0018433019e035407283df015a18343748ed7027e28da072c10d1706022a069c0fb010a4e9c0d882af160e032458080e52d064c8cad280fd01a503961088085021a3e8c85e80e51c2d03ee0d882af010a0b8c583882b02e503ce86680c881c73e8476b40d394e220ca065c08505a5023e41980cb145e06740478033056600a4b7b8f890552027c05b80850192159c948829b21c60bb40868caf0115032e7c8893301e6038c06581dd14a6075406980ff111a4bb429e8144819703cc07180cb1dce28ba079c01b1471038e0718051254d038e00c8d6b00125bdc5fb8019010a0434968964b17ea064c70b408f846616b43b88773011e0ccc2b193af0196176a05ac30d016a0ca437f831481970abc4998f910466031c05480cb00a23cbc3cb80e28197031c054830d010a196c3ce85311fdd023e157808e818f00641578d6b010a08cc09380fb25f2523406383ff080a2f3c2e185cd0c1a482a047cd6b0033023c05683df0dee57e476f86cd07be02b404786f701960064306855c81970214134408f811e0f7c0568edf01fe0214256852f0a5608cc5b5957f28424a3438082410d6a032c2d183e90c8e0e5446486e11f21032e04283df0ad212b2047c3df010a12b429783df010a12b4b828bd5010a0f7c0568edf01fe2dacabf8767046648cc25682b32b2209a48e385f905fe0af46588cb90b460fa432385af0cf24b44487856e810b023c03980850116032c05697572251032e0798073011604840658085011e02b4bab811d08a64284192411d805e03ce039808b0242032c042808f01e6115422d80ad2eae428437f40f3811e0214079811c8197032c03980ad0115032e042808f2eae44a409082b3010a023cbab8ccb055e03cc08682a904ce032c0bb90a12e4e06cc5858c7b259214440f68a1f030e03cc047852683671bfc482417782420acc042808f2eae332c13382af159e4b54a1092c882db0fb400140f38196021463c8233105a1e8c04780ad2eae4d4c37f871e819701cc045408580e6022c157808500065bdc1d28a3a810b4f64133808f055e35ac056883305520484042808f0566043476f94212ebe33e42968acf07b61084b9383bb26fd022e157808b01963ad41548adc81cf42941fe90e48197023c1578eb48117032c0b6801f0566023c090807b05c6000c07982a904ce022c04282af0646372c01a82111882024c62881b3088a039c0bb41b380061af41ba8e4082ef2c24601822118a105b67c78d8f0196000c4fa975102da002423e8d6a82db10cc00192d1081a4b145ca830d1f025cc427d40cb8196023c157858681970abc7c78fa3003e05b400182b305ee34b421980cb0d564732065c003258a103458081df207a032c7c041739f4603948c6810d217a32bc832816f806605a20b6d38517624f1a08ed5f10e4503ce159837081b7048425d40af8866126a018c0670012038424d80312252076204ec0510531020e00f804d24fa1122030d07b113901260338f3c808f12cc0c44043880e0e7200ad217094a12f4840400d802a019c993800d21ca019c91385ef0f364bc434d82ab0566007c3c3918d12560bdc4018a9b17f630744678227008e012200ac2b10556005415980672cf2003487292270bde010c13c8f9124f2) (ReplayFast.packedGroup 6 0xd7e16a800a86bb0a9c18e8bb10416055416387790ee2019c4b984ed232200cc3aa87f31b06065c60b431d82aa019c0ec42c780ce332c7a781d883db055403387811e9e0eec31881ed03b100c60aa80e1058e18d4963857b00610b1e0aa806701c250d40ac8305041608341dd83ff24ea0f640ec415586a6002c163820b06ba0c7402a959119621df40aa84b90e9e270a1aec26900aa110c21c831d0162270c7e2961f27521d3c3a3874d0386119444c963b1cf90d660338292858f002c02a82c700660d5e11783a505510c76019822e858f051c03383a718c6023c63d879301362c2a105c06707760d4c10582c70b8a0c74005922900660b5e16b8c7e858f082c391835300ce198431a820b06ae0b1c21e922918fd0d5e03386610c6a57bc1dd922918e2202c93a881302b207f4996435380660382105c305018e035c3a78353041628221a9c00b2312176490c420b818e435403383bb26aa0c1406b8997001655941ea80b1045d031e03385f727aa4d543a789730e860c1406b80c70d56265cb87873f0a96082c4a68dce818f019c06b83050e9e4d541ef91cd05c6561c6e78c75019231ec2b290188187046c2b28407083a031c8b18537018611cc29083c51e0a04aa0f8d29103e251c21a7c0670daa1d0c15b82b4841f520410743038cbe0c0c0f14287850e0a021a6d0d12a6614fa19ac72306690d2e41190e486870e1c076848885fb0d0c17e82f921850d0e3b5904a8573287415c433fa762038219ec4d509590cb68b0921521ce44f46ef918e865738b49a89064813b30947048bfa8013002404e40838012020a0bac00919ad007e00f81748653002427f431f801217b2095c00902550c7600f911086370024b52431980120e3a183c00907d50aee00f82ba860b002424d4303803e0d3217ac01f0fc90bce00f8b44824b0024092422b801208aa178c01f0d9d0bb600484e485af00243e442d58012217a169c0090bd50b2600f84e0856b002415a42c780120f0a161c0090ab10b0600483b481b3002406c41838012060a15ec00908290ae600f860e856f007c18342b380120bd2157c00920850ab600f84348557002420942a980122382150c01f0ce5003e00f800e8537007c7364299803e15e20b5c01f02d50a4e00493ce851b002456f4283801251a213fc0091bf109de00f8be6840f007c10341e9803e07a2139c00913e509be004880e84b7002412d426d801224d2131c01f0e41097e00486fa84af00246a742538012411a126c00914c9092e00f91ee83b300240ec424580122f7a121c00917d9090600f85d6846f007c9994233801256f2117c00925d108a600492ea8443002493c420d801225c2105c00908e1080600487b483ff007c80941f5803e0b5a0f7c01f09d107b600f8d3283cb007c6aa41df803e38ea0eec01f148507560048a2c8393007c4b341bb801251520dcc01f124506de00f89208367007c48d41b180122a0a0d0c0092b4506260048a8c830f007c46441778012511a0b9c01f109105b600f87b882cf002493e40df8012037a070c00901c1056600482b6828b002411b413f80122a2a09dc009157d04c60048ab8825b0024560412780122b12091c00914f90246004809082430024554411d80122a6a08dc009155d04360048a7881ff002455040fd80122aca07dc009153d03c60048a9881cb002455a40e380122a1206ac0091545034e0048a9481a3002456640cf80122b5a066c0091579032e0048ac6818f002455640c5801229ea061c009155502d60048aba815f002454440ad801229da052c0091501023e0048aa4810b002456140539bca18ec6b2404f87060562000c4ed0002023c042918d009e0f7c5a783ed082a0b9cbb080ae809f02b4171804f05ce014c025943d228e029487f405380ce17a400f916f2206450ca8c924f0d6a55543a788c1062e4974310926d22d2014c0db827f0e860c1c47387ea815b45dc8ca910d0096029624c81888003023c13380a5231a05b42f48715015a440ca8c968b1182000492e926d062e0c64057d24f228502b602588dd2d161682052d18d010a431485c90bf21460fb424c85ff03121c540228f19015e3fb2047d18d011e535c17180a522ee012c1f687152d16121a052d4d705c6013c8c6826712ca05b42f480a52206450c38a951906325a2c46080012505029676488dd100212ac3d993a50e9e442a047d413009e463486290b900ce179c1f68267214625949d290af1182231418c925d10a659d493690bb0002136c1d884331e9d017618c805d24d9022e38a8ee281031144507845a80fb0034014407babe214ba035c4d5212900d65a48b0f1a5e0ce4677402f97164452013c6290c56436cb9390aa80331a8c353848080130214159810d0006002403d8027005e006407e80350bea01aa01ac01901fa00bc0428009056601ec001810d21560844ac880f08033021400482a900321154b938bf7005e009c159807b0006043401a806b9be603e46964035801202140868f8f0276439200cc02f004e002415782b300f60204001810d257a00640458d2d025900be159800900f6000c222802f010202147e881991f8610cc96a844324462fdc873810d05525c9c17891ed0322485401a8027227a025406181bf02d21814764880511aa0abc9d5922b0dfe1b7426a840b018e14a2017c0030566))) (q (ReplayFast.packedGroup 6 0x4603380a3003e00c400887370cae197c035890f046e056402a8e18814700c432f80a30f3201ac32b801f0022243c41940a380d600c432b801f0cbe08dc033801102b2039c02ac7490e8626dc179401180d600c402b806b265a07f40188067209e1e7c32f8185003e0b4400896d300aa058c134406b8062007c035806702b2007405180250cbe0f3c0b6868105e20b24155406b8062007c32b865f003a028c1e78fd700d6009409786d50a5d04be018801f003a197c05183cf02da1e7c073c1850ea9028e018801f0cbe061400e806729020ad40ac879f05a204dcb69406b803a009421980670a420f140738010805f08b4bd1401f803e00c4033802f0a52009418f8011003e00c409b8067005e14a4012831f030a103c02a91c708dd00be018865f0cae0d3c0f1401f80ce00c40c286570cbe007403580a3002233e429692190066007c0178d1f073e48a45f7402f80ce00c40c286570cbe007403580a3002233e429692190066007c3aa879f005e03241768f890ab613e2051c03100ae0072035c6dd03c5015e3a180a2803f01ac018801f0e6a04bc00e8057083a3da43aa93e9036a37b2097c7350146019c83780108147197c21986d9056e004a00fc06b025e007c01884330e6a197c3cf904f0eaa14bc36c82b70145007e0188025003e14b2097c06702b201540188657060609a49d482931d3a3a3a083c09918ad01ae2bb803080af019c3a48799002100760839385003a00c49d880e106bd00760838057030a197c23c806b0e6205b439b81ab003a0b7a035c107270a0094033906f0eaa1e74008806b025e08c4058410780ae1ad43a1810701ae10cc0734107856e035a063c1e705222eea02bc1311172031c02b80251d4e14aa02bc1310f46041c2d681fb2de620640b38057018e05aa083c0c7020d059e3a7816682f734b47dc4167826200940b38c790e36031c40c85ad03f65bcc0b5cb430162587c0fb4167a29a04c4063806711723a9c6148d6b068a0624676866901de13f44938b368263031c001914d00aa04bc1188e74825f009427680670c8a00a40988d03242633f2063c0c702ce04bc033830682cf031c0b38031025e56a452a82f082cf031c0b3812f81ae019c3a185f7004a05ac3a4817b0741031e0638269004a035c21983f901cf17dc00940d78bee0094033816b1e9d031e1ef8025216e031c21980310a464ec461480e105aa56b2063c003216e34b485990e9214a0b148724025810e00942f04087818e4bec01885f7004a019c06b80550f3e195c99681fb054e3a1c0738a411ef60ad4043826881cf17dc01280c725f600c432b932d03f63a1c06b8055054e085413b874300ce19147eb82b72c220ad41f3956919f22364b4889d881af031c97d80670e8600c42fb80250f3e195c996827703f60a9c06b889d025e07bc90681e481af46cc063c5f7004a035c26f80c70cae09dc073826704962cfa073c40501af17dc03380e701ae0bac33040d780ce00943a1874901ae17dc32b8277031630fc0ac8d6b1d2e2494164868107e9062e32b90ed2ba20db40fc89f100aa4642073c74f01ae17dc07384330cae009444e82771852065c7ee8c3f0d76463438a90c122e2062c8cc419784064e42073c025113a1d0c3a780d70bee019c9ea830505aa0dac24e8c3f0d7646347f68ec12001007600e802b04c22462012c0e7004a0b742e385d50b9e59840cb8e5103b9065e0cb803101ce0094b3082d9030a275459f419781ce009416e966125f61ae4a5c92b52762065a0c1c18513a900960c1802504ba039c14f82a7038617542e381dd167d070e0c1802504ba07b432f86571fad0096073818303da0094033815904ca552c2e781c283db082c26f81d9820e5ad20c1c183048a09a20c1c4df0062060c391874321aa0bc20c1c1ed02cf019c00840e782ce137c018818301ce197c32b8fd704c23eb40fd932c81cf059c0c184df0062173c35a8263286a05a407341c3830a163c4ea418382ce137c01881c300ce056414985f70d6a09a4099808d05f6060a0e1c0670e4600420b3c167038608d40ec41ed8bee51d20e1c1670f3a070a0ecc35902ce1e740ec81c3838616aa0ecc16703da50848ba8235038607620f6c48502cd0766248839f16f1065e0b4827482cf0a1402a803104d21ad42c7416580ca0a0a073ca512701015603380310cbe01ac0b2865702b207d402a828300ca27fc6b5405580aa091401881850bba019c0b2826702b201340b3934301ae039a02ac177048a019c0b281590062061432f806b086601542ee93c30796362a02ac2c305060154032801282cb00c40c2943502ee4f0c0cb85dc826f019c0fe8109265a056202ac0550da60a1409b806504fd039e0188433041e01545288fdf1a5a0d2c073415583c202c203dd1132bc101ae03d803102ee09140c280d71e2a4f0c0b285dc8063082c018806b00f6035c0aa8197a3f20a0a0aac74f060a1772035c20b0062019c1fc806b0bee1d3c1829355087a004a035c031011a01ac9c280330c3633a41af406b80ce0ef40ec403180ce00c40fe932d04e500c60aa803100ce082c0f69355058e0ffc40987f500d500c60aa82c70ef21dc4033897304160c742908bb106ba05641368755265a16140fc803105b65b244fe819685b71244997831080631614018806712e605a44ac82db1d0a) (q (ReplayFast.packedGroup 6 0x166205bcaf1019102d602196b5014902be84b90491c1e4162055c13302b10296008808500861b6c3cc8757015e010c00887990eae1ccc39b86db040e287401086dd0232012404286d5057209844e5889d014a0a5c44d80b5139a051405540b58162031a057ce5b04d102b608b8cb7048e071c19b40a584e605d2042c6db010a1c6404b8fd50b3202941338f28814b021404b85990e6a1c6419280430dba008409280a501025a5c2ee40a5810a008404b85990e6a1b6c38c8fd5064a010c3cc810302ee3fbc06d845a8133116c11482010575025e36e80430db61b540c3801d1439021602186dd004a502c5b2404380861b74010816920ca008436e95d480871b740108169010a010c01a815105ee4112021c085012e1b5436d8043035a04cc0c386630aaa00d436e80210d8602640ea80ad018a038c09f837906ee03dc05288b9015e095c2cd87932d22229c44392e710e24e1c40a84608133021436a86db0086061c01a80990afa15cc58580b506f2054c45c80b6816b1b5436d8133030e1e042aa86dd00422b945798af710e61024575954d08ee09ac128873f2646080c1994099812e1b5436d8043035a04cc0c386630aaa0084382809915f22bec5728af3044e1e4c46b8e092e1603b405a4099810a025c36a86db008606b4099818706ee02645be894912962c845a8869516fd026610c808506ee00d40a986d50db6010c0d680970dba00840b481330cc61d3c2aa86c301de02645928b930b3622ac45388ad11124b9c438925909864e1c9a38461022a050440a8791213d026636a86db008604cc57f85550086025c3318705162a03bc10c80bc810b025c36a86db008606b409981870cc6155436e80210e0a02145738123167a2c6c599821901da026459d80bd8f2638c446b8e09016b5a4477d85e31cd50266091857d0ae62c2c59c8141269a4bd2042c0210192025c36e802102d21b5436d8043035a04cc0c386630f021d3c2aa80350d86053c10b80bd01960334072838701ee0264093859b0f2622ac4538efb111e22244388895076e13042308473080e592c05a8577010a586c33b817109d604b204cc0cd0afa15cc05a92e10132021205ec217006a053c04b86d50db6010c09981870aaa1b74068857d0ae602f407680f31a2234140d280bf0fde072a079c6dd0db61b540218187026615f401a814f0ae602f40d680f301da0e1c10b87810e8a155401086c301fe342c08382d50225041e0d28217029e1f643ea888f111221c444a8495098237f433b817108e60edc2758d0881ff15840a087d50fae4b9c3f6930d039609ac0ce81a306de339a079cd131a1e158469040d18daa1b6c02181ad01a200a2069c18f2501034636d86d500861b7401a8097026615546128217029e166c3c981f3116607c40c781c106862fea05eccab194e158465240b796ba0294585856116c10266204907c812f13b486a80438e8a010c45c87990c8e1bd44a686dd004205a43a28599006a026404b80c881330be417b9048812f1664580814f2105010e3a287990c8e1bd404b86db03661b744d086d50e7e1904b6c95950092010c2cc80350042284c5f08b2d19e638b427a9616812f1b740108c3e80931b743474043804220ac36d87450f32191c0d986f5134200d436a86dd004230fc39f826b0c8209ecb6c80c918020e1407f80f3185a316462d80ed02fa0694266810b112e5c8201ac0490f32010c4d080990dba00d2021c6dd0db61b540c3801d00921e646c680990daa1b6c09981ad005230240c3866300421c1408380d30086288464693df051a167c4a788d71c623e946bc938b1bfa178c3148f3527ba193a021c0d3020e026436a86db026606b40148c09030e025c0688d79043203b4021811316f61f540d181a510e2355c6c0938b0ae62fa2021c6d50db6026404b80d1030e35e406982190266302436e801d016e02fc63a8b0f0afa5e146b4845900f2010a04bc1070dba008404b816903aa419204bc0d3020e1b5436d81ad005202640998c090702061c33181cf0d8632049cb883f25ce4c3411e88f701da086c42287f1029621e43ee88470f2a21d49c992e3271637f4166862b017a02e41cd809707320a3c375872b057e006435640d3820e026436a86db035a00a40c3802101a62f345f18243044a47643ca8393272638845f5884517ae21e4bc2938b087e31d2083c1cf01320084083882b1799041e36a86db035a073c1bc81068093026436e80210e8a1cdc3a18735029a2ef409d8ce51a2e33bc1ba81c31a3201240b48b35005241943ca813d108a1fc43ee886503ba0714aec8cff00f204420eec3750346531475e947918ea02dc20384588387026436e814d19de00845de873719ca0dd439a8d170276156c8ec414d829a20c441f873701321b74010804901e6077401481c3272905360a68099856202620a6c7350e6e1ca436e802102d207740e19065029a0ba41b041dd82d20caa0a6cb53029a2f220e1c37306f22f2209ecbbd027a3392033c067240d050610c8140813f1a1404f41b5826229c20d5c7f70021060e0c18cde832f0c1c008418b825e498a0c2c06726a905ae45c801082cf04bc966416380ca0c6a09bc067077504c62e58010825f4ec400840e78f420042051c0111039025e11d809680d70b94323405585c62dc2018d74300060fc4962401f89be) (ReplayFast.packedGroup 6 0x438c00184b3203e08440528bf5011d02969c684bf036d023600184b3203e13b404690e70882023a046c01f2dd1018e00190e500c60f7c74d807780ca5ba2031c063208a43a425e90e506963f7c528830880c743a40018077011a438405280630506007c87390e50e1a023c056cbf5261e1362047c15f1e31018e001808d014a023c86f90e100ee43a42f8806300ca062c85290d92c4a25bc21983ae814b0f7c0b28eb6811f062c84987fb05c602348708077000643a438882c307be007c87384d919865cfa046c04d011a437c09c969d29aa075c0e88173096a134c4d5408d82c6436403b90e90d3e04d40eb81d111f64e1414183df21ca0d2c2774077800643a425b8b770ff6438a038d4350269014ea05940700a501be2be80b680d70a2c04b402b80723c92014c7711081009e3a2874b0042006c00c843300461b840138029083e0ab417981e5124a149467c80b120ed00a63a7801b0032112c0118bf7004e0b8c2bb8433004255243698a090052438490e8f5b226d00a600d8027004214ba013c3df0e9e1d2c3a2801b0032112c0118433004200ac7aa892507f614a41718f210cfe00a4001881b1a5a009a015c3df08660bcc312802985c6002c00180451a5a3e4c873402380320084a1c898d0b06112c2bb8433003601dc006802b0dfe008c1ed84d500520a0c5049021019100a61ed84d50052023a011c74b0e8a00642bb8021287201dc00680230866006c032806f00e2149467c84ad20ed008e2188023197900ae232953f1da50036006840500ee008400d802b015a37ec37f402b8e9600642bb8077001a160c225801b0e8a1d3c1538405004200ac9d09548805713b40109439011a305c015868108ce269ca42806a811b151498c932321da46dc90281f904060c9c1b3400d80ee00642c1844b00361d3c010806507f20294ac39189001a0a9c61f808d1cc1003600c844b00ee1d3c010874b0e8a006c2bb8583014a02ccaa491a711e6269c80482a7001902961fc802108665c9c0b495d52b0e295c057407781e600642c1844b0aee006c3a2874f0aaa01cc05880212872101c03b80c904ae03dc1fd80c3191a309464c802b2902036c62583690ba202948db40dba8f24eecafe402b886215140158bb52a8e2272061c4ed04ae01dc20380db0b3a229c45488950fda03fc090811d018657f42a280fa81ff229c44a807d0c06235c07f948119061514a3c8c4481ff2fec608834715fd03de03e80d518da180c46b8c652902300a079c0190866006c01083ff0a5e0ffc058808f941241da00cc74b00c2059c070801880530cf44ab401980c2008400c94390e96059c29e801b0e8a1554361808f085a03cc37f89a70dca00a400580f700fa032415482d70566186412b92ae81ef002c16a82a905ae0acc1178505078a40248a6832704d207844c084688053155481c94e10192002c137825705aa0b5c01488a90fda0d1cafe8b0481e7198c03e80c92b0e002c137825705aa0b5c15981530f1a35f47d28887132205a47dc40ef819231d40a98cfa814b45ec294408f80563c3c5da95470016227416a40198e9601840b380e10aaa00843a7874b0e8a006c030853d02ce1b8400c82e30192423400582a9011e02c4001844502f5023e171892505e6000c312844527463ee200ccee92db6051c17186c3131201f4005839700061b4c15482d7056600a43c685051156229c44484c117ee0cb4222808f18861c5c1c186870c32184400c8d2d253e42aa030c01b0066161200dc74f004215cc2be93b1254a22e400d94391bd210bc991802b176a018461f81791835006e2be85730e8a1d2c37086d900360bcc492829880371b6445c857d0ae61d143a580210c7218f405292a5012e006c077842a8037006c011802b177e2032077d197064e20ca052c8b90afa15cc952802121da20cc062809701560404215400d801a0292072c00d032d038e006822a81b700345e840d1801a0b4a066c00d055d032e0068ef2818f003476d40c5801a0a4a060c00d04e502fe006825a817b003413640b5801a490a056c00d0c0902ae00681a0812b00346e14029801a0324014890d056501fe0b686431fad01de151954880d301a40c4407586165bcc3b440598f2a29ba017c66b01da0e1c113959b00f643dcb85802f114e22cc03a807725ce4c3447b862b012a01fc0d3805912a901fe28b84951ebe005c408405981da01fa01cc059007101fe0d1819f051d00e601c807f175e1f0a052c68102120964a429275034202cc0bf81d2812f00340ac4087806a30a2042c663052902060e684330085015601087228093008420b404381c2002a01ac0210f32169c52a81310aad008605286dd0042021c02188eb0092021401d86dd0042021c5fb80a500865c6469b94f3072200d438289972b2a434414484f106a1008605286d50db61c6404b8fd506b622e40fe802125b607fa010c0970b321ccc052871904fa0c940218021010210a2010c0850092008401a80970db61c647ea80a500860c9445c803b0b3201542908d1f0bf609f438283df08a2030417e834c80ab025c2cc80a51172010c38c83252e3209f402480850dba00843cc9759125a01540408f9b0182270c2da40a580860294b5a86db015605b402180a50092021436e80210a46147c1348261238e02b45a140ab82321b5436d80b50156)))) (q (q (ReplayFast.packedGroup 6 0x422c44382e302a606fc0b4801121064214844852f0036009c1ef8f8120fa592c1d14023801a307c0f58087004a3094282821d0aca10cc38285a9130e262c08e8c2500fa4c2c45392e7004603445fd809d07be185c335930d21ee235c47b802f007100969dc81bf184a159403e811d05aa0a9c04e402380fa306430c80d0803b006c1338b748033215c14140138e661b84186890f26bd003e58580e318fe0a9c1a48c52801b0034a1881fd0afa56cc00780130eb2103c00e81ab008e11ba009c035001a50c40fc973d0afa003c3ce9439131a004c00c8737280e4c8c0318f3680331e74007800d0afa00d44c680132e7a4ec4ad9943103f6006432f940b009208a4aa34019806a26340b6875700c6025a009c43308b6114c00e865f0026119417a400da762003c00692fb003205a4246803516f10066007800d2d6a4bec012802100460cfc0d7400d801e4ec40b48053005a0094001800d17f2010a006c02d004a016400692d500322412006c057006a003400793b11d065d2c79f964907fe2b2a02cc00f276205a4029802d004a0384053800280af014c01683a50005014e19f93b10552002a016c035001e00b411a897e805b00b4291800f117225fa016c00f276205a406481b10f3a16b40378b0b0ae60034016851f196233ec1a38d9e805b31d40648cb119f636646cb802d0ebe26cc35f8d5b040a3f72016cc7501de366406e8d96801b4ec4070802d00365ad497d800f276205a4012801b00aa01fc4bf800d25a900b600793b12d2e00b497d8055001601a44bf402da7621e74012802d0ae6003c092969714ae002c029806f208a4224843856b20d6422c314802320f9014e0bb81252d2e4b541c4842b085e5ca4167867902a900b640c93b1001e5a5c012802d0eb101261988b3e805b00841774025809200b400780250f3a05ac00e8267012e465c902927529021cd432081288093003c06b80e4805b00d4007816b012e4ef4134400f807e003c016808f0092018401093b101c222e496a96f6809345cc01680350e6e1de400793b101c21554047879d062a3aec7f792d518ea2c2c45c80c9029e314c6358349012a033c6b08058805b20643ce85ad00a6012400793b103f2023c99180e1120a31d40648c53005a025416b8dbf1aba1e542af818080a7012400793b101c2206404792a50016015c16b400f8afa114422d80a9286207f4b9e95b30f3a4ec409a82292786014c04880990db21b8454782a1001d014e3ce80528123023cb9e857d08b64ec409a822901221474a1881fd03f21e7499180a10db21b8418682e128160a6cb6988da814356cc2be845b276204d4114879d0133557c8918751062603349af40918d7e5d2c189408f807e0c8201bc0031ac600dc63a408d9fbe0224047968b0119023e82284b321c1023613390512e9a446a044d0870966486a01bc037225d01fe00d807f0f7e1c8c044904508ba43a2044c01b21c201fe00d92290602006c19a405d9f861c54ba1401b80ba006c21983df00ef27d400140679a5a000a02ec01b08660fe41ef90e5000600dc86c86d3042217f40ad834b00ba047a022c6df0dae132c7eb401b80ce05ac0018353001601141fc83df1816099c00d8b0b0762215442688090f6601dc4c890e521b2429402e882329bd01de91391ed21ce537c1a38ec88037099c001800b008a0f7c48292d5088a006c0138cf080cf0d4c1fc80972902000c005803500fa5bdc04f822125ba09e200dd743225e43f47d3400f88a202a4010800f0baa1b643598431125e122c7728c3f247e0cba007c02108a21b8c05483ff0042006c03380d92bae003c29491252efe0f34126406788660b8c1ef803f00ce04d411480030132302c69683ff21c6411485e8f3f14460572033c03f08b5015e96a802dadea314a00dc6e1012e1b64099803f27621e7400d87790e8a05b439b85ad04ba07f41528053050e3aec2ee401b8f3a1b8404b86d9026600d401f87570c8e006c02b806710660c8c01681d280cf00fc0ef883280af04cc7aa829700fd00fe00888b9007e039400f80e70bee1d3c3a48743012e16b40fe806300ae06140339275275d018e2fb801d0d0207a201fc03f03b2004201fc03f016200d400888b91ad500fe00888b9012e04bc3ce803f24ea1194194800b008e018c17a81ab270a0b52031c011117200fc023812f012e49d4194800b0c6a00d400182f303560d5cb7b40478c1a1bbc055403f803a08c4a0091f302c604dc1648314806f00fc02383f921b2018c108800307be00dc13390a500ba10cc18280af21cd017687285fd02b60ec442587af24ba4ac402e9675098a42cc18b833b0682493c8228d3121be050c6f64047a1c2011c82290e50e2a0232023c03f003e439c1ef800307f602b4047403f8586099c85290e5000641147ef804721c201dc0528705208a099c852800300c6439402690d901620244122805f007e12e47dc852f21c61acc2d280a0807f11ec1a08b68806f00fc7c7808904ce429486c803f1f1e3f7c01b80b300663aea059c1b91466437c859914d104d023e0b190e121ca1c5404784ab0932438c3fd90de814b018c00181471fbe02c486c85fd014a439c0ad80af97ea009c26c40a582b610cc182408d828e000c7ef84b3203e06f4428884d11261ecc052808d29be4362052c51b002102360ca8065011a) (q (ReplayFast.packedGroup 6 0x4b14005c015000d002601f800104d2003c0058009002e35cc30680050f961ba494682a71d69002e004800f007a001c1718bf7049e201c3e2800b243a2d9c8f6400f801e004c00f8433000e0004134803100a25884a1a816104be03140364031807a2fdc000800f0026007c2198009000a00c471592d5065a46448124031800e0b8c0078031003e10cc004803b1ac64b54b8089050322129404e403b800a001c171915723ba4784350870f20b9003e0188013003e10cc003800104d2003c0289621286a075c10680c50182090475a85210121003e00f9743003e001c1718013001200f45fb824f0ffe00ec00780470f5e01f48f686fd1bfe308c1df4047800e0b8c0098009003e00f45fb824f0ffe00ec007803110021ecc40387c50f5e000481f901d00b21bf46bb8e45077e1c4ca2d400f8f5e00f400291dd202e46b402d8be529ca02ec2629413001d00ee01e800705c62fdc12788010f66007c00497432e0217948f640318026007c00483df000a00041348ac9006200de30686e92ac20a744ed8134803f002400382e310360024031400fa2ae08fc8e5400ba47622d48fb40098012003c219803d000e0b8c5cf880710a61ffc93580130006554c220800b00a201c40dd8b9501be025c04980a905163d84899400b8012002a007c0770013003c009803d000e0b8c5cf87ff24d60004134801f00a204d403881d102c2075c06280bf012e03047f0821300120a2c049806d1ec24a3c1ff8eb4803f000400f80310017000c4c8800a803f01dc000801f2322055c8c680050002378c07c88430015007e1ef800500c2001c1b18096802f00040344013800a015a003c16f006d0016002800104d209641538080800b02f4003800104d25494002924f00261c8c1f384010951004e04b88b9000201f4003802509da007c0098001012e0014003924f14aa56a43d291f90b15001e00281a9000209a41308097117200442fc879f10c5001601b800505c600041349525002e0f9c2008b09008634b40034017808e00dc04b88b900fa0014000802509da007c010801382561d6cad7400585960b8c02386b5000200941348261064e03d440188cf012e01f406488b900fe00445fb80051a6e1e7c51f82f32b0e0a6c31e8625003e1bfc5338007055a193c734844504a61d747e3964b07e2044c657400591720044000804704d2032403f802500fa19ac1c882e301ea201441d880704c2094401d823909da007c02595e516e61e7c51f837d00260a6c0d186470aaa0ab41298085000a208498587f1009e323408d89bb127202e400b404b80023e8c832918d1e66053c4f2401f80fa000400cc10d0eb62c52003c0071f5e06547be400f800212b2003c199178d000600380230ed6000401987748003006400380230ed60bdc13382e705fe006c00f83df10b2012c000943d001d012e00d801f07be402c915899122f1003e00789911ff9012600d80548033012400380188093001c01bc76b0045003e003802305ee0b9c8a14007801a099c00782e300be006c003807107be0044001804b1a5a1a0cba1805d2d15001e003805f00360f7c02980490022099c1718003006e3b246968807010e214c346895b0336141ca108d52800f017c00d83df00a60124133800f05c61c8c1859011012e004400392bc80bf0044029800f05c60a0c16082bd00be019405880031a5a2fc4482405380a601ba033c3df00cd01be007828300ca10cc00ac2e30029003e007806f0092006c00f83df05c6000c7648d631a5a201c429808703360232043cfc32e765ab48fd400785162fdc38290d5010e3e9c0039742810f163494c406f801e014e1ef82e30866019a026c21f0145003e006800e802b000c0588d2c801f0054001803901c2003a01cc06f0629003e0058035045e0aa41d2800e805301f40638591191900561228177002a014c02693c32dd201940ed8039199e00a40434053862a005412282e30866004422d84550a5e5c8c0018985011234b2022c12b22b6023c03e401582ee09141338015009a4f0cb74860124fe019418a8087012e1b5c082853900890056133801502ee091421980110006116c22a89f50a9a5c8c05880892eae428438d85990a4e18f42a18cbf0391005600880530866000c22d84550a9a5cc400a40a3870e03b4138408981120fb48e840a1854e0092015c097004f0034012810d00fa2c5401383df005650d4a45402b8cd650b470480ed0cd64dcc71888d7114e178c973802b2619027601f9214804b00940068c0c804b00d46088025012d02561a38022804b2bfc012802301e2144ca1a878f019201f404a83ab17fe0e0c0d18c092bc222a43f68565127207cc08780d2804b00946044095812a2bfa04cc2270446043204ac34117f901d60b78035284201d40514087810e011a048c0c51065023e076807a810f55ac02b408397465782040c035106501fe10c8217021901be06c805680d30fcc6d9406382ae489a030c30f216e008a021c4330466010a02ccff5203a3ddcac74057861a2274011405386263a140114049804e2c2a023ca51062a008a01cc00d0f3e1cdc00887db0ea600e406c94768073038439b81830402020c153932d03f216f499195f71e6e1bfc13485cd0e4900b61d58022804f00cc040810c804b07ac282878f0b2e1b1c1718705037e054c10e856502d2) (ReplayFast.packedGroup 4 0x5e00080030632032403e866b0eb603b447b915b104200b40278c4a802313b400180110326007a008c00109da000c00b8045005a008c0c6807d0192053c008875b0241004608d8dbb0099003e2768073003a0112001c01900f90006000803b00424e14000c003012200041344003807a003401a806b106600942968a0900090006006800310660004001806b004a006c346800480070124000c001006a35aa000c00304ce00d4006807d0c3203f4065809f138a184c039806b002202d4504883300f6026c94a801d01d203ac020800f000209542118687029200a201fc021176100e61718094804700e401140278516009a015c28b005500f60da8022804b348c012403b85c63e4201bc28b0501000600090a680630004824401f8002411200bc0011ef1005600090b480270004856400f800243d2005c30b0045002600090c0800f00047c7400580024382001d0e5000300fc00083530005000600382e30866019c21980050002002c13480090dd20a9c0008269000e5c3c04840098002002400382e317ee0f9c1248d2d10023ecc7d78fa90f66022a005c00300020014134800b006e015a005c4330015000e01f800f07be000400382e30412201c4298009258a3d9c001400f801e0004134800705c6002400286e9052e174a007c0090002))) (q (ReplayFast.packedGroup 3 0x400180a1001e009c004811b006a03f42898004801300d4ac3800100fa0024050800b81da01ec039875a801300d4ac38001006a028400780270006000465080a126d650d4000915b005a312c0648009191a053c0188ebb001600dc00a83550025003e00080a100fa19ac003811b01aa00d407e80991af9001e00080a1006a01f4281800f2e16001c0658b08800f000403e8083047a001c4ce802f286a010a007c07d18da2c542318ca0800f087c03c807d0cd6001c08d8d7d01f9001e03e866b01da01ec3118ca08007000401a80a1001e00cc008800704d2094400084ed0006063c00b812b0f3e4cb40fd80750a51) (q (ReplayFast.packedGroup 1 0x352002c0010012001c0508005004d002602a8001000e0284013807d000613b419c800b007e30e2002d5870002028403e800300160d1c6504003801a) (ReplayFast.packedGroup 0 0x680010142001408d807d000600d407e94350192095c01c907f0056)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36977 : (runProg 6 (evenMask 217) (s36977,get4 s36977 0) p36977).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1.H1 := by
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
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
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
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
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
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
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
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
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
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
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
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
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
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
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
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
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4089 := (m.poolC true [11, 38] [16] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4257 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4285 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4287 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [25, 44] [16] 0 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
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
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6183 := (m.poolC false [17, 24] [46] 0 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6415 := (m.poolC false [24, 34] [46] 0 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [18, 29, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [20, 39, 40] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [20, 40, 45] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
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
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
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
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  intro h22 h28 h40 h76 h82 h84 h86 h88 h92 h94 h98 h104 h106 h116 h126
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u49 := Z2507
  have u113 := Z2508
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s36977 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3489,(R (R Z6982 u94 94) u98 98),(R u1 Z3 1)⟩,⟨(R u79 Z746 79),Z4448,(R (R Z7801 u40 40) u104 104),(R u79 Z746 79)⟩,⟨(R (R Z1868 u98 98) u116 116),(R (R Z5316 u22 22) u86 86),(R (R Z1868 u98 98) u116 116),(R (R Z1868 u98 98) u116 116)⟩,⟨(R u49 Z2609 49),(R (R Z6002 u40 40) u104 104),(R u49 Z2609 49),(R u49 Z2609 49)⟩⟩,⟨⟨(R Z166 u20 20),Z3701,(R (R Z7152 u40 40) u104 104),(R Z166 u20 20)⟩,⟨(R Z1070 u86 86),(R Z4740 u76 76),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2105,(R (R (R Z5390 u22 22) u86 86) u106 106),Z2105,Z2105⟩,⟨(R u127 Z2852 127),(R Z6214 u82 82),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u79 Z340 79),Z3882,(R (R Z7325 u40 40) u104 104),(R u79 Z340 79)⟩,⟨(R u28 Z1304 28),(R (R (R Z4938 u22 22) u76 76) u86 86),(R u28 Z1304 28),(R u28 Z1304 28)⟩,⟨Z2252,Z5546,Z2252,Z2252⟩,⟨(R u127 Z3063 127),(R (R Z6558 u98 98) u116 116),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4184,(R (R (R Z7705 u40 40) u94 94) u104 104),(R u79 Z551 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5034 u76 76),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u126 Z2390 126),(R Z5733 u106 106),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨(R u127 Z3257 127),(R (R Z6741 u40 40) u104 104),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3542,Z7011,(R u65 Z23 65)⟩,⟨(R u15 Z764 15),Z4548,(R (R (R Z7827 u40 40) u104 104) u116 116),(R u15 Z764 15)⟩,⟨Z1901,(R (R Z5334 u22 22) u86 86),Z1901,Z1901⟩,⟨(R Z2672 u20 20),Z6068,(R Z2672 u20 20),(R Z2672 u20 20)⟩⟩,⟨⟨Z218,Z3745,(R Z7171 u116 116),Z218⟩,⟨Z1167,(R (R Z4788 u22 22) u86 86),Z1167,Z1167⟩,⟨Z2142,(R (R Z5413 u22 22) u86 86),Z2142,Z2142⟩,⟨(R u49 Z2921 49),Z6288,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u88 Z391 88),Z4016,(R (R Z7382 u40 40) u104 104),(R u88 Z391 88)⟩,⟨Z1355,(R Z4958 u76 76),Z1355,Z1355⟩,⟨Z2276,Z5578,Z2276,Z2276⟩,⟨(R Z3120 u92 92),Z6596,(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩,⟨⟨(R u15 Z620 15),(R (R Z4278 u22 22) u86 86),(R (R Z7731 u94 94) u116 116),(R u15 Z620 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5077 u22 22) u86 86),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2479 u40 40),(R Z5761 u106 106),(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨(R u127 Z3295 127),(R Z6830 u94 94),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3616,(R Z7040 u82 82),(R u1 Z40 1)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4616,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1941,(R (R Z5353 u22 22) u86 86),Z1941,Z1941⟩,⟨(R u113 Z2745 113),Z6108,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z265,Z3793,(R (R Z7243 u82 82) u94 94),Z265⟩,⟨Z1256,Z4820,Z1256,Z1256⟩,⟨Z2159,Z5464,Z2159,Z2159⟩,⟨Z2961,(R (R Z6422 u40 40) u104 104),Z2961,Z2961⟩⟩,⟨⟨(R u65 Z450 65),(R Z4080 u76 76),Z7479,(R u65 Z450 65)⟩,⟨(R u28 Z1404 28),(R Z4980 u76 76),(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨Z2328,(R Z5618 u106 106),Z2328,Z2328⟩,⟨(R u127 Z3166 127),(R (R Z6635 u40 40) u104 104),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z679,(R (R Z4304 u22 22) u86 86),(R (R (R Z7752 u40 40) u98 98) u104 104),Z679⟩,⟨Z1789,Z5112,Z1789,Z1789⟩,⟨(R u49 Z2524 49),Z5812,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3352,(R Z6853 u116 116),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3654,Z7102,(R u65 Z116 65)⟩,⟨(R u84 Z952 84),Z4676,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R Z2001 u40 40),(R (R Z5371 u22 22) u86 86),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R Z2802 u86 86),(R Z6182 u82 82),(R Z2802 u86 86),(R Z2802 u86 86)⟩⟩,⟨⟨(R Z297 u86 86),Z3832,(R (R (R Z7273 u40 40) u82 82) u104 104),(R Z297 u86 86)⟩,⟨Z1287,Z4894,Z1287,Z1287⟩,⟨Z2235,Z5519,Z2235,Z2235⟩,⟨(R u126 Z3009 126),(R Z6520 u94 94),(R u126 Z3009 126),(R u126 Z3009 126)⟩⟩,⟨⟨Z491,(R (R Z4126 u22 22) u86 86),(R (R Z7616 u40 40) u104 104),Z491⟩,⟨Z1470,(R Z5007 u76 76),Z1470,Z1470⟩,⟨Z2357,Z5700,Z2357,Z2357⟩,⟨(R u63 Z3234 63),Z6668,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z719,Z4388,(R Z7768 u98 98),Z719⟩,⟨Z1820,Z5163,Z1820,Z1820⟩,⟨Z2541,Z5869,Z2541,Z2541⟩,⟨Z3417,Z6876,Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3496,(R Z6990 u94 94),(R u1 Z7 1)⟩,⟨(R u79 Z750 79),Z4462,Z7808,(R u79 Z750 79)⟩,⟨Z1873,(R (R (R Z5320 u22 22) u86 86) u106 106),Z1873,Z1873⟩,⟨(R u113 Z2634 113),Z6014,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u84 Z177 84),Z3710,(R (R Z7156 u40 40) u104 104),(R u84 Z177 84)⟩,⟨Z1075,(R Z4747 u76 76),Z1075,Z1075⟩,⟨Z2122,(R (R (R Z5397 u22 22) u86 86) u106 106),Z2122,Z2122⟩,⟨Z2870,(R Z6226 u82 82),Z2870,Z2870⟩⟩,⟨⟨(R u79 Z346 79),Z3886,(R Z7348 u94 94),(R u79 Z346 79)⟩,⟨Z1308,(R (R (R Z4942 u22 22) u76 76) u86 86),Z1308,Z1308⟩,⟨Z2256,Z5553,Z2256,Z2256⟩,⟨(R u28 Z3080 28),Z6570,(R u28 Z3080 28),(R u28 Z3080 28)⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4258 u22 22) u86 86),(R (R (R Z7713 u40 40) u94 94) u104 104),(R Z562 u76 76)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5039 u76 76) u106 106),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5740,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3261 127),Z6746,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3557,(R (R Z7017 u40 40) u104 104),(R u65 Z27 65)⟩,⟨(R u15 Z768 15),(R Z4564 u106 106),(R (R (R Z7831 u40 40) u104 104) u116 116),(R u15 Z768 15)⟩,⟨Z1918,(R (R Z5338 u22 22) u86 86),Z1918,Z1918⟩,⟨(R u49 Z2706 49),(R (R Z6076 u40 40) u104 104),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3759,(R Z7194 u82 82),(R u65 Z227 65)⟩,⟨(R u88 (R u84 Z1214 84) 88),(R (R (R Z4792 u22 22) u86 86) u106 106),(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨Z2146,(R Z5424 u106 106),Z2146,Z2146⟩,⟨(R u49 Z2930 49),Z6314,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z406,Z4032,(R (R (R Z7437 u40 40) u94 94) u104 104),Z406⟩,⟨Z1383,(R Z4966 u76 76),Z1383,Z1383⟩,⟨(R (R Z2291 u76 76) u106 106),Z5598,(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩,⟨Z3124,(R (R Z6604 u40 40) u104 104),Z3124,Z3124⟩⟩,⟨⟨(R u15 Z634 15),(R (R (R Z4285 u22 22) u86 86) u106 106),(R Z7737 u98 98),(R u15 Z634 15)⟩,⟨Z1727,(R (R (R Z5081 u22 22) u86 86) u106 106),Z1727,Z1727⟩,⟨(R Z2502 u104 104),(R Z5772 u106 106),(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨(R u127 Z3299 127),(R Z6839 u98 98),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3620,(R Z7048 u82 82),(R u1 Z44 1)⟩,⟨(R (R Z886 u20 20) u22 22),Z4636,(R (R Z886 u20 20) u22 22),(R (R Z886 u20 20) u22 22)⟩,⟨Z1958,(R (R Z5358 u22 22) u86 86),Z1958,Z1958⟩,⟨(R (R Z2775 u22 22) u62 62),Z6134,(R (R Z2775 u22 22) u62 62),(R (R Z2775 u22 22) u62 62)⟩⟩,⟨⟨(R Z272 u22 22),Z3809,(R (R Z7249 u82 82) u98 98),(R Z272 u22 22)⟩,⟨Z1262,Z4827,Z1262,Z1262⟩,⟨Z2211,Z5483,Z2211,Z2211⟩,⟨(R Z2986 u62 62),(R Z6438 u116 116),(R Z2986 u62 62),(R Z2986 u62 62)⟩⟩,⟨⟨Z463,(R Z4089 u76 76),(R Z7583 u94 94),Z463⟩,⟨(R u28 Z1413 28),(R (R Z4984 u76 76) u106 106),(R u28 Z1413 28),(R u28 Z1413 28)⟩,⟨Z2340,(R Z5632 u106 106),Z2340,Z2340⟩,⟨(R u126 Z3214 126),(R (R (R Z6642 u40 40) u104 104) u116 116),(R u126 Z3214 126),(R u126 Z3214 126)⟩⟩,⟨⟨Z691,Z4316,(R (R Z7756 u98 98) u116 116),Z691⟩,⟨Z1798,(R Z5131 u106 106),Z1798,Z1798⟩,⟨(R u113 Z2528 113),Z5832,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3370,(R (R Z6863 u40 40) u104 104),Z3370,Z3370⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3665,(R Z7127 u94 94),(R u65 Z127 65)⟩,⟨(R (R (R u84 (R Z1020 u82 82) 84) u92 92) u116 116),Z4694,(R (R (R u84 (R Z1020 u82 82) 84) u92 92) u116 116),(R (R (R u84 (R Z1020 u82 82) 84) u92 92) u116 116)⟩,⟨(R Z2024 u104 104),(R (R Z5376 u22 22) u86 86),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u63 Z2814 63),(R (R Z6192 u82 82) u94 94),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u15 Z302 15),Z3843,(R (R (R Z7277 u40 40) u82 82) u104 104),(R u15 Z302 15)⟩,⟨(R u28 Z1291 28),(R Z4908 u76 76),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2240,Z5532,Z2240,Z2240⟩,⟨(R u63 Z3025 63),(R Z6534 u98 98),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),Z4136,(R (R Z7688 u94 94) u98 98),(R (R Z508 u76 76) u106 106)⟩,⟨(R Z1494 u94 94),(R (R Z5014 u76 76) u106 106),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨Z2366,(R Z5710 u106 106),Z2366,Z2366⟩,⟨(R u63 Z3241 63),Z6688,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R Z723 u94 94),Z4400,(R (R Z7778 u40 40) u104 104),(R Z723 u94 94)⟩,⟨Z1827,(R Z5173 u106 106),Z1827,Z1827⟩,⟨(R u49 Z2545 49),Z5956,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3434,(R (R Z6894 u40 40) u104 104),Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3505,(R Z6996 u98 98),(R u1 Z12 1)⟩,⟨(R u79 Z754 79),Z4480,(R (R Z7819 u40 40) u104 104),(R u79 Z754 79)⟩,⟨Z1887,(R (R Z5325 u22 22) u86 86),Z1887,Z1887⟩,⟨Z2652,Z6024,Z2652,Z2652⟩⟩,⟨⟨(R Z189 u76 76),Z3726,(R Z7160 u116 116),(R Z189 u76 76)⟩,⟨(R Z1150 u24 24),Z4754,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R Z2133 u106 106),(R (R (R Z5401 u22 22) u86 86) u106 106),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R (R Z2883 u24 24) u40 40),Z6244,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3980,(R Z7356 u98 98),(R (R Z376 u24 24) u40 40)⟩,⟨(R (R Z1337 u92 92) u94 94),(R (R (R Z4946 u22 22) u76 76) u86 86),(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨Z2260,Z5561,Z2260,Z2260⟩,⟨(R u28 Z3087 28),(R (R Z6575 u40 40) u104 104),(R u28 Z3087 28),(R u28 Z3087 28)⟩⟩,⟨⟨Z576,(R (R Z4264 u22 22) u86 86),(R (R (R Z7717 u40 40) u94 94) u104 104),Z576⟩,⟨Z1606,(R Z5047 u76 76),Z1606,Z1606⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5750,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3271 63),(R Z6758 u82 82),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3589,(R (R Z7021 u40 40) u104 104),(R u65 Z31 65)⟩,⟨(R u79 Z792 79),Z4584,(R Z7837 u116 116),(R u79 Z792 79)⟩,⟨Z1923,(R (R Z5343 u22 22) u86 86),Z1923,Z1923⟩,⟨(R u113 Z2727 113),Z6088,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3763,(R (R Z7217 u82 82) u98 98),(R u65 Z238 65)⟩,⟨(R u88 (R u84 Z1226 84) 88),(R (R Z4796 u22 22) u86 86),(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨Z2150,Z5435,Z2150,Z2150⟩,⟨(R u113 Z2943 113),(R (R Z6324 u40 40) u104 104),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4052 u76 76),(R (R Z7461 u40 40) u104 104),(R u1 Z426 1)⟩,⟨(R Z1390 u92 92),(R Z4970 u76 76),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2295,Z5602,Z2295,Z2295⟩,⟨(R u127 (R u126 Z3151 126) 127),Z6622,(R u127 (R u126 Z3151 126) 127),(R u127 (R u126 Z3151 126) 127)⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4290 u22 22) u86 86),(R Z7742 u98 98),(R u79 Z648 79)⟩,⟨Z1735,(R (R Z5085 u22 22) u86 86),Z1735,Z1735⟩,⟨(R u49 Z2509 49),Z5786,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3319,(R Z6844 u98 98),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3637,(R (R Z7061 u40 40) u104 104),(R u65 Z66 65)⟩,⟨Z917,(R Z4654 u106 106),Z917,Z917⟩,⟨(R (R Z1971 u98 98) u104 104),(R (R Z5363 u22 22) u86 86),(R (R Z1971 u98 98) u104 104),(R (R Z1971 u98 98) u104 104)⟩,⟨(R (R Z2779 u22 22) u62 62),(R (R Z6144 u40 40) u104 104),(R (R Z2779 u22 22) u62 62),(R (R Z2779 u22 22) u62 62)⟩⟩,⟨⟨Z282,Z3816,(R (R Z7253 u82 82) u98 98),Z282⟩,⟨Z1268,Z4857,Z1268,Z1268⟩,⟨Z2218,Z5510,Z2218,Z2218⟩,⟨(R Z2990 u62 62),Z6446,(R Z2990 u62 62),(R Z2990 u62 62)⟩⟩,⟨⟨Z475,(R (R Z4096 u76 76) u106 106),(R Z7591 u98 98),Z475⟩,⟨(R u28 (R Z1420 u20 20) 28),(R Z4994 u76 76),(R u28 (R Z1420 u20 20) 28),(R u28 (R Z1420 u20 20) 28)⟩,⟨Z2345,Z5643,Z2345,Z2345⟩,⟨(R u126 Z3224 126),(R (R Z6647 u40 40) u104 104),(R u126 Z3224 126),(R u126 Z3224 126)⟩⟩,⟨⟨Z702,Z4336,(R (R Z7760 u98 98) u116 116),Z702⟩,⟨Z1809,Z5144,Z1809,Z1809⟩,⟨(R u113 Z2532 113),(R Z5843 u106 106),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3378,(R (R Z6867 u40 40) u104 104),Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z139,Z3680,(R Z7132 u98 98),Z139⟩,⟨(R Z1044 u22 22),Z4712,(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2029,(R (R Z5380 u22 22) u86 86),Z2029,Z2029⟩,⟨(R u127 Z2834 127),(R Z6200 u82 82),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u15 Z314 15),Z3854,(R Z7283 u82 82),(R u15 Z314 15)⟩,⟨Z1296,(R Z4912 u76 76),Z1296,Z1296⟩,⟨Z2244,Z5536,Z2244,Z2244⟩,⟨(R u127 Z3045 127),(R (R (R Z6541 u40 40) u98 98) u104 104),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z512,Z4160,(R (R Z7692 u94 94) u98 98),Z512⟩,⟨Z1499,(R (R Z5022 u76 76) u106 106),Z1499,Z1499⟩,⟨Z2376,(R Z5718 u106 106),Z2376,Z2376⟩,⟨(R u127 Z3249 127),Z6712,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z732 15),Z4412,(R Z7788 u116 116),(R u15 Z732 15)⟩,⟨Z1834,Z5183,Z1834,Z1834⟩,⟨(R u49 Z2549 49),Z5968,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3456,(R Z6909 u82 82),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3521,(R Z7000 u98 98),(R u65 Z19 65)⟩,⟨(R u15 Z760 15),Z4500,(R (R Z7823 u40 40) u104 104),(R u15 Z760 15)⟩,⟨Z1896,(R (R Z5330 u22 22) u86 86),Z1896,Z1896⟩,⟨Z2664,(R Z6034 u82 82),Z2664,Z2664⟩⟩,⟨⟨(R u1 Z206 1),Z3738,Z7166,(R u1 Z206 1)⟩,⟨(R u88 Z1158 88),(R (R Z4784 u22 22) u86 86),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2138,(R (R Z5408 u22 22) u86 86),Z2138,Z2138⟩,⟨(R u88 Z2900 88),(R (R Z6267 u40 40) u104 104),(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨Z380,Z3996,Z7365,Z380⟩,⟨(R u28 Z1343 28),(R (R (R Z4950 u22 22) u76 76) u86 86),(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨Z2264,(R Z5568 u106 106),Z2264,Z2264⟩,⟨Z3100,Z6584,Z3100,Z3100⟩⟩,⟨⟨(R u28 Z585 28),(R (R Z4272 u22 22) u86 86),(R Z7723 u94 94),(R u28 Z585 28)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5073 u22 22) u86 86),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2475 u40 40),Z5756,(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨(R u127 (R u126 Z3291 126) 127),(R (R Z6786 u40 40) u104 104),(R u127 (R u126 Z3291 126) 127),(R u127 (R u126 Z3291 126) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3601,Z7029,(R u1 Z36 1)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4604,Z7845,(R u49 (R u1 Z821 1) 49)⟩,⟨Z1931,(R (R Z5348 u22 22) u86 86),Z1931,Z1931⟩,⟨(R u113 Z2738 113),Z6098,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z249,Z3769,(R (R (R Z7238 u82 82) u94 94) u98 98),Z249⟩,⟨Z1235,Z4816,Z1235,Z1235⟩,⟨Z2154,Z5446,Z2154,Z2154⟩,⟨(R u113 Z2953 113),(R Z6411 u98 98),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4070 u76 76),(R (R Z7470 u40 40) u104 104),(R u65 Z441 65)⟩,⟨(R u28 Z1397 28),(R Z4974 u76 76),(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨Z2318,Z5606,Z2318,Z2318⟩,⟨(R u127 Z3162 127),(R (R Z6630 u40 40) u104 104),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4298 u22 22) u86 86),(R (R (R Z7748 u40 40) u98 98) u104 104),(R u79 Z659 79)⟩,⟨Z1770,Z5104,Z1770,Z1770⟩,⟨(R u49 Z2515 49),Z5803,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3326,(R (R Z6849 u40 40) u104 104),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3644,Z7077,(R u1 Z91 1)⟩,⟨(R u84 Z948 84),(R Z4664 u106 106),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R Z1975 u98 98),(R (R Z5367 u22 22) u86 86),(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨(R u126 Z2790 126),Z6162,(R u126 Z2790 126),(R u126 Z2790 126)⟩⟩,⟨⟨Z291,Z3828,(R (R (R Z7258 u40 40) u82 82) u104 104),Z291⟩,⟨Z1282,Z4878,Z1282,Z1282⟩,⟨Z2225,Z5515,Z2225,Z2225⟩,⟨(R u126 Z2998 126),(R Z6499 u94 94),(R u126 Z2998 126),(R u126 Z2998 126)⟩⟩,⟨⟨Z482,(R Z4108 u76 76),(R (R Z7598 u40 40) u104 104),Z482⟩,⟨Z1454,(R Z5002 u76 76),Z1454,Z1454⟩,⟨Z2350,Z5659,Z2350,Z2350⟩,⟨(R u126 (R Z3228 u94 94) 126),(R (R Z6652 u40 40) u104 104),(R u126 (R Z3228 u94 94) 126),(R u126 (R Z3228 u94 94) 126)⟩⟩,⟨⟨Z710,Z4352,(R Z7764 u98 98),Z710⟩,⟨Z1814,Z5155,Z1814,Z1814⟩,⟨(R u113 Z2536 113),(R Z5848 u106 106),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3394,(R Z6871 u116 116),Z3394,Z3394⟩⟩⟩,⟨⟨⟨Z159,Z3686,(R (R Z7138 u40 40) u104 104),Z159⟩,⟨Z1063,(R (R (R Z4735 u22 22) u76 76) u86 86),Z1063,Z1063⟩,⟨Z2087,(R (R Z5385 u22 22) u86 86),Z2087,Z2087⟩,⟨(R u127 Z2846 127),(R (R (R Z6207 u40 40) u82 82) u104 104),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u79 Z328 79),Z3868,(R (R Z7290 u82 82) u116 116),(R u79 Z328 79)⟩,⟨(R u28 Z1300 28),(R Z4917 u76 76),(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨Z2248,Z5540,Z2248,Z2248⟩,⟨(R u127 Z3056 127),(R Z6546 u98 98),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z519 15),Z4170,(R (R Z7696 u94 94) u98 98),(R u15 Z519 15)⟩,⟨Z1512,(R Z5027 u76 76),Z1512,Z1512⟩,⟨Z2383,(R Z5725 u106 106),Z2383,Z2383⟩,⟨(R u127 Z3253 127),(R Z6731 u82 82),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z742 79),Z4432,(R (R Z7797 u40 40) u104 104),(R u79 Z742 79)⟩,⟨Z1853,Z5190,Z1853,Z1853⟩,⟨(R (R (R Z2593 u82 82) u98 98) u116 116),(R Z5990 u98 98),(R (R (R Z2593 u82 82) u98 98) u116 116),(R (R (R Z2593 u82 82) u98 98) u116 116)⟩,⟨Z3464,(R (R Z6925 u40 40) u104 104),Z3464,Z3464⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3491,(R Z6984 u94 94),(R u1 Z4 1)⟩,⟨(R u79 Z747 79),Z4452,(R (R Z7802 u40 40) u104 104),(R u79 Z747 79)⟩,⟨(R (R Z1869 u104 104) u116 116),(R (R Z5317 u22 22) u86 86),(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨(R u49 Z2610 49),(R (R Z6003 u40 40) u104 104),(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R Z167 u20 20),Z3703,(R (R Z7153 u40 40) u104 104),(R Z167 u20 20)⟩,⟨(R Z1071 u86 86),(R Z4742 u76 76),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2108,(R (R Z5392 u22 22) u86 86),Z2108,Z2108⟩,⟨Z2855,(R Z6218 u82 82),Z2855,Z2855⟩⟩,⟨⟨(R u79 Z341 79),Z3883,(R (R Z7343 u94 94) u98 98),(R u79 Z341 79)⟩,⟨Z1305,(R (R (R Z4939 u22 22) u76 76) u86 86),Z1305,Z1305⟩,⟨Z2253,Z5547,Z2253,Z2253⟩,⟨Z3068,(R Z6564 u98 98),Z3068,Z3068⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4254 u22 22) u86 86),(R Z7707 u94 94),(R u79 Z555 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5036 u76 76) u106 106),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u126 Z2394 126),(R Z5734 u106 106),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨(R u127 Z3258 127),Z6742,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3543,Z7012,(R u65 Z24 65)⟩,⟨(R u15 Z765 15),Z4554,(R (R Z7828 u40 40) u104 104),(R u15 Z765 15)⟩,⟨Z1905,(R (R Z5335 u22 22) u86 86),Z1905,Z1905⟩,⟨(R Z2673 u20 20),Z6072,(R Z2673 u20 20),(R Z2673 u20 20)⟩⟩,⟨⟨(R u65 Z221 65),Z3746,(R (R Z7177 u82 82) u94 94),(R u65 Z221 65)⟩,⟨Z1171,(R (R Z4789 u22 22) u86 86),Z1171,Z1171⟩,⟨Z2143,(R (R Z5415 u22 22) u86 86),Z2143,Z2143⟩,⟨(R u49 Z2926 49),Z6292,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u88 Z393 88),Z4020,Z7387,(R u88 Z393 88)⟩,⟨Z1356,(R (R Z4959 u76 76) u106 106),Z1356,Z1356⟩,⟨Z2285,Z5581,Z2285,Z2285⟩,⟨(R (R Z3121 u92 92) u116 116),Z6598,(R (R Z3121 u92 92) u116 116),(R (R Z3121 u92 92) u116 116)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4280 u22 22) u86 86),(R Z7733 u98 98),(R u15 Z621 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5078 u22 22) u86 86),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2492,(R Z5768 u106 106),Z2492,Z2492⟩,⟨(R u127 Z3296 127),(R (R (R Z6832 u40 40) u94 94) u104 104),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3617,(R (R Z7043 u82 82) u98 98),(R u1 Z41 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4624 u106 106),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1942,(R (R Z5354 u22 22) u86 86),Z1942,Z1942⟩,⟨Z2750,(R Z6128 u94 94),Z2750,Z2750⟩⟩,⟨⟨(R Z268 u22 22),Z3794,(R (R Z7244 u82 82) u94 94),(R Z268 u22 22)⟩,⟨Z1257,Z4821,Z1257,Z1257⟩,⟨Z2162,Z5465,Z2162,Z2162⟩,⟨Z2965,(R (R Z6423 u40 40) u104 104),Z2965,Z2965⟩⟩,⟨⟨(R u65 Z452 65),(R Z4084 u76 76),(R (R Z7578 u94 94) u98 98),(R u65 Z452 65)⟩,⟨(R u28 Z1406 28),(R Z4981 u76 76),(R u28 Z1406 28),(R u28 Z1406 28)⟩,⟨Z2329,Z5621,Z2329,Z2329⟩,⟨(R u126 Z3208 126),(R (R Z6636 u40 40) u104 104),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z688,(R (R Z4306 u22 22) u86 86),(R (R (R Z7753 u40 40) u98 98) u104 104),Z688⟩,⟨Z1791,Z5116,Z1791,Z1791⟩,⟨(R u113 Z2525 113),Z5814,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3353,Z6854,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3656,(R (R Z7118 u94 94) u98 98),(R u65 Z117 65)⟩,⟨(R u84 Z953 84),Z4680,(R u84 Z953 84),(R u84 Z953 84)⟩,⟨(R Z2002 u40 40),(R (R Z5373 u22 22) u86 86),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z2806,(R Z6183 u82 82),Z2806,Z2806⟩⟩,⟨⟨(R Z298 u86 86),Z3837,(R (R (R Z7274 u40 40) u82 82) u104 104),(R Z298 u86 86)⟩,⟨Z1288,(R (R (R Z4905 u22 22) u76 76) u86 86),Z1288,Z1288⟩,⟨Z2236,Z5521,Z2236,Z2236⟩,⟨(R Z3015 u106 106),(R (R Z6522 u94 94) u116 116),(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨Z502,(R (R Z4127 u22 22) u86 86),(R (R Z7617 u40 40) u104 104),Z502⟩,⟨Z1490,(R Z5008 u76 76),Z1490,Z1490⟩,⟨Z2359,Z5703,Z2359,Z2359⟩,⟨(R u63 Z3235 63),Z6670,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R Z720 u94 94),Z4392,(R (R Z7769 u40 40) u104 104),(R Z720 u94 94)⟩,⟨Z1821,(R Z5165 u106 106),Z1821,Z1821⟩,⟨(R u49 Z2542 49),Z5890,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3418,(R Z6878 u116 116),Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3498,(R Z6991 u94 94),(R u1 Z8 1)⟩,⟨(R u79 Z751 79),Z4464,Z7810,(R u79 Z751 79)⟩,⟨Z1874,(R (R Z5322 u22 22) u86 86),Z1874,Z1874⟩,⟨(R u113 Z2635 113),(R Z6018 u116 116),(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u84 Z179 84),Z3716,(R (R Z7157 u40 40) u104 104),(R u84 Z179 84)⟩,⟨Z1129,(R Z4748 u76 76),Z1129,Z1129⟩,⟨Z2128,(R (R (R Z5398 u22 22) u86 86) u106 106),Z2128,Z2128⟩,⟨(R Z2880 u40 40),(R Z6228 u82 82),(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨Z349,(R (R Z3911 u22 22) u86 86),(R Z7349 u94 94),Z349⟩,⟨Z1324,(R (R (R Z4943 u22 22) u76 76) u86 86),Z1324,Z1324⟩,⟨Z2257,Z5554,Z2257,Z2257⟩,⟨(R u28 Z3084 28),Z6571,(R u28 Z3084 28),(R u28 Z3084 28)⟩⟩,⟨⟨Z567,(R (R Z4259 u22 22) u86 86),(R (R (R Z7714 u40 40) u94 94) u104 104),Z567⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5040 u76 76) u106 106),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5743,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3263 127),Z6747,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3560,(R (R Z7018 u40 40) u104 104),(R u65 Z28 65)⟩,⟨(R u79 Z786 79),Z4568,(R (R Z7832 u40 40) u104 104),(R u79 Z786 79)⟩,⟨Z1919,(R (R Z5340 u22 22) u86 86),Z1919,Z1919⟩,⟨(R u49 Z2707 49),Z6078,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3760,(R (R (R Z7195 u40 40) u82 82) u104 104),(R u65 Z232 65)⟩,⟨(R u88 (R u84 Z1215 84) 88),(R (R Z4793 u22 22) u86 86),(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨Z2147,Z5426,Z2147,Z2147⟩,⟨(R u49 Z2932 49),Z6315,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u1 Z414 1),Z4036,(R (R (R Z7446 u40 40) u98 98) u104 104),(R u1 Z414 1)⟩,⟨Z1387,(R Z4967 u76 76),Z1387,Z1387⟩,⟨(R (R Z2292 u76 76) u106 106),Z5599,(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨(R u63 Z3137 63),Z6608,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u79 Z645 79),(R (R (R Z4286 u22 22) u86 86) u106 106),(R (R Z7738 u98 98) u116 116),(R u79 Z645 79)⟩,⟨Z1729,(R (R Z5082 u22 22) u86 86),Z1729,Z1729⟩,⟨Z2503,Z5775,Z2503,Z2503⟩,⟨(R u127 Z3300 127),(R (R (R Z6841 u40 40) u98 98) u104 104),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3632,(R Z7049 u82 82),(R u1 Z45 1)⟩,⟨(R (R Z887 u20 20) u22 22),Z4640,(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨Z1959,(R (R Z5359 u22 22) u86 86),Z1959,Z1959⟩,⟨(R Z2776 u22 22),Z6136,(R Z2776 u22 22),(R Z2776 u22 22)⟩⟩,⟨⟨(R Z273 u22 22),Z3810,(R (R (R (R Z7250 u40 40) u82 82) u98 98) u104 104),(R Z273 u22 22)⟩,⟨Z1264,Z4836,Z1264,Z1264⟩,⟨Z2212,(R Z5492 u106 106),Z2212,Z2212⟩,⟨(R Z2987 u62 62),(R Z6439 u116 116),(R Z2987 u62 62),(R Z2987 u62 62)⟩⟩,⟨⟨Z465,(R Z4091 u76 76),(R Z7586 u94 94),Z465⟩,⟨(R u28 (R Z1415 u20 20) 28),(R Z4987 u76 76),(R u28 (R Z1415 u20 20) 28),(R u28 (R Z1415 u20 20) 28)⟩,⟨Z2342,(R Z5633 u106 106),Z2342,Z2342⟩,⟨(R u126 Z3215 126),(R (R (R Z6643 u40 40) u104 104) u116 116),(R u126 Z3215 126),(R u126 Z3215 126)⟩⟩,⟨⟨Z693,Z4320,(R Z7757 u98 98),Z693⟩,⟨Z1799,Z5136,Z1799,Z1799⟩,⟨(R u113 Z2529 113),(R Z5838 u106 106),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3372,(R (R Z6864 u40 40) u104 104),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3666,(R Z7128 u98 98),(R u65 Z128 65)⟩,⟨Z1023,Z4696,Z1023,Z1023⟩,⟨(R Z2025 u104 104),(R (R Z5377 u22 22) u86 86),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u63 Z2815 63),(R (R Z6194 u82 82) u98 98),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u15 Z305 15),Z3847,(R Z7278 u82 82),(R u15 Z305 15)⟩,⟨(R u28 Z1292 28),(R Z4909 u76 76),(R u28 Z1292 28),(R u28 Z1292 28)⟩,⟨Z2241,Z5533,Z2241,Z2241⟩,⟨(R u63 Z3030 63),(R Z6536 u98 98),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z4140,(R (R Z7689 u94 94) u98 98),(R (R Z509 u76 76) u106 106)⟩,⟨(R Z1495 u94 94),(R Z5015 u76 76),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R Z2369 u62 62),Z5713,(R Z2369 u62 62),(R Z2369 u62 62)⟩,⟨(R u63 Z3244 63),(R Z6690 u116 116),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u15 Z727 15),Z4401,(R (R (R Z7779 u40 40) u104 104) u116 116),(R u15 Z727 15)⟩,⟨Z1828,(R Z5174 u106 106),Z1828,Z1828⟩,⟨(R u49 Z2546 49),Z5959,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3451,Z6896,Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3506,(R Z6997 u98 98),(R u1 Z14 1)⟩,⟨(R u79 Z757 79),Z4484,(R (R (R Z7820 u40 40) u104 104) u116 116),(R u79 Z757 79)⟩,⟨Z1892,(R (R Z5327 u22 22) u86 86),Z1892,Z1892⟩,⟨Z2653,Z6026,Z2653,Z2653⟩⟩,⟨⟨Z194,Z3729,Z7162,Z194⟩,⟨(R Z1153 u24 24),Z4757,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R Z2134 u106 106),(R (R Z5404 u22 22) u86 86),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z6256 u98 98),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R (R Z3986 u22 22) u86 86),(R Z7357 u98 98),(R (R Z377 u24 24) u40 40)⟩,⟨(R (R Z1338 u82 82) u92 92),(R (R (R Z4947 u22 22) u76 76) u86 86),(R (R Z1338 u82 82) u92 92),(R (R Z1338 u82 82) u92 92)⟩,⟨Z2261,Z5563,Z2261,Z2261⟩,⟨(R u28 Z3089 28),(R (R Z6576 u40 40) u104 104),(R u28 Z3089 28),(R u28 Z3089 28)⟩⟩,⟨⟨(R u28 Z579 28),(R (R Z4266 u22 22) u86 86),(R Z7718 u94 94),(R u28 Z579 28)⟩,⟨(R Z1630 u24 24),(R Z5051 u76 76),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5753,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3272 63),(R Z6759 u82 82),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3591,Z7022,(R u65 Z32 65)⟩,⟨(R u79 Z793 79),Z4592,Z7839,(R u79 Z793 79)⟩,⟨Z1924,(R (R Z5344 u22 22) u86 86),Z1924,Z1924⟩,⟨(R u113 Z2731 113),(R Z6090 u116 116),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3764,(R (R (R Z7220 u40 40) u82 82) u104 104),(R u65 Z239 65)⟩,⟨(R u88 (R u84 Z1227 84) 88),(R (R Z4797 u22 22) u86 86),(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨Z2151,(R Z5436 u106 106),Z2151,Z2151⟩,⟨(R u113 Z2946 113),(R Z6338 u116 116),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u65 Z434 65),(R (R (R Z4058 u22 22) u76 76) u86 86),Z7464,(R u65 Z434 65)⟩,⟨(R Z1392 u92 92),(R Z4971 u76 76),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2300,Z5603,Z2300,Z2300⟩,⟨(R u127 (R u126 Z3152 126) 127),Z6624,(R u127 (R u126 Z3152 126) 127),(R u127 (R u126 Z3152 126) 127)⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4292 u22 22) u86 86),(R Z7743 u98 98),(R u79 Z656 79)⟩,⟨Z1736,(R (R Z5086 u22 22) u86 86),Z1736,Z1736⟩,⟨(R u49 Z2510 49),(R Z5796 u106 106),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3320,(R (R Z6845 u98 98) u116 116),Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z88,Z3639,Z7062,Z88⟩,⟨(R Z939 u20 20),(R Z4656 u106 106),(R Z939 u20 20),(R Z939 u20 20)⟩,⟨(R (R Z1972 u98 98) u104 104),(R (R Z5364 u22 22) u86 86),(R (R Z1972 u98 98) u104 104),(R (R Z1972 u98 98) u104 104)⟩,⟨(R u126 Z2781 126),Z6155,(R u126 Z2781 126),(R u126 Z2781 126)⟩⟩,⟨⟨Z284,Z3817,(R (R (R Z7254 u82 82) u98 98) u116 116),Z284⟩,⟨Z1273,Z4859,Z1273,Z1273⟩,⟨Z2219,Z5511,Z2219,Z2219⟩,⟨(R Z2991 u62 62),Z6448,(R Z2991 u62 62),(R Z2991 u62 62)⟩⟩,⟨⟨Z478,(R Z4098 u76 76),(R Z7592 u98 98),Z478⟩,⟨Z1447,(R (R Z4995 u76 76) u106 106),Z1447,Z1447⟩,⟨Z2347,Z5648,Z2347,Z2347⟩,⟨(R u126 (R Z3225 u94 94) 126),(R (R Z6648 u40 40) u104 104),(R u126 (R Z3225 u94 94) 126),(R u126 (R Z3225 u94 94) 126)⟩⟩,⟨⟨Z704,Z4340,(R Z7761 u98 98),Z704⟩,⟨Z1810,Z5146,Z1810,Z1810⟩,⟨(R u113 Z2533 113),(R Z5844 u106 106),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3380,(R (R Z6868 u40 40) u104 104),Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z141,Z3682,(R Z7133 u98 98),Z141⟩,⟨(R Z1045 u22 22),Z4716,(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2083,(R (R Z5382 u22 22) u86 86),Z2083,Z2083⟩,⟨(R u127 Z2837 127),(R Z6202 u82 82),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u15 Z315 15),Z3860,(R (R Z7284 u82 82) u116 116),(R u15 Z315 15)⟩,⟨Z1297,(R Z4913 u76 76),Z1297,Z1297⟩,⟨Z2245,Z5537,Z2245,Z2245⟩,⟨(R u127 Z3049 127),(R (R (R Z6542 u40 40) u98 98) u104 104),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u15 Z513 15),(R Z4162 u106 106),(R (R Z7693 u94 94) u98 98),(R u15 Z513 15)⟩,⟨Z1501,(R Z5023 u76 76),Z1501,Z1501⟩,⟨(R u126 Z2377 126),Z5720,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨(R u127 Z3250 127),(R Z6721 u98 98),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z735 15),Z4424,Z7789,(R u15 Z735 15)⟩,⟨Z1838,Z5185,Z1838,Z1838⟩,⟨(R u49 Z2550 49),Z5970,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3458,(R (R (R Z6910 u40 40) u82 82) u104 104),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3524,(R (R Z7002 u40 40) u104 104),(R u65 Z20 65)⟩,⟨(R u15 Z761 15),Z4504,(R (R (R Z7824 u40 40) u104 104) u116 116),(R u15 Z761 15)⟩,⟨Z1897,(R (R Z5331 u22 22) u86 86),Z1897,Z1897⟩,⟨(R Z2669 u20 20),(R Z6036 u82 82),(R Z2669 u20 20),(R Z2669 u20 20)⟩⟩,⟨⟨(R u1 Z207 1),Z3739,(R Z7167 u116 116),(R u1 Z207 1)⟩,⟨(R u88 Z1159 88),(R (R Z4785 u22 22) u86 86),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2139,(R (R Z5409 u22 22) u86 86),Z2139,Z2139⟩,⟨(R (R Z2906 u104 104) u116 116),(R (R Z6268 u40 40) u104 104),(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩,⟨⟨(R u88 Z382 88),Z4000,(R (R Z7378 u40 40) u104 104),(R u88 Z382 88)⟩,⟨(R u28 Z1345 28),(R Z4952 u76 76),(R u28 Z1345 28),(R u28 Z1345 28)⟩,⟨Z2268,(R Z5569 u106 106),Z2268,Z2268⟩,⟨Z3109,Z6586,Z3109,Z3109⟩⟩,⟨⟨Z587,(R (R Z4274 u22 22) u86 86),(R (R Z7724 u94 94) u116 116),Z587⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5074 u22 22) u86 86),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2476 u40 40),Z5757,(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨(R u127 (R u126 Z3292 126) 127),(R (R Z6811 u40 40) u104 104),(R u127 (R u126 Z3292 126) 127),(R u127 (R u126 Z3292 126) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3602,Z7030,(R u1 Z37 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4608,(R Z7846 u116 116),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1932,(R (R Z5349 u22 22) u86 86),Z1932,Z1932⟩,⟨(R u113 Z2739 113),Z6100,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z251,Z3771,(R (R Z7239 u82 82) u94 94),Z251⟩,⟨Z1236,Z4817,Z1236,Z1236⟩,⟨Z2155,(R Z5457 u106 106),Z2155,Z2155⟩,⟨(R u113 Z2955 113),(R Z6412 u98 98),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4072 u76 76),(R (R (R Z7471 u40 40) u104 104) u116 116),(R u65 Z446 65)⟩,⟨(R u28 Z1398 28),(R Z4975 u76 76),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2319,Z5608,Z2319,Z2319⟩,⟨(R u127 Z3163 127),(R (R Z6631 u40 40) u104 104),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4299 u22 22) u86 86),(R (R (R Z7749 u40 40) u98 98) u104 104),(R u79 Z660 79)⟩,⟨Z1786,Z5105,Z1786,Z1786⟩,⟨(R u49 Z2516 49),Z5805,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨Z3328,Z6850,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3645,(R Z7097 u98 98),(R u1 Z92 1)⟩,⟨(R u84 Z949 84),(R Z4666 u106 106),(R u84 Z949 84),(R u84 Z949 84)⟩,⟨(R (R Z1976 u98 98) u104 104),(R (R Z5368 u22 22) u86 86),(R (R Z1976 u98 98) u104 104),(R (R Z1976 u98 98) u104 104)⟩,⟨Z2791,Z6168,Z2791,Z2791⟩⟩,⟨⟨(R Z294 u86 86),Z3829,(R (R (R Z7265 u40 40) u82 82) u104 104),(R Z294 u86 86)⟩,⟨Z1283,Z4879,Z1283,Z1283⟩,⟨Z2229,Z5516,Z2229,Z2229⟩,⟨(R u126 Z3002 126),(R (R (R Z6506 u40 40) u94 94) u104 104),(R u126 Z3002 126),(R u126 Z3002 126)⟩⟩,⟨⟨Z483,(R Z4114 u76 76),(R (R Z7605 u40 40) u104 104),Z483⟩,⟨Z1455,(R Z5003 u76 76),Z1455,Z1455⟩,⟨Z2352,Z5663,Z2352,Z2352⟩,⟨(R u126 (R Z3229 u94 94) 126),Z6656,(R u126 (R Z3229 u94 94) 126),(R u126 (R Z3229 u94 94) 126)⟩⟩,⟨⟨Z712,Z4356,(R Z7765 u98 98),Z712⟩,⟨Z1815,(R Z5158 u106 106),Z1815,Z1815⟩,⟨(R u113 Z2537 113),Z5858,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3395,Z6873,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3688,(R Z7142 u116 116),(R Z162 u20 20)⟩,⟨Z1064,(R Z4736 u76 76),Z1064,Z1064⟩,⟨Z2089,(R (R Z5386 u22 22) u86 86),Z2089,Z2089⟩,⟨(R u127 Z2847 127),(R (R (R Z6208 u40 40) u82 82) u104 104),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u79 Z331 79),Z3875,(R (R Z7291 u82 82) u116 116),(R u79 Z331 79)⟩,⟨(R u28 Z1301 28),(R Z4918 u76 76),(R u28 Z1301 28),(R u28 Z1301 28)⟩,⟨Z2249,Z5542,Z2249,Z2249⟩,⟨(R u127 Z3057 127),(R Z6548 u98 98),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z524 15),Z4174,(R (R (R Z7698 u40 40) u94 94) u104 104),(R u15 Z524 15)⟩,⟨(R Z1521 u22 22),(R (R Z5029 u76 76) u106 106),(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨(R u126 Z2384 126),Z5728,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨(R u127 Z3254 127),Z6735,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z743 79),Z4436,(R (R Z7798 u40 40) u104 104),(R u79 Z743 79)⟩,⟨(R (R (R Z1865 u98 98) u104 104) u116 116),(R (R Z5313 u22 22) u86 86),(R (R (R Z1865 u98 98) u104 104) u116 116),(R (R (R Z1865 u98 98) u104 104) u116 116)⟩,⟨Z2594,Z5994,Z2594,Z2594⟩,⟨Z3465,(R (R Z6939 u40 40) u104 104),Z3465,Z3465⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3493,(R (R (R Z6985 u40 40) u94 94) u104 104),(R u1 Z5 1)⟩,⟨(R u79 Z748 79),Z4456,Z7803,(R u79 Z748 79)⟩,⟨(R (R (R Z1870 u98 98) u104 104) u116 116),(R (R Z5318 u22 22) u86 86),(R (R (R Z1870 u98 98) u104 104) u116 116),(R (R (R Z1870 u98 98) u104 104) u116 116)⟩,⟨(R u113 Z2632 113),(R (R Z6004 u40 40) u104 104),(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u84 Z173 84),Z3704,(R (R Z7154 u40 40) u104 104),(R u84 Z173 84)⟩,⟨(R Z1072 u86 86),(R Z4743 u76 76),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2109,(R (R Z5394 u22 22) u86 86),Z2109,Z2109⟩,⟨Z2859,(R Z6220 u82 82),Z2859,Z2859⟩⟩,⟨⟨(R u79 Z343 79),Z3884,(R (R (R Z7346 u40 40) u94 94) u104 104),(R u79 Z343 79)⟩,⟨Z1306,(R (R (R Z4940 u22 22) u76 76) u86 86),Z1306,Z1306⟩,⟨Z2254,Z5551,Z2254,Z2254⟩,⟨Z3071,(R Z6566 u98 98),Z3071,Z3071⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4256 u22 22) u86 86),(R Z7710 u94 94),(R u79 Z556 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5037 u76 76) u106 106),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R Z2396 u106 106),(R Z5736 u106 106),(R Z2396 u106 106),(R Z2396 u106 106)⟩,⟨(R u127 Z3259 127),Z6744,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3553,Z7014,(R u65 Z25 65)⟩,⟨(R u15 Z766 15),Z4556,(R (R Z7829 u40 40) u104 104),(R u15 Z766 15)⟩,⟨Z1906,(R (R Z5336 u22 22) u86 86),Z1906,Z1906⟩,⟨Z2700,(R (R Z6074 u40 40) u104 104),Z2700,Z2700⟩⟩,⟨⟨(R u65 Z225 65),Z3756,(R (R (R Z7181 u40 40) u82 82) u104 104),(R u65 Z225 65)⟩,⟨Z1181,(R (R Z4790 u22 22) u86 86),Z1181,Z1181⟩,⟨Z2144,Z5422,Z2144,Z2144⟩,⟨(R u49 Z2927 49),(R Z6310 u98 98),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u88 Z396 88),(R Z4024 u106 106),(R Z7389 u116 116),(R u88 Z396 88)⟩,⟨Z1381,(R Z4963 u76 76),Z1381,Z1381⟩,⟨(R Z2289 u106 106),Z5589,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R (R Z3122 u92 92) u116 116),Z6600,(R (R Z3122 u92 92) u116 116),(R (R Z3122 u92 92) u116 116)⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4282 u22 22) u86 86),(R (R (R Z7734 u40 40) u98 98) u104 104),(R u15 Z622 15)⟩,⟨Z1723,(R (R Z5079 u22 22) u86 86),Z1723,Z1723⟩,⟨Z2493,(R Z5769 u106 106),Z2493,Z2493⟩,⟨(R u127 Z3297 127),(R Z6834 u94 94),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3618,(R (R (R Z7046 u40 40) u82 82) u104 104),(R u1 Z42 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4628,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1943,(R (R Z5355 u22 22) u86 86),Z1943,Z1943⟩,⟨Z2753,(R Z6130 u98 98),Z2753,Z2753⟩⟩,⟨⟨(R Z270 u22 22),Z3799,(R (R Z7246 u82 82) u94 94),(R Z270 u22 22)⟩,⟨Z1259,Z4822,Z1259,Z1259⟩,⟨Z2189,Z5471,Z2189,Z2189⟩,⟨Z2968,Z6426,Z2968,Z2968⟩⟩,⟨⟨Z455,(R Z4086 u76 76),(R (R (R Z7581 u40 40) u94 94) u104 104),Z455⟩,⟨(R u28 Z1407 28),(R Z4982 u76 76),(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨Z2330,Z5628,Z2330,Z2330⟩,⟨(R u126 Z3209 126),(R (R Z6639 u40 40) u104 104),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z689,(R (R Z4307 u22 22) u86 86),(R Z7754 u98 98),Z689⟩,⟨Z1796,(R Z5120 u106 106),Z1796,Z1796⟩,⟨(R u113 Z2526 113),(R Z5818 u106 106),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3357,(R (R Z6856 u40 40) u104 104),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3658,(R (R (R Z7121 u40 40) u94 94) u104 104),(R u65 Z118 65)⟩,⟨Z969,Z4684,Z969,Z969⟩,⟨Z2015,(R (R Z5374 u22 22) u86 86),Z2015,Z2015⟩,⟨(R u63 Z2808 63),(R Z6184 u82 82),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R Z299 u86 86),Z3841,(R (R (R (R Z7275 u40 40) u82 82) u104 104) u116 116),(R Z299 u86 86)⟩,⟨(R u28 Z1289 28),(R Z4906 u76 76),(R u28 Z1289 28),(R u28 Z1289 28)⟩,⟨Z2237,(R Z5525 u106 106),Z2237,Z2237⟩,⟨Z3018,(R Z6528 u94 94),Z3018,Z3018⟩⟩,⟨⟨(R Z506 u76 76),(R (R Z4128 u22 22) u86 86),Z7619,(R Z506 u76 76)⟩,⟨Z1491,(R Z5009 u76 76),Z1491,Z1491⟩,⟨Z2361,Z5705,Z2361,Z2361⟩,⟨(R u63 Z3237 63),Z6672,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R Z721 u94 94),(R Z4394 u106 106),(R (R Z7776 u40 40) u104 104),(R Z721 u94 94)⟩,⟨Z1822,Z5170,Z1822,Z1822⟩,⟨(R u49 Z2543 49),Z5918,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3420,(R Z6881 u116 116),Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3500,(R Z6993 u98 98),(R u1 Z9 1)⟩,⟨(R u79 Z752 79),Z4470,Z7813,(R u79 Z752 79)⟩,⟨Z1885,(R (R Z5323 u22 22) u86 86),Z1885,Z1885⟩,⟨(R u113 Z2636 113),(R Z6019 u116 116),(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u84 Z183 84),Z3718,Z7158,(R u84 Z183 84)⟩,⟨Z1141,(R Z4749 u76 76),Z1141,Z1141⟩,⟨(R Z2130 u106 106),(R (R (R Z5399 u22 22) u86 86) u106 106),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R Z2881 u24 24),(R Z6230 u82 82),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨Z353,Z3922,(R Z7351 u94 94),Z353⟩,⟨(R (R (R Z1335 u82 82) u92 92) u94 94),(R (R (R Z4944 u22 22) u76 76) u86 86),(R (R (R Z1335 u82 82) u92 92) u94 94),(R (R (R Z1335 u82 82) u92 92) u94 94)⟩,⟨Z2258,Z5555,Z2258,Z2258⟩,⟨Z3085,Z6572,Z3085,Z3085⟩⟩,⟨⟨(R u28 Z568 28),(R (R Z4260 u22 22) u86 86),(R (R (R (R Z7715 u40 40) u94 94) u104 104) u116 116),(R u28 Z568 28)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5043 u76 76),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5747,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3269 63),(R Z6751 u82 82),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3582,(R (R (R Z7019 u40 40) u104 104) u116 116),(R u65 Z29 65)⟩,⟨(R u79 Z787 79),Z4572,Z7833,(R u79 Z787 79)⟩,⟨Z1920,(R (R Z5341 u22 22) u86 86),Z1920,Z1920⟩,⟨(R u49 Z2719 49),Z6080,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3761,(R Z7197 u82 82),(R u65 Z233 65)⟩,⟨(R u88 Z1218 88),(R (R Z4794 u22 22) u86 86),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2148,Z5427,Z2148,Z2148⟩,⟨Z2935,(R (R Z6322 u40 40) u104 104),Z2935,Z2935⟩⟩,⟨⟨(R u1 Z415 1),Z4040,(R Z7449 u98 98),(R u1 Z415 1)⟩,⟨(R Z1388 u92 92),(R Z4968 u76 76),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R Z2293 u76 76),Z5600,(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨(R u63 Z3139 63),Z6612,(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u79 Z646 79),(R (R (R Z4287 u22 22) u86 86) u106 106),(R Z7739 u98 98),(R u79 Z646 79)⟩,⟨Z1730,(R (R Z5083 u22 22) u86 86),Z1730,Z1730⟩,⟨(R Z2504 u104 104),Z5777,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3317,(R Z6842 u98 98),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3633,(R Z7052 u82 82),(R u65 Z62 65)⟩,⟨(R Z888 u20 20),Z4644,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1960,(R (R Z5360 u22 22) u86 86),Z1960,Z1960⟩,⟨(R (R Z2777 u22 22) u62 62),(R (R Z6142 u40 40) u104 104),(R (R Z2777 u22 22) u62 62),(R (R Z2777 u22 22) u62 62)⟩⟩,⟨⟨Z275,Z3811,(R (R Z7251 u82 82) u98 98),Z275⟩,⟨Z1265,(R Z4852 u106 106),Z1265,Z1265⟩,⟨Z2214,Z5504,Z2214,Z2214⟩,⟨(R Z2988 u62 62),Z6442,(R Z2988 u62 62),(R Z2988 u62 62)⟩⟩,⟨⟨Z471,(R Z4092 u76 76),(R Z7587 u94 94),Z471⟩,⟨(R u28 (R Z1416 u20 20) 28),(R Z4988 u76 76),(R u28 (R Z1416 u20 20) 28),(R u28 (R Z1416 u20 20) 28)⟩,⟨Z2343,(R Z5634 u106 106),Z2343,Z2343⟩,⟨(R u126 Z3217 126),(R (R (R Z6644 u40 40) u104 104) u116 116),(R u126 Z3217 126),(R u126 Z3217 126)⟩⟩,⟨⟨Z694,Z4324,(R Z7758 u98 98),Z694⟩,⟨Z1800,(R Z5141 u106 106),Z1800,Z1800⟩,⟨(R u113 Z2530 113),(R Z5839 u106 106),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3373,(R (R Z6865 u40 40) u104 104),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3668,(R (R (R Z7130 u40 40) u98 98) u104 104),(R u65 Z129 65)⟩,⟨Z1038,Z4700,Z1038,Z1038⟩,⟨(R Z2027 u104 104),(R (R Z5378 u22 22) u86 86),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u63 Z2820 63),(R (R Z6196 u82 82) u98 98),(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u15 Z308 15),Z3848,(R Z7279 u82 82),(R u15 Z308 15)⟩,⟨Z1293,(R Z4910 u76 76),Z1293,Z1293⟩,⟨Z2242,Z5534,Z2242,Z2242⟩,⟨(R u63 Z3031 63),(R Z6538 u98 98),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R Z510 u106 106),Z4152,(R (R (R (R Z7690 u40 40) u94 94) u98 98) u104 104),(R Z510 u106 106)⟩,⟨(R Z1496 u94 94),(R Z5017 u76 76),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2370,Z5714,Z2370,Z2370⟩,⟨(R u63 Z3247 63),(R Z6702 u116 116),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z728 15),Z4404,(R (R Z7780 u40 40) u104 104),(R u15 Z728 15)⟩,⟨Z1832,(R Z5175 u106 106),Z1832,Z1832⟩,⟨(R u49 Z2547 49),(R Z5962 u82 82),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3452,(R (R Z6906 u82 82) u94 94),Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3517,(R (R Z6998 u98 98) u116 116),(R u1 Z16 1)⟩,⟨Z758,Z4492,(R (R Z7821 u40 40) u104 104),Z758⟩,⟨Z1893,(R (R Z5328 u22 22) u86 86),Z1893,Z1893⟩,⟨Z2655,Z6030,Z2655,Z2655⟩⟩,⟨⟨(R u1 Z200 1),Z3733,Z7163,(R u1 Z200 1)⟩,⟨(R Z1154 u24 24),(R Z4761 u106 106),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2135,(R (R Z5405 u22 22) u86 86),Z2135,Z2135⟩,⟨(R (R Z2885 u24 24) u40 40),Z6264,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R (R Z3988 u22 22) u86 86),(R Z7361 u98 98),(R (R Z378 u24 24) u40 40)⟩,⟨(R (R (R Z1340 u82 82) u92 92) u94 94),(R (R (R Z4948 u22 22) u76 76) u86 86),(R (R (R Z1340 u82 82) u92 92) u94 94),(R (R (R Z1340 u82 82) u92 92) u94 94)⟩,⟨Z2262,(R Z5566 u106 106),Z2262,Z2262⟩,⟨(R u28 Z3091 28),Z6578,(R u28 Z3091 28),(R u28 Z3091 28)⟩⟩,⟨⟨(R u28 Z581 28),(R (R Z4268 u22 22) u86 86),(R Z7721 u94 94),(R u28 Z581 28)⟩,⟨(R (R Z1655 u92 92) u94 94),(R Z5052 u76 76),(R (R Z1655 u92 92) u94 94),(R (R Z1655 u92 92) u94 94)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z5754 u106 106),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3273 63),(R Z6763 u82 82),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3595,Z7026,(R u65 Z34 65)⟩,⟨(R u79 Z794 79),(R Z4596 u106 106),(R Z7841 u116 116),(R u79 Z794 79)⟩,⟨Z1929,(R (R (R Z5345 u22 22) u86 86) u106 106),Z1929,Z1929⟩,⟨(R u113 Z2732 113),(R Z6092 u116 116),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨Z244,Z3765,(R Z7222 u82 82),Z244⟩,⟨(R u88 Z1228 88),Z4799,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2152,Z5439,Z2152,Z2152⟩,⟨(R u113 Z2947 113),(R Z6408 u94 94),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z437 65),(R (R (R Z4060 u22 22) u76 76) u86 86),(R (R Z7468 u40 40) u104 104),(R u65 Z437 65)⟩,⟨Z1393,(R (R Z4972 u76 76) u106 106),Z1393,Z1393⟩,⟨Z2315,Z5604,Z2315,Z2315⟩,⟨(R u127 (R u126 Z3153 126) 127),Z6626,(R u127 (R u126 Z3153 126) 127),(R u127 (R u126 Z3153 126) 127)⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4294 u22 22) u86 86),(R Z7744 u98 98),(R u79 Z657 79)⟩,⟨Z1737,Z5088,Z1737,Z1737⟩,⟨(R u49 Z2511 49),(R Z5797 u106 106),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3324,(R Z6846 u98 98),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3641,Z7067,(R u1 Z89 1)⟩,⟨(R Z940 u20 20),(R Z4658 u106 106),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R (R Z1973 u98 98) u104 104),(R (R Z5365 u22 22) u86 86),(R (R Z1973 u98 98) u104 104),(R (R Z1973 u98 98) u104 104)⟩,⟨Z2782,(R Z6158 u116 116),Z2782,Z2782⟩⟩,⟨⟨Z286,Z3823,(R (R Z7255 u82 82) u98 98),Z286⟩,⟨Z1274,Z4866,Z1274,Z1274⟩,⟨Z2223,Z5512,Z2223,Z2223⟩,⟨(R u126 Z2992 126),(R (R Z6494 u94 94) u98 98),(R u126 Z2992 126),(R u126 Z2992 126)⟩⟩,⟨⟨Z480,(R Z4100 u76 76),(R Z7593 u98 98),Z480⟩,⟨Z1452,(R Z4997 u76 76),Z1452,Z1452⟩,⟨Z2348,Z5650,Z2348,Z2348⟩,⟨(R u126 (R Z3226 u94 94) 126),(R (R Z6650 u40 40) u104 104),(R u126 (R Z3226 u94 94) 126),(R u126 (R Z3226 u94 94) 126)⟩⟩,⟨⟨Z706,(R Z4344 u106 106),(R Z7762 u98 98),Z706⟩,⟨Z1812,Z5148,Z1812,Z1812⟩,⟨(R u113 Z2534 113),(R Z5845 u106 106),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3392,Z6869,Z3392,Z3392⟩⟩⟩,⟨⟨⟨Z146,Z3683,(R (R Z7134 u98 98) u116 116),Z146⟩,⟨(R Z1046 u22 22),Z4724,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2084,(R (R (R Z5383 u22 22) u86 86) u106 106),Z2084,Z2084⟩,⟨(R u127 Z2840 127),(R Z6204 u82 82),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u15 Z318 15),Z3861,(R Z7285 u82 82),(R u15 Z318 15)⟩,⟨Z1298,(R (R Z4914 u76 76) u106 106),Z1298,Z1298⟩,⟨Z2246,Z5538,Z2246,Z2246⟩,⟨(R u127 Z3050 127),(R (R (R Z6543 u40 40) u98 98) u104 104),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u15 Z517 15),(R Z4164 u106 106),(R (R (R Z7694 u94 94) u98 98) u116 116),(R u15 Z517 15)⟩,⟨Z1503,(R Z5024 u76 76),Z1503,Z1503⟩,⟨Z2378,Z5721,Z2378,Z2378⟩,⟨(R u127 Z3251 127),(R (R Z6724 u40 40) u104 104),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z739 15),Z4426,(R Z7791 u116 116),(R u15 Z739 15)⟩,⟨(R Z1840 u40 40),Z5187,(R Z1840 u40 40),(R Z1840 u40 40)⟩,⟨(R u49 Z2551 49),Z5978,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3460,(R Z6915 u82 82),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3536,Z7007,(R u65 Z21 65)⟩,⟨(R u15 Z762 15),Z4518,(R (R Z7825 u40 40) u104 104),(R u15 Z762 15)⟩,⟨Z1899,(R (R Z5332 u22 22) u86 86),Z1899,Z1899⟩,⟨(R Z2670 u20 20),Z6040,(R Z2670 u20 20),(R Z2670 u20 20)⟩⟩,⟨⟨(R u1 Z211 1),Z3741,Z7169,(R u1 Z211 1)⟩,⟨(R u88 Z1161 88),(R (R Z4786 u22 22) u86 86),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2140,(R (R Z5410 u22 22) u86 86),Z2140,Z2140⟩,⟨Z2912,Z6272,Z2912,Z2912⟩⟩,⟨⟨(R u88 Z385 88),Z4004,(R (R (R Z7380 u40 40) u104 104) u116 116),(R u88 Z385 88)⟩,⟨(R u28 Z1349 28),(R Z4953 u76 76),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2273,Z5572,Z2273,Z2273⟩,⟨(R Z3118 u116 116),Z6587,(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨Z618,(R (R Z4275 u22 22) u86 86),(R Z7725 u94 94),Z618⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5075 u22 22) u86 86),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2477,Z5758,Z2477,Z2477⟩,⟨(R u127 (R u126 Z3293 126) 127),Z6817,(R u127 (R u126 Z3293 126) 127),(R u127 (R u126 Z3293 126) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3613,Z7032,(R u1 Z38 1)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4612,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1933,(R (R Z5350 u22 22) u86 86),Z1933,Z1933⟩,⟨(R u113 Z2743 113),(R Z6102 u82 82),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z258,Z3773,(R (R (R (R Z7241 u40 40) u82 82) u94 94) u104 104),Z258⟩,⟨Z1239,Z4818,Z1239,Z1239⟩,⟨Z2156,Z5461,Z2156,Z2156⟩,⟨(R u113 Z2956 113),Z6414,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4076 u76 76),(R (R Z7472 u40 40) u104 104),(R u65 Z447 65)⟩,⟨(R u28 Z1400 28),(R Z4976 u76 76),(R u28 Z1400 28),(R u28 Z1400 28)⟩,⟨Z2326,Z5613,Z2326,Z2326⟩,⟨(R u127 Z3164 127),(R (R Z6632 u40 40) u104 104),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z669,(R (R Z4300 u22 22) u86 86),(R (R (R Z7750 u40 40) u98 98) u104 104),Z669⟩,⟨Z1787,(R Z5108 u106 106),Z1787,Z1787⟩,⟨(R u49 Z2517 49),Z5807,(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨Z3335,Z6851,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3649,(R (R Z7100 u40 40) u104 104),(R u1 Z104 1)⟩,⟨(R u84 Z950 84),(R Z4668 u106 106),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1977,(R (R Z5369 u22 22) u86 86),Z1977,Z1977⟩,⟨(R u126 Z2793 126),(R Z6172 u82 82),(R u126 Z2793 126),(R u126 Z2793 126)⟩⟩,⟨⟨Z295,Z3830,(R Z7270 u82 82),Z295⟩,⟨Z1285,(R Z4884 u106 106),Z1285,Z1285⟩,⟨Z2230,Z5517,Z2230,Z2230⟩,⟨(R u126 Z3004 126),(R (R (R Z6507 u40 40) u94 94) u104 104),(R u126 Z3004 126),(R u126 Z3004 126)⟩⟩,⟨⟨Z484,(R Z4116 u76 76),(R (R Z7613 u40 40) u104 104),Z484⟩,⟨Z1456,(R Z5004 u76 76),Z1456,Z1456⟩,⟨Z2353,Z5678,Z2353,Z2353⟩,⟨(R u63 Z3232 63),Z6660,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z715,Z4360,(R (R Z7766 u98 98) u116 116),Z715⟩,⟨Z1817,Z5160,Z1817,Z1817⟩,⟨(R u113 Z2538 113),Z5863,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3397,Z6874,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3697,(R (R Z7145 u40 40) u104 104),(R Z164 u20 20)⟩,⟨Z1065,(R Z4737 u76 76),Z1065,Z1065⟩,⟨Z2102,(R (R Z5387 u22 22) u86 86),Z2102,Z2102⟩,⟨(R u127 Z2849 127),(R Z6210 u82 82),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u79 Z334 79),Z3880,(R (R Z7300 u40 40) u104 104),(R u79 Z334 79)⟩,⟨(R u28 Z1302 28),(R Z4919 u76 76),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2250,Z5543,Z2250,Z2250⟩,⟨(R u127 Z3061 127),(R Z6552 u98 98),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4176,(R Z7700 u94 94),(R u15 Z531 15)⟩,⟨(R (R Z1522 u22 22) u62 62),(R Z5032 u76 76),(R (R Z1522 u22 22) u62 62),(R (R Z1522 u22 22) u62 62)⟩,⟨(R u126 Z2388 126),Z5729,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨(R u127 Z3255 127),(R Z6738 u98 98),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z744 79),Z4440,(R (R Z7799 u40 40) u104 104),(R u79 Z744 79)⟩,⟨(R (R Z1866 u98 98) u104 104),(R (R Z5314 u22 22) u86 86),(R (R Z1866 u98 98) u104 104),(R (R Z1866 u98 98) u104 104)⟩,⟨(R u49 Z2597 49),Z5996,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3467,(R Z6960 u94 94),Z3467,Z3467⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3495,(R Z6987 u94 94),(R u1 Z6 1)⟩,⟨(R u79 Z749 79),Z4460,Z7804,(R u79 Z749 79)⟩,⟨Z1871,(R (R Z5319 u22 22) u86 86),Z1871,Z1871⟩,⟨(R u113 Z2633 113),Z6006,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨Z174,Z3708,(R (R (R Z7155 u40 40) u104 104) u116 116),Z174⟩,⟨(R Z1074 u86 86),(R (R Z4744 u76 76) u106 106),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2121,(R (R Z5395 u22 22) u86 86),Z2121,Z2121⟩,⟨Z2860,(R (R Z6222 u82 82) u116 116),Z2860,Z2860⟩⟩,⟨⟨(R u79 Z344 79),Z3885,(R Z7347 u94 94),(R u79 Z344 79)⟩,⟨Z1307,(R (R (R Z4941 u22 22) u76 76) u86 86),Z1307,Z1307⟩,⟨Z2255,(R Z5552 u106 106),Z2255,Z2255⟩,⟨(R u28 Z3075 28),(R Z6568 u98 98),(R u28 Z3075 28),(R u28 Z3075 28)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4257 u22 22) u86 86),(R (R (R Z7712 u40 40) u94 94) u104 104),(R u79 Z557 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5038 u76 76) u106 106),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5739,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3260 127),(R Z6745 u116 116),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3555,(R (R Z7016 u40 40) u104 104),(R u65 Z26 65)⟩,⟨(R u15 Z767 15),Z4560,(R (R (R Z7830 u40 40) u104 104) u116 116),(R u15 Z767 15)⟩,⟨Z1913,(R (R Z5337 u22 22) u86 86),Z1913,Z1913⟩,⟨(R u49 Z2705 49),(R (R Z6075 u40 40) u104 104),(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3758,(R Z7183 u82 82),(R u65 Z226 65)⟩,⟨(R u88 (R u84 Z1213 84) 88),(R (R Z4791 u22 22) u86 86),(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨Z2145,Z5423,Z2145,Z2145⟩,⟨(R u49 Z2929 49),(R Z6312 u98 98),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R Z401 u104 104),Z4028,(R (R Z7416 u40 40) u104 104),(R Z401 u104 104)⟩,⟨Z1382,(R Z4964 u76 76),Z1382,Z1382⟩,⟨(R (R Z2290 u76 76) u106 106),Z5594,(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨(R (R Z3123 u92 92) u116 116),(R (R Z6603 u40 40) u104 104),(R (R Z3123 u92 92) u116 116),(R (R Z3123 u92 92) u116 116)⟩⟩,⟨⟨(R u15 Z630 15),(R (R Z4284 u22 22) u86 86),(R Z7736 u98 98),(R u15 Z630 15)⟩,⟨Z1726,(R (R Z5080 u22 22) u86 86),Z1726,Z1726⟩,⟨(R Z2501 u104 104),(R Z5770 u106 106),(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨(R u127 Z3298 127),(R (R Z6836 u94 94) u116 116),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3619,(R Z7047 u82 82),(R u1 Z43 1)⟩,⟨(R (R Z885 u20 20) u22 22),Z4632,(R (R Z885 u20 20) u22 22),(R (R Z885 u20 20) u22 22)⟩,⟨Z1944,(R (R (R Z5356 u22 22) u86 86) u106 106),Z1944,Z1944⟩,⟨Z2756,(R Z6131 u98 98),Z2756,Z2756⟩⟩,⟨⟨(R Z271 u22 22),Z3800,(R (R Z7247 u82 82) u94 94),(R Z271 u22 22)⟩,⟨Z1260,Z4823,Z1260,Z1260⟩,⟨Z2191,Z5482,Z2191,Z2191⟩,⟨Z2981,Z6434,Z2981,Z2981⟩⟩,⟨⟨Z459,(R Z4088 u76 76),(R Z7582 u94 94),Z459⟩,⟨(R u28 Z1410 28),(R Z4983 u76 76),(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨Z2338,Z5630,Z2338,Z2338⟩,⟨(R u126 Z3211 126),(R (R Z6640 u40 40) u104 104),(R u126 Z3211 126),(R u126 Z3211 126)⟩⟩,⟨⟨Z690,(R (R Z4308 u22 22) u86 86),(R Z7755 u98 98),Z690⟩,⟨Z1797,Z5125,Z1797,Z1797⟩,⟨(R u113 Z2527 113),Z5829,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3359,Z6858,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3661,(R Z7123 u94 94),(R u65 Z126 65)⟩,⟨(R u88 (R u84 Z1002 84) 88),Z4688,(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨Z2016,(R (R (R Z5375 u22 22) u86 86) u106 106),Z2016,Z2016⟩,⟨(R u63 Z2811 63),(R (R Z6190 u82 82) u94 94),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨Z300,Z3842,(R (R (R Z7276 u40 40) u82 82) u104 104),Z300⟩,⟨(R u28 Z1290 28),(R Z4907 u76 76),(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨Z2238,Z5527,Z2238,Z2238⟩,⟨(R u63 Z3024 63),(R Z6532 u94 94),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z4132,Z7623,(R (R Z507 u76 76) u106 106)⟩,⟨Z1492,(R Z5010 u76 76),Z1492,Z1492⟩,⟨Z2363,Z5708,Z2363,Z2363⟩,⟨(R u63 Z3238 63),Z6684,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R Z722 u94 94),(R Z4396 u106 106),(R (R Z7777 u40 40) u104 104),(R Z722 u94 94)⟩,⟨Z1826,(R Z5172 u106 106),Z1826,Z1826⟩,⟨(R u49 Z2544 49),Z5954,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3432,Z6893,Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3501,(R (R (R Z6994 u40 40) u98 98) u104 104),(R u1 Z10 1)⟩,⟨(R u79 Z753 79),Z4476,(R (R Z7818 u40 40) u104 104),(R u79 Z753 79)⟩,⟨Z1886,(R (R Z5324 u22 22) u86 86),Z1886,Z1886⟩,⟨(R Z2645 u116 116),Z6022,(R Z2645 u116 116),(R Z2645 u116 116)⟩⟩,⟨⟨(R u84 Z186 84),Z3719,Z7159,(R u84 Z186 84)⟩,⟨Z1142,(R (R Z4752 u22 22) u86 86),Z1142,Z1142⟩,⟨(R Z2131 u106 106),(R (R (R Z5400 u22 22) u86 86) u106 106),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R (R Z2882 u24 24) u40 40),(R Z6232 u82 82),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨Z354,(R Z3976 u76 76),(R (R (R Z7355 u40 40) u98 98) u104 104),Z354⟩,⟨(R (R (R Z1336 u82 82) u92 92) u94 94),(R (R (R (R Z4945 u22 22) u76 76) u86 86) u106 106),(R (R (R Z1336 u82 82) u92 92) u94 94),(R (R (R Z1336 u82 82) u92 92) u94 94)⟩,⟨Z2259,Z5556,Z2259,Z2259⟩,⟨(R u28 Z3086 28),(R (R Z6574 u40 40) u104 104),(R u28 Z3086 28),(R u28 Z3086 28)⟩⟩,⟨⟨(R u28 Z573 28),(R (R Z4262 u22 22) u86 86),(R (R (R Z7716 u40 40) u94 94) u104 104),(R u28 Z573 28)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5045 u76 76),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z5748,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3270 63),(R (R (R Z6757 u40 40) u82 82) u104 104),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3585,(R (R Z7020 u40 40) u104 104),(R u65 Z30 65)⟩,⟨(R u79 Z788 79),Z4576,Z7836,(R u79 Z788 79)⟩,⟨Z1922,(R (R Z5342 u22 22) u86 86),Z1922,Z1922⟩,⟨Z2724,Z6084,Z2724,Z2724⟩⟩,⟨⟨(R u65 Z237 65),Z3762,(R (R Z7216 u82 82) u94 94),(R u65 Z237 65)⟩,⟨(R u88 (R u84 Z1225 84) 88),(R (R Z4795 u22 22) u86 86),(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨Z2149,Z5432,Z2149,Z2149⟩,⟨(R u113 Z2940 113),(R (R Z6323 u40 40) u104 104),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u1 Z424 1),Z4044,(R (R Z7454 u40 40) u104 104),(R u1 Z424 1)⟩,⟨(R Z1389 u92 92),(R Z4969 u76 76),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R (R Z2294 u76 76) u106 106),(R Z5601 u106 106),(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨(R u63 Z3140 63),(R Z6618 u116 116),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z647 79),(R (R (R Z4288 u22 22) u86 86) u106 106),(R (R (R Z7741 u40 40) u98 98) u104 104),(R u79 Z647 79)⟩,⟨Z1733,(R (R Z5084 u22 22) u86 86),Z1733,Z1733⟩,⟨(R Z2505 u104 104),Z5784,(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3318,(R Z6843 u98 98),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3635,(R Z7058 u98 98),(R u65 Z63 65)⟩,⟨(R Z889 u22 22),(R Z4652 u106 106),(R Z889 u22 22),(R Z889 u22 22)⟩,⟨Z1970,(R (R Z5361 u22 22) u86 86),Z1970,Z1970⟩,⟨(R (R Z2778 u22 22) u62 62),(R (R Z6143 u40 40) u104 104),(R (R Z2778 u22 22) u62 62),(R (R Z2778 u22 22) u62 62)⟩⟩,⟨⟨Z277,Z3813,(R (R Z7252 u82 82) u98 98),Z277⟩,⟨Z1267,Z4855,Z1267,Z1267⟩,⟨Z2217,Z5509,Z2217,Z2217⟩,⟨Z2989,Z6444,Z2989,Z2989⟩⟩,⟨⟨Z472,(R (R Z4094 u76 76) u106 106),(R (R (R Z7590 u40 40) u98 98) u104 104),Z472⟩,⟨(R u28 (R Z1418 u20 20) 28),(R Z4989 u76 76),(R u28 (R Z1418 u20 20) 28),(R u28 (R Z1418 u20 20) 28)⟩,⟨Z2344,(R Z5636 u106 106),Z2344,Z2344⟩,⟨(R u126 Z3220 126),(R (R Z6646 u40 40) u104 104),(R u126 Z3220 126),(R u126 Z3220 126)⟩⟩,⟨⟨Z695,Z4332,(R Z7759 u98 98),Z695⟩,⟨Z1808,Z5143,Z1808,Z1808⟩,⟨(R u113 Z2531 113),(R Z5841 u106 106),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3375,(R (R (R Z6866 u40 40) u104 104) u116 116),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3670,(R Z7131 u98 98),(R u65 Z130 65)⟩,⟨Z1043,Z4704,Z1043,Z1043⟩,⟨(R Z2028 u104 104),(R (R Z5379 u22 22) u86 86),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u63 Z2826 63),(R Z6198 u82 82),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u15 Z309 15),Z3849,(R Z7282 u82 82),(R u15 Z309 15)⟩,⟨Z1294,(R Z4911 u76 76),Z1294,Z1294⟩,⟨Z2243,(R Z5535 u106 106),Z2243,Z2243⟩,⟨(R u63 Z3037 63),(R Z6540 u98 98),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),Z4156,(R (R Z7691 u94 94) u98 98),(R (R Z511 u76 76) u106 106)⟩,⟨(R Z1497 u94 94),(R Z5019 u76 76),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R Z2373 u62 62),Z5715,(R Z2373 u62 62),(R Z2373 u62 62)⟩,⟨(R u127 Z3248 127),Z6710,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z730 15),Z4408,(R (R Z7781 u40 40) u104 104),(R u15 Z730 15)⟩,⟨Z1833,(R Z5176 u106 106),Z1833,Z1833⟩,⟨(R u49 Z2548 49),Z5967,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3455,(R (R Z6907 u82 82) u98 98),Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3519,(R Z6999 u98 98),(R u1 Z18 1)⟩,⟨(R u15 Z759 15),Z4494,(R (R Z7822 u40 40) u104 104),(R u15 Z759 15)⟩,⟨Z1894,(R (R Z5329 u22 22) u86 86),Z1894,Z1894⟩,⟨Z2658,Z6032,Z2658,Z2658⟩⟩,⟨⟨(R u1 Z201 1),Z3735,Z7165,(R u1 Z201 1)⟩,⟨(R u88 Z1156 88),Z4764,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2137,(R (R Z5406 u22 22) u86 86),Z2137,Z2137⟩,⟨(R u88 Z2889 88),(R (R Z6266 u40 40) u104 104),(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z3992,(R (R Z7363 u40 40) u104 104),(R (R Z379 u24 24) u40 40)⟩,⟨Z1341,(R (R (R Z4949 u22 22) u76 76) u86 86),Z1341,Z1341⟩,⟨Z2263,(R Z5567 u106 106),Z2263,Z2263⟩,⟨Z3092,Z6580,Z3092,Z3092⟩⟩,⟨⟨(R u28 Z582 28),(R (R Z4270 u22 22) u86 86),(R Z7722 u94 94),(R u28 Z582 28)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5054 u76 76),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2454,Z5755,Z2454,Z2454⟩,⟨(R u63 Z3274 63),Z6773,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨Z35,Z3598,Z7027,Z35⟩,⟨(R Z810 u76 76),Z4600,(R Z7843 u116 116),(R Z810 u76 76)⟩,⟨Z1930,(R (R Z5347 u22 22) u86 86),Z1930,Z1930⟩,⟨(R u113 Z2733 113),Z6096,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨Z247,Z3767,(R Z7226 u82 82),Z247⟩,⟨(R u88 (R Z1232 u86 86) 88),Z4815,(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨Z2153,Z5441,Z2153,Z2153⟩,⟨(R u113 Z2952 113),(R Z6410 u98 98),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4064 u76 76),(R (R Z7469 u40 40) u104 104),(R u65 Z440 65)⟩,⟨(R u28 Z1395 28),(R Z4973 u76 76),(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨Z2317,Z5605,Z2317,Z2317⟩,⟨(R u127 (R u126 Z3154 126) 127),Z6628,(R u127 (R u126 Z3154 126) 127),(R u127 (R u126 Z3154 126) 127)⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4296 u22 22) u86 86),(R Z7746 u98 98),(R u79 Z658 79)⟩,⟨Z1765,Z5102,Z1765,Z1765⟩,⟨(R u49 Z2514 49),(R Z5798 u106 106),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3325,(R Z6847 u98 98),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3642,(R (R Z7075 u40 40) u104 104),(R u1 Z90 1)⟩,⟨(R Z941 u20 20),(R Z4660 u106 106),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R Z1974 u104 104),(R (R (R Z5366 u22 22) u86 86) u106 106),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u126 Z2787 126),(R Z6159 u116 116),(R u126 Z2787 126),(R u126 Z2787 126)⟩⟩,⟨⟨Z288,Z3826,(R (R Z7256 u82 82) u98 98),Z288⟩,⟨Z1277,Z4874,Z1277,Z1277⟩,⟨Z2224,(R Z5514 u106 106),Z2224,Z2224⟩,⟨Z2995,(R Z6498 u94 94),Z2995,Z2995⟩⟩,⟨⟨Z481,(R Z4104 u76 76),(R Z7595 u98 98),Z481⟩,⟨Z1453,(R Z4998 u76 76),Z1453,Z1453⟩,⟨Z2349,(R Z5656 u106 106),Z2349,Z2349⟩,⟨(R u126 (R Z3227 u94 94) 126),(R (R Z6651 u40 40) u104 104),(R u126 (R Z3227 u94 94) 126),(R u126 (R Z3227 u94 94) 126)⟩⟩,⟨⟨Z708,Z4348,(R (R Z7763 u98 98) u116 116),Z708⟩,⟨Z1813,(R Z5150 u106 106),Z1813,Z1813⟩,⟨(R u113 Z2535 113),(R Z5847 u106 106),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3393,Z6870,Z3393,Z3393⟩⟩⟩,⟨⟨⟨Z152,Z3684,(R Z7136 u98 98),Z152⟩,⟨(R Z1048 u22 22),(R Z4733 u76 76),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2086,(R (R Z5384 u22 22) u86 86),Z2086,Z2086⟩,⟨(R u127 Z2841 127),(R (R (R Z6206 u40 40) u82 82) u104 104),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u15 Z320 15),Z3866,(R Z7286 u82 82),(R u15 Z320 15)⟩,⟨(R u28 Z1299 28),(R Z4916 u76 76),(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨Z2247,Z5539,Z2247,Z2247⟩,⟨(R u127 Z3051 127),(R (R (R Z6544 u40 40) u98 98) u104 104),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u15 Z518 15),Z4168,(R (R Z7695 u94 94) u98 98),(R u15 Z518 15)⟩,⟨Z1506,(R Z5025 u76 76),Z1506,Z1506⟩,⟨(R u126 Z2382 126),Z5723,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨(R u127 Z3252 127),Z6729,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z741 15),Z4428,(R Z7794 u116 116),(R u15 Z741 15)⟩,⟨(R Z1843 u40 40),Z5188,(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨(R u113 Z2572 113),Z5979,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3462,(R Z6921 u94 94),Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3540,(R (R Z7009 u40 40) u104 104),(R u65 Z22 65)⟩,⟨(R u15 Z763 15),Z4546,(R (R Z7826 u40 40) u104 104),(R u15 Z763 15)⟩,⟨Z1900,(R (R (R Z5333 u22 22) u86 86) u106 106),Z1900,Z1900⟩,⟨(R Z2671 u20 20),(R Z6064 u98 98),(R Z2671 u20 20),(R Z2671 u20 20)⟩⟩,⟨⟨(R u1 Z213 1),Z3742,(R Z7170 u116 116),(R u1 Z213 1)⟩,⟨(R u88 Z1162 88),(R (R Z4787 u22 22) u86 86),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2141,(R (R Z5412 u22 22) u86 86),Z2141,Z2141⟩,⟨(R u49 Z2920 49),Z6276,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z390,Z4012,(R (R Z7381 u40 40) u104 104),Z390⟩,⟨(R u28 Z1350 28),(R Z4955 u76 76),(R u28 Z1350 28),(R u28 Z1350 28)⟩,⟨Z2274,Z5577,Z2274,Z2274⟩,⟨(R (R Z3119 u92 92) u116 116),(R Z6590 u116 116),(R (R Z3119 u92 92) u116 116),(R (R Z3119 u92 92) u116 116)⟩⟩,⟨⟨(R u15 Z619 15),(R (R Z4276 u22 22) u86 86),(R Z7726 u94 94),(R u15 Z619 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5076 u22 22) u86 86),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2478 u40 40),Z5759,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u127 (R u126 Z3294 126) 127),(R (R Z6829 u94 94) u98 98),(R u127 (R u126 Z3294 126) 127),(R u127 (R u126 Z3294 126) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3614,(R Z7034 u116 116),(R u1 Z39 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4614,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1934,(R (R Z5352 u22 22) u86 86),Z1934,Z1934⟩,⟨(R u113 Z2744 113),(R Z6104 u82 82),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z262,Z3774,(R (R Z7242 u82 82) u94 94),Z262⟩,⟨Z1242,(R Z4819 u106 106),Z1242,Z1242⟩,⟨Z2158,Z5462,Z2158,Z2158⟩,⟨(R u113 Z2958 113),Z6415,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4078 u76 76),Z7475,(R u65 Z449 65)⟩,⟨(R u28 Z1401 28),(R Z4977 u76 76),(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨Z2327,Z5615,Z2327,Z2327⟩,⟨(R u127 Z3165 127),(R (R Z6634 u40 40) u104 104),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z671,(R (R Z4302 u22 22) u86 86),(R (R (R (R Z7751 u40 40) u98 98) u104 104) u116 116),Z671⟩,⟨Z1788,Z5111,Z1788,Z1788⟩,⟨(R u49 Z2518 49),Z5809,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3341,Z6852,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3651,Z7101,(R u65 Z115 65)⟩,⟨(R u84 Z951 84),Z4674,(R u84 Z951 84),(R u84 Z951 84)⟩,⟨(R Z1998 u40 40),(R (R Z5370 u22 22) u86 86),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u126 Z2796 126),(R Z6174 u82 82),(R u126 Z2796 126),(R u126 Z2796 126)⟩⟩,⟨⟨(R Z296 u86 86),Z3831,(R (R (R Z7272 u40 40) u82 82) u104 104),(R Z296 u86 86)⟩,⟨Z1286,(R Z4885 u106 106),Z1286,Z1286⟩,⟨Z2231,Z5518,Z2231,Z2231⟩,⟨Z3006,(R Z6512 u94 94),Z3006,Z3006⟩⟩,⟨⟨Z485,(R (R Z4125 u22 22) u86 86),(R (R (R Z7615 u40 40) u104 104) u116 116),Z485⟩,⟨Z1465,(R (R Z5005 u76 76) u106 106),Z1465,Z1465⟩,⟨Z2355,(R Z5689 u106 106),Z2355,Z2355⟩,⟨(R u63 Z3233 63),Z6666,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R Z718 u94 94),Z4384,(R (R Z7767 u98 98) u116 116),(R Z718 u94 94)⟩,⟨Z1818,Z5161,Z1818,Z1818⟩,⟨(R u113 Z2540 113),Z5866,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3399,(R Z6875 u116 116),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3699,Z7147,(R Z165 u20 20)⟩,⟨Z1069,(R Z4738 u76 76),Z1069,Z1069⟩,⟨Z2104,(R (R Z5388 u22 22) u86 86),Z2104,Z2104⟩,⟨(R u127 Z2850 127),(R Z6212 u82 82),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u79 Z335 79),Z3881,(R Z7321 u94 94),(R u79 Z335 79)⟩,⟨(R u28 Z1303 28),(R (R (R Z4937 u22 22) u76 76) u86 86),(R u28 Z1303 28),(R u28 Z1303 28)⟩,⟨Z2251,(R Z5544 u106 106),Z2251,Z2251⟩,⟨(R u127 Z3062 127),(R Z6555 u98 98),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4180,(R (R Z7702 u94 94) u116 116),(R u79 Z550 79)⟩,⟨(R (R Z1525 u22 22) u62 62),(R Z5033 u76 76),(R (R Z1525 u22 22) u62 62),(R (R Z1525 u22 22) u62 62)⟩,⟨Z2389,Z5730,Z2389,Z2389⟩,⟨(R u127 Z3256 127),Z6739,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4444 u106 106),(R (R (R Z7800 u40 40) u104 104) u116 116),(R u79 Z745 79)⟩,⟨(R (R (R Z1867 u98 98) u104 104) u116 116),(R (R Z5315 u22 22) u86 86),(R (R (R Z1867 u98 98) u104 104) u116 116),(R (R (R Z1867 u98 98) u104 104) u116 116)⟩,⟨(R u49 Z2598 49),Z5998,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3488,(R (R Z6964 u40 40) u104 104),Z3488,Z3488⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36977 ok36977)
