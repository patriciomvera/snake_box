import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1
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
private def s37312 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359023) (lf 74772696432648) (lf 57349)) (node (lf 352291) (lf 1116999922857476160) (lf 8560054953404329705510) (lf 352291)) (node (lf 127008023060679) (lf 112162668757032) (lf 127008023060679) (lf 127008023060679)) (node (lf 13429788193594314408036) (lf 8855401038958056620110) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 13490004103) (lf 3490139) (lf 76973061865484) (lf 13490004103)) (node (lf 11476967565) (lf 7600761199080276983824) (lf 97863783350322) (lf 11476967565)) (node (lf 7584096273) (lf 1080976072432812078) (lf 7584096273) (lf 7584096273)) (node (lf 139104933028069) (lf 122606955347988) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 2214731785) (lf 878307490117713936) (lf 90167201529876) (lf 2214731785)) (node (lf 64325255864357) (lf 981894679593959440) (lf 64325255864357) (lf 64325255864357)) (node (lf 120410684874907) (lf 9150422830154240180278) (lf 120410684874907) (lf 120410684874907)) (node (lf 8255135803) (lf 105014501015590) (lf 8255135803) (lf 8255135803))) (node (node (lf 14698373275) (lf 927848737299611694) (lf 6272640672762163413028) (lf 14698373275)) (node (lf 67624059232307) (lf 837755299040804892) (lf 67624059232307) (lf 67624059232307)) (node (lf 7047258149) (lf 1135017070146060352) (lf 7047258149) (lf 7047258149)) (node (lf 8657969249) (lf 127556167467068) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 1597575) (lf 3506487) (lf 6272640657369000624136) (lf 1597575)) (node (lf 1026919682161262724) (lf 117661435715670) (lf 891803990382575654) (lf 1026919682161262724)) (node (lf 15570903176) (lf 119860189937704) (lf 15570903176) (lf 15570903176)) (node (lf 16040943791) (lf 122606687084582) (lf 16040943791) (lf 16040943791))) (node (node (lf 11476885643) (lf 3309929) (lf 6567806579146423091212) (lf 11476885643)) (node (lf 8781505959233624260750) (lf 79171279978512) (lf 909828285704781880) (lf 8781505959233624260750)) (node (lf 16309248211) (lf 9297978767246163886132) (lf 16309248211) (lf 16309248211)) (node (lf 7986896951) (lf 127556167467028) (lf 7986896951) (lf 7986896951))) (node (node (lf 12013756563) (lf 89620666974236) (lf 93465736462356) (lf 12013756563)) (node (lf 1098979476296319140) (lf 963849491537641488) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 139103053766861) (lf 112162400632886) (lf 139103053766861) (lf 139103053766861)) (node (lf 68727329366077) (lf 860288695306485802) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 121506840682637) (lf 1080962877555081268) (lf 765702103854563364) (lf 121506840682637)) (node (lf 1126004372998013082) (lf 981894680399265820) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 108203214782563847118569510) (lf 1080969471202164800) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3293443) (lf 111063492919370) (lf 3293443) (lf 3293443)))) (node (node (node (lf 172037) (lf 3506497) (lf 8560090965708674318344) (lf 172037)) (node (lf 1035923583015338118) (lf 1135020366734786638) (lf 9003056034351061729318) (lf 1035923583015338118)) (node (lf 129207314768011) (lf 1117010363385823272) (lf 129207314768011) (lf 129207314768011)) (node (lf 8255348851) (lf 105012488142856) (lf 8255348851) (lf 8255348851))) (node (node (lf 13758472331) (lf 3252619) (lf 8117396131735627300876) (lf 13758472331)) (node (lf 92487031301390908245950482) (lf 8043591143241168617488) (lf 945866977925742652) (lf 92487031301390908245950482)) (node (lf 48934106488855) (lf 9298023803242437673012) (lf 48934106488855) (lf 48934106488855)) (node (lf 66528306077785) (lf 860288694903832612) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 1237139) (lf 981874339434151964) (lf 990893079265738772) (lf 1237139)) (node (lf 101717107859607) (lf 963856087935942684) (lf 101717107859607) (lf 101717107859607)) (node (lf 6510321753) (lf 7600923351756606799930) (lf 6510321753) (lf 6510321753)) (node (lf 1056879) (lf 1004411580500721714) (lf 1056879) (lf 1056879))) (node (node (lf 778263) (lf 1116999922186387510) (lf 828752498637864996) (lf 778263)) (node (lf 516143) (lf 8855401011470265925660) (lf 516143) (lf 516143)) (node (lf 13282196226605860044900) (lf 1080977173689270350) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3457297) (lf 127550328922200) (lf 3457297) (lf 3457297)))) (node (node (node (lf 13355786375) (lf 3244363) (lf 74774039166984) (lf 13355786375)) (node (lf 32438747488267) (lf 136352529055840) (lf 1044928579018358826) (lf 32438747488267)) (node (lf 5302214671) (lf 7084387489496965791790) (lf 5302214671) (lf 5302214671)) (node (lf 9224480056519836713138) (lf 1004411577950584844) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 5301723143) (lf 3408255) (lf 76973062422540) (lf 5301723143)) (node (lf 8929061901273685835922) (lf 918836588229115920) (lf 108858899628102) (lf 8929061901273685835922)) (node (lf 189124053770326) (lf 9150512901047276126260) (lf 189124053770326) (lf 189124053770326)) (node (lf 136905641238713) (lf 1004423674189283364) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 12349341832) (lf 113254932480035) (lf 1044946171204288532) (lf 12349341832)) (node (lf 66524816023605) (lf 7896017197248293535772) (lf 66524816023605) (lf 66524816023605)) (node (lf 1876163) (lf 927843784262795322) (lf 1876163) (lf 1876163)) (node (lf 2056383) (lf 909832140437930040) (lf 2056383) (lf 2056383))) (node (node (lf 1826959) (lf 1135009371618508858) (lf 909817291930681380) (lf 1826959)) (node (lf 1663171) (lf 109963242799144) (lf 1663171) (lf 1663171)) (node (lf 1925227) (lf 1135043458961997944) (lf 1925227) (lf 1925227)) (node (lf 3522847) (lf 134153237332076) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 90119) (lf 3522863) (lf 6125057697579801018376) (lf 90119)) (node (lf 1400995) (lf 13691846851) (lf 7453286337776762372134) (lf 1400995)) (node (lf 127007486173319) (lf 1116994970222805032) (lf 127007486173319) (lf 127007486173319)) (node (lf 1639378441600868452) (lf 9150666037728258162766) (lf 1639378441600868452) (lf 1639378441600868452))) (node (node (lf 900799099506311300) (lf 3375457) (lf 738667308729532428) (lf 900799099506311300)) (node (lf 25841409253391) (lf 9150287701274697891856) (lf 9003056040948131495986) (lf 25841409253391)) (node (lf 1728595) (lf 1080959575597514798) (lf 1728595) (lf 1728595)) (node (lf 136905641205941) (lf 105015708942356) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 9731940489) (lf 927831143100301328) (lf 91263491948564) (lf 9731940489)) (node (lf 64325524299797) (lf 1135017066924834832) (lf 64325524299797) (lf 64325524299797)) (node (lf 9224371956933029609626) (lf 7600923349557583544374) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16980598971) (lf 945860936248999974) (lf 16980598971) (lf 16980598971))) (node (node (lf 18143888187405) (lf 1080959579020197934) (lf 7453232293481722200100) (lf 18143888187405)) (node (lf 67623924949035) (lf 900825489059872796) (lf 67623924949035) (lf 67623924949035)) (node (lf 958565) (lf 1117004870659801152) (lf 958565) (lf 958565)) (node (lf 17249050865) (lf 7248535612) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 1335443) (lf 3440955) (lf 747672310840082440) (lf 1335443)) (node (lf 56628003282983) (lf 13691543648) (lf 990883183661121574) (lf 56628003282983)) (node (lf 1486246157188972619) (lf 138551887888424) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 8855513644349823500462) (lf 122604673466376) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1155085) (lf 3244397) (lf 9002776796880513089548) (lf 1155085)) (node (lf 16174817455) (lf 6641611572038928285712) (lf 1044936275599753272) (lf 16174817455)) (node (lf 16443482323) (lf 7896044232040197341236) (lf 16443482323) (lf 16443482323)) (node (lf 16712130791) (lf 7248535572) (lf 16712130791) (lf 16712130791))) (node (node (lf 29139004465171) (lf 819744752848519196) (lf 891810587452260372) (lf 29139004465171)) (node (lf 31339772796967) (lf 9150566924451595370512) (lf 31339772796967) (lf 31339772796967)) (node (lf 14832738461) (lf 927841585239539766) (lf 14832738461) (lf 14832738461)) (node (lf 114852675792889672658288700) (lf 1004411579963850794) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 990879889489084556) (lf 1135006073083625524) (lf 7748434241857140441124) (lf 990879889489084556)) (node (lf 68723839311931) (lf 1135017067730141212) (lf 68723839311931) (lf 68723839311931)) (node (lf 15638257831) (lf 9298239982621621616704) (lf 15638257831) (lf 15638257831)) (node (lf 3227913) (lf 1044957722653294666) (lf 3227913) (lf 3227913)))) (node (node (node (lf 11074117765) (lf 3195205) (lf 828737104132898824) (lf 11074117765)) (node (lf 57727112241189) (lf 117660831187030) (lf 9002812842170206535722) (lf 57727112241189)) (node (lf 8634058123378647646346) (lf 131948912312360) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 7986896947) (lf 122604941901836) (lf 7986896947) (lf 7986896947))) (node (node (lf 13758505101) (lf 3473785) (lf 945832893065166860) (lf 13758505101)) (node (lf 133602945179827) (lf 9297969740255699828752) (lf 1044950569250865212) (lf 133602945179827)) (node (lf 103367511432038939215052822) (lf 981894682009878580) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 66527500640313) (lf 122606552842276) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 12282159251) (lf 1080953531236483100) (lf 108856349261844) (lf 12282159251)) (node (lf 9076653869361651925158) (lf 1116978477548240924) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 106390194929471084095537184) (lf 8855301948771138011194) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 1007711) (lf 122607492595762) (lf 1007711) (lf 1007711))) (node (node (lf 1319063) (lf 109963646361658) (lf 945846087204700196) (lf 1319063)) (node (lf 1564847) (lf 1080949679992864796) (lf 1564847) (lf 1564847)) (node (lf 132506789404873) (lf 117661166731350) (lf 132506789404873) (lf 132506789404873)) (node (lf 3277077) (lf 14966161496) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13355901063) (lf 3162451) (lf 9003056017858387312648) (lf 13355901063)) (node (lf 10994736881380117200906) (lf 1117024662070427760) (lf 7748461271151486107698) (lf 10994736881380117200906)) (node (lf 131405532717255) (lf 9297996778346138517550) (lf 131405532717255) (lf 131405532717255)) (node (lf 68727597867061) (lf 1004423672578670604) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 11745239183) (lf 3539327) (lf 1098955282677858316) (lf 11745239183)) (node (lf 31339638579221) (lf 900825488254566416) (lf 1098989367538155594) (lf 31339638579221)) (node (lf 67626072694859) (lf 981883681256456244) (lf 67626072694859) (lf 67626072694859)) (node (lf 1153058410315284664) (lf 105014367191076) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 3959660571) (lf 10939531304) (lf 1044950569250865172) (lf 3959660571)) (node (lf 12416639157) (lf 9297969746852769595420) (lf 12416639157) (lf 12416639157)) (node (lf 1892547) (lf 981886979791339578) (lf 1892547) (lf 1892547)) (node (lf 1958111) (lf 105015709204536) (lf 1958111) (lf 1958111))) (node (node (lf 4362346525) (lf 112163273834560) (lf 1044925280483475492) (lf 4362346525)) (node (lf 21744091140) (lf 1080962874132037672) (lf 21744091140) (lf 21744091140)) (node (lf 7315742763) (lf 1080977173957705806) (lf 7315742763) (lf 7315742763)) (node (lf 3260709) (lf 6124949611188743929864) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1106053) (lf 3309875) (lf 738665109706276872) (lf 1106053)) (node (lf 55528894308389) (lf 119860190797914) (lf 801732000385220646) (lf 55528894308389)) (node (lf 8486466154191170060422) (lf 963875879145439272) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7449960495) (lf 9150666042126304673878) (lf 7449960495) (lf 7449960495))) (node (node (lf 2885902347) (lf 3514795) (lf 8560027917512914272268) (lf 2885902347)) (node (lf 11142328850567594852366) (lf 819734300642836496) (lf 945857082320977976) (lf 11142328850567594852366)) (node (lf 63228026183699) (lf 9298239972726016966702) (lf 63228026183699) (lf 63228026183699)) (node (lf 16980549813) (lf 14965768212) (lf 16980549813) (lf 16980549813))) (node (node (lf 1812111379) (lf 981891930814890000) (lf 1044926379994693652) (lf 1812111379)) (node (lf 93091568025198314593222676) (lf 112159850496016) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 53332555816989) (lf 112163609296950) (lf 53332555816989) (lf 53332555816989)) (node (lf 16846250171) (lf 1044940128051331110) (lf 16846250171) (lf 16846250171))) (node (node (lf 51131384569869) (lf 819754099167117364) (lf 8560036937906308562980) (lf 51131384569869)) (node (lf 94905178124558541550600218) (lf 8043645193033766928412) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 15638241445) (lf 8855365002464456196160) (lf 15638241445) (lf 15638241445)) (node (lf 17248952513) (lf 1004413780866187334) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 872488965) (lf 3277117) (lf 9002758780282980319240) (lf 872488965)) (node (lf 88859811084653856798556166) (lf 138552156643452) (lf 909818390100131878) (lf 88859811084653856798556166)) (node (lf 120410416455883) (lf 136353133035560) (lf 120410416455883) (lf 120410416455883)) (node (lf 70926084186217) (lf 74771019038728) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 9887580933094851559428) (lf 3285391) (lf 801717705391882252) (lf 9887580933094851559428)) (node (lf 16174817425) (lf 8855220860888101011472) (lf 1044936275868319800) (lf 16174817425)) (node (lf 1999058) (lf 9297996781644673400884) (lf 1999058) (lf 1999058)) (node (lf 16577880247) (lf 134148203995156) (lf 16577880247) (lf 16577880247))) (node (node (lf 1243022085866012676) (lf 109962102800412) (lf 1044932977064558612) (lf 1243022085866012676)) (node (lf 65424633159703) (lf 9150666003643397701648) (lf 65424633159703) (lf 65424633159703)) (node (lf 1826911) (lf 8855401025763917086774) (lf 1826911) (lf 1826911)) (node (lf 1153060609606975708) (lf 1004423674591936554) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 270359) (lf 878307492667850806) (lf 801730900873592868) (lf 270359)) (node (lf 35738221977629) (lf 112160655802396) (lf 35738221977629) (lf 35738221977629)) (node (lf 16577781927) (lf 119860459274330) (lf 16577781927) (lf 16577781927)) (node (lf 3178765) (lf 122609640079442) (lf 3178765) (lf 3178765)))) (node (node (node (lf 4764803079) (lf 3342661) (lf 990866690986704904) (lf 4764803079)) (node (lf 31338833158153) (lf 119857706958938) (lf 8560118005998136262698) (lf 31338833158153)) (node (lf 120960038027404) (lf 1135039055815114792) (lf 120960038027404) (lf 120960038027404)) (node (lf 16846332147) (lf 1004393985764278284) (lf 16846332147) (lf 16846332147))) (node (node (lf 13758603405) (lf 3219847) (lf 1098955282677465100) (lf 13758603405)) (node (lf 102816619585683) (lf 7600878292670588829712) (lf 7248478268) (lf 102816619585683)) (node (lf 1108007568553951430) (lf 1135017069340753972) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 113643491687329514818043960) (lf 1004413778584485924) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 14429905047) (lf 1134996726765027356) (lf 127550328635412) (lf 14429905047)) (node (lf 1515577) (lf 7600842270470639566876) (lf 1515577) (lf 1515577)) (node (lf 827427) (lf 927851486883987514) (lf 827427) (lf 827427)) (node (lf 2105595) (lf 1044957721042681906) (lf 2105595) (lf 2105595))) (node (node (lf 1269911) (lf 927843788759089210) (lf 90167201726500) (lf 1269911)) (node (lf 96718788228421268288241696) (lf 9298239962830412316700) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 136904835899593) (lf 1080983770759037018) (lf 136904835899593) (lf 136904835899593)) (node (lf 3375389) (lf 120953527591004) (lf 3375389) (lf 3375389)))) (node (node (node (lf 22541129293831) (lf 3424599) (lf 765688905285664780) (lf 22541129293831)) (node (lf 15772016811) (lf 1135043458626453624) (lf 891810587452342322) (lf 15772016811)) (node (lf 1071978770998051014) (lf 927851486078681134) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 13724936101522781798452) (lf 1098983321835044876) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 11745222791) (lf 878287698908119056) (lf 828752495148040212) (lf 11745222791)) (node (lf 64325524299827) (lf 8043645186436697161744) (lf 1044956066809086040) (lf 64325524299827)) (node (lf 104576584825608357357895706) (lf 1116991671688233012) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2056315) (lf 1099000915631702052) (lf 2056315) (lf 2056315))) (node (node (lf 10537361555) (lf 131954482479144) (lf 7248478228) (lf 10537361555)) (node (lf 16711622839) (lf 819740900531290140) (lf 16711622839) (lf 16711622839)) (node (lf 1990851) (lf 9298239979323086733370) (lf 1990851) (lf 1990851)) (node (lf 2105473) (lf 122607895412792) (lf 2105473) (lf 2105473))) (node (node (lf 6510092321) (lf 963877535526600768) (lf 990882085223497764) (lf 6510092321)) (node (lf 47834057990151) (lf 109963377033256) (lf 47834057990151) (lf 47834057990151)) (node (lf 109412288176133265261412394) (lf 1080981572004216918) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3375401) (lf 8559919828922833928200) (lf 3375401) (lf 3375401))))) (node (node (node (node (lf 1597573) (lf 3359031) (lf 8117306057544056471560) (lf 1597573)) (node (lf 10773348927598900822020) (lf 131954818703472) (lf 828753596807315494) (lf 10773348927598900822020)) (node (lf 13490503816) (lf 1135012667535654952) (lf 13490503816) (lf 13490503816)) (node (lf 16175194343) (lf 9298239996915272777818) (lf 16175194343) (lf 16175194343))) (node (node (lf 11476770955) (lf 3309923) (lf 7748380185467472363532) (lf 11476770955)) (node (lf 16040452267) (lf 112159850037264) (lf 101162318004280) (lf 16040452267)) (node (lf 1522279352254488594) (lf 900819993112264756) (lf 1522279352254488594) (lf 1522279352254488594)) (node (lf 8121147507) (lf 122609640030228) (lf 8121147507) (lf 8121147507))) (node (node (lf 5570224147) (lf 1116982327450206224) (lf 828755793682972692) (lf 5570224147)) (node (lf 134702591025317) (lf 7896134284241535614992) (lf 134702591025317) (lf 134702591025317)) (node (lf 1567305453124927516) (lf 1080973873946427446) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 68727732084845) (lf 1098983323579875366) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 85837127663781805736280076) (lf 112162266964020) (lf 765702100633337892) (lf 85837127663781805736280076)) (node (lf 138001260044443) (lf 9298023790048298139676) (lf 138001260044443) (lf 138001260044443)) (node (lf 7047274567) (lf 8855401031261475225664) (lf 7047274567) (lf 7047274567)) (node (lf 3219847) (lf 1044957722384859206) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1409392645) (lf 3375425) (lf 8560054936911655288840) (lf 1409392645)) (node (lf 127005875364007) (lf 113262784675918) (lf 91266713583654) (lf 127005875364007)) (node (lf 129206375243915) (lf 1117005965339246632) (lf 129206375243915) (lf 129206375243915)) (node (lf 17248952553) (lf 945860934235734024) (lf 17248952553) (lf 17248952553))) (node (node (lf 1206980094371930116) (lf 3178869) (lf 9002812825677532119052) (lf 1206980094371930116)) (node (lf 63225610018867) (lf 900818891184701456) (lf 990900775847247932) (lf 63225610018867)) (node (lf 48934106587207) (lf 7896071253637961613364) (lf 48934106587207) (lf 48934106587207)) (node (lf 9150697582724241866934) (lf 860280998322323492) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 3691175955) (lf 112163273539612) (lf 891813885987192852) (lf 3691175955)) (node (lf 93696104730989123407757334) (lf 837755296490520604) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 778319) (lf 9150666024534118629430) (lf 778319) (lf 778319)) (node (lf 139105000128732) (lf 1099000916034355242) (lf 139105000128732) (lf 139105000128732))) (node (node (lf 221207) (lf 100066497658934) (lf 7453313358275015016484) (lf 221207)) (node (lf 11658630518499585720348) (lf 7896134290838605381660) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 66527500754985) (lf 138552156946556) (lf 66527500754985) (lf 66527500754985)) (node (lf 3326221) (lf 1098993770618060882) (lf 3326221) (lf 3326221)))) (node (node (node (lf 4765048839) (lf 3260743) (lf 891787498916200456) (lf 4765048839)) (node (lf 10920940896786378440740) (lf 1135026963804553306) (lf 990885382684377130) (lf 10920940896786378440740)) (node (lf 14765629580) (lf 8855247898978539700270) (lf 14765629580) (lf 14765629580)) (node (lf 16577880243) (lf 860288693293219852) (lf 16577880243) (lf 16577880243))) (node (node (lf 5301739535) (lf 3506557) (lf 8560235083095773691916) (lf 5301739535)) (node (lf 6863008549520194945170) (lf 8855256889685120040976) (lf 1098999263142838332) (lf 6863008549520194945170)) (node (lf 9076798001593970114710) (lf 1117004869854494772) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 136905775554745) (lf 105014367027236) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 10738647176) (lf 105564055535656) (lf 1044943972181000212) (lf 10738647176)) (node (lf 35737953558569) (lf 6862999529118679597084) (lf 35737953558569) (lf 35737953558569)) (node (lf 13060808272824844976162) (lf 112162669068346) (lf 13060808272824844976162) (lf 13060808272824844976162)) (node (lf 2105535) (lf 1099000916571226162) (lf 2105535) (lf 2105535))) (node (node (lf 1237135) (lf 102265520914490) (lf 9002902910864219226148) (lf 1237135)) (node (lf 17248559289) (lf 1080959575597105192) (lf 17248559289) (lf 17248559289)) (node (lf 1080992019110461640) (lf 136352864600160) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3359007) (lf 127550597431391) (lf 3359007) (lf 3359007)))) (node (node (node (lf 9740061023700435124228) (lf 3359067) (lf 891789696731086860) (lf 9740061023700435124228)) (node (lf 129205167022219) (lf 6862891436130552741904) (lf 97863783120946) (lf 129205167022219)) (node (lf 8781650092016033906830) (lf 1117002670428586030) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 136905641320629) (lf 122606552645652) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 1187857) (lf 810737552788455440) (lf 945846087204503572) (lf 1187857)) (node (lf 33538930286629) (lf 9298023783451228373008) (lf 1099005860212736104) (lf 33538930286629)) (node (lf 121510733439131) (lf 9298276004821570879540) (lf 121510733439131) (lf 121510733439131)) (node (lf 8389615675) (lf 801731999512805414) (lf 8389615675) (lf 8389615675))) (node (node (lf 12550627475) (lf 864786796906020910) (lf 1098999263142838292) (lf 12550627475)) (node (lf 16711688377) (lf 7084387479601361141788) (lf 16711688377) (lf 16711688377)) (node (lf 1876069) (lf 963880284305670208) (lf 1876069) (lf 1876069)) (node (lf 8658067521) (lf 12818513980) (lf 8658067521) (lf 8658067521))) (node (node (lf 1581217) (lf 107215269396544) (lf 6567806593440074252326) (lf 1581217)) (node (lf 1468229559387742214) (lf 1116992771199516712) (lf 1468229559387742214) (lf 1468229559387742214)) (node (lf 16846250155) (lf 136353133035616) (lf 16846250155) (lf 16846250155)) (node (lf 3162411) (lf 747672307484491784) (lf 3162411) (lf 3162411)))))) (node (node (node (node (node (lf 90117) (lf 3440943) (lf 1044909887320129544) (lf 90117)) (node (lf 417827) (lf 1135012670153392192) (lf 765703203366191142) (lf 417827)) (node (lf 118210990497927) (lf 963872580610506792) (lf 118210990497927) (lf 118210990497927)) (node (lf 1639371844329750628) (lf 981897974907617358) (lf 1639371844329750628) (lf 1639371844329750628))) (node (node (lf 9731907717) (lf 3539291) (lf 1098955282677137420) (lf 9731907717)) (node (lf 1351821) (lf 8043483056850111528976) (lf 1098976173398622258) (lf 1351821)) (node (lf 184725470445646) (lf 1117004869451841582) (lf 184725470445646) (lf 184725470445646)) (node (lf 16980582645) (lf 105015306240020) (lf 16980582645) (lf 16980582645))) (node (node (lf 10035172900632860393480) (lf 109964250185744) (lf 1098968476816801812) (lf 10035172900632860393480)) (node (lf 64325255864341) (lf 109960827240464) (lf 64325255864341) (lf 64325255864341)) (node (lf 9224371956933029675210) (lf 9297996782744185028662) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16980599027) (lf 122606687060006) (lf 16980599027) (lf 16980599027))) (node (node (lf 8043618171440365453450) (lf 981880387217866798) (lf 6567788577942053109796) (lf 8043618171440365453450)) (node (lf 33539064422427) (lf 8855274910680699322396) (lf 33539064422427) (lf 33539064422427)) (node (lf 7852630117) (lf 927853686309896256) (lf 7852630117) (lf 7852630117)) (node (lf 8657969217) (lf 127550328922172) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 1204363) (lf 3522871) (lf 6567788562548890320904) (lf 1204363)) (node (lf 1368103) (lf 117661435977814) (lf 909818389160493094) (lf 1368103)) (node (lf 1663051) (lf 13422559272) (lf 1663051) (lf 1663051)) (node (lf 16040911055) (lf 122607492390962) (lf 16040911055) (lf 16040911055))) (node (node (lf 13624369291) (lf 3342697) (lf 6789167508031340363788) (lf 13624369291)) (node (lf 1581231) (lf 1080943082922639376) (lf 8560199078488010473528) (lf 1581231)) (node (lf 14698569875) (lf 7084387492795500675124) (lf 14698569875) (lf 14698569875)) (node (lf 7986798647) (lf 127558314950676) (lf 7986798647) (lf 7986798647))) (node (node (lf 14161240211) (lf 783715955829489692) (lf 1098971775351734292) (lf 14161240211)) (node (lf 134152566751396) (lf 8855401004873196158992) (lf 134152566751396) (lf 134152566751396)) (node (lf 121510733389981) (lf 1080976072969682998) (lf 121510733389981) (lf 121510733389981)) (node (lf 68727329235005) (lf 1004403883382341674) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 87971467575436) (lf 1080971125033140276) (lf 6789203550022498926628) (lf 87971467575436)) (node (lf 9224227823600260169882) (lf 109961632546844) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16040927463) (lf 1116998268757999680) (lf 16040927463) (lf 16040927463)) (node (lf 3318163) (lf 122609103208522) (lf 3318163) (lf 3318163)))) (node (node (node (lf 303109) (lf 3522881) (lf 801715507710803976) (lf 303109)) (node (lf 1035927981061849222) (lf 1135020368882270286) (lf 1098969576329019430) (lf 1035927981061849222)) (node (lf 8634058124478226456770) (lf 119853210615848) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 7852679251) (lf 1098983321566609416) (lf 7852679251) (lf 7852679251))) (node (node (lf 9731940485) (lf 3375481) (lf 8560117989505461846028) (lf 9731940485)) (node (lf 92487031319405306755432466) (lf 810727104206766096) (lf 111056580591676) (lf 92487031319405306755432466)) (node (lf 65426915254295) (lf 112163609280564) (lf 65426915254295) (lf 65426915254295)) (node (lf 66528306077753) (lf 90164181827620) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1237127) (lf 981891931620196380) (lf 1044936275599491092) (lf 1237127)) (node (lf 135802102669479) (lf 981870486713860124) (lf 135802102669479) (lf 135802102669479)) (node (lf 8657838173) (lf 7896071256936496496698) (lf 8657838173) (lf 8657838173)) (node (lf 1056863) (lf 945860937054306354) (lf 1056863) (lf 1056863))) (node (node (lf 778255) (lf 1135007172595253302) (lf 9002839860469435924516) (lf 778255)) (node (lf 1581247) (lf 981870487116922908) (lf 1581247) (lf 1581247)) (node (lf 13282160193960349040680) (lf 1117005970708299854) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3490065) (lf 127558314950744) (lf 3490065) (lf 3490065)))) (node (node (node (lf 11208351879) (lf 3293515) (lf 8560280116893024223240) (lf 11208351879)) (node (lf 58827831894059) (lf 138549404860512) (lf 9003056036550084984874) (lf 58827831894059)) (node (lf 7449731143) (lf 7600896323561772761134) (lf 7449731143) (lf 7449731143)) (node (lf 2007157) (lf 945860934504169484) (lf 2007157) (lf 2007157))) (node (node (lf 5301985295) (lf 3441023) (lf 8560280119092047478796) (lf 5301985295)) (node (lf 1482805) (lf 8043618164838932889616) (lf 1098987168515063878) (lf 1482805)) (node (lf 189124053827673) (lf 963869282746941492) (lf 189124053827673) (lf 189124053827673)) (node (lf 141303956185273) (lf 1044940127917113380) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1269787) (lf 113262784528424) (lf 111057922768916) (lf 1269787)) (node (lf 66524279119913) (lf 810733701276532764) (lf 66524279119913) (lf 66524279119913)) (node (lf 1876131) (lf 8855364999165921312826) (lf 1876131) (lf 1876131)) (node (lf 2023663) (lf 1004413779926663224) (lf 2023663) (lf 2023663))) (node (node (lf 8191210140627507527822) (lf 109964049014848) (lf 945846087607533604) (lf 8191210140627507527822)) (node (lf 1728707) (lf 112162266054696) (lf 1728707) (lf 1728707)) (node (lf 7449976939) (lf 963883583645859918) (lf 7449976939) (lf 7449976939)) (node (lf 3178789) (lf 134155384815724) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 155655) (lf 3162419) (lf 6272631650169745866760) (lf 155655)) (node (lf 1466531) (lf 113263121031246) (lf 801731999043043366) (lf 1466531)) (node (lf 8486466157489772093634) (lf 1135009369000722472) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1957999) (lf 9298239990318203011150) (lf 1957999) (lf 1957999))) (node (node (lf 1138699) (lf 3408225) (lf 7305649320498383061004) (lf 1138699)) (node (lf 61026049810471) (lf 9297861653864642740240) (lf 1098976173398786098) (lf 61026049810471)) (node (lf 63228026216531) (lf 1116988373153349678) (lf 63228026216531) (lf 63228026216531)) (node (lf 16712114357) (lf 122607894986772) (lf 16712114357) (lf 16712114357))) (node (node (lf 720655664502898824) (lf 927848735286345744) (lf 909818389160312852) (lf 720655664502898824)) (node (lf 64324987297813) (lf 927853683088670736) (lf 64324987297813) (lf 64324987297813)) (node (lf 9224371956382669815962) (lf 864791190456238134) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16846315739) (lf 1004418176765280294) (lf 16846315739) (lf 16846315739))) (node (node (lf 33537050976269) (lf 1080971124630487086) (lf 7748380198661611896868) (lf 33537050976269)) (node (lf 67623924883483) (lf 918839887569354780) (lf 67623924883483) (lf 67623924883483)) (node (lf 7852564517) (lf 1135019269169315904) (lf 7852564517) (lf 7852564517)) (node (lf 17249050817) (lf 14966161468) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 1597587) (lf 3473723) (lf 8117315064743311228936) (lf 1597587)) (node (lf 56628540203047) (lf 13691805792) (lf 1044926379994873894) (lf 56628540203047)) (node (lf 1486237360290619402) (lf 113263388508200) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 1974385) (lf 1004393985495842824) (lf 1974385) (lf 1974385))) (node (node (lf 15944059559947) (lf 3260781) (lf 6789203536828359393292) (lf 15944059559947)) (node (lf 1581201) (lf 900815592649768976) (lf 101162318233656) (lf 1581201)) (node (lf 16376365266) (lf 837768493180338228) (lf 16376365266) (lf 16376365266)) (node (lf 16712130775) (lf 14966161428) (lf 16712130775) (lf 16712130775))) (node (node (lf 29139004465157) (lf 837759151358033948) (lf 909824986230177812) (lf 29139004465157)) (node (lf 65424767508519) (lf 1080943082923098128) (lf 65424767508519) (lf 65424767508519)) (node (lf 16980353181) (lf 8855364996966898057270) (lf 16980353181) (lf 16980353181)) (node (lf 114852675792889672121417788) (lf 1004418177033715754) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 120956816408716) (lf 1135014320561684532) (lf 801730899531415588) (lf 120956816408716)) (node (lf 33539064504349) (lf 927853683893977116) (lf 33539064504349) (lf 33539064504349)) (node (lf 16040911047) (lf 9298276011418640646208) (lf 16040911047) (lf 16040911047)) (node (lf 3260681) (lf 122609103372362) (lf 3260681) (lf 3260681)))) (node (node (node (lf 90169349832837) (lf 3227973) (lf 8560117987306438590472) (lf 90169349832837)) (node (lf 31338833174537) (lf 1080981571400237142) (lf 828755793951522858) (lf 31338833174537)) (node (lf 8634058124478159274122) (lf 136347495694376) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7718199347) (lf 860277698176778252) (lf 7718199347) (lf 7718199347))) (node (node (lf 10537246853) (lf 3506553) (lf 76971720015884) (lf 10537246853)) (node (lf 102816485367955) (lf 7084369458605781860368) (lf 115455969345596) (lf 102816485367955)) (node (lf 103367511432038389123694614) (lf 109963243159604) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 113643749955258445950943320) (lf 1004411579561197604) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 14429642899) (lf 1080971123422527516) (lf 111055640952852) (lf 14429642899)) (node (lf 9076653869361651925142) (lf 1134992876326158364) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 843877) (lf 9150449853951027707962) (lf 843877) (lf 843877)) (node (lf 1007679) (lf 990896933328093234) (lf 1007679) (lf 1007679))) (node (node (lf 1319055) (lf 109964250529850) (lf 90165859549220) (lf 1319055)) (node (lf 1581121) (lf 1116978477548699676) (lf 1581121) (lf 1581121)) (node (lf 136904835915977) (lf 1080981571735781462) (lf 136904835915977) (lf 136904835915977)) (node (lf 3293461) (lf 134153237332056) (lf 3293461) (lf 3293461)))) (node (node (node (lf 13356032135) (lf 3277139) (lf 1098953083654602760) (lf 13356032135)) (node (lf 90068884532267569981440010) (lf 1135039058432458864) (lf 828760193877082162) (lf 90068884532267569981440010)) (node (lf 113813078204559) (lf 900825490267832366) (lf 113813078204559) (lf 113813078204559)) (node (lf 68727329300533) (lf 1044940126306500620) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 13892722831) (lf 13423370275) (lf 747687700647411732) (lf 13892722831)) (node (lf 64325255864371) (lf 918839886764048400) (lf 1098989367538319434) (lf 64325255864371)) (node (lf 104576584825608357357961290) (lf 8855419039062914973748) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 1121531563521933496) (lf 90167202013220) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 6107144219) (lf 13087014952) (lf 115455969345556) (lf 6107144219)) (node (lf 136901614297269) (lf 6863008536317934354460) (lf 136901614297269) (lf 136901614297269)) (node (lf 1892515) (lf 8855419042361449857082) (lf 1892515) (lf 1892515)) (node (lf 1958079) (lf 1004423675531460664) (lf 1958079) (lf 1958079))) (node (node (lf 6509830173) (lf 927847087293972544) (lf 90167201955876) (lf 6509830173)) (node (lf 21744091140) (lf 1135006070465789992) (lf 21744091140) (lf 21744091140)) (node (lf 7449960523) (lf 1117005970976735310) (lf 7449960523) (lf 7449960523)) (node (lf 3309861) (lf 6567671468958578475016) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1138821) (lf 3326259) (lf 7453223270889304653832) (lf 1138821)) (node (lf 10773348927599102173218) (lf 13423108192) (lf 9002812839971183280166) (lf 10773348927599102173218)) (node (lf 8486466157489704943750) (lf 105559559241768) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7449927727) (lf 9298239994716249522262) (lf 7449927727) (lf 7449927727))) (node (node (lf 5033517067) (lf 3539297) (lf 738667311950757900) (lf 5033517067)) (node (lf 11142328850567594819598) (lf 837748699420753936) (lf 101160975827000) (lf 11142328850567594819598)) (node (lf 1522279352254513235) (lf 9298276001523035996206) (lf 1522279352254513235) (lf 1522279352254513235)) (node (lf 16443547829) (lf 122608834625556) (lf 16443547829) (lf 16443547829))) (node (node (lf 3422724115) (lf 89619862126608) (lf 91266713174036) (lf 3422724115)) (node (lf 101716973740197) (lf 1080976070419546128) (lf 101716973740197) (lf 101716973740197)) (node (lf 68725718605853) (lf 963880283634581558) (lf 68725718605853) (lf 68725718605853)) (node (lf 16846119099) (lf 1044957720237375526) (lf 16846119099) (lf 16846119099))) (node (node (lf 85835946946058649289785356) (lf 837768497676632116) (lf 747687705345048612) (lf 85835946946058649289785356)) (node (lf 102816351084699) (lf 864776896805077020) (lf 102816351084699) (lf 102816351084699)) (node (lf 16443547813) (lf 9150512907644345892928) (lf 16443547813) (lf 16443547813)) (node (lf 1157563659344281792) (lf 1004418178912763974) (lf 1157563659344281792) (lf 1157563659344281792)))) (node (node (node (lf 1409359877) (lf 3309885) (lf 6567806576947399835656) (lf 1409359877)) (node (lf 88859811120682653817520134) (lf 138552156905596) (lf 909818391442309158) (lf 88859811120682653817520134)) (node (lf 129206509478091) (lf 963883575726948392) (lf 129206509478091) (lf 129206509478091)) (node (lf 7584194665) (lf 105012487749640) (lf 7584194665) (lf 7584194665))) (node (node (lf 1206973497100812292) (lf 3482023) (lf 8117369110137863028748) (lf 1206973497100812292)) (node (lf 131954281660560) (lf 9150368766067990708240) (lf 1098979471933669432) (lf 131954281660560)) (node (lf 16376365266) (lf 900825490670485556) (lf 16376365266) (lf 16376365266)) (node (lf 16577781975) (lf 134155384815636) (lf 16577781975) (lf 16577781975))) (node (node (lf 10182836931262867980292) (lf 109964250284060) (lf 97863783038996) (lf 10182836931262867980292)) (node (lf 93694038668630720082395158) (lf 9298239956233342550032) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 794719) (lf 1080963973644025910) (lf 794719) (lf 794719)) (node (lf 140754468946164) (lf 1044940128319766570) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 270351) (lf 112162401181750) (lf 9002812838871671652388) (lf 270351)) (node (lf 68723839311925) (lf 1080976071224852508) (lf 68723839311925) (lf 68723839311925)) (node (lf 15503777959) (lf 13691846752) (lf 15503777959) (lf 15503777959)) (node (lf 3244301) (lf 1004423677276291154) (lf 3244301) (lf 3244301)))) (node (node (node (lf 2617368583) (lf 3162439) (lf 1044909887320457224) (lf 2617368583)) (node (lf 57728185999397) (lf 119859854442586) (lf 9002839863767970807850) (lf 57728185999397)) (node (lf 13758972044) (lf 1135043453861691432) (lf 13758972044) (lf 13758972044)) (node (lf 16443662547) (lf 860280996711710732) (lf 16443662547) (lf 16443662547))) (node (node (lf 7526974222789667537028) (lf 3375485) (lf 891789697939456012) (lf 7526974222789667537028)) (node (lf 133603213631667) (lf 7896026197850478526480) (lf 134148203937852) (lf 133603213631667)) (node (lf 999917328870719638) (lf 963882482523619380) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 113643749955258445145505848) (lf 945860936114782244) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 12416376969) (lf 1135014318951071772) (lf 7248248852) (lf 12416376969)) (node (lf 35737953558581) (lf 783712103512260636) (lf 35737953558581) (lf 35737953558581)) (node (lf 876647) (lf 109963645812794) (lf 876647) (lf 876647)) (node (lf 2105591) (lf 105015306715186) (lf 2105591) (lf 2105591))) (node (node (lf 1269903) (lf 963872585778118714) (lf 1098968476816998436) (lf 1269903)) (node (lf 11806492703664705601568) (lf 9298275991627431346204) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 136905372803273) (lf 1117012567778066522) (lf 136905372803273) (lf 136905372803273)) (node (lf 3391773) (lf 122610311331932) (lf 3391773) (lf 3391773)))) (node (node (node (lf 22541129293829) (lf 3490135) (lf 801717702841499660) (lf 22541129293829)) (node (lf 12550758539) (lf 702640709391581200) (lf 97862440943666) (lf 12550758539)) (node (lf 999912930287337614) (lf 963880283097710638) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 13724936103172250566708) (lf 1099000914021089292) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 13892706439) (lf 89619861667856) (lf 90163980304404) (lf 13892706439)) (node (lf 29140480991253) (lf 864770299735310352) (lf 120953527566424) (lf 29140480991253)) (node (lf 104576584825607806998102042) (lf 1135006070466150452) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 8389615731) (lf 860280998456541222) (lf 8389615731) (lf 8389615731))) (node (node (lf 10537361547) (lf 136350381572136) (lf 134148203937812) (lf 10537361547)) (node (lf 12953526453) (lf 8855256896282189807644) (lf 12953526453) (lf 12953526453)) (node (lf 1990819) (lf 9298276008120105762874) (lf 1990819) (lf 1990819)) (node (lf 8658067577) (lf 1098983324787834936) (lf 8658067577) (lf 8658067577))) (node (node (lf 1319069) (lf 981890282822516800) (lf 1044925280752042020) (lf 1319069)) (node (lf 56630687883271) (lf 112162400288808) (lf 56630687883271) (lf 56630687883271)) (node (lf 16040943819) (lf 119860458422362) (lf 16040943819) (lf 16040943819)) (node (lf 3424553) (lf 630578721870413832) (lf 3424553) (lf 3424553))))) (node (node (node (node (lf 1138823) (lf 3408183) (lf 8560027915313891016712) (lf 1138823)) (node (lf 12148056197) (lf 136352865214584) (lf 8560118003799113007142) (lf 12148056197)) (node (lf 127556839325832) (lf 13691846696) (lf 127556839325832) (lf 127556839325832)) (node (lf 16175194319) (lf 1117024657037197408) (lf 16175194319) (lf 16175194319))) (node (node (lf 13624254603) (lf 3539303) (lf 747674509863337996) (lf 13624254603)) (node (lf 11745419407) (lf 927820693310341136) (lf 1098979471933276216) (lf 11745419407)) (node (lf 14698602707) (lf 918834391621746740) (lf 14698602707) (lf 14698602707)) (node (lf 8121147479) (lf 12818513940) (lf 8121147479) (lf 8121147479))) (node (node (lf 5570453523) (lf 1116999919636250640) (lf 93462515236884) (lf 5570453523)) (node (lf 101167217918116) (lf 9150512881256066826256) (lf 101167217918116) (lf 101167217918116)) (node (lf 14832853197) (lf 1117002670965456950) (lf 14832853197) (lf 14832853197)) (node (lf 68727732084829) (lf 1099000915765919782) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 85837127663780156267462668) (lf 112163273736244) (lf 7453250307880231714852) (lf 85837127663780156267462668)) (node (lf 855786745484361882) (lf 112163609083932) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 7047274535) (lf 981890278326222912) (lf 7047274535) (lf 7047274535)) (node (lf 3227907) (lf 122608834936902) (lf 3227907) (lf 3227907)))) (node (node (node (lf 2483134469) (lf 3408193) (lf 765686710691774472) (lf 2483134469)) (node (lf 127005338427527) (lf 1080977171206242382) (lf 8560280133385698639910) (lf 127005338427527)) (node (lf 129207314800843) (lf 1135020364117164072) (lf 129207314800843) (lf 129207314800843)) (node (lf 140753663541480) (lf 1004423672310235144) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 9731940491) (lf 3277173) (lf 828739301277106188) (lf 9731940491)) (node (lf 63225878454323) (lf 918833289694183440) (lf 1044943972181000252) (lf 63225878454323)) (node (lf 65426915254355) (lf 864790090944610356) (lf 65426915254355) (lf 65426915254355)) (node (lf 2039929) (lf 1004396186398179364) (lf 2039929) (lf 2039929))) (node (node (lf 3691175943) (lf 927831143905607708) (lf 909828284765110292) (lf 3691175943)) (node (lf 101717107957927) (lf 864776894657396764) (lf 101717107957927) (lf 101717107957927)) (node (lf 1827035) (lf 9298276005921082507318) (lf 1827035) (lf 1827035)) (node (lf 140754468896988) (lf 860288695843356722) (lf 140754468896988) (lf 140754468896988))) (node (node (lf 221199) (lf 107214598307894) (lf 7748461263454904713252) (lf 221199)) (node (lf 532543) (lf 927827291588378652) (lf 532543) (lf 532543)) (node (lf 62129454227497) (lf 963883583377424462) (lf 62129454227497) (lf 62129454227497)) (node (lf 3375377) (lf 1099000918718709842) (lf 3375377) (lf 3375377)))) (node (node (node (lf 9597689991) (lf 3293511) (lf 909801897425715208) (lf 9597689991)) (node (lf 10920940896786378440712) (lf 131952334995552) (lf 1044928579018129450) (lf 10920940896786378440712)) (node (lf 1695823) (lf 9297969756748374245422) (lf 1695823) (lf 1695823)) (node (lf 16846315731) (lf 76970042294284) (lf 16846315731) (lf 16846315731))) (node (node (lf 3154239499) (lf 3539325) (lf 945832894810177548) (lf 3154239499)) (node (lf 8929061901273753084066) (lf 9150404794865009737744) (lf 127550597431356) (lf 8929061901273753084066)) (node (lf 66526963769431) (lf 1135019268364009524) (lf 66526963769431) (lf 66526963769431)) (node (lf 136905775456441) (lf 122606553071652) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 12349341846) (lf 13423370280) (lf 108858899480596) (lf 12349341846)) (node (lf 66524816023607) (lf 7084360458003596869660) (lf 66524816023607) (lf 66524816023607)) (node (lf 1892581) (lf 1080976073238118458) (lf 1892581) (lf 1892581)) (node (lf 2056439) (lf 122607895019576) (lf 2056439) (lf 2056439))) (node (node (lf 1564823) (lf 107214866743354) (lf 909817290588504100) (lf 1564823)) (node (lf 17248559265) (lf 819754091852234792) (lf 17248559265) (lf 17248559265)) (node (lf 1117020816129425608) (lf 138551887888480) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3408159) (lf 127558314983528) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1188972292462395396) (lf 3391835) (lf 945832893064839180) (lf 1188972292462395396)) (node (lf 8633913991695749628042) (lf 7084252365015470014480) (lf 1098976173398392882) (lf 8633913991695749628042)) (node (lf 7584096335) (lf 1135017068938100782) (lf 7584096335) (lf 7584096335)) (node (lf 16980549875) (lf 105014500835348) (lf 16980549875) (lf 16980549875))) (node (node (lf 1140973581) (lf 819744752043212816) (lf 90165859352596) (lf 1140973581)) (node (lf 33538930286613) (lf 112163608985616) (lf 33538930286613) (lf 33538930286613)) (node (lf 138003542139083) (lf 918836590779252790) (lf 138003542139083) (lf 138003542139083)) (node (lf 8255332443) (lf 1004400584578973734) (lf 8255332443) (lf 8255332443))) (node (node (lf 14698111123) (lf 878307492130979886) (lf 127550597431316) (lf 14698111123)) (node (lf 1116998273120780468) (lf 900822190524940316) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 7315726437) (lf 109964048465984) (lf 7315726437) (lf 7315726437)) (node (lf 8658034801) (lf 14965997628) (lf 8658034801) (lf 8658034801))) (node (node (lf 1335331) (lf 1080969474624847936) (lf 765703200144965670) (lf 1335331)) (node (lf 118211393167559) (lf 1135007169977434152) (lf 118211393167559) (lf 118211393167559)) (node (lf 15772246187) (lf 138552156323936) (lf 15772246187) (lf 15772246187)) (node (lf 3244331) (lf 801715503818244104) (lf 3244331) (lf 3244331)))))) (node (node (node (node (node (lf 155653) (lf 3457327) (lf 74774038609928) (lf 155653)) (node (lf 1351843) (lf 1135014321366990912) (lf 6789203551122010554406) (lf 1351843)) (node (lf 127008023109831) (lf 102261024309288) (lf 127008023109831) (lf 127008023109831)) (node (lf 1639378441600868458) (lf 1117005965339394126) (lf 1639378441600868458) (lf 1639378441600868458))) (node (node (lf 13490004101) (lf 3277149) (lf 6125057699778824273932) (lf 13490004101)) (node (lf 11409850508) (lf 702640713149677584) (lf 8560280139982768406578) (lf 11409850508)) (node (lf 184725470298128) (lf 8855364992568851546158) (lf 184725470298128) (lf 184725470298128)) (node (lf 139104933028021) (lf 122607492284436) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 9731956873) (lf 112161125957648) (lf 801731996492808212) (lf 9731956873)) (node (lf 33538661720085) (lf 1080973871396290576) (lf 33538661720085) (lf 33538661720085)) (node (lf 8191345281055680184474) (lf 900825490804703286) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16980599019) (lf 1004411579695415334) (lf 16980599019) (lf 16980599019))) (node (node (lf 1286173) (lf 95668451147822) (lf 6789149506826970382372) (lf 1286173)) (node (lf 67624059232299) (lf 9150422815860589019164) (lf 67624059232299) (lf 67624059232299)) (node (lf 893029) (lf 112163071721536) (lf 893029) (lf 893029)) (node (lf 8657838145) (lf 127558314950716) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 1335435) (lf 3359035) (lf 6789149491433807593480) (lf 1335435)) (node (lf 30239724216359) (lf 119860458971226) (lf 945847186716327974) (lf 30239724216359)) (node (lf 58829979639883) (lf 131954818023464) (lf 58829979639883) (lf 58829979639883)) (node (lf 16040911023) (lf 122610311200831) (lf 16040911023) (lf 16040911023))) (node (node (lf 13624500363) (lf 3391851) (lf 765688906493804556) (lf 13624500363)) (node (lf 1433745) (lf 1116971880478474256) (lf 945857082723811384) (lf 1433745)) (node (lf 16309182611) (lf 900822192135553076) (lf 16309182611) (lf 16309182611)) (node (lf 7986667575) (lf 7248273428) (lf 7986667575) (lf 7986667575))) (node (node (lf 14161436819) (lf 810737553593761820) (lf 828760191729549332) (lf 14161436819)) (node (lf 134152768102564) (lf 981863890047156240) (lf 134152768102564) (lf 134152768102564)) (node (lf 139103053766813) (lf 1117004869988712502) (lf 139103053766813) (lf 139103053766813)) (node (lf 68726792364093) (lf 105014769451050) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 990879889489084556) (lf 1116991674574110772) (lf 801730897652367396) (lf 990879889489084556)) (node (lf 35738222026805) (lf 1080973872201596956) (lf 35738222026805) (lf 35738222026805)) (node (lf 16577798375) (lf 1135012667535917120) (lf 16577798375) (lf 16577798375)) (node (lf 3178761) (lf 1004423676739420234) (lf 3178761) (lf 3178761)))) (node (node (node (lf 9463472261) (lf 3547567) (lf 9002812823478508863496) (lf 9463472261)) (node (lf 31338833174565) (lf 981902379597906006) (lf 801734196187250730) (lf 31338833174565)) (node (lf 8043708269824413548682) (lf 1080983764853276712) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7852679219) (lf 1099000913752653832) (lf 7852679219) (lf 7852679219))) (node (node (lf 10537279629) (lf 3424633) (lf 891789696731414540) (lf 10537279629)) (node (lf 102816619602099) (lf 8855247882485865283600) (lf 990902974870536252) (lf 102816619602099)) (node (lf 103367511432038939215151174) (lf 927851486481334324) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 66528305946681) (lf 105014366797860) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 1499287) (lf 89620667432988) (lf 101162317971476) (lf 1499287)) (node (lf 100617327796375) (lf 85768349745180) (lf 100617327796375) (lf 100617327796375)) (node (lf 6510321697) (lf 8043645209526441345082) (lf 6510321697) (lf 6510321697)) (node (lf 1007735) (lf 1004418177570586674) (lf 1007735) (lf 1007735))) (node (node (lf 86441664369572614215221262) (lf 864793393975787578) (lf 891802890870947876) (lf 86441664369572614215221262)) (node (lf 1564859) (lf 8855419025868775440412) (lf 1564859) (lf 1564859)) (node (lf 13282196222757368004648) (lf 1135020369217814606) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3178773) (lf 12818677848) (lf 3178773) (lf 3178773)))) (node (node (node (lf 13355835527) (lf 3211601) (lf 990866692060708872) (lf 13355835527)) (node (lf 10994736881380318601250) (lf 138551552344160) (lf 1098971775352274986) (lf 10994736881380318601250)) (node (lf 61028197556295) (lf 837765194645454894) (lf 61028197556295) (lf 61028197556295)) (node (lf 68727597867123) (lf 1004418175020449804) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 9731956875) (lf 3473791) (lf 990868891083964428) (lf 9731956875)) (node (lf 33538930286643) (lf 837748701971038224) (lf 945866978328461386) (lf 33538930286643)) (node (lf 1794139) (lf 8855401024664405458996) (lf 1794139) (lf 1794139)) (node (lf 1153058410315284712) (lf 1044925280483532836) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 1946378259) (lf 119857706909736) (lf 1098989367538040852) (lf 1946378259)) (node (lf 66524816023593) (lf 8855247889082935050268) (lf 66524816023593) (lf 66524816023593)) (node (lf 1925351) (lf 9298086856935755857978) (lf 1925351) (lf 1925351)) (node (lf 2023647) (lf 945860937456959544) (lf 2023647) (lf 2023647))) (node (node (lf 1318945) (lf 109964250579008) (lf 8560235096289913225252) (lf 1318945)) (node (lf 2654308) (lf 927840484519739432) (lf 2654308) (lf 2654308)) (node (lf 8255283307) (lf 981897982155374670) (lf 8255283307) (lf 8255283307)) (node (lf 3195173) (lf 630578715964833800) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 155659) (lf 3227955) (lf 6567779555349635563528) (lf 155659)) (node (lf 1351717) (lf 117661166649379) (lf 8117369124431514189862) (lf 1351717)) (node (lf 7896134315035445444742) (lf 109964048203816) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7584211023) (lf 981902372954128470) (lf 7584211023) (lf 7584211023))) (node (node (lf 2885787659) (lf 3440993) (lf 7748371178268217606156) (lf 2885787659)) (node (lf 11142112669538808283150) (lf 783705503087001616) (lf 891813885987225656) (lf 11142112669538808283150)) (node (lf 50033618214931) (lf 1135002771931267118) (lf 50033618214931) (lf 50033618214931)) (node (lf 16980549861) (lf 12818284564) (lf 16980549861) (lf 16980549861))) (node (node (lf 1204243) (lf 963877532305375248) (lf 91265370996756) (lf 1204243)) (node (lf 93091568025198314593337380) (lf 963882480107700240) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1810525) (lf 8855301946572114755638) (lf 1810525) (lf 1810525)) (node (lf 16846315707) (lf 122606687289382) (lf 16846315707) (lf 16846315707))) (node (node (lf 51129237020685) (lf 1116999921649516590) (lf 747687704002871332) (lf 51129237020685)) (node (lf 94905178124558541550665770) (lf 7600923335263932383260) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 827429) (lf 7896134310629814681664) (lf 827429) (lf 827429)) (node (lf 17249018097) (lf 134153237332028) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 7158066364012550996100) (lf 3506491) (lf 8560036922513145774088) (lf 7158066364012550996100)) (node (lf 56628003266567) (lf 131955087138928) (lf 91266713354278) (lf 56628003266567)) (node (lf 1486246156383641610) (lf 13690994728) (lf 1486246156383641610) (lf 1486246156383641610)) (node (lf 62129856946281) (lf 1004400582565707784) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 15944059559941) (lf 3309933) (lf 801717703512834060) (lf 15944059559941)) (node (lf 1974465) (lf 918829991159250960) (lf 1098979471933505592) (lf 1974465)) (node (lf 1802450) (lf 8855274923874838855732) (lf 1802450) (lf 1802450)) (node (lf 16712130743) (lf 134148203733012) (lf 16712130743) (lf 16712130743))) (node (node (lf 1243008891726479364) (lf 864780749122306076) (lf 945853783786012692) (lf 1243008891726479364)) (node (lf 30239992635415) (lf 1116971880478933008) (lf 30239992635415) (lf 30239992635415)) (node (lf 139103053652125) (lf 9150512902146787754038) (lf 139103053652125) (lf 139103053652125)) (node (lf 139105067245789) (lf 105014769680426) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 120957017759884) (lf 837769597188259894) (lf 8117369123332002562084) (lf 120957017759884)) (node (lf 68723570860085) (lf 963882480913006620) (lf 68723570860085) (lf 68723570860085)) (node (lf 16040911015) (lf 113263389507662) (lf 16040911015) (lf 16040911015)) (node (lf 3293449) (lf 1099000918181838922) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1105927) (lf 3260741) (lf 891787497708158984) (lf 1105927)) (node (lf 57728185999399) (lf 1117010368419266646) (lf 7453313361573549899818) (lf 57728185999399)) (node (lf 121509793849485) (lf 138546787385384) (lf 121509793849485) (lf 121509793849485)) (node (lf 111830139851395719213236274) (lf 738667311078342668) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 112710479093893) (lf 3539321) (lf 1044912086343712780) (lf 112710479093893)) (node (lf 133603213615283) (lf 900819990696345616) (lf 120952453791804) (lf 133603213615283)) (node (lf 135804116164807) (lf 1080973873812209716) (lf 135804116164807) (lf 135804116164807)) (node (lf 113643749955258445950943288) (lf 909832139095752740) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 12282159239) (lf 1116982328255512604) (lf 115454224334868) (lf 12282159239)) (node (lf 9076653869361651826838) (lf 900815593455075356) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 876645) (lf 9298023806540972556346) (lf 876645) (lf 876645)) (node (lf 974959) (lf 1004423675128807474) (lf 974959) (lf 974959))) (node (node (lf 1564833) (lf 112162669617210) (lf 990882084149493796) (lf 1564833)) (node (lf 11806208975238779568160) (lf 1134992876326617116) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 136905372803301) (lf 1135024767264325718) (lf 136905372803301) (lf 136905372803301)) (node (lf 3326229) (lf 134148203995224) (lf 3326229) (lf 3326229)))) (node (node (node (lf 7305658333200028598407) (lf 3293523) (lf 738667307118788620) (lf 7305658333200028598407)) (node (lf 12550791339) (lf 1135039060579942512) (lf 8560118010396182773810) (lf 12550791339)) (node (lf 131405532717199) (lf 864786792409727022) (lf 131405532717199) (lf 131405532717199)) (node (lf 13724936103172250681396) (lf 1044957718492545036) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 11745222795) (lf 13087014947) (lf 765702099425329172) (lf 11745222795)) (node (lf 33538661834789) (lf 7600923328666862616592) (lf 115455969394770) (lf 33538661834789)) (node (lf 104575551798932480008470554) (lf 9150566944242804670516) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 1153058410315186360) (lf 122606553235492) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 3959644179) (lf 131948911853603) (lf 120952453791764) (lf 3959644179)) (node (lf 12953526455) (lf 7084369465202851627036) (lf 12953526455) (lf 12953526455)) (node (lf 1990891) (lf 1080966172667281466) (lf 1990891) (lf 1990891)) (node (lf 1827007) (lf 1044940129259290680) (lf 1827007) (lf 1827007))) (node (node (lf 4362346513) (lf 927848738507571264) (lf 1098968476817227812) (lf 4362346513)) (node (lf 21744091140) (lf 837769590141796392) (lf 21744091140) (lf 21744091140)) (node (lf 8255266891) (lf 1135020369486250062) (lf 8255266891) (lf 8255266891)) (node (lf 3326245) (lf 630578718649188360) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1204357) (lf 3375413) (lf 7748371176069194350600) (lf 1204357)) (node (lf 10773348921001831055364) (lf 13423370336) (lf 828753594928267302) (lf 10773348921001831055364)) (node (lf 128106595147913) (lf 1080969471201902632) (lf 128106595147913) (lf 128106595147913)) (node (lf 7449731119) (lf 1080983764853325914) (lf 7449731119) (lf 7449731119))) (node (node (lf 9597722763) (lf 3162467) (lf 6789149493632830849036) (lf 9597722763)) (node (lf 11745452199) (lf 864770297587630096) (lf 990893079265771576) (lf 11745452199)) (node (lf 1522266157846519826) (lf 6863008549512073887796) (lf 1522266157846519826) (lf 1522266157846519826)) (node (lf 9298276040563618513076) (lf 122609103093780) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 5570207763) (lf 107212048171024) (lf 1098969576328445972) (lf 5570207763)) (node (lf 134702591025331) (lf 1117004867438575632) (lf 134702591025331) (lf 134702591025331)) (node (lf 68725987057693) (lf 981894682144096310) (lf 68725987057693) (lf 68725987057693)) (node (lf 9298289549712696230074) (lf 105014501408806) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 85837127537679366701088780) (lf 864790095440904244) (lf 9002758795676143108132) (lf 85837127537679366701088780)) (node (lf 138001260109995) (lf 8855301932278463594524) (lf 138001260109995) (lf 138001260109995)) (node (lf 134155989721252) (lf 9298086860234290741312) (lf 134155989721252) (lf 134155989721252)) (node (lf 3162371) (lf 122608834773062) (lf 3162371) (lf 3162371)))) (node (node (node (lf 2483101701) (lf 3326269) (lf 765686707470549000) (lf 2483101701)) (node (lf 88859811120685952352403462) (lf 963883583041880142) (lf 990883183661350950) (lf 88859811120685952352403462)) (node (lf 113813212455051) (lf 113256140750888) (lf 113813212455051) (lf 113813212455051)) (node (lf 8657969261) (lf 122604673794056) (lf 8657969261) (lf 8657969261))) (node (node (lf 1206980094371930122) (lf 3391859) (lf 8560090967907697573900) (lf 1206980094371930122)) (node (lf 1466419) (lf 6715425569931664982032) (lf 909835981346619452) (lf 1466419)) (node (lf 1999068) (lf 918839889179967540) (lf 1999068) (lf 1999068)) (node (lf 16577781943) (lf 860278799299035172) (lf 16577781943) (lf 16577781943))) (node (node (lf 1243022086335799300) (lf 112160655302684) (lf 1098976173398310932) (lf 1243022086335799300)) (node (lf 93696104730989123407855654) (lf 810733698323644444) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 778331) (lf 1116992771199860790) (lf 778331) (lf 778331)) (node (lf 1153060609606975708) (lf 1044957720505810986) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 516129) (lf 112163273752630) (lf 828752495416639524) (lf 516129)) (node (lf 68723839311901) (lf 1117004868243882012) (lf 68723839311901) (lf 68723839311901)) (node (lf 9076870068535266164902) (lf 131955087179888) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3260685) (lf 1044957723190165586) (lf 3260685) (lf 3260685)))) (node (node (node (lf 2617434119) (lf 3211591) (lf 74774038937608) (lf 2617434119)) (node (lf 57727112224777) (lf 1080983770423492698) (lf 909820588183748650) (lf 57727112224777)) (node (lf 120960038027404) (lf 6862999539014284247086) (lf 120960038027404) (lf 120960038027404)) (node (lf 16443662515) (lf 860285394758287372) (lf 16443662515) (lf 16443662515))) (node (node (lf 1171471) (lf 3391869) (lf 909804096448970764) (lf 1171471)) (node (lf 133602945163411) (lf 8043600150440423374864) (lf 1044956066809086012) (lf 133602945163411)) (node (lf 1108007568553951382) (lf 112162266415156) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 113643749955257345633878072) (lf 945846088077295652) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 12416458889) (lf 98966985670696) (lf 134148203708436) (lf 12416458889)) (node (lf 31339772813353) (lf 8855220867485170778140) (lf 31339772813353) (lf 31339772813353)) (node (lf 942183) (lf 1080973874214862906) (lf 942183) (lf 942183)) (node (lf 2105583) (lf 122607492759602) (lf 2105583) (lf 2105583))) (node (node (lf 1564827) (lf 963877535123947578) (lf 891802892078989348) (lf 1564827)) (node (lf 11806492703664705568800) (lf 112161863352360) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 9150666052579048063176) (lf 1135026966287581274) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3490077) (lf 1099000919389798492) (lf 3490077) (lf 3490077)))) (node (node (node (lf 9740061023700435124228) (lf 3211609) (lf 828739301008375820) (lf 9740061023700435124228)) (node (lf 15772115115) (lf 6420169578360718196752) (lf 990889780730888242) (lf 15772115115)) (node (lf 1071978770998050958) (lf 109962840506414) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 139104933028083) (lf 105014366601236) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 13892968591) (lf 783715955024183312) (lf 891802890870751252) (lf 13892968591)) (node (lf 64324987412517) (lf 8855301925681393827856) (lf 127550597431384) (lf 64324987412517)) (node (lf 121510733439179) (lf 9150666023434607001652) (lf 121510733439179) (lf 121510733439179)) (node (lf 8389615723) (lf 1004396186532397094) (lf 8389615723) (lf 8389615723))) (node (node (lf 12550643867) (lf 138549404860456) (lf 1044956066809085972) (lf 12550643867)) (node (lf 136902151184565) (lf 9150404801462079504412) (lf 136902151184565) (lf 136902151184565)) (node (lf 1597603) (lf 112163609378880) (lf 1597603) (lf 1597603)) (node (lf 8658067569) (lf 122608834625596) (lf 8658067569) (lf 8658067569))) (node (node (lf 12953329821) (lf 981891934036115520) (lf 9003056033251550101540) (lf 12953329821)) (node (lf 1468229559387799623) (lf 100062001020968) (lf 1468229559387799623) (lf 1468229559387799623)) (node (lf 16040943787) (lf 1135026966556016730) (lf 16040943787) (lf 16040943787)) (node (lf 3457321) (lf 9002641686692668473352) (lf 3457321) (lf 3457321))))) (node (node (node (node (lf 1204359) (lf 3424567) (lf 738665112927502344) (lf 1204359)) (node (lf 15369412773) (lf 113263389204558) (lf 828753598149492774) (lf 15369412773)) (node (lf 127556839325832) (lf 113263120072744) (lf 127556839325832) (lf 127556839325832)) (node (lf 16175194287) (lf 1135039055815114848) (lf 16175194287) (lf 16175194287))) (node (node (lf 11476787339) (lf 3178857) (lf 8117315066942334484492) (lf 11476787339)) (node (lf 16040452263) (lf 963849490866176016) (lf 891813887195267128) (lf 16040452263)) (node (lf 16309215443) (lf 819754094670823476) (lf 16309215443) (lf 16309215443)) (node (lf 8121147447) (lf 14965997588) (lf 8121147447) (lf 8121147447))) (node (node (lf 12013723795) (lf 1134996725959720976) (lf 93464394285076) (lf 12013723795)) (node (lf 1098979476296319140) (lf 9298086833846011674640) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 16980353243) (lf 1135017069474971702) (lf 16980353243) (lf 16980353243)) (node (lf 70926889558077) (lf 860285396771553322) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 85837127663781805736230924) (lf 98966986031156) (lf 765702102512386084) (lf 85837127663781805736230924)) (node (lf 1126004372998078634) (lf 927851484870721564) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 7986798631) (lf 8855419045659984740416) (lf 7986798631) (lf 7986798631)) (node (lf 3252619) (lf 1099000917913403462) (lf 3252619) (lf 3252619)))) (node (node (node (lf 106501) (lf 3440961) (lf 801715504489578504) (lf 106501)) (node (lf 819750800901554310) (lf 1080977173353726030) (lf 990883184735125542) (lf 819750800901554310)) (node (lf 120410416439435) (lf 117654187327528) (lf 120410416439435) (lf 120410416439435)) (node (lf 1990771) (lf 1044940126038065160) (lf 1990771) (lf 1990771))) (node (node (lf 10537246859) (lf 3309941) (lf 7748461250260765179916) (lf 10537246859)) (node (lf 32439284424723) (lf 7600869285471334072336) (lf 108858899480636) (lf 32439284424723)) (node (lf 48934106587159) (lf 8855301945472603127860) (lf 48934106587159) (lf 48934106587159)) (node (lf 66528440393817) (lf 860285396368900132) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 5838921751) (lf 963859940924637212) (lf 945857082320945172) (lf 5838921751)) (node (lf 101717107957911) (lf 109961632088092) (lf 101717107957911) (lf 101717107957911)) (node (lf 1827031) (lf 900825491073138746) (lf 1827031) (lf 1827031)) (node (lf 1056891) (lf 105015306321970) (lf 1056891) (lf 1056891))) (node (node (lf 778267) (lf 1080963977066709046) (lf 828752497295687716) (lf 778267)) (node (lf 516155) (lf 8855364982673246896156) (lf 516155) (lf 516155)) (node (lf 66527500738601) (lf 981897981886939214) (lf 66527500738601) (lf 66527500738601)) (node (lf 3408145) (lf 122610311200856) (lf 3408145) (lf 3408145)))) (node (node (node (lf 10134560903) (lf 3162443) (lf 945830694444744712) (lf 10134560903)) (node (lf 10920940896786378424328) (lf 131954482479200) (lf 93465736609834) (lf 10920940896786378424328)) (node (lf 5302214727) (lf 819750796135940142) (lf 5302214727) (lf 5302214727)) (node (lf 16846315699) (lf 105012756185100) (lf 16846315699) (lf 16846315699))) (node (node (lf 5301723147) (lf 3359103) (lf 990868890010189836) (lf 5301723147)) (node (lf 8929043885775664726162) (lf 7084387473004291375120) (lf 1099005860212703292) (lf 8929043885775664726162)) (node (lf 1549304248956297302) (lf 927840485727911988) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 141303956283625) (lf 990896932388569124) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 12349259912) (lf 13691543592) (lf 1098987168514752532) (lf 12349259912)) (node (lf 66524279136297) (lf 900818891990007836) (lf 66524279136297) (lf 66524279136297)) (node (lf 1925349) (lf 1117004870257147962) (lf 1925349) (lf 1925349)) (node (lf 2056431) (lf 891817741928415288) (lf 2056431) (lf 2056431))) (node (node (lf 1826967) (lf 1080966176089964602) (lf 8117477209723059650596) (lf 1826967)) (node (lf 1153027620231119008) (lf 837768490630152232) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1117024664621465800) (lf 1117024662405972080) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3473695) (lf 1099005865245966440) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1188972292932182020) (lf 3440987) (lf 76971719688204) (lf 1188972292932182020)) (node (lf 1400997) (lf 900805697044971536) (lf 909824987169898546) (lf 1400997)) (node (lf 6510206993) (lf 927853685101936686) (lf 6510206993) (lf 6510206993)) (node (lf 139104664576181) (lf 122606686879764) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1140957193) (lf 837759150552727568) (lf 990882084149297172) (lf 1140957193)) (node (lf 64325524332597) (lf 927851484065415184) (lf 64325524332597) (lf 64325524332597)) (node (lf 121510733373595) (lf 837769592691966006) (lf 121510733373595) (lf 121510733373595)) (node (lf 8255332411) (lf 860288695038050342) (lf 8255332411) (lf 8255332411))) (node (node (lf 12550627467) (lf 112161864310830) (lf 1099005860212703252) (lf 12550627467)) (node (lf 1531963) (lf 918836589034422300) (lf 1531963) (lf 1531963)) (node (lf 7852597349) (lf 1080973874617516096) (lf 7852597349) (lf 7852597349)) (node (lf 8658034785) (lf 122610311200828) (lf 8658034785) (lf 8658034785))) (node (node (lf 303139) (lf 1080971125838446656) (lf 7453250308979743342630) (lf 303139)) (node (lf 127007486189767) (lf 864793387331960872) (lf 127007486189767) (lf 127007486189767)) (node (lf 1126030764498567338) (lf 1117024662674407536) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3260715) (lf 828737101985120264) (lf 3260715) (lf 3260715)))))) (node (node (node (node (node (lf 286725) (lf 3506479) (lf 1098953083653881864) (lf 286725)) (node (lf 1368227) (lf 13691846819) (lf 801731997163995174) (lf 1368227)) (node (lf 118211393151111) (lf 1080966172666970152) (lf 118211393151111) (lf 118211393151111)) (node (lf 1639378441399517284) (lf 1135020364117311566) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 13490069641) (lf 3318163) (lf 6789140486433576091660) (lf 13490069641)) (node (lf 1433647) (lf 8855139796094808195088) (lf 1044932977333436466) (lf 1433647)) (node (lf 184725470445584) (lf 9298122879135705120814) (lf 184725470445584) (lf 184725470445584)) (node (lf 16712114405) (lf 101159298072596) (lf 16712114405) (lf 16712114405))) (node (node (lf 88520417976457) (lf 112163273441296) (lf 828753594659684372) (lf 88520417976457)) (node (lf 64325524299813) (lf 1117002668415320080) (lf 64325524299813) (lf 64325524299813)) (node (lf 9224371956933029675162) (lf 918839889314185270) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16980599003) (lf 1004413778718703654) (lf 16980599003) (lf 16980599003))) (node (node (lf 15944730714125) (lf 107214061436974) (lf 747687702123823140) (lf 15944730714125)) (node (lf 32439015923739) (lf 9297996768450533867548) (lf 32439015923739) (lf 32439015923739)) (node (lf 7315693605) (lf 1080976073640771648) (lf 7315693605) (lf 7315693605)) (node (lf 17249050873) (lf 12818677820) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 1597579) (lf 3391803) (lf 747672308961034248) (lf 1597579)) (node (lf 25841275035655) (lf 119860459233370) (lf 91265371176998) (lf 25841275035655)) (node (lf 50033081278475) (lf 136352864600104) (lf 50033081278475) (lf 50033081278475)) (node (lf 16040714415) (lf 105012487421960) (lf 16040714415) (lf 16040714415))) (node (node (lf 7453250302387237781643) (lf 3178861) (lf 765688909715030028) (lf 7453250302387237781643)) (node (lf 1974447) (lf 1134986279256391696) (lf 990893079266000952) (lf 1974447)) (node (lf 8929206034056095482002) (lf 918836590645035060) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16712130803) (lf 12818677780) (lf 16712130803) (lf 16712130803))) (node (node (lf 945853788618670227) (lf 878300893853155356) (lf 97860561813524) (lf 945853788618670227)) (node (lf 1499191) (lf 8855419019271705673744) (lf 1499191) (lf 1499191)) (node (lf 16980353229) (lf 7896134305132256542774) (lf 16980353229) (lf 16980353229)) (node (lf 114852675792889672658419772) (lf 122606955495466) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 120957017759898) (lf 1116999922052169780) (lf 7305712384087305895972) (lf 120957017759898)) (node (lf 35738222026781) (lf 1117002669220626460) (lf 35738222026781) (lf 35738222026781)) (node (lf 15638257863) (lf 9150666030031676768320) (lf 15638257863) (lf 15638257863)) (node (lf 3211529) (lf 1044946177043005514) (lf 3211529) (lf 3211529)))) (node (node (node (lf 11074084997) (lf 3178821) (lf 828737102253850632) (lf 11074084997)) (node (lf 22542605918217) (lf 117658683703382) (lf 801734199408476202) (lf 22542605918217)) (node (lf 8634004080183119200394) (lf 1117012562409111592) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7986896979) (lf 105012755857420) (lf 7986896979) (lf 7986896979))) (node (node (lf 112710479126669) (lf 3449251) (lf 909804095509331980) (lf 112710479126669)) (node (lf 100617462112403) (lf 9150395787665754980368) (lf 1044946171204288572) (lf 100617462112403)) (node (lf 103367511432038939215151126) (lf 963880283500363828) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 70926621024345) (lf 90166329311268) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 1761431) (lf 107212853477404) (lf 1098979471933243412) (lf 1761431)) (node (lf 7010591510958326464662) (lf 1080949679992406044) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8657838169) (lf 864793389479493690) (lf 8657838169) (lf 8657838169)) (node (lf 1007727) (lf 105015306551346) (lf 1007727) (lf 1007727))) (node (node (lf 1319067) (lf 878307492936286266) (lf 909817289648865316) (lf 1319067)) (node (lf 1564855) (lf 9150566931048665137180) (lf 1564855) (lf 1564855)) (node (lf 136905372803303) (lf 981902379933450326) (lf 136905372803303) (lf 136905372803303)) (node (lf 3227925) (lf 7248535640) (lf 3227925) (lf 3227925)))) (node (node (node (lf 11208417415) (lf 3342673) (lf 1044909887589253128) (lf 11208417415)) (node (lf 10994736874783047434250) (lf 1117024659922944112) (lf 828760191998033970) (lf 10994736874783047434250)) (node (lf 43435743043599) (lf 8855274920576303972398) (lf 43435743043599) (lf 43435743043599)) (node (lf 68727597867109) (lf 105012756414476) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 9731956871) (lf 3506559) (lf 9003056020057410568204) (lf 9731956871)) (node (lf 31339638579237) (lf 9297996761853464100880) (lf 1044946171204403274) (lf 31339638579237)) (node (lf 51133398278219) (lf 9150548929844295155764) (lf 51133398278219) (lf 51133398278219)) (node (lf 9445854497302812360888) (lf 1044957720103157796) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1946378251) (lf 6442778659) (lf 115454627168276) (lf 1946378251)) (node (lf 106115288719541) (lf 9150395794262824747036) (lf 106115288719541) (lf 106115288719541)) (node (lf 1990887) (lf 8855401027962940342330) (lf 1990887) (lf 1990887)) (node (lf 2023615) (lf 1004418177973239864) (lf 2023615) (lf 2023615))) (node (node (lf 2214830097) (lf 112163072270400) (lf 990882084149723172) (lf 2214830097)) (node (lf 2654212) (lf 98962489376808) (lf 2654212) (lf 2654212)) (node (lf 7315742795) (lf 113263388655694) (lf 7315742795) (lf 7315742795)) (node (lf 3227941) (lf 6051162634893771505672) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 9518673074317735018500) (lf 3277107) (lf 6789140484234552836104) (lf 9518673074317735018500)) (node (lf 29139809902597) (lf 117661167542358) (lf 8560090982201348735014) (lf 29139809902597)) (node (lf 8486430125394151096454) (lf 112163071459368) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7584210991) (lf 1080981565830070358) (lf 7584210991) (lf 7584210991))) (node (node (lf 5033271307) (lf 3490145) (lf 738667310608580620) (lf 5033271307)) (node (lf 11142328850567594852390) (lf 810727101253877776) (lf 909828284765143096) (lf 11142328850567594852390)) (node (lf 63227757748243) (lf 9150666020136072118318) (lf 63227757748243) (lf 63227757748243)) (node (lf 139104664461493) (lf 6375833620) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1543675923) (lf 981874338628845584) (lf 990883183660941332) (lf 1543675923)) (node (lf 93091568025198314593337364) (lf 981896878617214992) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 68725987057755) (lf 9150449851752004452406) (lf 68725987057755) (lf 68725987057755)) (node (lf 16846250203) (lf 1004423674323501094) (lf 16846250203) (lf 16846250203))) (node (node (lf 51131384569877) (lf 1135002774548742190) (lf 8117315080136474017828) (lf 51131384569877)) (node (lf 94905178124558541550665754) (lf 7896071240443822080028) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16443580645) (lf 927847082797678656) (lf 16443580645) (lf 16443580645)) (node (lf 17249018049) (lf 134155384815676) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 1089541) (lf 3522875) (lf 747672312182259720) (lf 1089541)) (node (lf 56628540137479) (lf 136353133650040) (lf 1098969576328626214) (lf 56628540137479)) (node (lf 1486246157188947978) (lf 131955086458920) (lf 1486246157188947978) (lf 1486246157188947978)) (node (lf 7584211053) (lf 860288693024784392) (lf 7584211053) (lf 7584211053))) (node (node (lf 9887580933094851559428) (lf 3342701) (lf 7748434228663000907788) (lf 9887580933094851559428)) (node (lf 1974417) (lf 8043564121643404345360) (lf 990893080339775544) (lf 1974417)) (node (lf 16376365266) (lf 9150422829054728552500) (lf 16376365266) (lf 16376365266)) (node (lf 16577880279) (lf 134153237331988) (lf 16577880279) (lf 16577880279))) (node (node (lf 1243022086335799314) (lf 878307490923020316) (lf 97862440861716) (lf 1243022086335799314)) (node (lf 65424633258023) (lf 1134986279256850448) (lf 65424633258023) (lf 65424633258023)) (node (lf 1135028616763637916) (lf 963870382258569270) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 141304224719069) (lf 122606955724842) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 270363) (lf 864791194952532022) (lf 8560090981101837107236) (lf 270363)) (node (lf 68723570860061) (lf 981896879422521372) (lf 68723570860061) (lf 68723570860061)) (node (lf 16577781959) (lf 117661436018774) (lf 16577781959) (lf 16577781959)) (node (lf 3326217) (lf 115461539430482) (lf 3326217) (lf 3326217)))) (node (node (node (lf 2617319431) (lf 3293509) (lf 74772696760328) (lf 2617319431)) (node (lf 57727112241161) (lf 1135024766928781398) (lf 828755795830571050) (lf 57727112241161)) (node (lf 14765629642) (lf 1117024657037197352) (lf 14765629642) (lf 14765629642)) (node (lf 16577896691) (lf 860278797688422412) (lf 16577896691) (lf 16577896691))) (node (node (lf 13758472325) (lf 3187075) (lf 76973062193164) (lf 13758472325)) (node (lf 133602810945683) (lf 918834389205827600) (lf 127550328864828) (lf 133602810945683)) (node (lf 118211661586583) (lf 1117002670831239220) (lf 118211661586583) (lf 118211661586583)) (node (lf 113643749955258445950812216) (lf 909817291058266148) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 14429642887) (lf 1116999920441557020) (lf 5906071572) (lf 14429642887)) (node (lf 9076653868811560468630) (lf 918829991964557340) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 942181) (lf 112163609329722) (lf 942181) (lf 942181)) (node (lf 115457138689183988937637950) (lf 1044940128856637490) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1826977) (lf 112163273785402) (lf 1044925280483246116) (lf 1826977)) (node (lf 11806492703664705601592) (lf 9150666010240467468316) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 132506789388489) (lf 119860189986906) (lf 132506789388489) (lf 132506789388489)) (node (lf 3326231) (lf 1044957723861254236) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1122313) (lf 3408215) (lf 747674506507747340) (lf 1122313)) (node (lf 11745452171) (lf 1135043456478969976) (lf 9002839868166017318962) (lf 11745452171)) (node (lf 131405532684431) (lf 112163609231406) (lf 131405532684431) (lf 131405532684431)) (node (lf 13724918087124272316468) (lf 105012756578316) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 13892706443) (lf 734172510832263184) (lf 801730896981164052) (lf 13892706443)) (node (lf 33538661834773) (lf 7896071233846752313360) (lf 1098993765584830546) (lf 33538661834773)) (node (lf 104576584825608357357961242) (lf 1080962874132398132) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1153058410180968632) (lf 1098983323445657636) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 6107389979) (lf 131952334995496) (lf 127550328864788) (lf 6107389979)) (node (lf 136902151184567) (lf 918834390011133980) (lf 136902151184567) (lf 136902151184567)) (node (lf 1925283) (lf 1135009369001033786) (lf 1925283) (lf 1925283)) (node (lf 9445859000902036996286) (lf 105015709368376) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 6509830161) (lf 963875884313002048) (lf 8560280132286187012132) (lf 6509830161)) (node (lf 1630279) (lf 864791188308672552) (lf 1630279) (lf 1630279)) (node (lf 7181262891) (lf 117661435166806) (lf 7181262891) (lf 7181262891)) (node (lf 3162407) (lf 630578720528236552) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1335429) (lf 3424565) (lf 738665111585325064) (lf 1335429)) (node (lf 88255274414891845003001860) (lf 131954818023459) (lf 7453313359374526644262) (lf 88255274414891845003001860)) (node (lf 15570903238) (lf 1116998268757737512) (lf 15570903238) (lf 15570903238)) (node (lf 16175194347) (lf 9150666044325327929434) (lf 16175194347) (lf 16175194347))) (node (node (lf 10403029131) (lf 3228003) (lf 747674507984289804) (lf 10403029131)) (node (lf 11745452175) (lf 109960826781712) (lf 1044936275599523896) (lf 11745452175)) (node (lf 1522279351986053138) (lf 7084369478396991160372) (lf 1522279351986053138) (lf 1522279351986053138)) (node (lf 2023543) (lf 115461539381268) (lf 2023543) (lf 2023543))) (node (node (lf 3422740499) (lf 1080953530431176720) (lf 801734195516096532) (lf 3422740499)) (node (lf 134702322573477) (lf 1135019265948090384) (lf 134702322573477) (lf 134702322573477)) (node (lf 1567320846489067610) (lf 109963377377334) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 2072701) (lf 122606687453222) (lf 2072701) (lf 2072701))) (node (node (lf 85837127663781805736280084) (lf 109964250480692) (lf 6789167521225479897124) (lf 85837127663781805736280084)) (node (lf 138001260109979) (lf 9150449837458353291292) (lf 138001260109979) (lf 138001260109979)) (node (lf 1892455) (lf 963875879816708160) (lf 1892455) (lf 1892455)) (node (lf 3187075) (lf 1004423676470984774) (lf 3187075) (lf 3187075)))) (node (node (node (lf 73733) (lf 3350935) (lf 765686709349597192) (lf 73733)) (node (lf 100617059360903) (lf 113260637192270) (lf 1044926379995103270) (lf 100617059360903)) (node (lf 129207314784459) (lf 1080977167783411752) (lf 129207314784459) (lf 129207314784459)) (node (lf 16175194345) (lf 1004411577682149384) (lf 16175194345) (lf 16175194345))) (node (node (lf 1206980094170578948) (lf 3424627) (lf 801717706734059532) (lf 1206980094170578948)) (node (lf 32439284441139) (lf 7084360451406527102992) (lf 945864778902454332) (lf 32439284441139)) (node (lf 1761367) (lf 7600923348458071916596) (lf 1761367) (lf 1761367)) (node (lf 16577650871) (lf 1004393987374891044) (lf 16577650871) (lf 16577650871))) (node (node (lf 1237015) (lf 112161126055964) (lf 101159096746004) (lf 1237015)) (node (lf 93696104730989123407855638) (lf 819740897712603164) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 778327) (lf 1135007169977778230) (lf 778327) (lf 778327)) (node (lf 140754468946140) (lf 1098983323848310826) (lf 140754468946140) (lf 140754468946140))) (node (node (lf 778273) (lf 981884785264377910) (lf 7305739405685070168100) (lf 778273)) (node (lf 68723570810909) (lf 1135019266753396764) (lf 68723570810909) (lf 68723570810909)) (node (lf 1908841) (lf 136353133691000) (lf 1908841) (lf 1908841)) (node (lf 3293453) (lf 122609640243282) (lf 3293453) (lf 3293453)))) (node (node (node (lf 4764917767) (lf 3227975) (lf 1098953083654209544) (lf 4764917767)) (node (lf 57728185999369) (lf 1117012567442522202) (lf 93464394432554) (lf 57728185999369)) (node (lf 120960038027404) (lf 810743596881182766) (lf 120960038027404) (lf 120960038027404)) (node (lf 16577880275) (lf 1004400582834143244) (lf 16577880275) (lf 16577880275))) (node (node (lf 3154255887) (lf 3416479) (lf 945832893468000268) (lf 3154255887)) (node (lf 133603213598867) (lf 819734303461523472) (lf 120953527566396) (lf 133603213598867)) (node (lf 1108007568553853078) (lf 1080976072835465268) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 136905775554793) (lf 1004418176631062564) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 101165808402568) (lf 102265520603176) (lf 108857557303316) (lf 101165808402568)) (node (lf 66524279136309) (lf 6715425576528734748700) (lf 66524279136309) (lf 66524279136309)) (node (lf 942187) (lf 1135017069743407162) (lf 942187) (lf 942187)) (node (lf 2105567) (lf 1098983324385181746) (lf 2105567) (lf 2105567))) (node (node (lf 1826971) (lf 981886984287633466) (lf 891802893421166628) (lf 1826971)) (node (lf 12953526433) (lf 95663954444328) (lf 12953526433) (lf 12953526433)) (node (lf 1117024664621465828) (lf 131954818023520) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3522845) (lf 127556167499880) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1188959098322862084) (lf 3277145) (lf 76969840640012) (lf 1188959098322862084)) (node (lf 15771984011) (lf 6641530507245635469328) (lf 1044932977064640562) (lf 15771984011)) (node (lf 1071978770998018190) (lf 1080973873409556526) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16712114419) (lf 90166329114644) (lf 16712114419) (lf 16712114419))) (node (node (lf 7600842263877932630150) (lf 878297594512916496) (lf 909817289648668692) (lf 7600842263877932630150)) (node (lf 64324987412501) (lf 9150449830861283524624) (lf 134148204101720) (lf 64324987412501)) (node (lf 138003542139091) (lf 9298239976024551850036) (lf 138003542139091) (lf 138003542139091)) (node (lf 8389615707) (lf 860285396503117862) (lf 8389615707) (lf 8389615707))) (node (node (lf 14698127515) (lf 837765199141748782) (lf 120953527566356) (lf 14698127515)) (node (lf 16711622837) (lf 9297978754052024352796) (lf 16711622837) (lf 16711622837)) (node (lf 8929278100447367282850) (lf 927851487286640704) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 8658067553) (lf 122609640030268) (lf 8658067553) (lf 8658067553))) (node (node (lf 1319057) (lf 105564055797824) (lf 1098968476817391652) (lf 1319057)) (node (lf 1468229558850871302) (lf 1080963973643681832) (lf 1468229558850871302) (lf 1468229558850871302)) (node (lf 16846250187) (lf 131955086458976) (lf 16846250187) (lf 16846250187)) (node (lf 3522857) (lf 738665108095533064) (lf 3522857) (lf 3522857))))) (node (node (node (node (lf 1335431) (lf 3473719) (lf 9002749773083725561864) (lf 1335431)) (node (lf 125906229436549) (lf 113263389466702) (lf 9002839861568947552294) (lf 125906229436549)) (node (lf 127556839325832) (lf 117661166649384) (lf 127556839325832) (lf 127556839325832)) (node (lf 16040943823) (lf 1135043453861691488) (lf 16040943823) (lf 16040943823))) (node (node (lf 13624270987) (lf 3211625) (lf 8560036924712169029644) (lf 13624270987)) (node (lf 96218744414351) (lf 981863889644093456) (lf 891813888537444408) (lf 96218744414351)) (node (lf 14430134419) (lf 8855256909476329340980) (lf 14430134419) (lf 14430134419)) (node (lf 7986896983) (lf 122610311200788) (lf 7986896983) (lf 7986896983))) (node (node (lf 14161207443) (lf 1135014318145765392) (lf 1044928579017981972) (lf 14161207443)) (node (lf 134152768102578) (lf 8043744265628499492880) (lf 134152768102578) (lf 134152768102578)) (node (lf 14832853149) (lf 927853685638807606) (lf 14832853149) (lf 14832853149)) (node (lf 68727329366109) (lf 1004400584847409194) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 121506572230797) (lf 107214464090164) (lf 8560054952304818077732) (lf 121506572230797)) (node (lf 1126004372998078618) (lf 963880281889751068) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 6912794663) (lf 9298140903429819285568) (lf 6912794663) (lf 6912794663)) (node (lf 3285391) (lf 1004418179181199434) (lf 3285391) (lf 3285391)))) (node (node (node (lf 2483200005) (lf 3473729) (lf 801715506368626696) (lf 2483200005)) (node (lf 1035927981531652258) (lf 1117005970372755534) (lf 1044926380263669798) (lf 1035927981531652258)) (node (lf 129206509461643) (lf 1080981565829988392) (lf 129206509461643) (lf 129206509461643)) (node (lf 7986913395) (lf 1044957718224109576) (lf 7986913395) (lf 7986913395))) (node (node (lf 112710479093899) (lf 3342709) (lf 828739303156154380) (lf 112710479093899)) (node (lf 63225878470707) (lf 7896017190651223769104) (lf 1098987168514752572) (lf 63225878470707)) (node (lf 65426915254343) (lf 9150449850652492824628) (lf 65426915254343) (lf 65426915254343)) (node (lf 66528440295513) (lf 1004400584444756004) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 10256777044238822162438) (lf 963877533110681628) (lf 101160975794196) (lf 10256777044238822162438)) (node (lf 135802102669491) (lf 112160655343644) (lf 135802102669491) (lf 135802102669491)) (node (lf 1827023) (lf 918839889582620730) (lf 1827023) (lf 1827023)) (node (lf 1056887) (lf 122607492366386) (lf 1056887) (lf 1056887))) (node (node (lf 188431) (lf 1116992774085738550) (lf 8560118002699601379364) (lf 188431)) (node (lf 516151) (lf 9298086840443081441308) (lf 516151) (lf 516151)) (node (lf 66528037642281) (lf 113263120220238) (lf 66528037642281) (lf 66528037642281)) (node (lf 3440913) (lf 127556167467096) (lf 3440913) (lf 3440913)))) (node (node (node (lf 11208302727) (lf 3195211) (lf 1044909887320686600) (lf 11208302727)) (node (lf 1400875) (lf 136350381572192) (lf 1098971775351881770) (lf 1400875)) (node (lf 7449731147) (lf 8855256906177794457646) (lf 7449731147) (lf 7449731147)) (node (lf 16309182643) (lf 122604942229516) (lf 16309182643) (lf 16309182643))) (node (node (lf 3154239495) (lf 3383707) (lf 1044912086343942156) (lf 3154239495)) (node (lf 8929061900174174208146) (lf 900822189719633936) (lf 134148204101692) (lf 8929061900174174208146)) (node (lf 189122443157590) (lf 8855364995867386429492) (lf 189122443157590) (lf 189122443157590)) (node (lf 141303956283577) (lf 990882084351082532) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 101165808402568) (lf 13691805736) (lf 111056580591636) (lf 101165808402568)) (node (lf 35737953542185) (lf 918833290499489820) (lf 35737953542185) (lf 35737953542185)) (node (lf 1990885) (lf 1135019268766662714) (lf 1990885) (lf 1990885)) (node (lf 2056415) (lf 1004411580903374904) (lf 2056415) (lf 2056415))) (node (node (lf 1564815) (lf 1116994973108994106) (lf 8560199067492894195748) (lf 1564815)) (node (lf 1630403) (lf 864790088797028392) (lf 1630403) (lf 1630403)) (node (lf 1117024664621449416) (lf 1135039060915486832) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3490079) (lf 1099005867393450088) (lf 3490079) (lf 3490079)))) (node (node (node (lf 9731907719) (lf 3473755) (lf 1044912086343385100) (lf 9731907719)) (node (lf 1400973) (lf 918820095554453520) (lf 1044932977064869938) (lf 1400973)) (node (lf 7583948817) (lf 112161863761966) (lf 7583948817) (lf 7583948817)) (node (lf 16443662517) (lf 105014769303572) (lf 16443662517) (lf 16443662517))) (node (node (lf 2214731789) (lf 864780748316999696) (lf 1044925280483049492) (lf 2214731789)) (node (lf 31339638464533) (lf 963880281084444688) (lf 31339638464533) (lf 31339638464533)) (node (lf 138003407855819) (lf 8855274924974350483510) (lf 138003407855819) (lf 138003407855819)) (node (lf 8255266907) (lf 1004403883113906214) (lf 8255266907) (lf 8255266907))) (node (node (lf 14698111115) (lf 112163273687086) (lf 134148204101652) (lf 14698111115)) (node (lf 33539064487979) (lf 7600896313666168111132) (lf 33539064487979) (lf 33539064487979)) (node (lf 860261) (lf 1117002671636545600) (lf 860261) (lf 860261)) (node (lf 8658034753) (lf 127550328660028) (lf 8658034753) (lf 8658034753))) (node (node (lf 319523) (lf 1116998271643877440) (lf 8117333095634495160358) (lf 319523)) (node (lf 113812943986823) (lf 109963645501480) (lf 113812943986823) (lf 113812943986823)) (node (lf 13429788193594314408036) (lf 963883576398102606) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3309867) (lf 74770817384456) (lf 3309867) (lf 3309867)))))))
set_option maxRecDepth 524288 in
private def p37312 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x511e337944587d6510e42788bca883044ca0e543f8f9622f2a1ec05f00d61072a1dc06b0b66104aa1cc20b0e121c0c17040f181e203b401654378ad200841205435878e1ab40a2834aa86714cc3c28548a60b05f49825431a85618eaa09c14728251f5e42287d6a81b07c4a06542f8e120e72a16c5a90bb5426e88692270316426aa15c6190c2e15daa14c3c7028a0d1aa13c1710059509644688c5918e2312a11d0531fe2062c80154218b52175aa0fc7530eb61cc2a0ec0410262506e9e183eaa8330f8c258541782e602f40d154158f121ccaa09c53d0d66100426b54118a7a2fe4a0286b309ad503e3c49375280615daa06c5330f0a15249c083d2a8170f842fd8576a81315a40108242873f0f141cf540783e607440d3540580be090aa01c5b10b5a1dbaa00c26d07390b0610182c0a7ff07cc0ab53fd8e120e7a6aecd89176a0e9c6ae53758f124dd29fdc78b07b94fe645087ad910e1eb29fbc1f702bd4fd60a2834ca7e7081c2d4823ea7e30f0c0fc83dca7df035c14943a1878a0e829f6c3c50e120e829f5c17503514fa63b986690e514f9e2bf85c4a7cb18943108576a7c712e427053e18402023413453df8afe0faa9eec5e9040202349da826926321ec29edc75b0ea21bb29ecc7750e514f5e0a384d4a61f17bc98793cea7ab00f49db53d3838e07440ac53d1878a194432a839ca79f08040498268a79b194c25653478b0a17a4100808d007a4d1a427c887109d4f2e2c98694a793045401f830b26624f1e99481308f97221c3e553c58c7218dc3b753c390a21f3641b87cca7831d743a885910c754efe2b285670e294ef62ae855f0e292fe62d98bf8a7771e2c39b53b98ef20f429dbc58507d14ed60469368a6bf160c9af53b3a6321f8a9d8c1610f894ebe9ca87870edd4eb61ef853f0a7a104a9d5c6db0dc61dba405c09304cd0586467880a82bb05740e48160a75304942534337877e0cda9d3c03707d201dc9d2c7a710914df61dd937ca74700dc1f453a186762fe216ac02d029a0b541a5539f813611129cec48108f62c2a9cdc8391003237c4005399839a077c085539791161f4e46b87d2837f1a740df53958e0a1c0c2bb53938be618a2120c20704814e4604d844697f3081c5fc538f8bee111c22180250e1615da9c6c58f0dc2175a9c5c7070a4a1cda9c4c16b09e14e1e3078225052511d629f80f508e94e1604d8448a7071c2c2508506a7032104447c891111d4dfe1df835926fb07c41ea41bf877e08943078293037e0ce29bdc14503f20db40af53798e0205bc1c75377878a1c449bac6170edd4dce29d83c50e261dba0d6c65f024a0b720d5c1ab038e06b29abc55926ae181a9adc2f7022604ca99fc581042d4cee2cf805907f11e9e46887a68f4715e499d92a90b22163c8de92ad00864d6c99d92a90fd61e8c4278591267d1bbe384876e8dd71bbc3a986eaa6e31e24398536fa6961f9a9b6c25504294dae38f8606a6d300c49b3c0fd01654d6e9ad92929153212c319879d8f3a22a4301536590a6211a9afc7210c0d4d76454879d10960f929abc8a7119e225299dd33b255a4d5c8de935f26b9084e0fe8212a6c707f401d8218a6c3179c301535f861644fa9aed35d0fd61e8c4279357267d4d769ab91bd008607f42bc8218a6b707f49acc30704314d5e99d92ad255618cc955857926ae42fc1409293249e1c842f4860111521e744259339227d4d5e01e83ed10961e7445486050e424a4a9aac5e90c054d4e3908604a6a307cc0ad534f87d2181c9a6c84b2697230445453498e4219c299dd3490b2646f402181fd0af2086489f830525251fe699d87f8a6931fac3d1884f0b264cfe8de8043267d1e7e3cf88bb0ce14d1e13487978ff21e5c9a2c84707d94d0e3f587a3109e0fb29a0c6b702a20d2a99fc57907d94cf601e83ec90bb217499dc8cf108d4ce62c4933780820fb299ac65d0e260b7a999c11502654cc62c5830b04314cbe35b815109a94cb60f581c50a921f6446f8888a65704cc994c7e90f9322c43e45327838a21ec46b87daa64b1b5c36e876ea647206446f88c2a63f0f8498f46098b520d0403382428c0b18242a68604a643179c303531f8bf60294223489d8e220e723f7c89d0fdd11d631384748e7714fc31384788e731ce43a8873aa63b000c988531b8a7e11d242dc88710b54c4e467885c90a71e5c4294007800e00141789312913b233c44e519b8bd2179c8cd5319919e1fe298bc7250c0d4c5642a885e913f051c0f1486b8f3e21aa3ccc799113d4c4e1bf86450585203e3cf880e90ab1e6442a53118bce10b2987c42d10c7218c3ff530d90ba233c45348638f46218a985c8cf0fdd203640687fb91821fea3e0c8b30f81053e0a5814f005905360a681490059343e0a1814100592fe6035824297df14ec218847487a70eec1e9435586aa0d841a9835f17f10d565f78d0f06aa305a5f7c35706c62fba984c1c903a206a2981c17302ee1122980c1cb03a606a210ac1fd04294bfe980930325fd4c1e856908905ea4342981d30323a60b9c93d53058eb21d4413983a0a6034c0417e82e505f246ca981c2eb0602469297fd2ff26034c04178830723454c068e182ed24dd4bfe8da926705ea4a6a97ecdb309022bea7f2d2fd1fca00c401a906c9fcb4bf47fb803b1fc94bf60198039007e3f9a97dc1f107a1) (ReplayFast.packedGroup 6 0x54060bb81a8a9ff07cc9e981a2a9fb05c40d354fb8ea61d6c39b54f98f7222baa7bc0d1035553d613d8284a9e71c2439b54f18d5e1dbaa77c70d073e53b632c876ea9d707d49f55303a60611e2a74c7110741539e24d85070eb61352a56c3b529594cc61d79330a9cb1d8c15054e382d2538637c8390913f14f444f54df8ef253761e9872b29b722d441d54d9a87610c407980ef0a0a128c01654d789364f5aa6ac0cd0349534e3f68850a9a309c42fe54cf829a0d32a66c7130a15532e24d850aa9931a9409e84c8a6631be40b483bd0a2a1ddc0f585331112222c41287d3116a0e441c7819703321cac3949331011a17a432281130c06229c98c81610fbe099c16086a30c262252a63c145069553163eb88daa98702a4a60c52708b152fe33d8730a97b108c2188ced0dee13ac39484890cc614a425554bb82de13c2a5cc42308624dac67654b7839607640ac54b580be0902a59c61d0c7552c62d48240a95f523c1e954ad8ef20f4aa55c1770a1152a62d98410a94f05ac28994a58dee13c2a51c527290152862188508a93f161ca2f936f0c0d52760f981a4a93710d40535499886211d2a4bc43103021c4c284549587f611caa49c3fb08ee1d8c26b54918f060f4aa47c7c3108152363c283d2a917011c11054898846115aa43d397033152160ae814506f5520e2c785daa903032422c547f8f2a211aa3ec04728a151eea088088a8f30abc56354778c2a0a4aa3ac5a9280951ce435884ca8e31bdc277546f826651b600680b6a8d707640af54698a921caca33c8b511154dd630d943b26ea4c6aa2dc84f0fb951462c88220a823016c02e81e2a81f003c3ee5401838a22629fac61b08ed4fbe2c49446a793143425a53b983e605629c7c0bf00594e2630d863aa6ff0fec26b537599da108c9b5c6f711814d6e3bb85150a914cfe092865f05bd4cc639485830e554cb6103940e85ab0f1c16a530f8a664cb297dc20728b523a6103941091cf0f1c9fa41bf86ba06fa472c0330261238e2c1936a91c30f14a2848df806e4f7a46ec70526e9235e049930e91ab0f049f748d187925002467c3bb2771231e0fe93c8901717bc40548c18a6a4e2245dc03f266122de0fe933e91671e149bf489187c24e3a443c04126b50f561dd83d485230f04148426584020992134c20104d109ae100826a84cf08041334339877e0ce2119c1ff046508c60ff8230846b07fc11a429387820a4a146c3c105190cd61df833486670efc199438d877a0e32147c3c1051d085e0fe8216843307f410c42c384060b0a440c3bb25f50f461dd83d0879f0eec1e743cd87760f32422c04107cd13b629a84ec89e314d427844eb8a6a13aa3e7c8450f9d210e4228842905f21144174823908a208a404c84510111fde42287f6838b22440e247d591221f5241bc89111011f0e44887c2827f20dc09f4835906e20d23f6c8370fd91ee641b87b88f5f20dc3d74813906e204a007c887001d1ede44387b690db221c4364805916620123fac8b30fe91936463864c902f231c40b4871918e21c23f0c8d70fc117c646b85f0916b235c46a487b91ae21ea413c8d7104d225646f88948f43237c3d0487991be21e2412c8df1049206646f8818916322c445d48859162221243bc8b110ed20c6458883090c3230443047b391821eca43ac8d110e9219646888648fbf233c3ef4795919e1e52434c8cf10d11d3e472874e914b23a43a7489b91c21d3a44cc8e70e9d225e471874e912b23743a7464d916e19323f0c8b50c9917c645285f08b43226c2d04559912e15623efc8950ab11f7644c8558838b1f7c0e247d98fba07123e7c7e103891e863ec81c4827f1f3c09f400f8f42003a3cdc79b001d1e563ca800ea8cb1164224535983fa160c9ac438f877a0e3a1c8c3bd072113ce29a84f289df14d427744c58a6e1312263c537098d132e29b84ca899314dc26445498a661522a19c1f1286550be1e2942ea7f70f0c9fd5405840e50129ebc53d27ad502e104940aa7fb0f149fe546386e64fc29d0c5b3274151863c2937ca79f17bc9e7539f87c24e7a9d4c65f27514e161f09384a8bf161c9b1533584164cd29bcc3bd26f14e461f09390a70714ec9c1489d878a2272150c3c905410886102822088f314fc23c45038a76140a225c3e1089511161f0844488870f8422144738a7e11ca238c53f08e111de29f847686930f1c1a4434d878e0d321a7c3c7069d0e8e1e283a2873b0f141ce439b878a0e6a121c207048508fe103823e85b3082c16c42dd84160b72253c3e3094d08f6103823c88230f7c20844d98a7a136226bc53d09ad135629e84d4868f0f1c1a3434b878e0d2a170c20b05c10b6e10582da85bf082c16f427b841209ea209c3df0825103e1ef840e88170f7c205440d87be1032223c3e1088d11261f0844889a314f426844d38a7a134a1eec3c307b950ee30d8bee8a1714ec28545078a76141a282c53b0a09142629d8508a6070f84981543587be50eaa04c371286915d62ba9408a65f14f499741ad841606b29a0c3c7268118261038608a8bb163c34a545b97f2090c2d4841c8fb71f6c0e25459a83604caa2bc115283951562c785d728a7159c34a47f3918e1fcaa08c14728220562439c89110e52076463881ca8a309b41cd544f82ea068aa26c18b1fe5512e11e823f0022156c11054498082)) (q (ReplayFast.packedGroup 6 0x2d5e021955e918f192c08d849690230f141e388111d6a2d5c77b82db035a19547848e7b118e3c625abc8111d6a565c7888f01078e0f0c64b83c5192a1d843ac83a9074e32845ab87370a5a326a408d5952b363bdc7888f191cf6568c02095890c8a0b04408959d8f9604c2acdc3c5078e0b6c16c855f2b3300541105589ab120bdc77b5591ab320dea788d59b2b3a3ad4acf95910b02162c78855919cf6568cace8eb5007e56443f4c1310f921fa410c55a58c8a19baad1c3c5078e043408982d91ded56862c58645117f19bc45f87ed0431567e0ed81cd02b55676aca959b0eb21d9c37281db039a564e2c89592ab3756441e383c3017e0dec77e835b06ba2f7aaccc7590ece1b92acbc2f31cf556560ed81cd0b26564e110804702b15646ac48ef72b1639ec17982f71d6a3c64ac7c0472b1b164c1105589878a0f1cac4558b83b607340ac4f119e221b8478c558985b60b642af8655002a39ec1108f1906163ad2ac3c37702b556161e383c92b07017c11e55818766233aabfc3bd0df22252a8ec1cb03a65472abed57d19660ea4652557d875a0ecc69e5579908622926e0cdc12af236fc23f8b02aaf3120423d8afc9b832c146e0847d1bad55d65ae8cd1075e3292ab9c0432ae30f94a698214a9db1974a764d458d3a0adc1ab83349a871be439542cf859e049c3298320995f19ec34693e498c3351cab88b792aea12a43318d3f0a4e146c6a6957315ba31842408d4898c3198c28684a92ae22de4aba8d3f0a36149c6a683b7194619fc349957315ba351437b816b03d6352c4e289c728560a9c6308caf1182108c22980c1019e11f46a0931b03a6072c0ec80f3005a049c18a815a995f035c1e0877d0a66220c43c87cf111204dc2a4847d09b634f46a08caf1a8555ce6a282af0dee352c3be85331a920a9463083c10c1e55cc44a88c32af234f2abdc1d10a1555e63be957303ee021c0ae815906a2051c36784db1a8555de0a38158aaeb1a0c3458d4d076e328aab9c6970d364f5c6a155718a5234faab7c09f012a114aab6c04f006e01ecab5d3a507cd519e0c087130a0d039e3bb946681cb0394073802caad3020c03f802ca91f523c1ea556782d21be41c755658d6a0d3a19cc6a5027a0ce2ab1c5150331558640e8828aabf16341f5555d9046224aaadc14d005a0b1c1a54dc39bba11ec6e1548783d605ac28894870a915566254850aaaaf555c95886c525f1555e36086c9256555560c7819120f92e7e5cf84db1ba6143c6f04b9f973e14546e6555382a21362aa8c69b0d9d553e0b881a2823f048c08f81e2aa9b128c29754e3980e3144a718b46aa97126c26855498df21bdc6b5415786e6055aaa3c3c502ea078aa8bc0f30c36545a704c1750741033629480cd08b1050e0f9814302b12c6e58d8e1b166211f47044b1b9636120423f8e0496372cb423d8b1aaa8b189c07a8476a93703bca4d5375827a4dd2aa1c4811bb15506413883aaa7f4e6c148548d83e25232a9ecdd9160e11f46e1553b962a37e42408dfc8bbf10c422745dd8bba156c2ef553984da0e82410c13d0d4a07144108336aa6f126c26a5535809e08caa99c4a3095954c637b872a997f32fc0cb552f82920d1aa96c223056a0d3aa8fc52901a205c40d2551d81a2068aa81c2b726f1525e09e9496a9ab20949bc54bd82a2135aa5cc14709ad519e2a494670e51525e29b83bd0d4a0adca3cc33710462292a13c2b724e94fae24d875b0a0d4e3e1f183e10a09050e29481d102860504a4e94d5271d4dd6352833699e310c46784cf9827a1a94a004cf582f6078a678c7510eaa33b62848ce183a64c6a66cd4c50331333e28d9496997f1f544164caf87f6134a5b3c14726fd2b1e1de88250f420e3c09b82b50695269e3dc8850934b1e6442440bf99ea51e45b394b919f207cc5b3951f19b202fc9f58cae817f33d405f83a92a0502fea968cf519e22b1c05f937519f102fe5638b67017e072c0fa89a5197d02fe5b3951f158e02fc65f952f134b2d9c67a8cf103de523441d88b5108220dc3bb847d19c2186c66c943b263633b428794bc817f2d9ca8f8cf519e22b1c66c951d017e033423e8ce10c36333c4d389a50786343ca13952f83a6069aa13c53f08ee078c1ff9426aa3b2d9ca8f81aaa7d703449f54cf599ea5474563952d96ce547c66c80c70355547e66c852916cd53be3888275074152061e294ee96cf2d9c66c4ce7a0a248a412391cc96cf2d9ca408ce696cf33642938cd916ce547c65f81e919f252b441d88b5108220dc3bc83b50a1a146c676816b0dee1ca4277952b8cc6546624484b0a9431c1ca504ce799ce2b1ca5cccf1090233d49bac7892a31339e67c8ac719e22d9ca8f8cbf03d252b44208837111e0eec299848108fa1454a198cf5199e338466c93750c3652e406a847107f6339ca948ced0a36113aa94c83702d61bdc0e284bd09dd549e1ff8472aa4b4154a91d22d048e4742a8fc2ab2a3e2b1aa90c7d3033154664d389a508fa333c6708cd90c3618ec2e485cf272a5462a8fd51d055a33d2a8ec48119e1546e0a2815aaa33149c39b550984e65422a8bc3ff08ed54561fd8416aa27149c9dd551190f6222aa87c1f3034554361e9950b83321f54420550985a200b232cc6590d71541e2c885daa9c305a4a70550582e205cc01654e1875e5382a81c2ad197d) (q (ReplayFast.packedGroup 6 0x554e2b38242a6570c140c5932b043154362fd8448a78f05dc28553498bce4d0e3198602a623023c9884fe18b3201441fb4fbf8b32571a7dcc33b04853d5e38487329e97166ca9a4f4386760b72777c7cd02613b769e3945e8d1f1a3c3994ed38d6e554a71ec40b082601842104c9584e605f41cd480f82360bb41618e3d04311ff601f837f022609a43fe9319101e1f8c161854f0431204e40987eb80ea32543f595ad05da0bcc74647eb8b1a010c7418f3d060a08643f587cb026a063c7a584a92b9e3d0a64acc952b593af64588eb98586221c1d786709ceb1634731c0430431392e021821902264f1a64acc951d060c2c7ab4e3d82c21f8a658d4ad0f4220e2650c1e92a19325617a82f31d5d316e08d864b0931315600682c297bb210c466481380ea3af472588131cea3b141778811078a0f1c1e48c5b1d720dfc62a8bdd1929316e76282ef022656f46588ee90bc23bbc2c2864518b52f761128bdc98b720440ff87610eb20f1c1e486630e421ccc62d935704563282409ce751d7a204c1914cfb889a565a64dc8cd10860f52630c77f07a9204e08982e31026155c2a78ee918c23b12409cec505c6044c6588eb906fe01041618813193532c6ade8ee90bc216146304c9b90a24edc77447ad878a0f1c1e18b6f1a0e0e9c67d407580ea1eb464d8e4b19620b8c71e8eef1cea3ee473a8ec504fe3ae477485e918c301041e283c307da214442587cd269604cc303818f076a0ebc6308edc9c7b01d464d8ee900ea3bdc64d8ed30f5a32c41718e751c7a4d247624cb19dee0f141e382d905b6043432a8cb09c8f4d0c456860699633bbc7698e751d8a391c6588ee89c8f1d843ac87329937326cacd4cb180820f141e183090e424d246588cc1117a0e9c7df4e3da68622f264dcc9b1c7a1eb477b8e630506391a731c2e31cc60a0c08a80411cba4d24ace88bc9cc70a0c7314c9b99363a5e1e283c70caa0c5c16d4e3d850639ba3d6c58900ea1eb47778c9b850639c23d6c585078a0f1c32a82db062e3ba203ac58d1dee204402180750f5a398c72381151c7a39c47218c9b1cb138f603a87ad1c8e010c1858ef71cc620440ff95e08f5b38f43d64c9b9d2e091464d4e3d902207fc71e933910a21fb445d4e3d80860f241e183ed10a2212c3f6934b1c7a390c159827f1fc218ac9aa8f369c7b010c71e8e97042d4d0e42793389ee7159c2af85da9ecb005401180d29d2f0f141e382e305fe0b6c32a8f729c7b010c40883c9078609141598f6f04fe18ac7908e398bd2389e1f6934d0c051eb677b8e970f5a3a247218eaf0c86389c35d80431d1a0c1ca234e279d12010c1e383c306f60b8cad147ad9022091474682f92b8101d64088e3d048a01d47138e4680eb204471e824501f2010c17f82170fd61f2c3d680751c723d927dcc10d1f7138e677b81092b9e38e27b2c8110086091417f82170fd61f2c77b95cf1cc538f602195db1dee38f47b28e631c8e3964ae58e431ce13d9671380431dee0f141e395df1eca572c7b9865505b60b8c9a155df9dee390c25855cb8616577c10b4e2781f220440848e27009e572a71ec811048e38f472381091c4d38f640880431dee07fc71e8e631cb2390c738830b2bc3577c45d4e43878a0f1c7214e3d9022091c71e830b2bc138f60848e3c9c87195418a82da9c7b0f1c1e18e2f1c8638f4370831506f55786408824700863bdc10c81091c72577e08a93c680eb013c03a53498c864d22aeec3ef08ed56f61e283c92b79576e0218811049255c2aebd34b2bad238e2f488e28427084c9b7d36f0c05571e02895c6abb3166431985c2abaf10bc05b851326414fe61e483c3056501e603c93f90b85575606482b2aba717a42f38f332b6e3e9a73dc37f1cf54c5698a842c96d32da43ff87b72abd57461e483c327320acaae7c115026157362b6827a9f7304541e283c71dee0b8432a8fb8ab9700dc1f593a500f1216e42d87dcab93214c9a255858afe16347714811ab0a2042ae3c45d07ed5616ac2958aab8b15b434a55c3878e0f0cac855c180864d0aadfc3c5078e0f24adf823ca6874d0c10b55bf803a0b842b3823eab7b026413d55bb811a02caadcc7eb109e4edaadbc3c5079256d62fd80a504f556ce42887af00f556c62f487de9f7f1f2c099486b8bde10b242cc57d05ee3efa3f2c86b10b11e9e03d87a70fca08527dfc6451df93da67b495b11f961b0c7df55b18d921b147ee4f699ed23db43608f729d6b174c3724b6b8036034a408cb6b1d6a2044ad7c2e32b5b1634ad5c0432b4556a604787eb2b4f1edc05b55a3a6860862acbc4f527093c6603084109e2b024c2f7842e9e03023c05b4efd8d8219ba77bc3c5078e3bce092865f05c139ee001800504d220341614e4f901222923ecc8050fb12dae1418b6a96ef04c4a1f866e96d739ec72788110ec20f143ac81cd03aa09f478a8f0103463bcc0c58b7716d63bf418c83131e321ccc77b872106fe2e1a5bbcf011e2a20443b083c50eb20f0c5bc837f1dee0c5c78c87330e422e625b5cf0110221d841e2875916d60d6459c837f07523bdcacb8b4a96d73c044088761078a1d641e38b6b06fe0ea477b8b772b2f0c5c39955958caa0b6aac4c3a71961557e04680b696d30dfc5adc5e927c12d665ad8b5907522da2994c5991e2301441fc4f09807e326e0989329042d) (ReplayFast.packedGroup 6 0x190c08a857f00822ddab1bcefd2c56575c77f854b0b02094c0218f950d925862782c5812b813bf6b048f0500be07743b282b51dfa0d2c1214efdac123c14a0294b52c5e58dc76594491f860bdca248fc30afa3bf2a24c3192b1d3bf678286452892058445c8efd1f2958deb17858105e658cc1438f0500be0a5479496371ca258e60228109011158de01f808d04321f8c98c816104ce155ca2456338b6e105ab17c5b72c49152e2db85970b361664b1c8e2b2c12152cb1255d7ac1258ca2a5c59b0b3258e4715854b05c6165c782962f2bae522cac7855f1f860c0c17b8eff2c6e58aab17c2f305fe58acb178efeac77129c258563980de57e2b1bcf052c6b0cec16e801d1f7158ae29e853f2c55152e2cc859b0a963e5210bc255042d5126193833b1e82044c1604fdf850639422a5c5990b3616dc7ef8fc32892152c7da95d6ac673c14b17c05f1f71152e360854b0aaa58baa24c6c10a961554a244fdf8b32166c2a5853d0a7658cc7af86531fbe129c086941cac67152ca2b8fdeac633dd4a1a8f02ac5f010ca23562d83ba073c0ad562b9e8250d477d4f5f8a7a14fc78594351f2538de2c98317291538ae29e853f1c6e50d47154eff8a7a14fc7af94351dfd394629e853f1ca11e9e02787a68f4b4c2c3d255d78a7a14fcaeb562786760b6ab12ceab2c4e5892b14c53b0a7e026c22556278bce17a4b07d60f1d2958967da8e7901c216040219612ac473a647308e84ac4308042bd95b0ac3f0a0c734561d85ba0e8a7dac8a905063922454cfb501c23aacb038e810bd215ec45493d4ac371f5c4525619934a4f9a471c8e32c2f4d349ea561585c60882b08ceab2c2203842f4803b0b02584e45483eaac233ed4b07d6071d0158360548458abff117475149a5934a0faa118c59b009e093c118536d8b024db2aebc59b0b324eb675b94351d953f6e0f8878507aa4e04a1944918f2a12443ef4fb581c23a5401e857f07da3ed438b8eab10964d2c2bf93209f6b3a549d68eab1f6a3a54070803d0afe0fb44239313011e10b442887b901521da43ab853b0c76114c319852f1fb637da9d6c5e71d553f7e29e853f0b36166473e94351d253e8e3608fa29fb7061423e80b09f9f017c19d829504793e5629e853f1e1a50d47ca4fc38a7a14fc78d94351f393ed674f8e951d56023c070857b0bce00f41f6884710a2212c98987b92bad3ea612493e69f33064405b4f858632522a7a8c8510f7202da79ad55f134e4eda777c6cb118a225a773c44d273d3a8e02c859f07ed38fe325849683c3509436940e19d4603847e78e3f1f6a3f6c020811503c138fe0708fcf1fb614f429d83e327523d44751804102260786aff93b681c303847da8eef1d45038675180e1001a000c79a88510f9a04c417181e103ba073c7e1815909723e6403093ad0ab6522c77383051f09038679a884726263f6c0708fa90bce10bc7518eef1c7e3ed2777c0411e6a21443e6853d0a760f8c9d484a91ea23bbc7ef560980c24eb279acfdb0b0a0f9271fcfdb0b0a0784246848b1e6a38fcb04960b908e0f92b04cfdb0b0a03847d485e70a7a14fc989842d08ba3e64a1a80611e264eb40ff85970fbd3cd67ed858501c23ea42f3853d0a7e00dc9d18847262610b422e8f99286a3c4c0ff804f0f291e7e3cf884c9ddf044c17b81309cdb159c16e40e181c23a8a3dac56d094d03860708fda85771ed43e4812c81c3582473680390a7a14ec1f080e11f6a4ea47a881130a7e0aec2258023094e194c7ef93d505ee0fce777885085771614b038f350bd258247368039011a14f429d83e101c23ed49d48f51022608040f085650ada129c00e93d5268e4eb442388511f321e543e683f302620aec3ef56098a7a14ec1f080e11f6a4ea47a881130a7e4e7c7ed844d1f9e161402083ed2bff21443e6812d031e3e12070c1e10a7614fc0708e6d0136112c2b2853d0a7e3f0c71e95fe81c3038475156078a7614fcb02c0a50bf6112ab01c65505bd03867ed80e10072045409687c9109a4f52070c18b1f09037606e80e10f29580629e853b1cc155b6123956c8e6b1a4439a543f826250fc33855ff89723e62afed3c3025957ee26f887590ea21220f0c1e10ed21d5c31d553f9b9211f46dd537d8f0a4df407186152a7d57e60ee81cf02b157d629e8b0d0a7a14fcafa95f788fa378aafac53d1bdd07860f0853d1bde0784afa853d0a7e11ec6f155f58a7a37c20f0d5f50a7a14fc7008e0f03c211f459141e1819214f40f081cf0216021c6e555f58a7a14fcafb847b09022c6406495f4abef14f429f8dff08fe2c8406495f6abeb078429e81cf0a7e11ec2408dbb2bea2c62afbc1e10a7a073c29f8dff1c1e11fc6e48b212beb021c08555f38f060f3aaf8c1f10f0a1bdc28783b32b0257bea6d8728abdb0c147314ebd8c8a044c1f5884710a221340b087cd1d7939861f193a89ca33984a1a8e50881b018420655eb8e2606041d054dd8ef21bdca6e55e98bce389e2c28e26abcf0e9417b9378a95301aca5455e58f1a1bb2377c7890ddd4ec6089864505ee04c49d882c2abc726942e155e18afe1b2412685c4abbf15f477e55db80b208c2ae5c5a91f71571e14a8240904f209c1c755bdab7a0bd417b8ff6ab7b3fec185900cab47169c207559d82661f243da559b8f1a1b94acbc7630c754cce184818b2665)))) (q (q (ReplayFast.packedGroup 6 0x576ab44c1e9076a233ab43c87b10755a16294949cab7b05ac66c9530833b0834ade900705e641120cdc19b035e0672b0dc5332c36558a347c75d0eaa1a3ab41c30b2b59337e66f8ac508fa33bab40c35d1a1959fe60a835b17ed59f65518a9b2cf711ec550567980ce090ab3bc3790bb959d699f834eace7127c01656719bfa136c6f853a580d6090203ed3a500f91fbe3f785c2acdf56f480f4d919b2211f46d0566d97ba1b4ab35c7730cd21b3aa19d34d276d4e0698c880a910350cc9c08880acd31b0c97b40b9823e129a05ac69d0da5000e05c80030169599ea2d9338ab47105403095a2a72311349c856658cd20d8494d566380c2103ab30c12105b9578eaf183e8acbf157c2ad833b1f720074170565d82e2049ab0cc57f2c31084e2c38212901f192c4074edd80763b723fec2ef0ff9208629b882085ab15c416a534f8b0a4d3ab1bc1ed2c6d3e660468f98aac707acab1562f824258bab08c1eb2c213ec62888fb0842f160410b565b80760852b2cc57f266d1bbe1e286eeabc3166caf0533380724ccaaecc57b2bb1559e2c29320a69315ec9a4415783f2055aa25c20528954e1e1e093869e97093c7a554ad875e559aa50c1e92959518e29094a09017080440548bb83fa22ea440c78511013c4e3c59462892b12547895657acae59644f083a712a159661d483b51255595e4e28a03075e24b2b2acc2b08fa30b2b29c08d0bd2099ab28c58907d5593e27a8448ac9b10d40778472a97b1adca5e564b8b4616943b755c78b52571ab22c51f2c89592634e8336ac8f09b4af55645893659126decdcf160211f46de564582ee141ab21c5f30895590603281e2ac7f12046da563dac7a44bc17690faac7b0c1417791aaac6f0f349cd88d4ac630dac11f5289ac624a241859130ac630bd4179917c9edb204412482451ed958be0eb81d52c5753b416f56118a2215227a4c4db1e9157b664580d71659575e1d283a716c52d861d283a716c10c3e15b830ea90f187c2bb53ad8eba4c6a9d4c0a309fa11229b6c7550eba1cc2995c7870dc933d629d8cf49fbf07d41ee4fc38d161baa7d8c16b1ecd3e5658c847b16453d9e0f581989e931df4aa84e519f5a581c79c4e3f8c8a0b0245bc30b05ee3afa35fc5b70d7e589237dc4b9118d1afe2bf849500820fac42887cd0fda57e435f96010caa38dc37d810d022a3e5476b8129116e094c7b3833b1c470c5416e46fb8afe1254a0e82e303ba073c72846bf9c560fbc2db8f49082e57e42bf804107d6213443b88510f9a211c37d941d05c61afcac78e3e8d7f1bec24a805f1c5607f417986be8df704347af8fc28d7f388c43488530a9614f4298853b025a3ec47a284b927c60fd41fc84df1b8e125c35f86fa9f6312a47af8f4d002a063404481091cad38fe71583ef0b6e3d2420b84952bf2017c2bf804107d62124432884d10ee211c4348ebf022638fc2548f5f1dc200542a0808909c6308c07c85bf090d3d26afc857f1f623d24089941d05c60bccac78eda9f6357e42bf96011c6e3ec476d8115283a0c147bd4e519ca2056a71fc2f31dae12e471f4fc3822a044c7a24f9b82260bcca0e4f95826a04b4171810d0226563c7af8f451dae195416e82ff06763d9a3a5c4ef0e961e827c8c36d02b53d7e29e853b1e2f194c2534f0d8caa1a52785d3c302653c0e2c9831904413bee2c983191c4301241104dbb8efa521a506cee1031e3b22323c6471d7e0c1479f464785e60bbc76444959e1a16dcb1285b71f2215fc7af8e2b1c42152c29e85310a7e0fac4238851109a214c43487cd116221dc7818f0f1df63c5c78584b9092e12545068dbb1b920fe432386fb8df6037402b812d27c61b1c0b581eb038a118c44c4f178a7a14ec1f193a909523c5a77dc53d0a7604540898f0b1cc23bea781c5b71f2238ac2bf83eb10a21f3442388531ebe152c29e853b1e06371c6e483f90a22002c0964f038b6e3e44715857f07d621443e6853d0a7612e478583e327523bec7ca818f1e053e56089812c9f2301040218fb51d6d3d7e71583ef2c653c5e77d88591e3539463af81d700be0cec7dc823d0ace394416d4eff84da4fb2728c295074138ae7288e2b11be21443e685b71ebe3e447da8f17006604b47af8f910b6e3ed477f818b1fbd3e4629e853f27593d7e7288e2b1dfb00d446f8efd10a13c5e08a81131e2e3d7c32f962a9f0b00d49b64f2986760dea77fc53d0a7e58c277ec7ed26d9394677f8f751dfe3f0c2db8f911ca222a401c818b1dfa3b2c71b962b1f3609f45b48f289dfb3bf42b385b70b023e127c8ceff1dfa159414196291d963e442c08f9b269222bc3f695ed2c5d3e16b088f17007e4caa78bc53d0a76043408a84a71ebd3bfe29e853f286a3bfc3198f169dff14fc29e94352bae3adc7ca85b72c4a15fc02083eb10921e647e18efd0ab6152c2e086c91f0a3bfaaebc53d0b6e58942bf804107d621443e68efd0ad2159c29d95d72752129cb15810d05e604c2aebc5b72c4a3d7c08a853f0a7a50d42bf804107d6212c9a58efd0aca575c728932b1e05575e2bf96291e0e4d2478b5447860a3c0a7e1cefd0ad216dc7e1857d1f2a1b047e195d70a7a14ecb1284b100824ea4a2382f72c55575e29e853b0c8619147af93a92c553bf62db96091dfa58acb0095d71ebe3bfcb1b8ecb1f6a38dc7e183030d86) (q (ReplayFast.packedGroup 6 0x4e3ca6c4d078d220c925f9cbf32f22341c6c4579186b20d946924d0786ba341abc7c0412bd14936926978f06ba0d94682578f9a360d646bf578d9bae37442888ba4af171df42a4578984b6361e3f9883c9803300459f4d5b9b0e356c1d38bb2980330041d38c0eaf0f17cc2215785a45a474412492daadab5b5499753b186fe4ec2bc1c0a1072604840c1578182a6078a314c5a30c515dfe4009386aefb0feca5e577ba59e489c12491caaef316ac2349662aeef017cbb3577583a2141abb9c0a30a02060aae0c58d2b815dc60be83a0aedf4b74917824923a551162c48041288a19cabb5d76b06b20d9469a523b83ee042c0ac504b874e356280cd01920960954123923a8b5b16b411f576d8b7e45ba5b4c18b16d149366068c2706b62fc2833c5a30b221762817c5e70bd249325f9cc31181e0d6c5f9501d8b225af280dd01b247e47cc1239066a037406c80e8249205d406e12a901aaed7368c1ae8d0aaea3304c5fa835b1895418e0f881eb167540aeba88db490d7024c4355019a056406412490629fe34244123909e9fd33fa41248ff0a32342441279084a09747bc127918ea05b16248fa5025a3be093c8c4501ba326093c8f9500f864a0cec1915009a322409480d9009049a403a812d02504a609148165025a04a412a8c8d76b04ae092c1289190aed75dac8c2824f237d5dae12a824724355da62c2857f23e55d9e2d68240a04b09248125765806e4fba81cc847262610ba810d03904924082bb1d76320a640441249026aec75d8c8e7824f230d5d8e123825524555d8642e842caebf35ec6bc8d7eaeb341248de8247243148061d39758983f309c61184db183d467e8cf824f04aa46028cfd19f048e48029c9c46927255d76687815e80fb4e8c01b807ca9a701049f74217a0aa4b6c8e8803711be534c10b575b8c6636d2bacc169194135de6bd8d771af95d5e22e8a0aaeab1e0c1ea4d2f8d3634baba9c58d2ae55d4623d8dac9aef11ec6bb410b8392076408544c58d361312ba7c3df08315d36ba683a9076a2e02ba6cd6f074e2f32ba5c0c908a55d2609284b0ae8f1bdc0b5851309dd5d16a9b852e9b87370c6ec570182f65c02b5ad6b507520ed45c256b597a60e9c6b95661874259841ce46d58daa5ad2ba1c82715f15d060e881d9014e343a40dc81b2c915cfe3b587690bea09ecb87809d03c55cf61de869d06ae0adc4528823105e5ceeb24973983720e3ab9bc51d0e615cd60bb949cae670eb469f573188fa35dab35cbdd2cd55ca657c83b7156d08ce02c8232904f5ca453d83af15b9206e413881a97330eac1d68b9891471f3445157158efe5c52b97c805103d5cb602280d2a98b0edca62572b82d6542ab94c3a9076a29e2b93c6690ee607b41b095812e4b2f74aa84b918a1e2e42347d13724ce0bcc8da467d8eba19f4347942aadb30b14b6c839eae4712046c35721ae420ecc1da8a76ae432a2c1d88ac8ae3f1b3c6ef4ad38d362b4ab1dc51b2c755c7699f84acae37005c01280d296d700445b55717807a5c5ab8cc3ad16f55c5e2f4934ea97f1d743aa94bead471d743b196a2997f0adc65f57158ee63692b89c3ab1a794a168ba91ef05e64a12b88d603267e12c2b87c0a12de55c363bf83d0ae172e4c6a383af1b495c1eb838bb72e130ea45be5707ad2a0e9c6af4d65874e3592b82c3a916f55c0e2d58412ae03128c28551b1a2020bdc8d856ff8caa0b72b7ec0eb08e55bee3be877f1b415be617a9132adef127c26a56f58d361a7469856f38bea09ea937c2ef24dd35266d48b95075e3522b78d29b226e0bdc9334d9f973214446cf467d8cfa505239fd6b30e7d2e1e1d283b107662e1ab6bc6552dad286e50d8a1509b6283ab77c3611a3531ce26d8c72addb0e7c13d4d7989b635e2697c69d1a5d5b262898df2a6db1a349b6566587665992a85c1e90762542cb6456eb87620ecc5e856e98be6111ab73c9e512660ec44cb56e58caa4f2ab71c097012a078ab2ad65515315b86008801301ed5b7e6ee96dd89b6372ab6dc4db027a5b42b6cc1d106955b5eb5884b0ace70f8cb3956d582a25ac41a756d38dee35a2a62c6f70a2605aca6256d18a2205ac98753978a2a4e5cab156cf8a36141ab66c6910e6538f671e84169d6b1d543b18eb4ad97168c2ec56c983d20ec41e856af86d25abab63c5670ada18a2a62c197298a4fa2996c76b0eba1da43b1942b265a082410596c7069d1b3e3b981eb0d9d5b1e0e883a2ad8b0fec26856c3840e082c1a446cf876e145433486cf0a915b06abf86f9075e234c39456bf90f6226ab5ec5a30bad32fea5683af02d232fab5dc5a30ba9521e3119486ad73198c25856b7859a0e7ab5ac5772d670f8c1ef84d0ad63082c1f1865f0aed0b26164834aad5f0b24a6356ad8e0205bc27756ab8cbe12c239fc14f09ad1b5624e93d68da31b5439f86d0ad53127426856a781ee078ab52c1eb14f51b3e446888b118a22d4367874527d15a8e28581d109b152ae29484588a4b1494a554c7d98fe11f463e56a18046007407b569f8df2039ab4ec2c526815a6e0a8834ead2f04f426356918eaa1d8c3725397a72e1522b37c77d189d4a2694496912d2e47d20cec19d2cdd5a660308472ad2f0bdc18591aead2b14541da8880ad2707441a75691a51243fab47c04307d95a363498594ad1705441a655db8b3e) (ReplayFast.packedGroup 6 0x36ca76acfd90a6614dc29a8e0d0bbe3b52bfec36f1fbd3f6629b85330a6a3f6470657fb87f65a8abfcc1810e260e7abfbc37927e1236e46d884307a55fd62d38f18afe71aac9bf57f18b1e18eabf7cbdd0d995f863ad84cd2fc113660ef81d90a621dbc26c97ed87f614cc6d944d989b213fc23857bd8ca2194c32781db09a953363aa87532f7937262b3856b080a5f92509c379056510a62588dc9299a10a429b853307c6284c24d8a470942521c23897eb89ea12d2509c3e31b92284ca6684290a6e14cc1fd83fd148e3f1c25094870aee10ec98d81d31fb21422bf4c75508e15f9e1fd8b670ec611c20bdc17b0059552e1bb815c9b9314e429985371bfe533424d84ab0a17146c6f3444189365aa4aa584d30eb61acc0e8814f0aee11042854a138a7214cc6df94cd1426126c6e457e5a90e11c423b843b03b25f8ebe98576aaf7186cb654dc98a6e14cc6e44a13a99a14dc2998a132af610c46f7557ba99a338429b853314263f629d6c1d103b24eb42854a13a99a5a8c50987630eba11a4abd84d49427051cb51840507be5334214853309aa1d6c35797e1263610ec5098576afc3074c235850aad47134c26881d90ec611daa66d4cd096159ce29a85330a6e38343b193d6804b00942bb560b8c362c7c3b754cd8a7214d429b85331c1a380ca6684072c1603bc2358df32ce6033c22956738a6614d452885372ce63832b05c5350a6637cc29c85350a66380cb05931b0a6e3834a66840514a20f8c2148433093a15dab05c5350a6614dc7068a510a72380c1f184292c155336299853514a214e470185371c1a0f8c21494cd08ee582e24e9486a99b14cc29a8a510a72380c29b8e0d08520764be984d70ec61abc2388577086637ca9acc1d909b1338628185050eba3382990c18129993f6628d8dee9f9b5a8c2384fc78e161c3c2bb4fc18c364c6a76fc0eb08ed3b5629b85331bdd3b3e3b1846909b13b1e2d286af0aed3a3e2d385da9cef0a549d24e4d860e56b267dc00d015d217e432885e8a2f1e3431d44dd8c3659d2249c8a7264110a67e685790852124c29b85330d820f9443a84dc892714e429983e51092219424186331f8d10a67e68579085214dc29983e5109a21dc26f8fc0885315e4b05886909263f6498984290b2215747478ecf1daa39dc99c804110a221343e687b9110a145c76f8cfb1c9a3b1c0c5830928dd3a3e7ec804316ae21443f6935916ae21443f688bb1d1d3f667ec8b5710a21fb445d8ea89fb33f642c88eea820f01149c2846b013613f40f1810701a5124e32185350a6e124abefc05f2b8d145e29a85330a2d5f7604d802c8a2f1c7c28b55fb812a026c98d44298a7214d42f384289f9b3f3475885370a6657ec42257db8d564f5abecc64b05813376240847f19b936b6023805f01111fde57d8db308fa36b212cd5b5263502d611280b504b21fdc46657d7878e1ab43b7550d814a5432207c06b081d5f562e685c70aed103e2d9840eafa71acc26b57d18aca15742ed57cfa9da0b6a45fc58b117d5f3632d86570edd1946328864f0edd5c960f6877f2e4a0f52be5c5d30c7551de0719476af93185411288d4af8f1aa43538576af8b1e3c1ba8fdeaf870ddc2ee57c186e2239abdfc6ab0dc95ef61fd937f03b211dabddc5d32bc95ee62e597b899371df41b08c9b1e915ee62e893948e631e1c39857b787f65512001c60529f2000a012c02508915ed633a932aaf67133c0348410af631aac26b57af876a3282a4bc353292d5eb62d7876eaf4b55f4bd241a5a7a60692944c5bf25115eae10382a0af53005c00f8088a9cb53941a74f17896a3c5c25657a783da0f4abd2cd81074a355a727c539078218547278292859f15c416754af83da52bc08142cf8ae60b3c01657a3acda11c2b9cc65505c159d6044805b00c211dab36c41100ca4c6a6a2c06101112ca6b3683d4964f17dc221481b86e63f7a19bc1b1035e206a0e1c83d107220744129739066d06e638381c3165206e43418ae38ea21d6c37441b98e0e06e457881c306f22ca256ac52b0e71070e38381b915e20ab40e14aaf8b92173c9ca41c38e0e06e457881c3164d207e0a894bd265e4e94b3a41c38ef61c1c557860f0e122b8c1de86f11e262b049e0836d153e2b54112869d1a8a207c40e8805112e070c9c353c183f24fea541c6910e7106e60dc83cb0565243e341932a83731c1c48789110eba1d4431d81b9272a172458041b98e0e2444487875d0ea218ec58f8b29153e0d943848ae30b1e4f0439c97a515060e9c0dc82b506465e8abd2c52d161d2c7e2e685c7272906e6383870915c6243c48886f10efe0f3c41e8839103a2314412838f037205a4b248a8315aa2c9429587390cc6163c7a49395163e169ca5e57a38e0e2b04488890f0e122b8c3ad82b5056e2b54bd193950b9e2c02bd1c5a90d7f05141a741358d7e0382097c135000a04babd0c5a7082a1762bcfc3a9167136565ff8b3d074e30326a0cb8d1a820ebc6ca579d967630641d78bfcaf370ea45e8570bae9a5c2abccc7810eee36a2bcbcddb1af60ed45d156cd8eba1d54b66579580660faabb8c2732ee15da62c69768ae2b1df4b8a56e5862e5b92b7dc77b2df50b2635882c8ad531abcb545793806e5942b57c6b12d5d14963838524ad171adcb4553a58b664e92a94c5352a515e4629694f6a9b3))) (q (ReplayFast.packedGroup 6 0x2a43f54e3f9cce38fc7968f7906fe4d1a71fce3f007a010c73382811db138fe7bc83c9078a56d47d08e9b02260bbc71f80a90502204a71fce67011e062cace80b6845b16141e283c9045a3cb4ada8fa11dd6399c01e93d5011e211c42887cd1d3638fc1848f789c7f179c408822f1e8e3bdcae78fae845f05840ff864502261f7c3ca822f1c7d3cc62c896149dd70a047bc8e4d1db108b674d8f3127aa3bac1168f469e633a6c03a8f471e1f4ce4775c2f702263b9602083f29dc30a0c76c422d8bd2161440881ff1dee01d474d8faf007a02349ea81150c86211c3ca93190fbe08b4b294ed58a7a53c274fd4ed05c139a625a964f09612dde321811516ed38ee14d824092c727b44b18365147d38960e8839e9c0b1de40b585131941380e3be96da9bff1c34b5b4dc98e124eea592c60f044a2c94147416d875a05b2670c78f2ff92c96b97833496330d94a3049a78eba1da43aa964b2719233e1b786ad0dd91bfe27784ed0dfe10b2461c9e913ce00b245fc11b2fb1228e3b19777069922161048205050921ee2c2857f0b124be2437c57f205920a63cc95e0902b15942ae85d68f8f15a42b085d68f3b15ac2b185d68e930824bd54743a65e2fe22f6d4bd274a5a2a2f5c6ad069514e616383468a3354140d145078072062c05b4469875e34fa220c145078e1adcb45876f069e0da41cb962e871b17a430340ff81fe3f4a19bc9a707cd03fe07f8ee12c3e00f49db88510f7211a4054803d276e212c9a5858501fe3b8413e8506838704d425a41bd840202343ca40ff81fe16340e18e3b037a18ac9d1884b26963f4c9aa827f1e6106f60e18e3b0b1a010c9d1957310a206f412382510fda3c3c7b58e750b524e342208fd48387163402181c3037a55c20e1c0ff021214fcad18f970b1a010c07f8e250a7a14c429d81c31f4a581cb14939f1e6217842b2855d1fa64d3c1f4884710a2212c42987ed269639d49aa862b0c6a18bc2eb8fbd066e0e3423d8b21164a12e425f86f72d7e13aa1c6c53f2b463e5c29e8ea316323c3c25c94751f665804a04433781fe14fc240847f01a23df41db8bba838714fcad181c31f2d03fe71285310a7614fc734803b066e38ec1c681bd2b463e5c2c683eb1f7a21443dc846901f203fc07d85191f4a1144047845d2bea02dc0e08de51bce12fc26085eb0bda05ac2a394008a3339a401d858d07d621443dc846910964d2cb0385079e6203e429f8fd308b24d549ce847f1bcd11a605995bb011e3cc4b038fa488830c2c74f4429890230d21c6ce6900761634ab843379cd20e347d296071e62023419b438d9cd2023c19bc03b0b1a0c3e9d188510f724d9a0e1c45d16ae211c42993131d463c3c2d4805f048221ac14a8f3083835d845ab41bd81c2092409a8fd5037a3a7c18588bf0d823ef20dec6450c863d34b008fb282db0d5c15b869d0df21dcc3348429102a230c469830f061a1b34393803f0af6070441494ad071e0e340de816d0bd25cf4316812d0f3a1f1a0e0c6690df21dcc15b83570852234c39387290d3a230c366857b0b6e2054187830d007e070c19b88cf103a0cd4b2482490b36070409c973d0c1618b42208515025a228c2e144419892304c3c8863a866f0d5c15b833688532064412973a81cf14540f580e6881721ec43744018d0e19dc2bb41b78b4e102a0bfc469085214e429b85331bfe14644428bbb08823384200817f2b4614e429a85331c0628e451b8fc70a6e37fc3a481b70e86126c331814727ae1aac70293d30a0e143428e815902ba381c0fc83511b92363a285c6ab29ad05fe28c84690a7214d42998e03147228dc29b8dff088233842008fc70806126c210808502f6142c283417b82fe05ea767c0452fb9110629c853308d236fc29984690a72146451c8a370a6e37fc29a8e0308320214220488588d214e429a85331c06147c4424e0d828e4ee2442c8850a6614e423485352e6a380a442c0d10a7214cc2348de68a0b126c28245198a7214cc2348535085215e42c98e0d1bce11647678fd11dd62d5c428884d0fda221476a81850a313b5602185390a662eec29c85350a66380c13f82192bd63f347c44ecf88d214e429a85331c0610a47068de708b2163c2c985791d9e18cc772804316ae21443f68ed5177609fc10c95eb1f063f361d58d609dab03446f34ecf8a7214cc2418865109215e41f24e0d88d214e429985350a16380a66cccd90e51338623485390a6636fa234c4690ea63b54a6b8ce09b930ed43274ce188d214d429b85331c1a53346e7464f8e52536cb86446da6b211da234c4291daa11b4329864f08d233849d684d499c310a432985312ce65ef2234c42908da194c76a85312f7a11a4b5144d984fe57aa236c4d908da3b54214853319c2163ca8a851b1b65338676a84d91b9211b4298853319c2146c5144dc987c60f841ef8fcc99c3521c6e497e51f8e15dc21d931b03be5f843b744d988da3b5421485350a6612a467096a288db3b5429a853308da1364670c3fb1b9d136676a842909b2194cb5144d99daa11b429a853319c213645288a53290e11dc0ec8df308665f8a670c4290a6a14cc2c784171b9d1366299853508da113c6f9446d9daa11b424d8ce088db3b542188ecf03a611b49f584d89d9f10c476a8ecf0eba5fb423b4ecf88623b54299849b0a0e0744767847707f6) (q (ReplayFast.packedGroup 6 0x1fb473a830522d90fc608d83e7108e4c4c4348795085a0fc4463490385c656b4475c3df07c2476c8ea845d11d6105c50596fd2fc2240c50c8481142923ae1ef91d507c2476c22e88eb01f2130c50f80c9211e00f404780b30f621ee498988511f7a10b2475c3df23aa0f848ed845d11d6242c4ad862b23d616142f38603114e22b4989884f263a0fa24adc3df23aa0f848ed845d2f3628e2475c3df07c25bdcbf084710eaa0accbfb87c68aeb1ddc9cb448f858a0d241a3875b1c49109e213974f07c2123c2ba88eb12b6272c14184531411272e2b0974f0ad2176c47583771395256e4f4895b246e092c12389e523d127a64ad825504ae093c90c89e9231923aeba7895b11d640a482f8249049a405c4f49048891f5d3c4ad848f13da23ac82f857f049a094c8149017286e0a0c14382951fde418481b89f5807a1e5cb2948eb87c2416c1ef90592e9e15842b488ea93db109c1b49048891f5d3c213848f06d2272eba789cb12b60f7c1f092a1253a5d64a1b96f72ead272e4ad85610ad20f7c1f0825104ae476c8ea91e911d71764bf09756891f00dc4ad88eb07be0f8c141827d13da272c4f289e9254a4a7485f92ab249e166404688df108e123cb1049e9863250624f2c3e325520c6425849cb87c2095c125926125ce4bd491b8585274650dc42382872701109eba789c7132e15c401589e5084e0b74b1e91ca884f5d3c4e389e5084e265c4e589e913e30d7c4ad49e9a6f6031a4e5c9c7237a0f8c8f183e123b6265c4f4895b13ea0e944f884e7139527d62b085692e56031ca1b836f231a176c12791e893e33f6c50a49e9938e472a4f2d74f138e109c4cb89e513e227a4176895b04aa27b496749f1ae9e271c21389e52ea60954128824713da4aa419d923693db15842b485d90bb60a9c95c49e98ac215a4ba98255048e49fc90585d9054e50da4f2c57100560b744f2895b048e15d490549e5932e0bb4179914e884f5d3c4cb85710056405c21382dd13d9109e80b89e9209216344f2974f132e109c4f6d03f05e64002213d74f07be0f8c7698a0f07c2416c82e905911d615c4015833b05be40a41be8059139612341f5884710a61e542138ea293d35d3c4cb82ff2001279601b8043202d271e2b08019044125fe2c6821492f7183c306897f2dee287a497c5850c064d349d142338b3e08ca480c0930bde40e2461c75b0e65130e1ef83e12df9031e0638a0500420064015802711860f84228c527089d031e4f4897b13fa27e4261892f07c25f844f6847d1202031c29484509363174c20b497b93f225ec1ef83e108f65f724bdc4811201140e0688450898727e44d884c314021dccbb0972b12f60f041f083e30a6607ac28a85030a92222444788992afe5c324d8d72b12f60f7c1f0860b0c2a11c44f6450389b65cec4f844c3938e5cac4bd83c113f214cc3bb81eb0a2a5acc4f8850313ea05ac37b89b12a52279496289ed0c2a226425d84c3264e13ba962c3df07c25bf420b89010ba612044fe49b1ad6627c4b95897b07825b4409e89b125731ab4a1b97c0938f5cac4bd83df07c2035c07197dd1201140e4fc89e907be0f841f193210a36140c9c7875d03a611e44f689c7075e14541ef83e12572117496257e187be0f84b6d57ddadfa27b2b95c2a52e555f667708ed8a3230d0c12149cb87c20f8c4e5932114213fc68c882551fe15ef60e383dcaf57406c80c87252ec54fee0fa93faae570a8cb95579b88fa120451e576187be0f8c34e869b13623b4c4f8572b854e5caab9dc3df07c65cd60a384d2ad671aacb59572badee27b44fe847f12015c5e1ef87c7082d5bde31396f6ae1b271c37b932113e95bde1ef83e101ea11e2b6dc61b08e15b560bb938e8e7703d439d56bf83e6069ab5bc3712a355a9e0f99546ab130ed43f54b878fd62e1cac4569baa825a22b39d673060e3b62b39d67322060bc4877567385de0c248d955e9abd23b32b34d62f0699593eb4a8b3cac5f16bc35b8f18ac530db4a14561f97fe05b461456158a42112ab05c0a3089512ce27f84b2abeb5b8cb5355e18d6e5b52ae2c30105f24b4aadec511110135266a4959dab3a2e0c1da8d70ab3b0e9cbcd55738a225caaab8c55d2b8930de61b847d189155867c18125265d545624f84acaa070bfcae054f1813a027c2fe54db8d565bdaa66c7630eaa1bb2a0dd1e90d8647b29f5d66925e9233e3c788ce9a9b0edc6a653cd893e12c29d6c14b09a93d5e3c58f56a6cf4d2488553598826159422553298aae0b0a816d35d0c093f6627a852e9fab14bc27a84b09fa75c042974fd1a1fe0bbc8d74fcd8afe166caf14fcba37e1b048e14fc5952a0d6c5484c5586fe31541344fbd8a9a0fa2785c1131e153ece30d97029f5f1c84b8b4fa584da0a8264bc35d192d3e863c3960a9f2f0514b3c4f89a83604ba7c1c6b72d353df61d682b72a0655849ba448f80a2214c3ca848f26511d0e3a194349ef309f41504f6b8036004c0444f4d8bee13ec2244f478b9a5f1a796c39f2b6917562b3855f0ba93bae1858edc9dc30bd4183830b224d3b6676c82f3060a49ea76cd15505da44d274dc1d9039602140ac4e678d5a5f0271fc5132b79101e30d840708ed2de63c797f696b34f3434a47eb96b22e1c5cc8b78845b3f141e283c7045a3f2c3f58f471d2e195476c95af05b51fae71f8ee11c7e) (ReplayFast.packedGroup 6 0x1d2c29b802b056a0f8c51584db145e2824a0489b50d4a23b41ef8499136228b224cca2b14661ddc15a9409136a25ec24c852f091e07cc4cd82b7289e273a24cc50d07c20f8c990851f139e24e4b5c96c088cf119c51a974f010e11f4486442f885e146c511442f830a13a429742b186e60c6a06eca4f14921ddc2b88561085d00aeb9d80dd00560ac449f442f949a286c0f981a3283207449e981750cc61a540ad808713aa0d441b9890d018e07bc1d4864e856314a4511402b81ba00ac058c0b10a5214ac51940b19272149c4a9402b81ba02c401589470562136c4a7402b81ba02c438b8529085e5064517868b0056266a058c907007a27e4047850d0932251c49c84db0a36253c1f3894316f2211c42886f7018e4c4c3dc81f10162537c23e9310893314340f985290a3e28ac513941903461ddc37b866302ea1ca44e794d511a500ae24785710056130c16e81f32d6d123e3459418885f15c42b086bb09b629940f981a3283207440ba869502b6276c1b983a9018d0ac61f18b79018e0ecc493868b0961037606e874b09b60ac40b586bb0a1a28ac2938a650ee6123c483803d07ce21443e686f70ae21584a0c842f0cc61a5439482e311b204c441b811509dd123e26d86bb075e0edc1da89db133e1264b9580c70316261ca1b837312d60ab42478a5d0f8e26ec2df822522211d2eb9d885c89d30f8422944c392060c144f4442f87be0f8c8a484b922990376b9d850d07c20f8c06e842f14922914990851d13aa293c37c94ad0eee0ebc41288d32832198c394442f81ba0f7c1f1842f120e126426184b921160c1483c44c3a11a0c1483d449987c6126425c95ad211912661ef95ad211510be215818b0ae200ac1ef83e107c6126425c890321ea1634ad582e307620be416e82df018e10bc89c4499831615c401583e107c6240c87c95ad05c60ec417c82dd05be031c89e842fa6420dbc52b442b87be0f8c4fc808f007a0f9c423931310d210bc21585570932117495b44998972126408a91488563294c28d8a2a81bb5cec28683df07c205ac06e82b114c2292451c96f7130e0f045bc80c703d2130cbf08a5d0f060f4c3a580d508e5130e1da8a650a4e28aa158c0dd2e760ac451a846787be0f8423396fd1219119e24097e114950ac6b9d816b01ba0ac423384e90986260450588eb121623de043974e91d712041538a3c89875bdc26188f709025f844c544e987c623ac274819711db1a0c25844e98a1a0f7c1f088ed01aa11cc50584e91215241e1ef83e3218a12e486448ed8f0a0eec0f5816b07a61d2e29a83df07c6210441c81c50e9612f495b48eb83d6143406b846111d6290c24097e114d923ae2938481145a5f8450f446783d6143451f84c32dee246c4c680d708c229c42938a2e88c30eeca9484ba856307ac1ef83e12e56031c1588b79131a28fc26181f90782119c06b84612fd20f72230c35106da20844e042b1818e2de452640ddae761434483852701ba118415880c689d3021c20c42b188f611f423382b116f229a2233cb79123511861ef8461149a11ec52589b1141d11863c283bb03d605ac29a83df07c6065c4fc845d256e12f42748460832f0ed41d88a7113561a2c1bb832481bb05ac1ef8a61149223b453286f713fa0eec0f483b513f212ec3ea88372a52065c0cc84ef08ce00e408a91c501ba211c47544bb90825282230c9f907be0f8c22e845f08c24adc0e284bb1131241e4838a2a93fb2de406349f987be0f841f192b509724b02483c3df141211f420c8087120d27b637b87790e5127a61ef83e3235212e48d3490387be0f8c89684b9225121761f0845314451d2e43c8537097213043a5480daa8252b22b4d5cf084f4f0c1f3442583ae1dba1f8c6ad069100861f083f125860f841f88427084a2034974944925420f8c9728903007a00842b0856900320884171831722be49f408a818b02661f140b088bf064e0ca41219230901b240c01e858907da0fc41f183e125ca240c42887cd2666457a2a8c11b06fe0b0c40693ce87e3240c047803d084a109c1ef83e310ba15342a885890b0a15fc97b92e125da4bd4a3e831707e24a0242ec90301520f7c1f0845310ba4b8422e933d143e211cb7b88531d4650dc91c485d9206023c01e885d267a214442587b9269602cc4f2c47f26c1272e22e885da67a21749884903884a0a0c481496382ea0e6a481c903084a158400c822121be506418c868b217e0f8486a83df21a61f1c15697e108ba258a481c4250ac2006411083e31206435c2bf82e328ae41f2481c283084923ae2c6933c891756245c3442591d6240c2128b5710a21fb4425934b1cea15c4015856113964b4c4f28695229e0bcc17f927309164a4a4f2c3e125861c5cab392d0939722ec8a7442591d6240c21285032b5a0c14ba989cb0a4e24e41d880c716f20ab451787c72eda28b24e5c30505f200842b085692c7a506489f8f0d1f721b84886824922dd256e3bb96d08a070f8c256448b86e20b72212c8eb07c2122c2128b5710a21fb473a830522bd122e1f18b5710a21fb473a830522cd109647589030a061094294899a884b07f42b8802b07be0f841f182f9060a14a4b1e913f22ae16345ab82df05ba211c42793211da60cec4298a2714464434245859f1d4610943ee450387c25b544ad84e70a06289a4adcb5710a2))))) (q (q (q (ReplayFast.packedGroup 6 0x82c10289bb135629bc9448a6a937726ec47c49ab91ea082c10282072ce65dbc3348ee1135626fa4ddc481134126d610582072c5126c61028207041247ec1239198935708948c349a3841608241d683b712ae258c490499f94c6267c4d1898f1339268e1058209075a0edc4ec89631289267e4b48207055a296c4cd8b7914be1e742df922a933725a447a820b040e0894b1489b8932f0d64a1489b8931f082c10282b0931b149c5414983841608141ba898293170da4484c20b040e50a21c4c95506b22642197c1472f610cb61c4832d065e500247ac8f5054e24224c3c78d2f9526163c4863a93071a2c18e497d928a0e9c4ec491791fe23f41d388ee921325f447a8749122e242451b847f1225245e47a8749122e28ec23e8a5a9213120423d890892fb0a9447a4979a43a4ac412491c092ef07b4baa495f9fe23fa47f3495387525e9a3a4c0f50c4e1d22491c249219923d64c2895f124623d44a98979040a08243c28987131e25f43c48977050a02a4900850d0a221cdc3838982930f254c4bc878512be248c1da8515130e25dc3e389831c0a26260548884930f254c4bc895f1246221405492009303082c10292d9239a0bd493a497d84160824a17497b85ee253a4a1c20b040a0c8a47ac205041223d44a1828492e30344442496b818a0a124afc20504120a14068897c92a70aac15688f591ea26242408984929f082c1028ed923a5252e91791d3048e415a3e3c1810f8d251e2188cec92870324152897c927f1884150493980322c7c9e249338eb61d4cbde839e924f37e46f5847b1bf9247e5528a9d09b62a8248dc0190d061d6cbdc932a922b00643c685d3286124466ed8ba30a26373a486d4a9121758bc47348f78c3a228a385c59b1f51140e02095fd07d512ae0ef853f0f1a186c25597cd0ca212c2255c70b0956140a478c7792bde0f3a281c61b0f1a18ec00c861b01e6077c29f93ab0ba6171c20884710bee281cbea44ab80321c2c255861b0f1a03ac0ec863b0ba6171c28184332faa5ea49dc470b83b2186cbf984ab01d6072c0e995772cea01140d144ab8c361e3407581df03b2072c29f84ab0d565f6cbf997cd11e223dc38580cf2cea55da47bd7a92aed23c60ec84ab0a7e186c3c681df2fb65f34bf986ab01d603bc0e588f1140e1c2e00c878d0a7e077c30d876f06ee18ec38597d50bf20a12478c0d3008a55da476c3b3176d23ae2978f168e1f093c8c5450b808a0a12274c0190e1a1c44bea44ab8032186c3c680eb03be07640e5853f095618ec36d85d31f425ea40ac44ab8c361e3431d80190a1613a430d837703be074c29f93ab0dc2171c2e6850308661c2c255870d2faa502c105839a895710cc38a865b09551c2e0ec81cb2b2512ae07a95b5050a1134255450b89d2186c07980ef03be14fc47593ab0ba6171c20884710bee1122274c0190a1613a4387870b2faa23ae30d851690bb0ebc66044e989d2186c3c681df0a7e1dbc35485028ac307ac0f481e715e5142e274850b0ac11f1e10582090e260e8a2b0c56b0a0515460f481e711fd140e30d878d01e611c4be5841089d3186c3c681df0a7e13a49d5863a89d310ec218861b0f1a03ac385863b00325f54b8d8884898707640ad449987420b82247c78f1fbd10be1dd816b196110ae3bb854887c7199c332966687c31c24a0a43df84fe38220cbc57f2cb21664a2d40c78a5600aa058c77d2c2100ae3c494f2804f1454a064021858a0c6a00cc0210a06009cb9d8019143600ac4fe848f01520f2c0f8878501620f5442087d5141214a428d89332dce3ec450840b193e2265a013ca1500335cec215802b09d2006452e971701520f7c1f0896b11ee2454013894703ce1064037847f14725bdc2398987286e0354733810313765dfc3dd40278932130c29b83e107c6067c2178b791376031c352878303da0d641ea883d1072207444a93750de20ad49e3839f14a61c044ed401989d25cec215802b09b60064534848f134625c451680a90a1a149c294851b14da252c52a877716f205ac063835f2a15006627483df004e105c20c80870f8e0064240852911e100660158b79018e5cec21584db0152158400c848f0a4e146c11081970902247c7028910804f5cec21584db0056009c00c8a2f12be1544247899b127202c4217851f16f250644da8a27018e198c1ac95f08aa3061447b80d289d30f7c4d888f72e7610ac274885d2e561544b9d842b0a6e143451584c314c2261c34d80d72fc228e429385290a361854532894714a61dcc37b81e72a52226242ed73b085614340f6885d14565f8451c85270a52146c06c8a65128e1184529485dae7610ac2a8c4db2fc211f451f44e9ae7610ac48a84db1235119e1da8e04885710ac524442f83425ada215c467141d03763258550805700ac274973b0856136c06e893f085e293c4e38691283110be38b842e81bb13a421584db0d765cec286852b0a3e037452786f7148910aeb9d84e9005621744758a1b28320c640ae8087123623b4215894f120f07cc0d1890383a2056a476c0c7055a1204534442b89d223acb9d8a4d14362174015941906320574043891b03de1a44538850d076a241c21580fb08c123ae247885d938e00aa3a5c4e30ae321d41f344e989d228aa261c3bb07825cac4c3402b89d200aa24cc60d0c1e28e4b7b89868057) (ReplayFast.packedGroup 6 0x14540c980931e2a244c089886101ae040c03980710f35059e4a7965712b225d44ab892109de14544b4416582ce003c0128165055e06540cd41659462253c335816513cd19ae47a82870566108c4e689e7120a28940b78a2911ea035c0bf81ed07821de4bd38841038a20dc23e850f140e2874a06861b08e251c41fd84bd1441059e0b3819b929e279a0b3c02502ce06564a788f5050e0acc1028209050a03144a796571462273451489370a2a13ba0b3ca31004a0abc272894f040a08243bc82852e3606140ca83a902ce210441c883b0f8622d451486f907521de40f8866b1a861ca40cd940c802f248c844400f804a005c00741658e5628c200bc017129e595c102820912e20594142472b875227320b2ca310752059200bc94f0e4e595a007c00f129e005c496894f0e4f0814104828501a2279a00bc00f002e254444280d11461005e007877902ce20ec45a8017110a0c44068866b14511af610282072a4519ae286850f144a15660bb96be862314344a2850f128224dc06488ef08fa177c49d421392e225720b3c20b040e0f3ca468351132e25a200bc779001e00944a782050412059c3958729050a005c4a280d11451005e1028209050a1de429981f1281a523442088390f8620dc0ca94bb0336005c0648936802f248405488f5050e081410388ef05665c6c06b8103002e11349118247238d066e299820504120a14054866311ea0a1c06880c5056618ac0cd91cd24b2260400b82630425066e28f8a24802f23d41e0801f040a081c10480172452473492c828b0512091c124889520a2040c96a86bd0112174c48c419582ca24aa0b3c6f9125625c44e6416581a22732007c025129e23d40fd81852cae065439381bb02d2059c0b289c512ae2764a508515107a210441c883b102e1f5440088b503361d1c37a86f305260a441128229044e09a44d687ff0ff624244c5800f0ab20d444c9820f0cd604ac188419b8ef2082c10282090e52198c14280a90f8e066a393c94f004a0614b2b8195040a081c1048727105a210446c94a112b227144fb86f9295a1ddc0f585150e520a144a18955132a32fc33489af1cce27fa4aac8f5040e262c4d78225244648a422689e69287198c105820505ee0c8c4ca4727929e00940c29657032a1f54393882510725284407c2050412203a393c7d5129e00940c29657032a08141048727101f203c4fb47278faa0814104872713b2203e4aa95628f8f0c8c4c98ee112f64692393d4a1107622d4a5694e111ea098437c81e90ef21f0c3ea820503f60824277851512d228a43e38727050a02a406481931226044c06b810300e201cc3ca8847276d1f1e2778515040e1f1c4ce82b70cd226e47338a5e8f8f198c4a144f191ea0a1c10282092baa0a12277c77902d2081410484ee832b253c01281852cae27840ca8169129e280c102820914c61e14277c95519410656531851114b228c40ca8a41092711f423d891d055e29aa0cac4310a824b0a012c94f041608243e3839d073626ac378816302ea06545018975138629644a88359004a124c4e784f08927220c421946114c5009647a819512ea26ac4e18225129e280c1058209073605d44a887c714b20df41028423050a271c1d889cf004a124c4079319114e559a249c02506fa124c27749cf8a22298a4e3c205040e08248fd9187245a124e9e785872632124a3fed085031643aa0cac20b04120e6c0ba81631356253c47a89c713b627a41128195125a22144ea820b04120e6c0ba894f125a108c1d987c706fa273c3fe84ef0a5e2514ba588d708fa23ba3fec20b040a081c104920d23fe463c01285e901261ff488749d58f8e25044a2850f11665a1ca5249cf93aa2502407c205040e08248c093cf231115be01e955e832b23d44a7820b04120e6c0ba89c713b626ac4f482250f8e08141da83b713e6144c0ca8285004b1f1c1be8205040e08248c99203247a00944e79232832b1f1c4a783b513e6144c1db8209040a0a1427781950aa203244f344ef840a081c10495ad23010656102894f04120a143e3837d040e06548c78585004a46249e789e711ae4c64ba588a713ca23fa012c0190ae6158c2b7856b0049065600c85e9040a082414280a90f8e0df42b9820b0ac615bc103856b0b0e06549068e750fc64c649e79209004b113401241958f8e253c4f9820b04120e6c0b1839d0de20df440784ef11061f5c7258194901f192c73d880e93d326bc1da892893b725641da8920938f253c47a89db138e08944f449db841608241cd817513561f1c10289af136e276c49449c7929e271c4f4c20b04120e6c0ba87c7040a25644b2892113b7255470249c7929e0df43e3820b04120e6c0ba820723f6058c47a89c7125a25043bc8359079e210441c8837100251dc4ea88d7294927562878944939f4f3c9d98e74938f1f1c4e385150a2629424e3c205129e1f1c105820907360a140548163138e27cc3bc97ae938f08144a7820b04120e741cd82850152074c3ae88f51c0a271c3e8880110f251dc9b589eb08464c6a4e3c0a902c606642a8810927a5253e155894e93830adc90349ab8416081c104839d07361d6cb4949a383920f724cfc1f52a01263e479848112dd25560548284929f0ab44cf85730ac62de44c789b50f3a1a544d5897512e6255433489a3129d26ae2b185730d2a)) (q (ReplayFast.packedGroup 6 0x59406d89c505560ab418840db84160824007942f11ea036c112895681b723d4a468289108206ec06f80db0faa064a0b2c20b0412003ca17892b057e066c47a8205040e1d043078615051627744e882ad055e2714142816501525c6c42087d511ae3ec491183878862275a1c0cf13134108ae10582070456481c15b819b11ea098c1038205230e003c38b922d0b0e181c196c8af0fda39d2144d48d27360a4a115c19b11ea098c15f83d30a66003c38b83c1041608140fd828b04560a248d28381065a1e14a468839071e0e2c44a92790d420e1a1c7d48d1072209447a822b071e1bf41058205234a003c38b81fb24f20e1e2c39356870323d411282ab055a263a196c8f5044a2562144c8f5044a0a24145853307820e1c15b832d0f0a0e04156895887a707c40f781eb125a0aac47743818f0a1df43c089fb14ce260c4d042bf836626e40cd88f504160824007942f13b209844c4838104c61c5c10281fb040e25a41129207230e48b415f82bd056e161c4ce83d3204e04244898f1313ee4d5c1ac86132c6d0f4e2c388f5044a07ec12a803504321f8c3f387950fbe4d2c06f80510c261a8c3009387101216821c0c8f5040e425c1128968836706cc4da89f7128a28a410582071f06291c29b81e90412003ca1789d902d223d410282850152032448980d707022104bd383cd0efe0d441f88a5e8703003c47a83c10416081c3ea81c5033204dc1c041b384160824007942f040a06cc0b183d3050a0324277892b11de05bc23e894128c624ea277c16304160824007942f02d205ac47e89d708fa518c4e843d384160824007942f139a05a449b41b3936a23d427780d7036623fc157831c836723d427780d7136a06cc47782af07a506ce47a819b09de523442087d50512036c06f81b30327081c10291870416481c007871703f60824142922d015217a42c381930c0e044c01f8551a6961e6a277c9b504160824007942f040a13bc49589c50f0a0a140548667194113be29989b50416081c00788f50782081410484ef0ac60a14054971b0cce154433581eb0f4204dc1a7872b8a4e53ea335c20b040e3e0c496893d281a136c733894c8aa31f4441c8f670aa1199e007820b040e1434a7d86be8ac70abc1028563040e15ac104828502125d8c73385d68aa3523449644ef92b21e1483189210a66003c47a83c1041608141038209291a210414281c5015204dc9008381869e1434a7d4195801e082c102819484971444460419b83360ab40cd824b12d225bc155848111e5092e0cd820b0412003ca17824b13b225141c0849387563c4c4ce4381840e08244cd91fa8497066c1058209001e50bc155824b0623277424088fc8497003c47a820b040e08245bc8f13136a1e744dd824b044a0adc8fc424b841226fc12589bd0b7e496a125c929075626420cdc19b062227dc125831d89e2279a125c00f0f120abc47f847d13d6186c12589ff2f96278a125c2af040a082400788f511fe035c315853312b21c5c1e0820b03f6081c3be824b135e089434e91fb23f2480c8c0828d07020afc3028587100a1d3c45386110c261f7a125c92d0416081ca148369132a0eac12543118336082c104800f285e23d418883a5074e24944a2892109261e24157891701ae11f449d861b12625f2c4a68b191072200414682250639124e0cd8311074e0f4e2788936863b262c4944311841208148cc820b248a081c8fd88f5050e158c2b5824b056613c44ae89b1048a092481a924b24b604242eb938d214a1aec92f803b05ea5682125c209001e1c5c315925d0c0a22b44278209040a2d5c8cc419b84160824007942f13b2082c104800f285e066c4e288f5050e0acc1058209001e50bc4ab88f511fa035c49581eb040a1e2414280a908fa274430d8311051a08944d6831d10821f0c08189b1048e092c1d8919706d2264a18ec20b040e518458c835107e2277a188c957100220e458c89c92f96277a0cdc20b0412003ca1782af09e227320cac6910639059e3bb961a82cb5234bd38912804b2184435400f82ca003c4a782af09e1003e0b2800f084600944a788f5050e08141038209056625c4b2b82850152059c0ca892d12a223bc3bc80d703da0f4c420888f0f86040c03789312ec6174c4a6894506225e2c23e84db12765f9c49e4195804a23d4143894f056605944b88167040a082414280a92cae18ac0078551032a247406b819b0926040c4d886bd1e2a4c343024493929e280c10582050f8220fc1e6835106be0c6c4d4419b91ea065448e80d7004a253c2a8816512e2081410482850152595c0cd81030f7a1f4c7d88a62833700940ca88f5050e253c159816512e2059cb2b862b001e26c435e8605114e4c4c531849310d506564a78551004a23d414382b302ca25c40b3820504120a140549657001e108c1038195138a23fc37c816909de01bc0cd976313c6174c4ff89f71b7611f426d89eb2fce27ba277c8f511fe035c4e281690aa2081410482850152040c3de87d3101d066e3158205040e01bc4d886bd2ec63c544f185d3262627fc45389f70ee64d5428a866719b106564a78551004a23d40b2897102ce081410482850152595c00794a11c0a21043e1819511fa035c08189b10bde024c78a886304d10656a508839104a21043e187d51c0a253c2a888f503f613bc0b494ad29c2) (q (ReplayFast.packedGroup 6 0x187e3b187550c46187c48ec6890dd10e0e7b6838292335c145c449178d4a5a5a440c3a91101244e1b389332db20d2c3a889a28bd71e3c4d185ea921346c418596f8920b02840aa97808d131a2433c84ee92034e94a5e48ff8c8a160c39085e90ce222e447ed31902c2315247dc90116ad23e6af582e08d5f1abc0a584d291e7163c3708f0c91df1de490048d58d561ba2407c59f101d230606896849047144c41148bd8936134a453c4f102b101a60349640910b17442e584ee90df52149dc486d889217dc39b48638446500c2d4813490c3474c17b91a490b703cc016483f8a4e1ce22acc51f0ab1208e0b594712d0e5a22410c47f2cf51abe26894bd0d5e0b72000c001001604c240dc2a72b69203e42d83f68883075c220480990da22b23f4c6f70a1e2254444842a8dcf1d8c3aa86e68fcf0c4cb2f82208fa716acbd6440b898a102c27547c7894a195409347bd86c259acac0401980323d1a200c01908011e8600c8ece8f3700647e3474f80323b1a0bdc01902f5146600c85188e9b0064a82474180325ee2393c019163d1bf600c97c68d7b0064a6746a380322aba350c0192fa91a6600c975c8cfb0064ba0466b803219f2333c0192a11196e00c94868c27006499645a1803232ba2bbc0192ad1039600c80e48aeb0064aad41438032050a2b1c01927c9154600c942a8a7300649d7453380324e520a6c019029913c600c8d0e829f00640a7402d803200b2277c0190aed130e32d84f7094d124e00c93250bf21002245c03f0fd1109645e884f27a9101e90882f322250fc6adc8e7487a7186c4c34391a7ea0e3e0e584c287171a643ef43898b0a4e9a1c3d19f2042402a1c2c03d07cd0e0e4088ee3049a3b021c0c5d30d565792199d0950492430a196c1d5084905962af8164863b07ac2ba431183da0f5216ac77912a50afe2c289ca84c70f2c24542618ed6269a115c7072e6d036e2b980da8427010c4bf41fb81e6101a0d9c58d10dd06c60a4853883371a9cbda41958f0a5e62078c019050e23d40784193ac7612d20b2c5672dad045e28d94d881bf0efc41040db8d620b52039c3a5173101c62c285fe801f06c40c981650336003c06f878901b64e2c15782ad040a082414280a9144a1c040b785330c561c5c47a83c103f624144f3895d01ae07bca46884110721f0c0e2882502064de41c8807300e21af408b82610aa2181206fc1950426003c06d80df27f6064c0b288f50416081c4b78373134208ac0d989bc845726d406f421381be26d40cd89b301b6003c06f878b0336084c40d89990326059447a820b040e0adc9038225090225a2109c19301b6003c06f93fb02ca23d4105820711e60dcc4da88f911f606ce11289c082cb06540b240eb81d64c6a0cac205041225ac06d416581b6084c0b280db0e4e064c1058207074a06541a8942906a2082c102831b071106560c9819511ea06c4a30883d1072207440081b303260e940cd89b3131626620d9c0d7044a0a3446a837f0e9a0cd20d8ca29033725c406d419581b625c44824165855a05940c9c20b0412003ca1780db2f2227320b2c00f01b6037c3c5881b01be05940c9896f032a26d44de419591ea082c1028207056e08948c183052209064e06f800f01b64fec0b288f504160814103856b032623cc4da88fb056e08948c1830724264e3490785bf16f224620c9c0db001e037c3c5938b02ca5e440c989b51365064e47a80d7001e036c9fd8351056e064c0ca895d056e23d41e0820b040a07ec1038209044a4e1c77c91f92306200c403826304c20e0c108820f103a071419a813b02721a8c350940e832b23d406b800f01b64fec1a881b1032a08949c3972f066506565bc897283271a740ca817f0325065647a8701070a2c944b241938d3a1dec47a860f078222944118809037e25720b2c00f01b65e444cc40df91ea0a1c15940db84160824007942f01b6059406f89d90926251206fc1650556036c1058209001e50bc06f848111fa23bc1d58f1311f1037e0b280df01b6082c104800f285e27744a483ab0701059606f831d04120814142820b0412003ca1780db12fa037c0b283a713ba064c24089168327082c104800f285e03244e6416584160824007942f01b625f406f81651291037e06f80db0336082c104800f285e23d410282ad055e0a1448b971b032625f40ca892b12420dfc1128359116620f441c881d10020cd43a688d4832b23d41d38957044a0d64459883d108220e440e883710020ce423e88d513a627244e888d70e8e5f9c125838683270814104800f055a18ac06f80db0336082ca17871711ea081c49689c512b20dfc1d582252422460c196860481bf036c1058209001e50bc06f819503260ab44d7892d138a0eac4c58994832b037c06d820b0412003ca1789d9128a26e44fb83ab032a26720c9c0df01b6082c104800f285e064c0d989dd137a27ec1d589a1032b0d9c0ca41b381be0c7415589b5090223ea0c9c92d136a24a20b2c481126e032448b40df8412003c06d820b285e037c4958929074a262c49240df8412003c06d820b285e0e9c1d889ad1316264a06dc20b0412003ca17820503660afc06d89ad1252037c4d7878502ca1e2414280a92402143428887370e0e26da0b2c4f11365037e15582ad11f612044de40db857e0f4c0cd820b0412003ca17822b1256) (ReplayFast.packedGroup 6 0x1843f2859701c2170c2e2863313231b047e4498f8cc654647c996011e1e3d024c5c53f1313308c60e847b08fa30941578a96930f017ca58498383ba073cac349819bd62c5423e8df892ff0abc55c497d8ace157c2ec497b9996136c663497589b631cc1128d1292e3167c3ef496f832e57024b5c0fd274d25a67878ebe92cb06a407f853b0a7e3b9a325c847262621ac13f8eba8587192c161495d8832169c2eb4959852a0a124abc55f0bad14f629e853b2c4525567bb96011e7d253e26d80be924b0d94b5a48b790a21ee428348a1a8420d3a3f3c41928591e9ea588647854e50822bece610961075e01a82470f4d065e2be81d7026a03844a481971dda065c0eb80e10afe589402083eb10964d2c4a0934283af065c0eb87e71db5075e3238197114214fcafc95a303ae22dc01f83051eee3dd4494858d2b9122de76b8ecb1dda24a42c280412b91191eb1695f9032e2284323875f288e3ada450c53f2bf2568cb16819703ae255473c8e9d1d263a6474280430b1a0fac423885312521d7c73e47e79ef60c1474e457d8afa065c7788f8f060a3aca2bec57d032e3b241858e908ebf017cae5457d832e0c1c1848e7883af06a407f8489095222da0cbc955035203fc0cb81d7095215beb008f5883af065cb16895503ae3d647a28f3f2892164c716856f01c204d4127892512aa3a1401995b311bd15be4aa8e85006604541718221002201243f28e571e82062c028856f04fa3c7a0ebc19705c61d7c0eb857d04fa0e843f3947d0b2208844508011002a01243f296031f3a3acc7dd8e731e7239140288115031615be0de87b10add1f9e3af81d704fa0e842be81970fce3ed401c818b129e03844ab8fbb1e72391408a8201011a2494a3f88de929f58b4a248f391e6a3f8a3f3c1972c5a1f9ca24894e8fcf1d7c0eb827d0742065c070854b2c5a0b8c4ab8e731e72391402488df0fce3f8c4238f1b2616588412795350c7a0c9c16d495785c6164c4ab457d84fa065c7c7859305c61d7c0eb83a112ad065e29e853b12ba39844ac8fb5061215f472f82811e4e080429d853d12ba39844ac8fb506123e2c7bb864301c2152c4b29621108e065c46f8e34832f14ec29e895d1cc225647da83091eee190c07082e32916156c0cb96091ee915f629d853d12ba39844ac8fb506123ddc32180e10afa152c13e8f27040225943ef884727aa3e2a4b2c5e91f1525764aa8f3f06123a124acc2e30b22088400887e5009251f4450895906123ddc71a8e5f1eea04542c4805107d6211c0de827d1e4d2566171947d11423a442c483eb10964d2c75585890e42559c1c6960e92af5664b01495592aa255c17882ef05da3acc74581dd039e39e4a24815892af0ad44aa8e9105ee3d6c3238f8f289257e24aac3512c59254ea1e8242929f0a0c739492d82261cd2450c041006e38a2431ced72b9e39e23f2c53d0a7e1db21f9c04107e621123b6c5a70825070e25c89290fca231a0d4d62d03521d7c3b687572792218c11181350a7a14fca1a81c30b1e1b84a108419054e52d20e1c1a9044614340e184b50b1e1b84a1647018b521762306c557269d12563da844a835306a435d860d01c2125438088a12c4a143449684ad2c02191a450c0e10e1622844a2c84f16ad24b64a29601129d06a6306849503521c043af892d2a260ab4070850d039e075c29d9625034e254c1248a0d12aa255c2878bc90b7e2f2a4abcbd30b7e2f424aacbc50b7e2f1a4a9c50d0a765d4c5068b4b168a143c5a1494f8a1a3afc506857f07ca0104785492d8c1a125407087010a1a24b41719625129e0924506857f12a301047c4494fa7921834b1282e301c21c04286894f1ebe56bc0868a0d0afe140a4a7cf05128924b628681dd0a7a1d9429d837b125a0d3a4a6c2a1056525261249752928b143473c8ed7141a0454213c041084e04ca306c7010a1a14f429d8f17021a251473c8041108a21443e6860d05c628340994945ab5e18369e486e10a1a163c3068b58925312e499d48b78a7614f445b8e6112523a624a1c4db1b9925062f385e91da2581c75d493d891212ba49bc53d0a763d547308fb6926719c42ab935e925b3984256491992322ea2457c1131eb11ef609787cd115d1cd677293388e031c0418c93c88e03143429e853b096a3c5c2c995988c2b07c426d869b0f790a260718615051106a60d4875f0eae143439b41a9835214340e781d70a76069c49643d19bda11f458b41a98a1a1d7c0e781d707a23564306893307be06a2306c75f0eae1cda1e8c73519aa14fc6f3860d162224dc29e8def0e6a33543068b11128237e434d853b1be61c041de853f1bce14c430a893d055a36141d281ed06c21dfcabc83d08c1b14ec6f987010a7e379c29e8def03ba1d9415782a5055637dc63f8d85185a183407183a50f060d7ca4b95f31a4220e44008825052654b49bc49418a7e379c4a0893798fe0a9c49b49418a7e379c39a8cd50c2a24f41568d85185a0e941af9637044608947338d20927b14fc49dcde7126f11fc6fb47358a1a073c0eb8735034e24ca39ac75f0eae1cd2499c53b126324b46fd8df30a262ec2496c92b176e143c5d7492b8a2214546fa49299f760c2c76b48b7916e3acc73c82f51d0922de45b8f5905e63bc2492c04f00a238aa491cc4d0cd2312a490c5270d06507a259c4fb0965)))) (q (q (ReplayFast.packedGroup 6 0x4a6c185913693a719fc19249d185ae13ba4e7c6fd03c527368e3845d2389272e2bf95e2939305540a98650938f05540a980fe80f3013c2cd8078938b0c0c8e949c38e9a03fa4e0c16b0dee33624dfc05b2d3126f60e981d9024d26ee21c80a6937313c49a8427985a209e401649b786b602fa4dac2750bf91f2e01c87cb0f6e51ba2c5c5870b1645fa4bdc97b017d02ce20080b2936714f416e49b191ce399c2d285da935f18dcb6549ad8bee112a4d5c7250c0926a6156837a934f2b7c6a8847d1aa5248649081e293475e241ea49a1952e11f460e496186b208944b0499d88fa31c24cdd73115d10e661cc827a93331c1c0c144e9878a13a40cb499786f21e3c3744995820a03fa4c9cccd198a11ec66549918a2a143c5d0498f823e00b24c5c17d130705e4016496f814611224b4c1cb28d5259e1e3814501fd259607e905681d307dc07480fe90c35f6443090f292c3096c6c3946092ab3b7cb3a4913858a244a4a0d40b08a524e624d851b28cd24deb3f83652d01249e0a3815a920b158c46ec0f10541019e033806301fd22be092865f1e850c3e01b830e915316347cd4887910e4f0cb2848738ef60d742df937526461b32431c0a101fd039e37c83af01cd03861aa8bdb017e0d6c5ef406981c201a23e9c0e10fa51f96070890489270384249476f81c224e23b4c0e12f9d1d9607095f48eaf0384b53470b81c23a7a083c0e1020d1bbe070962a8ca30384b71464b81c25f32323c0e10ca11716070947a8b870384beb456f81c2592a2b4c0e1278914fe07086ee8a7b0384a76453b81c2551a08fc0e1023d14e607094808a630384a0844c781c22372160c0e1280508ce07093aa83c7038429c41dd81c24c920d4c0e126ed065e070876e81ff03840f140b981c25f3405c40b38dfa1ba2002c00d000a02ca070c0e103ba39e429f95f901c2065c45495a31d2603fc0708e9c81ff03fc1608197007a06a49db884710a6038411989290a7903fe1608197007a06a49db884710d21bec07f8203032e00f40d493b7108e0afc2c280e11d2a39f475996070b3e1914ad88e80858357e40708197115251f42c889830c8d08ce0708e7c839f1b149f741a981c23aaa0cbc19712ca06a42c680e12bf214fcb128e952b463a4cb47845d108e214c98995ff10d639f4bef8e80835303840d485851d5506a60d480e11f6a39e20d4c53f2bf2568c4b282831d963b441f2845d0c9503fe07081a901fe12a474c41979c9203860cb80410ad214fcafc80e12b4601040cb81a901fe0b042c293b7108e4c4c26381cf09523e4c7cf845d0bce10b4006941c839f131c02082c1276e211c0e78fad1f7608cc2b744c780820b049db88510f72073c2118965098e3944739808d0a0e3e3a263c9652c0e010416093b710a21ee40d480ff09523cac732808d0a0e3dda160c1cf035203fc7f184a91f6d08ce08981cf0a7e57e407095a31f3a11740cb885302c24c4caff82331e36131c16042338aae155411944c7864e51d20e7d52b039e131a119c42d00120fda0e7cf0f0a62073c11945318b1201041f5884d1162065c306867084671c844aa41cf8b12065ca2b41358aae19c2070c1cf008203842bf93df10964d2c11984232c0e04d412682490a76198c298453b8afe57e429d854b1fc63dc4a248eec8a7757e47288f2328923aea09ac2330846010407093df10964d2c2bf81350a763f8c728854b8c664d5229dc0e1026a08ccb03804127be212c9a5857f039e14c6a8c85310b7e1b047e493551e5d14c602080e127be21243cc857f0a96065c2e094d30c66191449b4233808203849ef88490f3215fc2a582331f5618cc2e0853b026a14c229dc0e10afe152c02093df10921e641198fab0c6617040e795f9049a09247b18ed1289214c67d18fac8467010407093df10964d2c424879910a21f342bf854b039e065c0d480ff0a76170c2e082331c5607fc1248eed128217fc1f185308b87010407093df10921e6442388530a96073c0cb86330b7e3bb43858e2b026a11747f183f729a600242ab81c08a77010407093df108e4c4c429854b039e065c29d86330b7e170caff845d026a0fdc7f1800929a6155c21645c38ed21d5c31d80e12bf21d9429f8e2b049a3dc4a2482830dca114c493453b8ed21d5c31d853b2bf20a0c2298db51bee021c23e8b128a771da43ab863b0a7e37a414184528467010407093df10a21f3442388530a96065c22e800107ed07760cb95ac839f211442887cd2bf208cc2e1853b28fa0104afc819703ba073c0ad813128920c4c45745c390921e64070854b0afe170c29f95f91316171461a80871041171629f95f9090211ec0438a9a8a7721443e6896f0082065c0d480ff0a633bc425488628467198ca8c8233098f3c3c49b42338fca25a42c8858910964d2c0cb82330aa6165c2aa860329a618ac35d85d68467198ca8c884b269608cc2ab864526be2552119c5890cc6213445887e512d254642c888490f3217144c788472616214c0cb81a90a6214eca6986710d761dcc38c89610bce178c2f4864712ce576c119933b078204f434e8899106e21cc27584c709b6310a323d5f90c8e261a4b3cf072c0e3bd24b0c84b2696211c29f86030fbe258423d896692d325bc33195191dae58044b447e590921e642e2898f01c2152c9f395d9132117162c495f92c12) (q (ReplayFast.packedGroup 6 0x4d6a711c6551c4503a61e480e88bd70dbc2f548f3862a23ca5d7c65d175d3b2e20a97f48297052ca6d42c184460b0267cc5b1032d14de29b8cf888c3144c23040b586ba02d2217c535085d24be2f4892e9c070efc701481f8d6e207a64dc1f1193506960f981a48ccf082c3334575ad8615d2764c47527493b1e57587a51b093afe1828307228d3aee01689d182f2274252cc1f3282e26e2407c18508b632bc5268a5904023aec889913322fe456c322858900b2203a75dd41d025e153c2c487c511fa4a2a75bd5eb1cc13ad677982752d6128e60078a389d673bcc25847e5813a1f92755c36911cd3a7e25884b50a3e129a27ec4fd08a53a76229844b1d2b146c22c4bcd979a3a541d983b516c505361a596c30299290e5218207068d3a663ca9344945f28bc2ed4d899d3236241b08d1f1861362660783631b113a665f18d1f19693a5665d83b717252f365e68da5076233ca749c52f09f212c2508ca111b49193e3b9864e8d7b5b0c35e49ef93de0d4cb774601a69a1802748c72117d5274600789d107413a2e09080fe9c8b3914b854e85859a0e7248ed29d217e4aac15f92a08033171c3c6801912393a0659e8c29076a303273dc02302fa58725b6cb9706ba2db2722d7071c8939e673d8e7897fb2ff45f6835b18112e065c08e8119760eac6a34e81abae0ec46554b819726575c5c04e7d998636dc6a78db902da344273dd79d076a0e9c6054e7996965e7c59d4e7385960e6a632cddb174635ecb4d8c649ccb58f48a791cb05e649ca632cba329c2354a62ecc8d18ba322c62b816d18c935365f38c4d076e2d12651c68d0aa1274613a89d1073d217642e8ca280e701cc6a64e5f8ada17e45238196829f053c26a4e5792320ed4728c3a71aad28e62a88a389c9f303463582251a09392e39394149a3731e41128d1a9c93028413d4e459a7e2e2c1d78d8a9c6b12b408f8f168987130c25a4e2d96ba32cc1da8cd089ef13dc2584e2b856a52b2714d511049527fe4ff81969c4b1c9c1194d438e12350a702c7890e6d37f630e85ac9beb028c2224deb94020b826ddc5cf09dd361ead691ca9aa305f444f4d438d22505268fc35f06ca02fa487c683121e1d6ca0a4d138e0e065a687c75d0e6d3366ad69010998f331c66c91cf04a2414a66cc25304ae4042663d297236a09548234bdb97b646d48c3824d239d2f6e5ed8253048a48aa660cfff2212091c8794a1f8eb6287a65fc1790aed185e31d86170c321002658c967014615da657c58526ba180a64bca352d5200b421c84ee98e74e94b344c718c2e186434486e6922b4db448a4c55844608fc160c81105812456a5f85508d03566c3408914986b19a437b88f0985718ec9c4964294bb1e3431b86db09d112ce0cb864b09662972480c9011f0530463a8875d0c75286630c8a18932348d497889cb23cd24464888991175214446ea4bfb9852308c28a8b3c97b74854124929697ab0744053814c978f36cc6ba8db92d2a2e6a5d7c39702420b825d0c3a102f226cc1ce4b99878e053401680ff02420d3a4b7c17b12dd2e460718e4e970f1ddca3449a58afe26942e04b43844a51da504c2c514112c966098c4b180a2d143bf9200953736bc54d8db6963f010483646b38d6616d251ac14b14690cce1999086955f1874bbb4a9b89b636ca538c6fd09d10d561e280fe81c30d5407047318d061cc2537cb49166e0d6c59d4a6d8eb21dac31d47ef849e166c3f78f4a94d71d4cacb4a69823e12c24e5c0430b3609244e54079849e01e2533d0252025005e00b909689fb112c27e845894cb028c0bd844a94c7100c0164a61a342464c8eb91e114bf17bc049845d262a57fa52ec5f70e29296e278815a94b344849238f0f24c9295e028804f2441295601b956b00ed294e66a8fdb196929466078c2d18564df45ea485f88ba4c4442f8484949f332ca068cb2869b1adc0a8834d06263e0a526d2df22a63c3c93c4a4ba45a415412792da881f3e0c20794bc81c3038405f8365192d29265fd8c1906b6314a261c4c30961291e2d286b8948b36bc6dc8cc31aea36dc30a8db294871ac41a54a418d62531a51fc1cb02b528f6358834e9477348468f847d159d28e62fe84ee946f10cc2fe4a35893e134a250c4a10a5d28ce388870d110928c62b7938c945f50b4ab24a2d8ef61b4a515c77d0ee63872514c5890b1a16148fb4a278b1e191c34a4a258c8e192c2584a238ec61d543744a218b4e5f4a500c3c5032e06a60d48a00943f17f43a74a1b8eb6286a50ec5151721286e2fe86b09433185c2008eb4942b10d498d4a11997619a46d14a0f9a3205b46ee4a0d80d21042033c0670479282e60f8c0d1852593c6114a0986d2531a503c2c1048528160f581e71541280e1a181968d5f06b43574a018e1a13ba4ffced50d6613ba167c4f1059d1e9623e8d8280f71e9403d49fdaaae4faa4fdc4f52c09115e29384568d631ad435884ee93f305ec28449f7850e23d4312862108025a424f9c5f7032d1b6636c86df032d27c60cb83a30a7a1ae24f7cd0506ae35fa4f5c09d01ed1b0e4f586c325ba1b1496746c38d861b2496949eba5364a5c360929293d3494c360925093cf003c3c486a30e6527962d8919093c71e1c39949e183a6072c0d349df982e136c60849dd8342067c07f49db859600b24ecc2ff1e11275e0f9889e93ab) (ReplayFast.packedGroup 6 0x3a8c8ec4c699f42129a419c18b1065302e6348c0b044a340a909cccd1996120455c4b1f80862c7a908c4b1035a21825ddc821150a11fc5dd47678eb61d8c3b389fe86ab0d5416e520baa8a2fe482c5209a0b22fe439d5203abd63bca8ffd1cd21e606348444c8b9a6a322caf69386995b2d9467b83af195946a6a3a8bf9082d412e052839504f539166c2904b17612e7629795eb1c892db60d0819f0ec9266611f82c10e12088c408823f047a019c160801b003a2662537cb6d14dd2dd65d1847d17392db65b6836506b22dd2894c5e90bce4952365c77d0d950bae894830305d6449a894d15505d249ea29cc5392252414283ec041006e3ffa036c4f100d9326635888e694a7143452949efa8661812431c92523510d6e4f7835a813b0274431435b817e32641ad8cb2a0a314e48284617801e185a6e2cdc5161211f46ed4715872a1c52354c6a920f947e62f491569f575c84b948a7a9c5b3eac71651ef952a29cc1da8aa6a3db00f471351e9807a475e2f48e269337266c6bd51d5a69a0fa2335c00f0f1219aa8d8c43d00592f560ec8bd4a35311f46a04b27a82a08ac59351a785e20c248924a01801e28043ad8e08a33f0344a5549dbaee2276c1ce5191854e4e928c7c67b0d1a13ba267c4b1099e40fa8c5c2e11de64eb28c4c78d299a18ea8c0c65101a545b610e8594a2cf003c2999414a2bf308459e8c0d08ce30a252fd24b251e485452f928ca2af161c9b78218a25b43e4069512984ea13ba87cc09b04ee17f2024c04928a118062c2860107d543d633f849d096141e683c8c0d17c20d8461341b7acda06da86ecc4b18260d845f350d785060c9286ad7532369434e00783c514021d6c51c853d0739430e2c2830e9a975ad46a547158bf21c52800c11d05b93fc68008ff0a12b07e43c883dc93432684611508b828e52f4be9824289270824249507d8eb61a9c51c4fc59f8a2a9283dc5a7141941e668f8d7f06c632ca4ddc02d137613ba831d3311d9d4186ad691bca0bf11dc07994b0a0bb15bc27750598c4e416282dc0fd152d416607a82a0a0a353a4277503f896212d426697448fa7065c3e986b886931ac41a445718ae2138281cc00b07e540de01b8076a05715fc2c292b0a053044c1f950258b1e175a810c8850bea17e40ee501783a60a82809c11d05c119ce9d284188cdb19cc2a7866c9d933b24a1a45b18a36251a269d33b23091346a54932f17f2134426985b12cf1402e09083a0a00357148e582fd23d927564ea91b49fe346f4949830725593fbe08e82de9ae70eac1db8d729e2b196c23848339e2a20cc1dc4fe9989612045524e579cae393a7cfce791a923e7c2df8d4a9fcf5fac2584e1baeaa0f54b7d8e1a9eeb159c0c94d8bae66362a655ccab075233ca6d5c3a50766357a6a5cf751a960ebc6d54fab9f5636041db8b889f131b7c3238f889fc7074c1d04fc983261ed27e3c7251d393ef622c845309f626b27ddcdb91aea0ed45cd4fb7ab5a47ba7dacd5f1b160e9c5db4fad9b663f6c6ba4fab87660ec45d44fa99b52143c6ce4fa39a8e0eb46d24cd1aafa5e946684fa19d0a060a7cfce791a9216fcb5a4f9da5a218cc96744078492101a703d1eb22e20bcc9404c7d8c764e24b74466b8cd618ea599cc7d15592cbe6a0847d2e852c765998b1d165e11fc7034b1d88f6120458e4f9b8eba0a82534ca6903253e4e4118c428dcb1b9432588849acb0ed46b24f8f84924b527c5cfb30c7523b64768cb516be0ed466d4f898e2a1b627bdc16505c12186b39886091db23b46c583b7171523b61d888ec9eef3b648e74f75ad6a2e5a7b8c5212c093db6615845289db05ac2764f6787fa3d8e21984ee9daf074476b4f5f90360a127adc501094d3cfe25a8f3f09613d6612297529eab1a2c25a4f4b860a39d250dc7631435382e2ad945296672ccc70e847d1c153a2e0209458823b04747454f47899e105a7a2cbf12c3e309a3dac4b1096a39a427a87b49e835bfc32a8355824204741aa82da9e7f13e42534f3993e6112211ac59b046917ce2f985f704662052797c04728a2522c2c986ea9bd33c4c5ab4d138f16344a4f9c5f313e5337e28d953299bb2a3c5f4848117cd24ee49d939d162611f46f44abd99be337455e847b158510362068f190c4603aa503c5c3140d3cae23984712a8a072c0ec973e894312842584abb99ae2aec2408cd49e4f43740c5916c9e470e4cae682e09ddb09c477647258aca15742b689408d6b1ad4a5a40038e4a06440014f1fad56064a58fc03d163d24ee49d8b109e371d6c3a886e49e173c2cada4f1583161f2a789d3651d453c2ebfc96049e1340ac6d949fb88a627ec22c49578ace255a783c3b51a79358610481251de609cc0164c37839a068a5dec48108fe3582410cbbd150e11f45e44429acfa30dcb3e882108513c1632d84769df330bc54c848118593bd660d8db70b7e36d2778cbb30b7e2ed2776c23909dd3b9e1b28b1a9dcb16fc58a4ee18b7e2e1276dc5e7195d3b6676c830505da44c276cd27705e6454247cc4b10646049447c84a69daf07240d144e98f1a13a213cc20904f121ce35288728a9715ec2a548ff85e223fa217c1e9085d14660078518822f003c08b48878082221a76ac58707193b4e32a88f88a3f147ca994ed1807a3cd20b2c56d02c93a163868e8494571dec5154ecf83d6))) (q (ReplayFast.packedGroup 6 0x9fc19181652e923bcc47c83e12826336c2e786390c6e14e48698a01089a3a4a66dc5951822108451c8c9781021e825cec2a7096212841b48323050a2e742e485cf1d692e7677b85950842105c75a8155010202141fe898e94db502c05284a500591286171862b001e087410d8313096a12c453685d30b92459c1b9836904fa0a0c31c863719b612845ce810d093e129452384ef0bc227cc1f98caf1d4d2e7625884b51fb23f9c0078a81173a10540408c971306129c512822d165e2ee67c68f3d1e1e3a325cec4b127a6562c20c8539144a12cc26681928943114c2504b2f965e5c2c6a5882709b611f46b28bb88943128429784f7147129b625884b50626086c10e862b06a2003c6088421082e19ac536959b0506018415682a704fa260c66d815502a62e747ec919501fe55bc23580f6973b12d400784531fa640fc2509225173a378c526927da25232ba5cecb9d2196293489491ec99b753fc0f98cda965f2cbcb855251995e4b5a8f2c023093e053a357d4bd0d5d05261e381970986052493e50158afe0f926c8c3fb1e292bb65768d91090249424d9d2e513652f965478be508fa2f9a61dc47d18751c3e8f2870f20292e5e7f6824f212d2e3e5cb8b9309b62e3a9a2d345017d4db604088a6a6d72c4426d8b0ca6cb145458b535f8046274413d4bbd977a35b29aec6c92c3148c63a99230a6b71be4b6953578952049a9a6c1ed291e040a4c1c39b192a260a67cc23f0b5a4efc67c53459586136c55f476d8eda1062914cfff22a209548794f8fa4523e3c8e64f519ea24cf26f1c9812e16209c376c47d09b6378a059c6fd0dda172c05949bd854226f446e504b87fa3c12795c09f1e0932a68e682f324e929c61688ca89283173453847678ada250236ac7670da92a2e5b58f2a925724ac5454f2381423c8a689c0f32a4d0a7e031829e8d67188c35949f18bf6412a3f4c3c31a2515ce1e289f0859f15cc167422f85ee08ba083c44d020d14d629a87e8943f1d8c50f4e5f8bea397a538c78d14e132c60fb8cb0928315944a049c18a262702436c09b10d914de1df853688c307a42305343aed65d424fec35113f92eee3138a8187fe2852336c8b10cd90ffe1ff92e8904320845dd8481150106469988191031e41d2540c82115022eea482c2cd1209402e16e900b05b54cce0d3817102ee129a998d137252a063485d4bd5819e012a1a5cbd506953afeb918aea99b7020428c49d599b632d41d48ca6938b27541808ebf138a43ca75fc2fd05f6440a4eac9d51d7e470c18490f0a65b0214995c08100591d9e3a987669ea300f47a8495d92ba1082993d5ad23694c960f796a486030bfc17c830122a94c8e03986c3264302fc175c2eb2de14c561b2835d15952b9e08e82d895175b246fd4827ae86209c57383a715153e867d091c4a5fb077c3b5931aa4c30ff4311847092cb25948684cd399aa136c669496f8046049c251844888e7074c4b7847296832d145a484db16811cee5fc873b24c14a9623a93a52549489642d8cb98cb64c6a654d30500592d866548b6119710a7e14f823ca443488425c92249e3f5d2478f52b1a5620dea97ac3c72b213d0e7a185671f71263e00787e513d6263a976c1d308ee2992974c85b08ed4b961e282d8a5a70824b028a15805a216c50a46598b5e1962576caed15e93cae0078f650f4104be3e6812e98c70e9c631474f8e9e52e2579d5b51e552bb65768af2a5070b6432e83a080cb019407b4ebb89b6339270fc00f2b6a029475d4d63ace237da036c06d00592d8e240847d1ac529de5b18a7709022d926b9d2e525a645cc177928297a72f2c1db8e1e970b35cc5e983ad17094b9e6298c4b0a2a2d22972d2e506120bdc93952e5a25e0bc48a752e18026088206fc2b701bd4b1606b8e02a58700dc0208ff6a58302f495cc0cb00594ade05e80cb03e6229a95acca519660e9c5ae52b18d621afa952c47308e203ccbb352898a5606aa93fc1d30396068a93ed749069d3c1eaf58c950891394619e833f072e0cb407f4d57aaea355cb8c8ba89aaf0edc1d58d56923324647288f0706fa0ebc48c52419afa377c1da8ba4a0d341a41239240a06337841db8ba69ff30954124903090bb473c8e586c123a51faead691ce84c709247fc407390ba1fac131807295db11ec2408aeca4c34e9411e85ad00c611e242ec26310ba1faa92cc1ad0959495611e93f32879494e54b8c2309023092928c47f1b1d48f63078898972308945c8485b81de216a91cc375056548de0318476a46b32d45c583ab1a7d2dee1d28b7aa46750bc9f681791c453ade75b933ea4631d542da40dd9b0e56b406e51afa5fa36d28d5c18b21fd460e8d58a72950311ec54046bf8d7e0dea708d6f51a721a9470846b3880a1aca806d1af2306093c806439781fe0e5c7f750e38316438a911c08d061d487682c82b2a41323741594fa3aea64732728ce511b01228635888a09adf48241594cab99563e8c1d983a51add478ebed932f06f527fe0a384d50ea627fa655ccab1975405e0078e850736158c80b4bafab7e2eba482c2cb120927fe3ad876313fd476e16e814102b12ebe11f8067175e0b028cac1232ee5407e80f91f5049e46528d5caa7075e2a4a7cdc0f11f35467687f830923e903768f1919d23b603748d551d9a38e21ac8cc4fa1a57609249104d03a32a) (q (ReplayFast.packedGroup 6 0x412c0628ad527f2163c007881512ae5af42eb942120ba16942d380cb001e02f439f90d3266612b2869c0c5039607d44a6c27f1299230e3a988c29d77003c75d504ba096163c56a504b80fe412c3418ad4a09714ac980886d001e17742eb89572982412c49d4c3783aa30da846c27d24114176397872d0c8e4172436d79110d941163bf86cc90db21b4295904490db14ac30d87892716003c39c87370356163c299886d0b4e278423c5045a9ee0abc00787890e6e1a8c3fb503f963e0fb2800c03b2b52596a7f1d55f29f20e327b1c61b07f6105c23896a90b9e17247b141bb837603ec0cc4fd1a08640f439090449f971a8478d42f5a45e461c17a92069ca33f2c36486c523e90d5672883549f2f157c2ad96349f1b01fc7bdc0471a89052615781489a7314ec69c4f77810a01fc02f82071f2e5014120815b0d5a55140fc893b08522bb41af8abd0aea5abc21c8689110a1baa79eca351d36216a793c42308a53c8e124908c9def3bdc3c0966e9def31243bd8c4a8edb1db4210461f8c3e11da75dc74113c53ad62f48268901b2034a504ea790865242687c7551a1d123e24782b29d1b163c37085da9d0b005400e80889caf016c07b4e4783a6144a682c3bf0776341270fc4050da937b61a1823e9ba7062c7684dcfa33618026e1c49b1261360e6c195551e4d360e8a790cb031a4b325aecccb16ba32ccade8cc88b5716ac9c94d77974e35fc6e984671bc135466be8ba51ba2119c6ef40798c6601e269ccfef069d1c5629e8715032d346eb02839a97733f9ca864657899a16bc32b86b896f709dc1424a6d8eaa1d743994a038282056a3a2c7450d991ad61a386b5298d09660e9970f04b126deb7682848bf34ad42bbc57707622dea1ccc32917d90cb638489e28143028419685f90731265659e8ba70b7e2e924c7c5e901852426484928b23ee0bcc8bf47eb840e01ac01641f78146111a043c29d1405020e08e898e80ff021c3f5807f03ee020c06285188fd7021c062923a8cfb0bdc96e40bb9eee1faa043c087021202ea2bbd713171110361c98ae686a722742bb4273a4664f4434a40c38b06391a05dc0870176003c06181f7114d057e341883e820b0d4c1b08d3881c73aec05f40b9936e327a043c0b9010e076408293f6810f02e40fb951b02be020c00780b903ee0aac206815b028213c40a38a6d0cfe09cc13e867d054a0c5c64a82af010e1a2c348958302b6051c0ed8bb90a1a038c4ca8f0881c7051c0e88e951232038a5dcce3508b210f47844273850a0c6c13982e094db130c18f97711ef5103605c81f7124e02e40fb815f010e1034797958f01c2522c2af87a302b605040c98a9a881b0a140af80870106003c05c81f7055e056c27880a52e961034b7e8f08932b10f4297498fa0025b1c4d940e381c6526c407c00f09e1038e2ee8137249a038c5058d771b8650344ba898f24351e1e78f832082bf02e40fb815e8ecf203c61140e98b7e346a071cd7b1b7e31d45d18dcf01c6376a072ca6f268629240738bfc817348ec0a980b901d21d9ca24808703ee03941b98369062626543ac87610e6605f640883c51cae2ee2072d23b02a602e43b3944903ee51f4155817c817348ec3b38205289212c4536919503a612d405c80e508a63a4a072d4492d9a20fc04382af1aa102e691d8767040a5124258812314da465403f808302f607540e984b503ee522ca3e855f094e0aac072974b06f614bc3c380b88ecf48ec0828285010e054c0fb8d830ece03fa6c1c2af2b6e4bf4ba58f088ecf0abc152923b020a0a140078087014229b472496f32b6a15743b38d51a6363c22669cde51b06208c6f64cbf9db23f447bb40b989624bd4b4897bf017132c648d89e2973b3f9c253479f8b121e7a5c0cddd174a5c7c6eb4b61887a23aa569d1d120aa55b4916442f824610ba24ac1d503a60474711442f8146140424a415f8216057a071c0e3085d253e5b0894f170129c611985dc8aef3a14277449fa506476a207c0ff023a3c8a0bed2f513290396043808303ee127c0728577113e32c40be933f103e11d42074a6d82fa32fa4c7c98f2dbe16fc6e1498f983e203e6eb85bf1bb11aa62888c448ccf1a74569451383b2049c42d44a18a2614546214149894205243c4800f1bc61cca250c5d32b3505260a484a1055a0dec9e6800f054e207c48094bd0806504c1e3880f010a1054354866718223f8a407c42127a6173c31c86370a711aa604281551aa200b2339c9870ce5052615384a1055a0dec1e384b1096a18ac0078a710b92173c31c8637144a3a3427785e114da0204042898702aa51f420a814910c21d6c4c786a9050a3f9c3d0844d273e2e74086880e973b1d6c007827f225a11343544a6d89620dec53886390c6e3a341e38a250b9e17241538145096a10649e993b9274a14e40398149173a21846c38a6d04fe1aa42268fd494db0a145368cd2973b514413e8013002a3f243544a71854e05145358421082e2e740408085274a0d3c538933e931f263c70f96da9d1b39846d5933e9bc71a8c60846a98d52286c1bd4daba6e60cfcbfc4cd399a602fa6c5cdab1b1529b622989fb009629b26cfc63913e5336e235935894db545c53648f995b623e45594b9d8842105c0308f8a943b2bac7ed8b10940328746cf48f9844a2a92250c4a1001e12d42588369173a) (ReplayFast.packedGroup 6 0x3409641c186d20c82001c2a922065d4c103917d0382000c80342078552440cba995ad04aa094c1249007228e4454103958306762182103c20722fe16141f8908307d2211c98c8fb687e3110415491030382401c00183f0888345f4103917f0b0a09fc436912287e30aa4ba99102855345fc2c282a8840f010c01b91030882401a001c24704a244540019146806b1644380400380060a9c2c54003a2fe25048aa85a9047e0ceca58801d003600449d2915d1bda081c0e090071d5e18ac2b48b6d0006420c141910310c200d41f840038382401c75780fd0006217c8bc916509f61934225458b9d5e0a7414a91230b160df442a904b06fe45522c5d17f0b521f8c11f91350b15250689a85a9047e162e19d91030b160704803803507d221443f691552ce639d23f1c1c1200e3abc1438295053a250489185e9128a420c1419103006a162c13293190fc6086417189dd1f2e21824eec5a9040e175c2ec8a33046525160e093dd200d250614a9123053a0a1c75788551282420c14a91230382401c9ee917e928307048038283220600d4bec917f0b1617a410c93b304c9215619d95cb2cbe007438586e30c725082326cd9f0be517be2cc88550f3221941fa85c109b6120a220c1c122fa45fc31981c122fa45fc2bd827d0506448c5318e38838345fc2c281c122060aa6141827d2106298c8aa80b7224507068bf85ef2172011484181c1222a261c73b82872246594c4a287fe8383088c03f85ef082a3b2c0a3864d038211acbbc820d001e3abcba995ad048a0b8c8a38155113e277482c82a914e225f41cb97d8855317ec31c82a9103611044a0837a93bb0b8c75789dd0c720d5443049ddacee0aca2f7c64d08b61634021915d2a8a261c1f48f1322290706326916508b6277489180930bde07024eed17f0c9a459422d85e704fe420c04781c08c9b163402195a322ba19348b2845d07d2211c42993132bfe21ac88a97df2245225e4fd931e8c9b568c8ae95ad13ba45cc021858d07d2211c429917f246a445499d84bf1d46118c494859f10964d2c32691231fce5812326c1fd1d623ab42f48ed526aa1f7c3ba86f3112e193415a97d8a46b08343af8f3493bb45fcad180430b1a0fa4425934b108e4c6403f914713ba44544c3805f0b52571c14391232ca64d5484197532b5a18ac81c83631eee2c6a4eecf59228d041e23589dd020d3ede14a82872ca6448a33ad2851f6d18863108674a467508440a83489a770d941ac8d3aa4370e9c53752098f1a1ba28fac07f0565428eae98fd69e9b17a498b4e7b84fa0a0c8514a2bae2a0ab45154a138b0a4c5a3abc00f256d069e03f8a1282e307cc007950f2a9e4cb49e9409783e6003c0d381ab27a6025c0b8804526551b7e9ad88f08a27003c0f9815b02ba0214a0b84f085af003c77c8a81085105d60f9807f001e0f140ba96b705ae1b7c28981590eae056c29886db1e9a47d42e88a330b96021411989d101e200b442d87e52d8e39ea8fac07f03e6469e0ba83c50b8a0114a274f4d801e174c274861b0c3a3dac07b4f1b810a176236fc1f306ee1b7a16bc1f305ae1b7e0ad851383e6003ca279417019613c21efc46b082d0b5e16b807f03e6469c0a9875702ea003ca27941711c2032c0d3839f1cae3c6c254851285af07cc8d38175078a14c400783df05ae513ca0b92b887bf07cc0ba81a30dbe3c6c1ef46df83e605d48d3807f2d6e0ddc16e8e8506f21b7c0d181a70046054c3ab83c50a6254748fa900b1e9a48243b282a7127548269c48d6ea3eb0f141ca826d0db2395c8d9c46f082d469e0f9800f256e513a8cdc27f074118a614c86288a7b0c7c99043558a7a0d52809c2ed2b593ed631991be9ec356dc7b04e45938a02fa6aed6031389356e4c593ec9a9f090c2b39012809b00240268267050e090265ad47d02b92df63ad8753058237b2342c753067e26ca234c68508d20e9c5be8d5b00fe2bac2408d8496fb1a1423483a7196911a62348d5b00fe2b842408e4496531dfc1b28b2888d3353c6ae84691f6a2df434889e69abb11a47da866b16f930060c78fda8d0b1a143d6c07f14fd1a165c581ed16fa11a47da800f233619ac60086851aba1dfc1b283d5107a23143d68de317351eb62db94150cc61b3434b869d0f5a15a2342c00f0d0a392a8cdcd5b176234fe03f848114fd2df691a8d3f16fa0e945af4d3f874e0ec46534cb588d23ed45c58d3f075632d40078691282a378c6ba446988d25c245c54469876a11a2503d3db299a281a8b3c9811d8e0d94b2a4aff960e2bfc26d8b028cdb4ce4181866d109944d62d4824100221644a2896312841434e17490288e6b0c0c39a48bf85e622fa85cc07f082a3512825c38d1e6a46ca81cc05f2c7140b6a0485dc9e6b2184ad64bdf86da0aca5b6c63725d1022603f808881b7081410e821b04de036c776407981fa01e259dd03914a90e361c6928a8ff700f405bc0b710964f521c6d27b050642e413e91350072062c79a9248816f02343fd87b326962d6c05b83af07192cd659a83b7076a2f7a59acb3507662cea56ac7530f221afa531c041007a420a436c5e92c251d062c2863320591cfe8d3926f228d19d638294d0818b03145b6448f8e7e479453140bd90da412c0628ad527f2163c068800f017a1b8433a87410ac6123a3a0c00f03ba1d048d740bd90da)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x114c9cc85f30dca0a942d542d5821616442d385d706d61764098820504fa48e41e4920b0506114c2f984ef1d3a006c87a876c84372d8c5de417d977e0ea45bf410b8506081418c81310b22042c1bb84191ee6154420c85db0b4a3dcca5c958b296e15a422c845308ee13ec1f189ac821704c42c8821b021605f476f410b84360b54098831908325744085906712fa29c4bd88fbd07c7008c0c9421b85aa0dd410d827d24724fe41b581310832482c833803514e242340118fbc85ab04c41b9807f0b22508480e94b704cf3de4159417d883255ea098c37307c604c428d83190962467c41f815502a601fc10e8369008e0c4c102827d04ce02246a28f6b1d0a36b416a885902fa14c242cc183166a5f4c1a942d59d0a3dac1e4901703061712133c27d063212c424483e30262146c8cf883f0a1a0ddc03f8369008e01bc189820d040a0d440a480810566260c133920b15d9099e1338561120a20f4420883b0fe620dc45a82d52b3a21646b896ad1c3121663bc954910461ca470a8c451ad6385c44086c104b90b5616a8827149a216454f9747154d0b56240974d149a0b5442cc63304b90b567c98c4c84cf099c5398b4709022d12133c8b904ce2e0c5e88a87179e216416a426791721e0c13388591796120454448b9972629ec2408b9490b320f442087f3106e097418785bf2d5a2f12338c1e918c10f8e18c84b4871b1c842c1893284cf0f541e781ed104d080e1128a3a82630a0c13e821d000e0c4c18c82e302620e3413390cf215a4294020858910b2080c32285e91c4e534c31586710d760f8c2cb85d684cf0e340988267000e0c4c18c82e3125a49e49228ed111c6263c0c292750e2e3f521c6c131000e0c4c171838d0e42263c390842510b24282212c721018710942ab80c2871b04c40038313071a491c853818b110d0e36098800706260e3485b804127610e360c5808d026716247a841318626001c18c82e3071a080c08988b902624994874837f0072062c09987c52632058499493e08263044c02081310f9221349db48b9a1a24b7c92f803927aa023442388510f2a1f3400048598b1201046ad47df8b12044c3228eb88f3f01fc3fb426780fe011c18c8267029202244df87f684cf0dcc0aa8377043a0a0c13e8369008e001c189831905c608146b782b31e120a1c04091a9130614642348a4d22521e7c20a887b0ce200e41f5941d108e0034089931904ce49123cfc4172d7a237408683f28e3b2c4c7728a988deb04340164671a19a434485690cb266e510c42c45f18f3e594225fc27d22410c3e59c8ee11705001e25f830f0632000c18982e322e244cc8a9917b10f6191436095a527de22e401e81612102001c1409120897f0ddc18785f122b6164425f942d222601642ee82af0bb6165cbe8831900061624739933d108e214c1fb95ff08b6458c4b58fe7200a3dac22545f1897e0c64001830f062644cc322859105c6169c5d085db200a1aecbb244bf863205241bb830f062645c42c8831900060b8ca1085d72226165c2d3915b0b120f9489981c322d60164001864504063aa47529153108e213442987df116257fc1fb83f90ce256948b1845b08c612dc25f84db0e3a1bd4391842f1132226c8bb88370be213d4275825f06fe0e6c6b44e7385064202187c31900060b8c18787211ce63abc212c583084a19c2757c2830632000c187831320e623fc13e90709d5b03f401887af0f7201dc00493689ce70a0c18c8003061e1c842c183130aae191483996170c0d0c3e14183190006160c83b803d07d2211c429830f06d20c4c8938645040639cc8a89475174244248a79149038625c475182bf229a17a422d914b112e446a739c3190006160c83b803d07d238ee425934b0a9638e613e911a861f41dc13e911b1ffe0c64001808d0b060c3a70dc5db0292175a3ecc3c10fb24e1a1a0c34100cd32c63418cb0837f200440c81be9bdb34644898d548527183c1494745878e1adc263473d8e7a1d12121c5672d5e090a6ecc5330e6d367e04690c29b170cec71146d18da202fa6adc1130c8a50fa665c313267d18a60078d5a8beb17d43144cc58b0a4d82634c00f1ec50ffe00a91e4803f007c1ff43978ec20e5a342c7630d0930660a0965c97d7018c71d417982f239ca24ac1c709292e8620a8f8c969707c403f9324966b048c6344b2785c64842482d4611c35082e105890486975b0c1a54a3fa5a654324fdc00f20a114e6007853893b7003c4ed49dd878a2e824eac789164d14d63bb853487ff00441ff465d913a3c1a1cbc65d072d06de2d381b6936f0824776499f9b162752291c52301a2267a4c9c6c50e5125fe6658cc5132611f44bf494589b63b3a4a0cf4517c1217e2248f2b088514f6361853c90ab2cd460c8beb07622d2a0c8c191266243040c591408fc736e42878db08c9b159474e462383f25ada2c5c6870ba21baa22ac50d08aa24c2220c4410efa1dfc6bd44419bb21e146bf40ef9af612046be40eb8c464c6c0ec8a3f01de188c075931b06f211d425582b281df188c98d81d90396056c311931b01de072c0e98471080a169c075926125fa11d42b385650ab61714022844108a626148d744418b8a011422991af055a30442208695062a26da220c3512792114c54d8fac87e300e4103c3e910a21f341038f50855300e4283818b040f) (ReplayFast.packedGroup 6 0x4d403f8e4327f218ac0ed83e91396212c7748ecd269633120edcee31fae428c76c9156826b04ccac2881307920f1405482852b6a0e0c0ed8ee31f023e9c09a8ea083b704cc1c18813007a20442cd822d26ba5d4c76041358316400203ac13500ea204c3ac87610e6620441e283c707920a0c13e8e5d1caa39bc7388e530e420dfc605413587920f1409a95b504fa00f409981db03be01fc9fc95c30c560b8cad695e883bf04cc4e281df2ba63b8c7ee8f810e42527a0efc133007a0e0c408859b1ed258620edc8111fae25247744135815204cc43d87590ec21ccc40883c507860a1409a8fd71f0e076c7b7824d186e39e20edc0012b8504d609a8f331fba3e04390898f1d4104d601e83c9078604d47928f370e4201fc159862b23aa181209ac03d10d904ceacf81df03b63b140ed8135078a0f2414295b508a604ca0edc1db039a0004ac941df841a204c1e383c30406077c37095af06f5077e13481df1c6638bc17c95ac83bf083409a8811078a1dac0ef83c9050a56d498d95a31eb23dbc7b082bf1eb9080e10182bb841a0a064e295ac84070d44106813510220f143b581df078e0f241e1807f050a097cada8453263629441018b3284d355b4408413581520a0c4094133878630dc23441318e5a1cbc160412d8d5e3ada057c78d296501de3c583d7052a2662024c13100020124a3e80771fe609f481d808d015e04cc83540af80ee0004a3e9451002a00bc09880491fe609f481d859120aa02bc8328e410022081437082a504c21e9c15686370c724ac451394c1113a02f423440af811a3e647a887b10a9a162498c826920d60df41bf9603208501de0578001026a04c4a28802f01fa01da057c0af000251f4ac58135026251440178049219e09f4853812d216e0a04874858906122542140c00128a20054342859104fa0a94b0188f300fe343c6e493ed0a7e074c133412d82260bbc09685030f8a15342a788fc815f04d4098800128a2004402485912b9602bc85b888721d21b843d340af8002514409a8131005e0a0203bc2d500ee002400582bb015d0b563d587a90f921ecc67d812c8503211442887cd0f7251b4096413580020124840813128a200bc00a947d0502000c13e9121011a454c09a854d05aa4f84ad387fe85ab0df41bf960322650a06000947d0092162425f8135a102488c802413180020124a3e8131200a420407e813484c3164400082050dc2098209ac131097e04c400080492102514401783372b7504c60009451005e0a0415a81350cc6293417b8130826b00040248313000201241b5947d2b16164410286e1026a0986a2a8261102a417209ac5910002514400886e128fa04d414087a704fa012416a82b5030a081415682a706f64ac4480889d06320bbc4a74319a45a433c02780fd14a90b56a26905485030004024828105aa0004a3e958b28a20054024859106d60a94189d2df031643a2152c6850caa23cc71196030e5e1cb40cb861314610a060009451002a0044024859128fa0a040c5830905aa3fccbc985891e86211ca0e94572632003486d81ad267e197c19e837d04fa429caf58269094e178451095e085030004a28801500220124a3e82d520aa433c2c48f43245a013c4b5413580020124870818b25a104c62c48ebc8193014474c40078ff216aa000c0070002044c17183f28187136cbc5400182620c4c00083191fa240f42f9904b000e0b8c0618281131e40ca000c00700660c4c18c904b0be6160c000859102620b8c1f5884d10ee032409a82a50b4e49cc27086bb1c350a96019858307d6211c429927126763c44903855529a61aec3f34135800e0c4c18c904b006617cc2c183a907d5032618983192096001c01985f30b060fac42887cd05c604d44a888e528ae043406486e50626001c019813505c60c6482585f30b062544a2b83eb10a21f34472810d0192367c15240c9896e0c4c18c904b000e17cc06482e30e42063c0c594450be2136c31e8283215e42cc253851d1bf504d618980070f5e1f7c0c581348fbf0c4c93947af800e17cc189831920960b8c2c189508be70c4c18c904b0b12001c18982e30fbe2542061c72101863faa2ecca6d130904d614190b080030c4c18c904b019204c400382e30bb200048259339109a22c443d80410f5e04d439086650be649da09ac1350c56216603f91ae8f5f412ca228db70e42566cbad927680034ce44268877116221443d787cd00824a1c82192810d82577c27180010aaa40dc24089a48fbf0a0c16a46e5850642b22f9d5df24e5176609884208753212c9a5884d11620b8c1c640c9800e0ea417180c9063221ec4a845ab86fe024c75a43a985c60c6418980070262032414183a887c7093c7e643a9808221ec1d49337108e2144426884b02c21f34458934b07c616ac0c585d9209643a408986330c0a0ebc99496128bb301043ef82d50c661c8409ac1350c0116ae2d590d11e1e42b22d5c0fd16750f8e1f190571e1e40f21f1c18b1fe60e347fa43a9a84621ec9d1884710a221340b087cd11620ea40c590b50fbe439a1d4d277022623921b5c36b031e062c872436ba19e063496b42d5a4f2062c85b42a584fa4912085c10b031e0634866410ba1c64b52064c10b0b22169c06483770bb5032618c81490216169c2c88131063208142eb85d905aa032425886e30db6)) (q (ReplayFast.packedGroup 6 0x23d42b1417f82fe0ae20eac17f03a91f660bf87d8941b05fca004a0782fe3bba4ffc17f2e7927d60bf96c093e705fc56347db82fe1f6a0e2c17f03891f3e0bf87ce914b05fc452489b82fe226a44cc17f113122560bf889493af013cad949cf99a2258c71649c9867631524e3c35510c1270e2c7864709dd26fe0fc95769333042454541a18546512a062c1a1033e14c406242b985721bcca3c43a9920e032c1d442339e520a74119497da96e11da4a7c41108d6184a4a3cc1126e124ce008801b26d924b6a87817302e11d5e022819f0b89068e9e981f30eae068a490c04502b91a060a393508337174c0cd86808ce31dfcbf7867092031c14a7a45b5a9f616d46ec48fd8c36251a471c0eb1e325b6a199c8e306652396472824504a648fa471c8e3048a094c84f48e5a3e609348c948e3a122093484248b9a12246ac8e742a5a0de41b4124907e80eb01d4152434180ea0d02130c07504c1227e03a89c6913b01d46a7410780ea041a443c07514d1220603a89c8818b01d4062409d80ea0272436c07520b9204e03a8d38902301d4503435580ea0d52206c0750819020e03a80828e2b01d438a408780ea021a405c07515cd103e03a840e8fff01d467c47f980ea46023f5c07513fd1f9e03a8a308fa701d43e947e580ea3e223efc0751fdd1f2603a907a892701d424947c580ea3ce208ec07502391ece03a89f28f6301d471247af80ea38d23d5c0751cbd12ce03a84b28f5301d4512479780ea283236cc0750db1019e03a80668edf01d44eb476b80ea24823b4c075139d01a603a80688ecb01d43f2476180ea1dba3acc0750ed11cce03a87648e1701d438546ef80ea1bba328c0750ca1192e03a864a8c8f01d432345c580ea1712372c07519e9184e03a889e8adf01d42b7456980ea15a208fc075023d14c603a8530898f01d4263423380ea08ca0f1c07503c5077603a81dc832f01d40cb40ff80ea03fa301c2972dc117ce03a87890e0e15ba2cfd53709365dd22a7c075001e4dc4263918e8a9b0184b1c420980ea0824810451980fe494a25fc075013a09ea21bceab17e510be17782f1000506a63ad81a8884b01d44e4972c87e30ad4331832287b7079c0f483c980fe2baa168c07503e6270a0a6c01505a205321e3c44d09590f1606c80d716a2318c6a043c39ece32e21d4c00f14b106ce2bc833703650e660f98518872f05b45e74383861210921b5c18d07e10cf6176936286470c8c000831e866f0004a4543298ada00647b942e58c7218dc0078b6d2db611dc02281d3050a14e440d42518c36551482f414ba952052c3f5422da2a60b948a8832920ee04cc425934b0a96446c13e915305ca454419490770266212c9a5854b223621243cc88510fda18cc1288fff045a017c2c290f32ea6517c301860504a60b8c14a85530e2e44dc12095830b82156c2b3833b0d761a54430432985ca45448a986330b0a0a0c8798b5710964d2c9aa827f22350c662c2879710150b961288fff045a261c143805f22a60b948a490b9008a571c83b826922350b961f7915304a23ffc1168987050e017cae3911b0bd209a483b8283207243cc0218b572b5a389c423934f05c618ac98c87171016452c1729455246a2712172c2511ffe08b42d4947506e23ddc89b42698b0a27d2116c2511ffe454c2c2910904d208b41418ba120ee09f48a4803d223601642f483e91c4e211c4288853037a1ee4751847f000908b68a88269045a454c1348e3b026509a688490f304d225248a84269a2120b948a490f322a6161403f8b57108e212c429934b1d46116caff914b04d24c7c88d93550c5624ea134c2e5229244248798b57108e214c2cf805907f212dc18c8f1f04d10c6603a90f305ca4524884859f00b22d5c423885307f212dc1288fff2bfe452c8a78929229a3a8c22d842f00fe003c2c786530952116418c81251cc21e8421b84ff00b614c4b5885a50b4615bc2b483db12990c6603a82e5229244248798b57108e214c1288fff2bfe452c04d80451d46116c03f800f224e56b417182e7226e1b84a2e84f102aa53ec298876505461afa172d0f3008644248a993b705ca4544189c63313950b9642887ed108e4c4c879910904a23ffc03f91531d96169c20a95a31d0a35140a3845b008a41dcba9931128be09148a582e3226e5de4235815505ca3a3413442e580ea0e5c342856914e10b5600784ef04f61c349af425184a243cc8a9858505aa41dc9d188510f724ed471c42d584a20a0c879425184a2083403792292ea50946106806f2ea6094466091370b520b949c6919105a90b962d482692b5a0cecae582e3047e00747cb82a7053a26cc371942085ab163c37084190bb509a61068f34845b0a0c83b4203853a52c20efc2f905ca0bec87741db8c3606dcb6d41d5878248f20e6ce51283646f209ac00f04fe033c4c141338afe4cf203ad58b00ea04cc09a8e97289209f414181cd1e6639ac7c08fd71d423d3c01e8b68839b07340ea8283034609f42bf81df007a076c101886d1f0d080e40883c50786080c7418f531e76062c1268fe30e2e39e2101c37f04063dbc5b48e88840720441e283c7049a0e620efc811078a0f1c72e8e551ca63964194837f049a2fb20edc811078e3c9478e8e7f1e420ca40c5824d166d04d603a813310220f141e49585102602a401e82852b6a) (q (ReplayFast.packedGroup 6 0x7e403f8a0302ba240c53885c5008e2f6c15889d32b060a5456382e080cf05740fc83dd0ea6249c5bc90950bba29fc50182e327820f2c03f82a3159a307c4818a710b8a019c022804706660ac44e995ad05c20df4bb4903f1066212403e90ff105243aa566c07900fe0bf403f8ae715e6120454b8b0914fa0d741d78acd14122b7a579cddf184a2e941d7835d1bd92b9e6118ba31bb60d741d78d171412354a563c1f907ba1d4448183a094ff2de49e08a7f03f242549e0807f242601fc4938ac7076e2e8c56dca7d09022e92563cc291bb60d8c4a1807894ff40c405f42fd85fa2c1a4a0c1f907ba1d4ca63909516f217749e0807f02ba240c7b585c5158e28b40238d5712822f6ca028e0b0a7928b60ae800f120e01144dc406b80d6572a4e6cf97284124762c88e8e8ff70d440ae46fb8df651cc5ab47b783f229c41c78f408f470a8ca7a4723810202144c54025a39e46648e291c7004a404217ed5431bb90bee5a585611725036e11b80da84cb0bf417d800280f34a4c1328079237917d6538958288bb062c7a8426584ca4aa4141827d255642fc92792930af618cc0469355115a1edc283913e8503003c52d81f90565099695582650c560a04141827f237a493c02191d6850342fc01e92ab0b0a003c949828104fa46f499e8e271c9a4184809884b0bc24ab4935934b0e461812140d0bf007a4aac8eb924e84cb4aac2c28265050609f485f92930ff6493a132c45d20921e8cbd0929d255601fc00791bd20c22d5c423884b10a64d2c13282a3130e4864aff8ea32542116c6e0893b0502116417182851fe23c2c2fa85fb10da515432a82088503161413f844d249e4a4c7a692a684cb46f45ab884b2696211c98c9061255601fc1598287050209fc92792930bd23b541d682648503117482487a32f4201fc1599545050e4aac85f891d04d2493c31e828080f34184182807c806300c42bd8078938f01cc993497180864b0a448c8911bea1114bc394f101fd24d60a394e6919b4efc2b748a585c6271c4e2489b939a476242bc7cf11051ffe1ec87928fc34e9480c4307860a0c1c00147db81fa2bea019c03900663fb231acfc5262a18d23e5d54515e51eb600094508e5f22a4001469f80ce05dc3ff463d84e20aca31acaa515ee0d6456d433d88a616e20bfc07f0b22011c04487010bba5b2c02d8b7904cd04ceb7f8ae6816f39dc142407da28a02dc03e82830f9501f6878807d0c66450c3158b572b5a211c4298133220e05fc88c827f138a163cbd091392bfe3a8c89d845b0bf60a060528e9d263d05fe8788b5710964d2c423885305c607f403e8633228601fc00786350c5e16143158e870bd2271476a86630b1e1c5cbd0945522721b5c36e95ff1d464cec4b8913f227611fc31e86f30d3e24a426087b311361f840bf8885056a40b45664133a1e256b4021800f00be0a742d489872b8e0a1c88c8319138a44ec81286dd0e3501f6099911900fa09fc83a4133826643c402191d7228904ce397807d80fa02de22e8ffc80fb00f405b90f1050245142c2807d228600f40548133220e4cf4ad68e27108e214417185530bce17a442987ed2276446419e8415227e44e402c83f71252116c44b913c867b163c03f8e8513625bfc892833d226d1c8e32a82e30b1e1c5c1d983b71e1a082435086dd1afa3f7c5d24133a28a017c4c395c7050e09a488c407d807a15fc099884910961e649a5807d228a152c3d69119226e4d4c71393490c0a000c2a985e122761c5c2e080a50d7609f414a9583296a09ec0108e0a80fb00f47fe807d04aa1c8a03ec57f01fa01f23d6d107062643c43d687cba0ea00f405b47ada20e0c4c14190f0853b0a74bbb472f850641d2391c0b721e11176037815c816f0a0c13e9145226e41d488c8585016d00967df845d004a215a38dc6d70f66270a322c64505ee534a332c1910b711546007867f0d26154230ac00f1c951846396872f032d16f6a9087da8b732cd45d68b39176228b45c59461107a207459f8b130d361eb41578a7f119a07bc59485b9049e0ce45b7847d1756186c2db8fdb2e4a26145db86150e3e2d7c1b492aa8b731eb458988cd167e2cd45d6869b055e29fc5168b8b17622ce423e8bab0c363f6c0f78b290b7a16e42db946110865c941dd877d126a26141538bb7169e1854391871f0cca1c6c06b94af114a18448b887cb0fb928b615687ac919b2cd45d688cd16251eb659a8bad16261eb4466c4db17611eb65d987ad14fe12045d847ad97662ce45898b35175a1a6c35d8b3f1de228b44668843166e2ce44bb87ac96732cec59c8b6e96772c4c1ae8b3e96732ce45388b8a96732ce45894b35966a2e6a59bc2ab17152c4e5d88b131a7e2eca589cb1317562ed41e98b9a96270abc5898a7e966b2cdc59a4b3986ca2cfa59acb3508312cde03f8a7f001e02145898bab16ce0fec3b18a3525d12cd603f8a7f07f62eac589c47d176112664818499063d240e0e3890295d7003c36a85a70e9d2b9e902824924d92b1e3a8839e95130a6c08e4a7183f205147c84a19801e2862534cbe118520ecc6064a59854e08f252ac00f0aa237aa528c47703b2135a518c7c70d2928560078a148f8b065c3cd87c4944f4d5c19145738a4e1fda0d4c00f035215ca512ca7f26ca2c4247acb7514f90b0616082408ac7003c2a842b9850e) (ReplayFast.packedGroup 6 0x10c459f8a9e8e63149c48d8730967f2a545398aa723de529c753888296772a548cf8a7308a6113c05485270a362a9c2338a9e96731e3c1bc80b291cb09bc32882848cb7498432d88e509dd2cde03f800f09e2020472b82d0954b2a940688d848aeb0da42ba4b218ba6185a552d4ab1b0927f624493d69143205445046178f1a185cacd49338dce145a405d7d1285a3264926457d8afa0c8a33ec4db2aa250940614579801e24ca15ec2bd02725922217c5bf223d05c621782f704590316062867d03e6505c1418170818b0a8c33e81f3282e05c403f80d107520dcc1568abb16f207cc156867d0752068c04b941702e20344065807f001e0204016810d136a054c062845b06da560c0cf80ff06e60614593852b146212a43e394552ae215e460c8417020e140c16d846f07b209fc1be953b154a27f44054aa5a23e235c8b049fd849216fc8898edb221526d603f8ef890e72c84595887315ad202e405850321ed202e3ac837d0a06235c876453b8a76202a33ec2ad00fe467c8d742f18cfa000c11682f1226119f633e92770612412a33ec2ef0cf9260e2b68a470f6510d621a845292f3555c4fe80788063485494b904700624a624b9c00f0f1a31c431d4915a8261d148c78148920b582c68d48fd801e23f2472c711136921b630d8a148e7f00047e144258b0e4d521f1c2532a0504260848424868300dc1f141d183a20d02132c2650e7d15ae0078cb0869315ac1a4439d8e220e723f1c5d300310536011814c87ff1644a1041c783a6071a014c02907fd007e00e801e8f3b1e74919457f8afe584a3a4c3cb12091ad64728978820f041c9c8456f8b1e21b20ddc1e70375036e00080da8a8b051435a4353801e0d4a2a1d6df1bad02ce2c580b2881b003c4c141c7838e10321a3c74917750b1616283468a5b062c199451f88624a92282c07d0a0a094c12690ea8a0b43fc1229110895f177c6e0440988622fbcbd181d30a0902f603f80bc880b3ed48e040bd817a1e7c28691af080a1c1c30d8ced26e210ec007918f0be61fda202c79f235e003c05e85430a8a15042868db90a2a16e42028daf081212bc1f782ad06a235d41ea883d10e25324688836906e22912257c79f235e186c25744098f3e003c8d784050c36102423684ae88131e7c8d7861b081212be4f084768813156c007840902ba147c0bb9383095e0114a4e44afa3624892236cf1902b9101630d849b2c8a1d6c3a8846d080a1e6cbf884ae817b1f8c6d885110b7201fc8d7879f0f1202f49c44117989615bc29692e718a62d246188973182e245459b8117188d25ce1558aa509020ab4627452d8a5a313c7f494a3186114b61568c170a5a30c247eca6d0cf6328a2b7d19f186114b662588fd188e2ce43c482af154a25cc23e8c271872378c30d93890e6e50542b7852d13862d2421983a70bfa09d46044b398f12312c1578aa5291a11f44208c3927122ce405e8b4896731f5462594c31f612cde1578aa508ce0ed4a06847d01f6309c61c846118d2310208bcc4b055e2a9423e8c27187250ec0e98e9b022d23f61578aa50a421c1c47e847d18712c560548a5d9e4e529a48acc4f1896120403f8aa4886f10dc6c447f7922a2612347cacf1a4212046914539a6d62c521edc109084a0f6cad68105096701f4182929887b70424b968099084a2a2c10680a9092640bc03e803f2b5a0b8c182830b0b724a3c925929b04ae23ec3db934f07b6389a249c1052b590f6e1ed87751381041617f82f9045902e605c8d0d197a0d5c6d340b9820a02e2104c67704110d262ad856504720d22194c5c91b750b961368284803301fc7b58e850b9a006436d89af0ad20b947de87f685cb1b6c007876114ba1b842e683370b8e1e3417283291d9612ccbed432989563f0200cc903071e17342e3878d00320ca44d782a70a72124cada89c5064a4c6c4bf4329850a006603f89031d0a003ca3e82e900320ca4a778e6705c21a3a1cec27507392cd631b89c296530ddc7e14acd90b600b4566931a962703cc23580eb08212bce6ed8fdb1b012b9e34b8a6b0b6e19c256fd4b12ece18ea566c0a301fd2b1e2c8856f0bad29fe14b89ea947b1ab435e49d38cee196c0ee48dba35e5b6c3fb47798ef2236c4f649418ace157c1208a3c8bab1754a2e4921a74a16b423b4907a6224b1a34cc33b0d31227615784dc906727141929212905301fc6e0434b94360d2a320c3250c811a660408155047a0a6c44f87231139190636186eb1c8911962198f14801742ec0059089050a3d64bef9096801708b4020947d05c601fc85d90cb219e002c2c290d307e6515c856810d219238dc32f90d10d8a073c2b88557096e32bc0c9862b2a75002e11686bb05c6396c0ae868f1c6e43443758ba1218a0cbc2c4804116ee0faca698951283a51148648847109a1554320863f00160444730885310ee3f9c1fb84e3218e11940b3468f8d160c7a174c07f1b59095e116868f05fe0ba48d2406783f20f743aa9095001e019c49082570d3258e4033469980fe42540fc83dd0eaa019c00789210d3257ec6e042b1808e0572033c90700cd095e03f801b0d3259d46e04067a12a2de403f8067056201e42ee92cf0a32094c12682572396489c6d6904e8563019c0fc8b79124e307c158897b02ba25040fc807f12061edc4e280470b890ac65bc90950bba)))) (q (q (ReplayFast.packedGroup 6 0xa5c1488bd887e30cc41a8802703f231241c58c5108ba3b3c44688710a2a1ddc03f8aa312da0b8c8318927180e30fc4898bf707ba0efc09e89170ea212241518bd901ae4c3c4ad8163185e5b3c6224331804e07e4624838b18a21174767888d118a20740fa811712da1b3c5f4906306e6301c4938913187e2fdc7a483f126e9009e62481f5022e01fc007802709b630fc6128147066210a2013c45d0716314460a83b5004e312222ecb4700fe467c77c41f58716314462489b50b3a305422e8b470a52148c06897c503ea53ac9849301188a2fa46708c070a76143c5fb83ad284d11762ce8c15136a0e2c628807f0852177c22e83b717d21a2c24e857c88bb01fc21489b50b3a30542ef8c450716314437b8c490a2a06143bb859b105a2364394866306f2167460a807f24a610a43c789b50716003c2c580b314462b8c2b684330bfa196c22e459d936a0e2c628807f189210a48cf85df168e31141da84bb8976166e3ea8837162a3ec21c5c38b00fe003c617873124a50e2e1c58c2509322d1c6248be90b3616744da84a1180e2fa42fa93c106da4eec39c8bf72b2a1c1c15b86a924e917d61d58dc9180d167603f859c8b3701fc2cd859d8a4e3be22cdcc15189201fc61281170e7253ec3318c9b187e051c9bf8428893314ac04b445d84be538a1c5c69100fe20fc77c432b8d4e1982154cd7f076a2e9a145c011003608dc35e4245a74a094210cc56d05a609ea0ffc00f0db613a20d9d475102101662a295828077035c3ec400da66e21443dc818b0a0e00347454003854617d400140398bd2161401c81ff27aa3b449a38e27108e2144425818d26321ee49a596532b76181c145848113ea0cac2ce838b1a69000e13e8283008e006401d83370f5a00040d9836d0abe000c02c8219245e434492f836b0b3600e49ea85e91da24d1c657934f108e0df431686312c420b6c4fa86492095086600c80470f5a0164001801914c64f7c42887cd0f720aa485482058bd215fa02cc00321ce498c6e992dc807707e41ee875311ce00ec3a8827d008e08842af900b2096514443d800304ca510201dc27d03f2280c1ee875311ce1d4424c8165063d006600c8a2900b247dc97b803b000600fc03f8e85040a018402d805f25c6490c1f5872f048a211c82592b310a6227c99d8929096e4bbc32f8f3e840b00ec0018019145247dcb1c90e9267a21443f68205060a4b7a102ca291cc504a692984dd1341016600c975323ed00660238205007601643d6817f0b220a0c03392b30032202a02cc03b05d2490c09481b3000609f4141926525be43a4046845c807700ec8fb8059000504a697c89790dd64acc126811680b30a0c13e90e924ca4b7c04688b7108900ee10681292566016401d872f24861d7c825405982524acc001820d001e4be401d8059248504a618095ac8077003c8fb815302aa020404292f70e5e2d5c825884710a6252497c841500764b8c3288929005a049497740598d32412c48481130916000a01dd1f7082a28a497192f70076490c3af89092b5900ee5ab88510fda1ee4423885321d200ec02c8ea32bfe24a422d92eb25de225c93281bd2abe086409480028dd325e437581168d573dc4229448b8b02122a1e1c3c31e0912862938dc8893b1aac345878f06ea1ba2198c3fb1e7a524a175d3752aba030a132c26505d50b56834901e837718ac21485df0376310c2408a9e837718ac39e8429233e003c24e8b450376149c4c687312a261e2c2278dc90e722f9c08b8ef70de21c0c602868d07563d9c782954503962f5c1ee860f13fe0db45fa41bba33e1cf424e8b4502d62814550862b0852003c62687750dee246c0dd83af180a0a8c4898bd717ea0f0430780d70a6e30f41fd96a309125d1c43f8883106e201419841bb989a1dd448d86f7233e2d142ef84a102d60b5421194a710fe220c43c8837100a1f5c41788d303764f643318323056a4de460282a312262f5c5fa83c10663075414983310f9d0b568cf8b450bbe12840b5845308ea02a406080cf05aa06644e08c050fa2198c4128e2b0645246e8cf8b450bbe31342508be71a9a246c22980a913822de4491491b8dee108c21994a710f2234c548449d8c561cf4214919f001e1204539851112362a9c37b8a9508a6108c21994a7110621e441b882f11a6127454783b715234fa459c8116893b2a9c37b8a730a221e0424e918315264f641f894ac893b003c1518913151a2a440ea86970d4a1a7454e81172d8a5fcc24e88851e8d2a568cf8a730a22246c55386f7140a1e0400780a90182033c54a8a8f1676460c1518913151a2a4416a8423089a529c41b81d50d3a3d5408b42d59a264984016898b02f20b2ca7782d50d260c8a59dc16b1382558c33187d110f25464ba34a9581520edc4e0866916f2045a48dc527131a53046e48a8f107e2a4c34683ab1c423e8a39ed19f0c56003c39e8a73152a246c3c1898d29821cc42148aa1151e02a408b85df06c255cc54f473da33e120439e8423089e304c5a2851b1676310a39ec481233e18ac007842918262d143c181ed0bbe310c0b58b3b167e3134293898d0e62437408b83d5107a21044628837095a12d424486630cf61a34279873d1ece58ca59fd4a12d0e529a59dc453089e02a429384671899177e28d85de9237467c59d8423152a29cc0f4862b0852) (q (ReplayFast.packedGroup 6 0x37e37880df165606e456c8b31150e380c59140df9c22037c0f781030f7e1eec46288790686399436843438a82151c27586cd1c2d037e6778e151c1e2f246998d6d02d6079c06f426185663bfc35441e58dc2163c01f85d70b4e205403f83730d2212b415987932a8a1f9c4ae8459089e22043af403f801e1b84130836903ca0e7401f85c90c7218c42568459089e260c3d995150cae325c20c403f873a098418a82e30c5601d41a1803f080656b48f3403f845a49cc96891cb007e044c8fc8edd24ae09fc8654403ab5a43ec8f5818f0f7a26aa1a1c39d0b1e180437097d115d6307c2ed85a51ee650b41a181e504c20da418a82e3055a01d403f83510b6e15a420184ad089e13fc25389111d0a339a201c07f054e2464bcb97f9173e1da4154439d88ba0794370807504c20e7418a86010b1e176c28d84032fa2168c2d384fb03a611dc74e807f095250b42788e850686060c482806f15d60da417182ad06a216dc50582a704fe0aa406e445d83ca1b8403a8261073a18042c785db0a365f442d28aeb0a1a0d0c1b482e3055a01fc1a886631b0e0a9c2b486f108b913ee03a8261062a0794300858f0dc212a41ce942d0bb6169c28d840309e2055403785a52fa22bac286834306d20b8c156807f06a2198c2db85c5008a0a9c2b486f109f6361c22ec45d11e25d7a27dc4fb2b5a1f3227dcc1f05531104bcb845d16960aa46bc8975134513c69e994b717aa049a201cc950e5d049e007806d09e2049a1cec00f04c219fc19485510952079418a80750c720a9c339839d028e5cd49eb841508061d6c9e98bd5024e00b487c8b7a873b003c194826103ca0da418a82e300ea1b843d58983050a037406780c104c20c5403f800f06520e742f0834303ca180417182ad0c5601d4370858f09f61054a5b83c3165e32bc56944fb80fe003c20c846501021bd4597849b87e608b21a1c1e50a5207cc370858f09350796370858f03ca0d0c0f9849bad7e025ca0389e102ee176c51087ae86871b8403a8261062a0d0c2c785db0b4e126c2d1807f0f3e1f2c4be850b2ce9126ebe8807f2ff2325422488da8687003c130867f065217842e481e50c020c54156862b073a0d0c498846924a10d0e130867f03ca0da400786e10b1e1e6c256849b148e15a20f2c07f001e13ec13086010ab219fc194852f0b92163c3cd86e109520da415683510cc616dc2b486970d725cd40a3853f082a05640f28ec70686260227dc6e10b1e176c2d385a50ab2180403f85690a5e13ec46d45598c02163c37084a904c20c5403f81f318321a8c2ed85590346469c397c63911991a8e0f9800f125a15e496046018d22098229fc43b1b210d0e8228bdd18c10986156800f0dc2163c1bd82610caa23cc19f8563098e14fc2b7971c84c3163c15686e106f6051451785c90c5601d403f800f06a2198c2db87510c7218c431b86a31c0a065c29585270a3a1a5c1a184a904c210540aa808502121804448833d0ce326043388ec68c03391c9fa42618bc21c5c9e993fd08d208b4020860115a501d600786e10b1e00040248f03002a00bc130837b028a1f44315873700ea28bc39793cb06521c5c2f086008e5f1f442c780010dc209841bd81451e06005439b8075145e1724007872e8e6f163c00086e116b21f44130837b0e6e1d14575473780021b842c787d116b21e2478180151e2e1c1c39b47d18002563ca5b86e104c2163c03f9421203a099a130c0012b1e52dc37089bf055a4dec0fc8261203a255ca2a8a470fd21eba3e6d1eb211e43ec2c2800c8ed31da4123920d1152443a3b4d0fd205246b23a8c6e12ae2382c3a8475f89fe112a3a8c00f0c611d1e0f681e9150d1cf634e869b1a4d1cbe2b6863088e324ecaa282b308e21fa442f4713a3160c8a367c7e302b90776007872703b91aa699f86be8d4f159c2b6855f0ed23dca34cca3327b51a3e0a397f28cc3477487e978f23e113de27b8e931faa532a273cb3f2e8e139ca6e465b93160e82324c33b175d0d561aa8cbe8c6318e459a462d84da4162303c12106450e660408085073117d64e186dd29051676034894e8a77074c98145238282049a24ec2492045018e11e8063124111ce1278ff688bb34746f08dd51bb62c2463d8dcd258a2ea21c5c315115d0ce619b83710ab65012198ca1f1436291a148c0c5056506fe03f91af082a3be4148807f235e3be4198868f12761054aa2838b044a01bc2db825b0fe2206419c81bf08ba051c1c7949288bb37c458684811bdd06fe03f91af12761054aa281a700fe46bc04287ad1df20cc4347893b082a55141c582250102261c00788152a7611cc44f885b08ba06fc51a8d6288bb44348c695ad060a489a1c5cc7f19021204556433180fe46bc042893b082a55144c38e67102a2f7caa28987028a003c64c94291146163cba492e8852324ecaa282b3052229c4347429186ba2de4a9d41f58efe0d84a854027989207d408b80270522136c61f81f9124e31240fa81170522309426d8c3f028e009c1c58c5108ba145403f836d06e62fdc5f4816d076e301c1988c450dee4fa477c83f18b362362198c181117a1c4c49c95eb29960fec98f4291804e0e2c6288c4908ba14540fa81171d9e22244458801116a07e419883f117d20edc33493e906ae039c3a386f717ee301c6228145030203fc06a95eb04be) (ReplayFast.packedGroup 6 0xab44cd919f21ae23d42298e9508462cfc6de434387b20dcc1b689b2858b13dc297428b801e1fda0e8c5b706a21b24af2811681ff174c05740a183a2028407f425180fe05a412880ef15d105a683c800f06a205a4405858f0b220c9210fd1912d1505a615782511afe493483c96af001e0d4453588e7298e0b1c0b4828b0472266c23a8d75086621b4277821f2d1905a65358a091a7a0abc574814506a231ac33580d71b021be43b982c527fe24645c4834302d227cc44488d3073a35ea162ca6b11ce4e94157814511ee01d44cd4251a49a0d4403f840104a254f430d82c5002259d40ae42c580fe54f430d82c500ea52a420885af11cd094603f8401249a41e41a883651342306c12882c5ad164644a5e425184a224340ae425184a22ffc30d954508ee074c4b48545131a230415a8c29101a2cf2128c14514125a741628a6b29520942200c2fd06ca494a1cec51513263b3a144cb0315fa0a24555434383ce07b45c442ef95922b0c2878ac084af30ec62641df84ae077c03e830505de468a198ca7d15d22c2459f8b0080c7551403142c383e61dbc3e441b18046004c0d842bf8bd232ba158d30d26390aa66ca8eff1d010a0605e940c84f301cc1164277888611142ae92e084d75e5443a84e084c30dfc08dc11b0585096e19d83d707b22eba125c33b2b0507fe3c681ff271108265768ee70851080e11c82c713750796234822c83c7042c8ba41c9895213520dcc37d04d506ce15183d70e6506c613788dc824f030421a40df8a3612ba025c7b308a5002e01f858f00fe003c00582b1050608840ae838f04fa0c5c02587e316f219e4a04817f05662214a3a893e8097163c02586372d79012e005803f056209f42c78221062e05745d0806f071e083403f86630b6e11dc02580810f4e50a415080df0566175c0fc83dd28261dc40938b1b085206c412e8e11036506c621481b104ba1a740d9c7f511921b32093c07f024e10a40d8835d163506c60d88d2908fe2b5a0d8c48108f62b42093c07f004e2c6c1ae8d331a5611f456c40df807e002c1c7815d174211dc02585c90c72191c84a82b10b1e02043d38221062e50a41d4828301be5cd409381af895211620d4cd2d06b2364a093c5b917e612a40c840df801e18c401f800b212a18e4158858f04420c5ca1483a905061ae44c18569098e114c19e879b0a5e10dc0c8404b801600fc0ae828300fe163c2ee8f6b01be176a005c07f001e00fc2c7800b009602a40ae838f120601bc02290391a8a3a147b585c5137226bc4d881f904fe0a8423b894d0c72191c09397d10e9e163c2ed97d1001e06a42b785f31e2d06a6be8803f0b1e1a5418d8ed30896003c01f858f0b6e457c40580790552297a093c6390c8e003c01f858f0dae1d842e384e914aa0c6c039825712fd012e005803f0b1e012c2d385db02ba169c85c87e31e35012e005804a80eb0e3c23b404b80fe00fc2c7804b135e3dac1c7847700ea176c2ee80df8b4a15a47de879e80eb01fc3f18dc0809700fc0ae400b801e00fc2c7815d071e020420a808500161aec2e585d30dba1b5c28981bf009606cc10195c70c46170c38d847703c6114c2278699018212a42ba8073045a01b402083e7108e2134989887711360bfc03c929127c64a32036c07f1579012e01f815d0016174c0df86d70dba172c042838f00fe003c1048401127e1ecc22980c10501002e01f815d010a1054040838f0b1e012c2e493f50f4e0ab431b800f0c72270c323803f02ba163c036940b04ee26e4016827f146a114c3d5952f04f206c42348d8900164a3494782bf253101b6156803f02ba01fc007858f0cc616dc03a81f300da5a2ca5c9735146a287c34b84a90f4211645f986710b7101b603f803f00ea07cc0e48637001e18e44e18647120605742c7828500da1d6c35c8331225a1e8439581b1146101b62f0862b098e1ecca2e82e32b5a01b203ac637001e18e44e18647007e240c1c7858f02b6184c4b38141148e06a438584c706365172036ccaf14c1012e01f815d071e01fc007858f284206fc4ab88152d7a0f0c025803f03f2056c0a0815d010202140078a5b0b1e5af40df80c11d2a114c51f828480970acc4a682a104de3a7201fc58f0dc201fc03a803f284201b40d781b9062a0dcc2eb96bd0952169c159804b137a0a5c13f826f024e02040df80df08a5049e9e98126809701fc0428e9b129a012a0dcc03f0dc2163cb5e86e1007e515403686e1007e003c40a856e835f01b401f800f0dc2163cbe897c30baa5aec2b7406d8dc200fc03685dc81bf00fc00786e10b1e255c40a895d07860214532889e80db1b842c7803f0bae169cb5e942100ea01fc00780df037e06bc479945506e64f4ca5b82b311c22534150804b04de01b409384a30ffe23320d7c58f00fe00fc3708957102a5af42eb85a50b4e037c007847081bf1b842c7803f0bae504c2d385a52d7a2054a10807500fe003c1a886630b6e0794a2a849912ba1164227806f010205540a98085015209fc21187a125da12b49f6812d19be047c1308489114203549dd82a301be06ec37881b90902092c3e181af0206079c5e1424b900e232c6458d2f0ef61b320d7c7c3106e040c0d784f283731bc40dc824b15862b945968ad7056e21ca125c781049621f43f988c504b623e433386cc8497092c279816f14f1))) (q (ReplayFast.packedGroup 6 0x2b607c8ddf160a14a45d280df1ba205ac6eb81ef0eee14341518c77015a0f0406b8101294e5d1c06489c10b7a0c7471f85830c86046425e93611012125a064c0f9174a377c1d78d55076e33344898d191bae037c6e881f901920dcc6ee89271c06372a080c1ef10fe220c3e087d70f9e040c0cc813700de0edc0ab8ccc815b03e46ef8b050a522e9407d80a91bae037c6e8816b03de31dc1e080ad0f9e220c52e40ad8a522e9458280ab015a040450b8a711a3204e43ca88470709040609d8a711a3103e607c85272c7e375a06fc0f901be375a07cc07f1609037e07c80df2c7d03265bc9240806300c485d401b80363a7205dc6331f99014619388be806f014401b9011239a472c2a091d10b0a0f94426887700fe138c26f8db3017612dc22c844f236a0114082815510ba12b42e28e850ca63d6a048c633000901468e691cb0a8247442c283e5109a21dc26f84b7006e4044040800f00a2116422787a1021a026c25a822d095a337c1f98e610246077c44f803f19b6105a028c03700fe47348e58541162230b40288071000901468e68541202a2134424887710ca138c36385bf090637dc06c82ad1b0a0144a57403780de00dc2108071801612d201bd1cd239615046d991cd239600dc1f3884b26962124432884d10ee213c2a08ec30e96137c25b869b23a211642c280bb236a0414002885d0c661b1c1a08483090e461c06c8101295209fc8e29199097216642608463040217a48e487dd00e20e2c379822d234a28340898091019104168e891cd2396150400591d30e721c7c6ed40bb8d921b14002800b23a5014605481ab009b47fc2dc403d809a00f41118051055e47a481a829523220ab420d8d751c4e2bec63787fb0bc658da028c0a9050a36d473b841a809b00142bd88df125e211c428884b10a61fb49a58f85233239dc8e28fe108b64c7c0284039800a00e446f892f10a21fb47c291991cee0132028d361238d013600288df10a21fb47c291c500a215ec4b540398a1a00f40548223000a00e4142825f1cee0a54826859927aa389c66c89a5109617949a5807f0c0a4fa420d88d3160a31dc40080fb051900e6286803d044600149ea8e2719b2212c2a985e90bca178c9a589a5206a181433493e91cee0a5447888d308360ab4400828f18d5001601c91cf2b5a00140829296800b02ec866810b030a013401c91cf0b1a3d44046925b2b5a0b8c002927f197e4b7432a812c821700e48e795ad0176433400292dd022216e4116810b00724b6c8e782e3020a32fc94b865527aa211c25492cf10a64c4c964828501764334026807f1f9e48ac49492bb00c204b453f845b08d6241a096c155113e0e4c3ef4111809a02ec01c91cf2b5a0b8c1428005020a32fc96e92970222105c22980a50e4a3a5474e978308d6227a088c04d0072473c05d92cf008616341f4884710a6114c052872508b201fc74281530952362c34296032592135491583931252227c95d8b131d3902ee01c91cf008602ec31592db1c4e17a427b40bb84fe013401c91cf00864b6c9db884710a656b417192cf0176496c08892bb082e04b481c92c9125248aa088c167252e4b6c2f48111009a00e405d818d239e010c9db8847110201142c681fd001e01849d0802d2456049496483c7258e0c6447d8093044e08a4248418d809a01fc084827f235e24ec20b93a120b20a420b3c0390926473a088c0390a15013696d8039239e161c82993a30a16211c428884b2ec64c6442987ed269639d4088925b0bd21094026816708fe0e220b3c0392ec6331c0b392bb07ee165c65f800506763ee496e801d1c45059e01c9763198e4e8465f404d80a201342d992ba822300e42859053239e5d8c2c393a310a21fb473a8cc7022201fc14a82b304b632fa088c039239e414c31592db0b0e4e8c428884b26964d5492d827f1d5a433201cd2db0b0a0a0c86680390c564cf4425934b26aa13ea01cc167050643342c2807f00723dec17492bb24564cf442388531d46116c6e040398506433420b8039050e09a427d4039822201fc13e82b3274a496c1418b7903f248ac86683dd0ee21d4c4739297045a001401c416789f6161482993a310a21ee49da84f0822313c496d800525ba512427f9052800b08b402085892672211c42887ed1176473c0888005252e0a0c86684fb066e156c96d952b25924c640468b5b2ca617a41be8287199652d493b822f2455044699c88510fda22ec8e790531d5a13c2002c22d267221441818111000a4b54278818d025d04461169683239d0016116952b000a4b2496d822d1e1e49dc092865f0a1a0c0c1a89339109a22c42c48663008201fc7bf92cf0dd61b0c336866f07e61d2c4a885710e3218fc088810f03d616f425b816701aa129c0c9860b09ea4c6c4c04005800a4b6c18183510082198c96786c3039e1d2c2ab8481195d001696d93d510a21ee400287348a175d4c8e744ff806e4edc42887b9276a13ee13e925a89ef09fc92d44f185064332275c00f008a09fc32d44e9930a002c1f044af8c56198224ccd5d03bd11ee2e9918887a30f446fd41a983520d741b28d0888e340ac99b445d873a1e7a222c5270a9d110e022889c88071e7c30d8403008a15344aa44038fc61e34200d3890f3d0e761ce893321ae1f8a1cec39d055e3dacbe890d71d390e76157866b1b8a) (q (ReplayFast.packedGroup 6 0xc94033963900fe3dac765868112065f44bd98c73035a0384142827b27fa38b499340518962010c76584cd2412105403f8ba11065010e20a85a72b46018403f963902aa010c5bc83710fc651d40df845308b2167429482b30c5a4652021cecb099a010c20a80612c722e842ee82ad232200f62ee89a90ad23e0c01e86a88087105403f8e8500c258e45d0837706460da4be18f7305c215a401ec39505090026004803d095200da01ec22d007a00141f19298807b001407c91d100860fac42887ed007a5e14109403da3a2010c1f588510fda0e2c93c82f31ce90026116800500664b2c08a803d01f2474402183eb108e4c64429816110d2015402892bd0b321bec25c927907f2125c18a865504963f3c00485572c4e0a1c0dc925c80ab4744bc2975280a34e845fc805124f100f611680052596045494c91d10b02094c4ec403984fa4872019d055007a00cc01c90110016415c2c1827d206a4d54456884f267208b201ed055000a00e402a90108067040c01c9011045a00f481e810b204e002c14190571fda00cc13e90550b1240d499c85e9011a08bc423410b8072404431583ff0d76002c116803d207a191482b4103800a18cc82a403d8072404401e800520aa015683e93b710964d2c2a5827d206900f6005803920220a0c83e822d056a3fb482a9057267221443dc8847263200e48088e3104fa40d476891d7268e263cb2995bb0312061ca5680fb105a20ac0e28805021e0a4c02a81bc807300e43fd9047007e415cb41822c807341540218005276e21443f68313204e18cc0858581041a040c13f8fed007a00e422c410b800a40d4021820520a9028614a8b7d05660d9c1eb83d9053e16b4050410384a60852066c00b14d50266066800b0131033604c80cd055e18dc4f3810302ba0114b3a8572820702644f386152fa21e2411586370206042c3cf93852636076c0e581092aed02663c49389055e0264b2a810b8a4e033204cc0cd0a4e042c02282830f120a9c08180cd0e2e0abc7b28b6b02122a2cb9683db013218a409c8059155e046437741398c56141435a80411b9d042e210810a82330b0411e872d201d04461af8361022d042e08182af02222dacb1c810a8223040c066850d01521e241578521271219ac6de88f512fe0ab40b5890f133605a4220950a82171e241538103055e19ac141938908022b7c13f82ad1342033c31485f92ec5040e29580cd8e72343c0058984818714a43cf407581862c22038c78900e201d4535863b18221864222879e80eb0eec0f68075079605a41ea8841107220f44628071019a5f44157857315d61a3439c40cd8b6e1e2415785732a7a002c11593711b7a1bc438489a702de54fc41b869b112a1b4c26d8dbf01b2117c0e284bd09e501c603a80cd02061e249c481db0e0e002cbe880710a4e112401184c280e31e240389388820b25ec5ae410380ea07b41e5816907aa033438387090eb61e249c4800b108220dc39c850d0206041465a89c5199232944fe96ac820b1e249c4800b019a1d6c30d8325123a2942081c7892712002c06687090eb6003c30d86a702060da4389410380ea0f2c066870906f60a9c40f40cd8f124e24005941480eb1e2400780cd0c364e240ee87b10b8e23542368074819b003c3cf86170b9a171c393876b0f3e1d8c22240c3855e030c3c68db91b8a4e2400580cd287610c425588d503b503366ea80c30f1a0abc6e293890b6e376c61483cb019a2ea41538c7b048a399c68e88b312c2210403780fd0faa552c7168fb0819b36e400780cd028503ce28d8408818707b41e5816907aa21044478db9020637840f681051b9a0abc6ed8dc5018650ec218850d01e6076cb6d8cf11f1504161578dc52876074c28d8934820736e40f683cb02d20f5442088371bc20abc6ea8ddb02062bcc4a18dc5028e07ec0828ba9022252dc0858fc0822358e4229810b884613b424493d70962198c5734105819a4ee2081cdb91222040c70680cd855e033426e8dc4820707cc0078db91bb607b41e5816907aa20f446288711bc20abc6e689431e92198c6e280cd0c36040ca8f92e8820714341f7893d098904064ce8c7481f316042bd91d081bf14ac70240c98caa0aac1b696ff1d0a476a056cefd211102ae05680ab199a019c1b980ac815702b40fc8101015a032415180df01f25e345d280ab1b92377c1db8b79004e37742ee83630cd24a5496c83d90c925b947c741018192375c07c8ba503d6037cbc680ad015637446e48ddf076e07e45bc80271bba0d8ca628669252a2e0465492d90a865124abb40c981be03e4bc68ba5015a02ac6aa83ab004e032415a82b71a3217ac6ee836306da4a52064c0ad0156037c07c978d174a35541d582ab160a0a8c63b80d7077a0b8c6e8816b1bae07ac9bc9275105a4cfc44781c5026e36d40fc8b79019237746ef80b12dba1e2ca89932f0eba1d62064c0ad02b60de41b68a0e815b0324056979110b102b603f91af019202acb0680ac8193037c07c8d51015203246da40f9a33e36d2064c0df1ba2377c6be80ab174a522459f40ad9bae35f43c280df174a5e3405692011bba3554341832c815b35f406f8dd1174a5e340b581f5131a3332055c07f235e375c58281ef01f2377c28680df1ba214a45d280ad1afa35449208b3f015653743bc85e70b0611f49b0930d0859) (ReplayFast.packedGroup 6 0x38403e85b909ee14b218bc38f1f822d9c15683d30c5623ac29789310046519421b85e1218247b495741d3859e29ac5b3861b130a021400f8155062e074c33343178c36021400f815502a6180c08681491e060b3c084841723220ff4608863b130a0ab41e9889f08d60cf402a8fd3125612b4257812515aa19d4171968d091627440f242cf88aa105c1fe8c110c362614042806f055a007c3158a1502820b3c0e9838f08d605242298f030f8e09fc2758a392d1a01cc93e8008859f186c00f8085142a0504011810d182216c420b919114d62d9c1538985055a0f4c7e0843309fe240c35e8317059e038403e83a30f8e0fcc29e827f2016077a29ec07d2ed2043429684f70a0514b642a90d489ef14b45ed43a39e3e4bfc79683a3138d0c5e141827d08b20e8418b958f00e63c7c29e43178afa0c5c5134455882e46445358b67054e304430d8085055a0f4c00f84550b622854011814109ee3f0421984ff12061af403c8a6f01c20b3c2be83170506289c6c142cf92060b3cb4683c289ff021444f8155029217ac72487af1e06041c14244f78c36007c0428455142a050420b919107fa30444c282ad0c56074c1c7846b0292114c78187c704fe13ac51c968d00e6489c00289cb2395115620b919114d62d9c608861b130a021415683d3003e18ac33681cb03b20e3c23584f709fe05247e997011e0611544c8466d886e01e444f81550ccf05ec29787ae8cc30ff4918448581fa3ab443384848cb7002c0a44653a3ae4292324c0130f59191eb8584c110c639e2322c099021200fc1cb419983da0662321c367054608f22dacd0f0b690e5e210885880ff2dcc5e88b65072e2e0a01cc07f0071028603f80a0801f003c996407580fe01d231fc07f15b518f603f8a3a87a301fc1e842ef80fe0bba198c07f066118d603f88f4851301fc144463180fe3712101c00f0405188e03f874685fb01fc17e41b380fe06ca247c00f091d082603f820880cb01fc03245f5801e17d230fc00f0e6104a603f81288c33003c48a41bb80fe06ea30ac07f11b50d2e007834a8c0b01fca9e4329801e0ca229cc07f0a71119600784648c07003c5664601801e274a2fcc00f12810bee03f82fa8be701fcb5045eb801e1c8a2f1c07f0fb5176e03f863c8baf003c3e2419b801e066a2dac00f0b69175603f87568b9701fc30142d1801e0b421e1c00f0785171603f899a8b7b01fc8b345af801e37622d1c00f10bd099e03f82668b4301fc38e42d780fe0b5a2cec07f1439166603f905a8b2f01fc4a6458980fe2bfa2c3c00f1f95160e03f908c8b03003c30f457b80fe3a122bac00f1c3d15ce03f8e568adf003c723456180fe4d122acc07f26d5155e03f8be48a9f01fc47c454b80fe28922a3c07f15d902ce00780b28a87003c4fc453f801e2a02299c07f1d7d142e03f8a768a1301fc90944ff80fe1fe227ec00f0e9d13ee00792b089f301fcb9644f7801e216a27ac07f157513ce00787ea89e301fc4f544ef801e3d9a276c07f0c69138e007918e89bb01fc7d544d980fe2cca26ac07f1301131603f9654898301fc41344b980fe2c7224bc07f1275124603f8cdc890f01fc410414f801e053a241c07f1ed5118e0078a1a88bf003c5cc445d801e296a222c00f146510c60078a40885b003c358442980fe10a220dc00f0d111026007888487f3003c45343f780fe15821f3c07f123d0f8e03f873282f7003c0bd43ab801e1d321c9c00f0df90e2e00786a0871301fc6a2438580fe59d21b0c00f0da90d0603f8b6a865b01fc6de431d80fe3e52189c07f1ec90c0e00785a085d301fca9d42c180fe2c6a15bc00f0a65034e03f80d281ef01fc07b42b380fe2b22157c07f156d0aae03f8ab8853f01fc55a429580fe2afa149c07f158500b6007802c852301fc546428f80fe2a62134c07f14e508be03f8adc8453003c277422780fe29d2111c07f1551088603f8aac842f01fc574421580fe2c22109c07f152d081603f8afa840301fc55541fd80fe2bd20fdc07f161507d603f8ace83bb01fc58841db80fe2b120e7c07f160d070e03f8ab2837b01fc56541b980fe29ea0d7c07f150d066603f8a84831b01fc558417f80fe2bba0b7c07f15ed059e03f8ae082af01fc57c414380fe2c5a09dc07f158104e603f8af0823301fc58741159be605bc6ac410fab5a4732085c0050c66085a081c4d91231023618a8f0c80bb1e3463e4055aab21422028c0470112016c02a889f00a208842af855d04fa0a0cac7805d00fe3a147b58f7b05d20234081836d018a12c425a8f3f09f2135c0c1875b2cc1040e01c84fd1e110236023808900b6015444f80510442157cac7805d00fe3a147bd808d2f623cfa046c2ad0112016c44f807f1d0a0deca5e8f3e80ab011c02882210abe09f4ac7947d00fe3a147bd82e91e5e019c02a8a6b1822176447394b92cc2064c73e405585d201fc02a405180fe0ba4000806700a2015601c882880a3000402a890300ce01fc7b58a2d00a23dec174808d1c6e0a0c13e839b14d619ac0b48103297201e40d78a9a820705a448c807924ce4a4490a81c325190236191800100aa01fc7bd82e914d6239ca5c857d096209f49014055800201fc7428f7b008e003c0bf800b16da1172028c73f02fe0a0c3f140438016105402885dd054e10540308ba10962010c02885a7138a))))) (q (q (q (ReplayFast.packedGroup 6 0xde01280450052022402d82fa80532c8415680290b92173c06e83a9003e026431b800b050618e413f8903138a0c944fd82af0aae01cc68f93268053037408182ad004a02041d4801f14d6304414184eb00520f6c234803680530204060800f0052337c20b9359089d074e060845c8207009406e8c110752105c083808109d60ab4535850d020607468c888e6820700948d48102820f11344cc4103850603741d4801f013218ac08186471cf201f4257978f0d69040e1418a6b0752066404c80a9000a19045ed866321aa2c945248bfd03a25a7a06ec0251102007c0818025008a196c5358881001e055400f82a70ae6047c0a781d30102054c1f18607023a3044275827f021a0ab4171828306a201bc04c80a90aa218ec71e8417095a1dc42b2810701ba126cb8584c11a960f1426d847d269a36320e9c65b14d60094440801f008a02640a48e0b091e0204209841682070a9c21e4025804a074c15382ad0206057413f8025048a0afc9f9803f013218ac0b9836906e225fc71686050cd200cc96f892f24bd0afe04c863082070ab4081410f8b8a12d428d841f0c69040e0ae8025007e0a0c04c80a90c5605cc0818919006601d415f9525145209fc08742bf981a2cf45fd88ef17fd01d66c08ddb0f0a01d2081c15d004a05cc081815d004a00fc1418a29013238b4019862b04fe2b4c087c10f03ae14b2087c2bf23f5040e081815d004a00fc19182cb296e4f4c1bb8f7305c605cc1418099015209fcaf583a112221d6c087852f089a064c7e084fe82070574012803f02e60264054810304fe12d429793d3296e15f422683a11f821d6c27f40f3888201d46c0402582ba03cc21080c3004a0ab404c8fba8513007c262402588420574079802506d20004061834105122964bb14289983603ce210802502ba0ab404c80c30512262430d83691312018c1bb80a906a230a46068b3d1416119c35980f318410a260ae8025000218ac144827f0066001412a91d10a5b24bc8cc44ff8c62171431a94d7083f119c19642898132057415680c312324f4c1444101806609540024025804a566c9e982ad013221bc0808073051330448cd410182ba0ab44378289296e009404c803305060b3c25881010c364c6c2268fd88513009425a4101800a18144c4825510b90096210861702ba0ab49e9886f0202026477d835114d638b40198005051252e44be8a0b0f3e095413f8037089a0092144c15d1df602647168c1102ba0dec1a882a704fe46441d09763103e282a080c617055a21bc9e9861b0c3a1d74305809902ba0dec1938efb06a218ac13f83a100e600cc00280f90fde13fc9d2841f0b8a0a24b1b810089ff00cc002862b06f60c9c07c87ef2ec65d4c8c340558a5e05240bd805485bb2a945c942c38db255c20c0c09b01a502761f093ed04da47d2021c4b110c227141718043024a4cfc32f815302aa3984af5818109a202740968531005a172c7e482c28087218409282e3267e197c4e282dd06761abc021859509fe47d413682b9050a011446e44ff938a0b8c43086af0086165416e933f0cbe0dc41f081490ac601a4241854d099e13fc326966289ff15d43888725146d0b76ba482e302ca0b72268d64723e9019604f8064895f485c8dc8249254512ae1b682a324a9122e31691f488cb286428b43c99aea0f242328d8488f3027c44f44658f4a007c29942af99760abc65941a587320692157c2af08fa120465b801f197911560dc8b9308fa12045c48b8d003e2e521c9c4c709c5057e2b5815f0d06278c38287030b0e216213ac5c3032e277413a839288871df433e443d810a2cda0ffc61b03fd0b0e00f82c288531c2446841718cc605c212cc55d04b1104615696768033006483543f7849e275a1e2c3c509810b5e16b851885d715b42fc42c380a2238a12cc56d08c906ae2c78600833f07bc1754173834605cc01f919f029206fa0bbc0c30a3105ce8cf8859018706ac0b9878d03e6030c2ea87e30906543c20081771ed9030e0b981ab01861e34255861b271211dc9e982c282e706ac0f981730baa068a0b9d50f00d200040f9944f01be1e7c14282a704b1037e29481aa80d306ac2948068816f25fc30285c5065a30d43184069835607cc06f80b70132067c03481730282051c20885671c163a7a0b9c0b72772110c3cf40b781be0ab40f9944f24fe3b5ca7f805100c226a4b178173016e1aa20b9c1f323c6134420885671025037e156837b0f3e186c0f983f72a1e553c93f81730a7611e42fb80df2ae252f43da43f7835605140f985d527710bee2a693f483575afc0d594f70f3e110c9e9419987ee2d2c0cc82fa87a708e48fa43aba41620a210bc3fb0fa503be077821680c72fe403140dd9cca03721d1cdff29de08a21c0d54508510b6e16c82db003a554a18bc6af1e3d033615385ed055a173c1c0838f02ba240c3b784152e6a52e427e80cd29de3bcc18f8265291603844e342cf8cb6108200fc2cf003e1082167c01f03a7196c0ae401f803e10549fa865b071d007e04282ad0c36007c4c28c11082e0ff40e9818503e60ea41d5919f02a6052444f86031e0611ac08687c72ed224b413f8a391c125a344cf85030459074e20b919107fa29ac30d8985010a0ab41e982cf03a6240c1c788e71f82266418b8fe7087610f4407800f12de1f1cb7282292d1a) (ReplayFast.packedGroup 6 0xa2460d40af815e022c156808d00e20d4403a959b017a11d40c140bd80e210843cf40af806e0524045408d8116017401b94490291017602e80710842100202ec08b00e201d401287530f1a1e443c489a90842030c0a288ed18362914102879f000a00cc12791e31b865d1407e92a5213900ae015878d00e21004045802b06e20234690837719aa0ab41e4805d185a01c404583510a2e02bc0cd860b18fe37ec11283b32c6d0236045802b055a0f2403883511fb6119405e405d811600ac1b882ad07920d44147859d03ba07d4a3080bd1072007c07f880103f62d0c110402b81160ab41a8802500ba00ac2ce850d034a022c15683510056167428680710516152a015c08b06a20ab41e4805d003e1354046802b028e01c40128a6b18224f5c24480c707a224b42dc97451046167c6f940c781160d4415683c900ba007c26a808d005601c40f68c61107220043c494b30c3203aa046c08b06a20ab41e4805d003e135403880251fb61434535802b27ae06941458dc28057017400f802b2bee37ba015c08b055a0f240f6835118c2017400f802b2e4a198c08c83d10f12031c2dc808d07c208ac06c408d8056022c15683c906a23f6c0c7808c818f017400f802b01160ab41e4835100ea009429280c7021e036641c8825108207b41dd8de71be6356408a80d92bce071466a813d06d2348208cc08b055a0f240f6835118c201740129727023224b42dc41199072200404582ad07920d44b4a8cd506d20a9c075405d8056022c15683c906a2030c2dc805d1b6500ae15683c900561e143bf8df880570a9c04582ad07920d44012802b018607cca27810f03ba35641888839100203ac1b48cd5074a08b2087cfdb0a1a0692015c2a701160ab41e4807106a206642dc83d510722004015836901d63f6cb4a80bd003e19ac1e840eb83ba30b463f8d212f92379c00f8db2811b022c15683c900e20d447ed96950502143400f894707a100ae11685b901160ab41e4835108d223b41d88a53005501c6038863700ea023430a879f036e3f040e59576811b196c0454071811600fc038408b855a0234535815d075206640128075067a0f24075801f08f6021404085bd09aa3184815883d108221c440e8837082e0fbc03c83e5108e2134989886910ee022ca1a85392e061bb447389851bce37bc31e8d2f1bf6036409e937508c2316c265408b94d60f2400f84b728264f5c24794d709be12240458541021e11f408c88232d5a050c0b3839307c1043e6f2816b0dfd0236075801f02ba02341e485d309aa1dfc1d4819918c220f446285b72b46131403789a30fe609742c68b57108e214c425934b021e01e429c86ed1bde1a6c36688510fda22ec03e410f8b9e18ac25b80cd09fa4cec38b85e10bfe4a7a03ac075003e03ac03a861b021e145c087807506a204a415682a70307007c60d861b130a29ac01b8db3017a3eb454d897d29ae383429787e0825301d4087801f006e186c012800102523c0c15680c3130a23b40198db91986178c6db866921a104a6017800100ea007c08780370c3600943158985055a09f406188ed0066178c32990ce821f01d430d8025021e1e340ff85c70db6173440d85d70c920a12087c075003e0ab47b997d1021e541c48e80010b221eb42d485a50b4613ec00a93350ad1043e012803f17720a12081d1c928ae08b2075c03702b9037623c800e80eb009498f828500ea0374167879e81bb0cdc2ae844703ee11e203ac02500ea09dc0ae83a901ba1994297869113a90376156808d1f860ab42de408d804a1f8c2de407582ba023498f95eb006e4c7c1568a6b00ea5eec2de4075875200943158074811b009498f95eb055a18ac0ae83a90fc616f403ac469249642ec8f4929880e3052401b405d98020a0201bc03700ba0e443cf4037806e01c402e838f0f3e120c7348fc0806f01c4014803700ba0e3c4818403005e01442f085651e32184c0fc807517e61d1426740758c5601f471391c12d064aca038c79f0c36100c33180710b4e5f442fa407180ba0ab41e480290332306c2dc8403006e00bc02880250c565da45359191086e141435a833303160dac71389ef1b6e1794327405d8052120c2bd879f0c3601c402e807508d6227c075803f130a3044046844927520372046c5650aba10ec2fd82c3011a0d4c0c140eb8f6a133c2588e69099a131a03ac48300e20174081848300521e7c038805d0c360ab41a8898514d62f1ca5c8a9a80bb00943f1805c80e31e7c30d802500e21f8c28b40718c2a1e7c30d805101d65e8c0878db31b6e0ab41e4835128c220ec45a8785005216e41028071099e01d47dd866313da2b9ca6b8db0821f02f46d94103afa200fc73440dd8a0212b204cc2a528ae43647919098806f022402d838927ea1e7a014c0c30751009601b80dd004a0114014808900b6014481c8099015218ac09486310c0a040c1a8889f055a030c0b185c50332043c01f827f18c221043ea863508ce0ed41969785045a558caf5804123ae3192087c103005200dc15680c3013218c43cf80a9021d040e01480dd006e181404c86310f3e009415685c502060e74b32897e820700940148037055a0ea42e280990c62011409480512072002c5ed83b50c6903760128029006e014415680dd12fe185c005804281bb00a401280370f3e0ddc4b9800b0739)) (q (ReplayFast.packedGroup 6 0x7c2479358802700ac014802508b229ac25493d70036007c01580290062108420b802508b212a43a184531d2a5814590811700c2198c2868c1114d601a471e93591f660f9c705801300463aac12b88dd2ee239e403193430dbe00f2031c01b003e136c23e8c328063198c0158025003611642298029182229ac034801f16423a542548421082e01843a180311c7a4d6470580a3013e227c75580792ee20392018c02914d64f5a017c01b003e5dac276847d035100a6014800b0056006c0128453298203342e982a70ce63c7ca1486390c6e260c3d483288053196c00dc01b001600c4014806300a20c9200dc02f006200a41718025055a0a9c00d815d00a25da458f807100fa56b41f69185237e470442880bb09ee04ba038c03702d100be03a803100520b8c01580712d5e0574028857b005e01f428d95ad2056515c25391ba80eb00dc156816880e3054435b84d70062087a031c03102b9015602a901a806300ac15680df006101762b9889e806300ac0128e950052000402e802b004a114c0388423006e00c4079807522da0a9c00d806308660a14191881b059a08a43598f1e80c70cb42e28b3f0c69006e0158025047e08f40318565003501d601b8f73004a00a40008b1f00ba00ac2298071145200c4171828506460a9c31c86372c0a27c438a89c908b6291c25b84b10cae56b41f48847109a212c42988b12696340c03a91d12126003488040758c5632bc1c6855307ea4712038c02514da13a47af405d806200a4000802b004a00fc18a8285055a0a9c12f80c3131a1a4c017850d0a3612a402e80630e4a4e242298c1109e61dc42118f2d02c6066401b803100520004bb4835105c6009468280f31416026419880fb00e2201c42083d51c9e0a346354071906e0714a528dc7027a345202ec02900020c54015802500e2114a01ecc1318da368c6d28d9b1a16363cb8a86f70d3a2e42018c369005100be015802508b100a601b802b004a18ac0148031007a017403a845b0c364e244c28a6b0f22051403488e7069e38b41a8800501f20a9c142808b09060e1410c802f08a604b423594bd14165e14bbd8fa1276e17bc424408b807a01d430d898527121e4402e80691c5a001401880252ec600cc2cc80ac80eb00f460880310056009414280750d56381203ac02500620a1415680691312017401e802b1c5a5d8c2418fc680e30094045405d80e20174018802b004a114c03a808b854e3c2c1424075806200f42ca802b004a114c2ec8a6b005200dc9c484330a3e1e44a6380c31c5a0d4403a94bd10c2041203ac575295101c601e8a6b005200dc01580250116382c5f580710c3611dca54815103921162038c037007a022c01580250c0a25fc4c483630c6201c431d87910b8a0ecc22c8e950a1a02da038c037007a022c30e807480bb00f4014803706760d1402e8071054e01d4045c8fd130901d601580251c1655c400d824080e329ac01b802b004a186c4c28e0b17d611dc22c81c908d901768c8805d007a00ac4bf93890f224a94219861b0bb200a41a2833b00620094aa2847703960a1425f944f1c5a190202ec029067600c44e2403d80ba46440158025006e01742d3948308a6108c31c8637006200a414282ad054e56d4274803d02ba0d446d581731c5a00cc0388075067e38b4198810501fa4c1a03ac7150d7d01c635b87151f0500f601b805d0b4e009401882ad00523c64b17890b007a4f5a02ec0371ee600a4005802b004a114c02e84830af652f47e4405d806e18dc015802508a600c414280a52fa225f474e4031805200dc01580250c56014402e97d11ee632d42c89451085a158c1a8942d007e0ab400980150ad21afc2298fbd266a0b7c211817308b613a4716803315d603cc198848500620412034c02b004a52aa02ec02b004a114c22c807500ba1e242ec852100e230aa02ec029006e01d40a282a700d24f2cb72805d1e0501a60288075006e0ab40348e2d000a00ac01284590a1a022c05f82ab149e1b044b2408b806e03cc0288e2d006600ac012845308463a5419880fd006325943348d76805300dc4d48075006e26a40158025011600c42418029011a0ab44c482a7050a560c5ed845308b21c94b0a8e2c806302bc0458037135200c40318dfd131218ec4c28cc70f2218c41d985c48063022c01b89a9004a40244c4861b271226143c8835b14d200c2057c97f011b00dc4d4808b27121e441ad861b130a018c0148e2d17b64352045c03713520094be8800b138a25fc30d82ad050a0d6c153863902ba120c014857b04f626cc274807d1c5a4a6c787926680eb01440ae407180263c0a01bc0370c2d0156390804ba03e3fe416a40378c6e00dc025803f0961012e01286ce806f1e34325838b004a1f8c015815d0db6012a015c08b00aa030c01b80bd00560da4156800100e201d43cf873b2ec602346a18468811b022c02a80c3055a3eea02ac05500e2108202ac025125a0234045802b06d2007c31e837709aa01c46088081010a0ab41e480bd06a201d40cc85b918c220e44008055095a150c2448cd316860a9c26c408d805601c4335405d80220baa015c0af01160ab4046802b00e20094315805d00de00dc0aa81530102007c58f82a7018e0a143b284f1001e227c372811f0bd612b4234852f00121c5c4f740c780ba00dc0128398817b) (q (ReplayFast.packedGroup 6 0x5c408680f1006e02fc167887b001a42d20f2c0011e1e07945bc8ca7012a2f8c05f837f085d0b16001846882e3412ca0e809fa26641cc7d791168033051c00084b1267e0cdc2ae828305aa027c0df801905e1027e04f8e688033051c00084b1267e35cc141827d125a01bc0b886c1003105c6141892d04fa01bc0b880198032000c5318469058905c60a3800109624cfc19b855b050609f416a8beb0abe12d40a9817105ae1c5c461815f0a3a0b3435f84a7054617cc22d82db061244cc158912a85b708b4526898f24890b5e0a3800109624cfc6b983370ab60a0c16a8beb0abe12d40a981bf125a011c16b82cd069e0b6c4cb82a3022e007c9038d25044a320a16dcbeb007238f216bc76305ae553410f42d796f229c400f86b9045a12dc2dc812b0ae10b5619b855f096212d40aa8153125a227c08f8f3f059a230c74942cf97c616fc04a42c5a25215fa0a3c1bf050624b4040827d008e1bac0a3831f081a522c2ad855f04ca0e3c05f86c3058a531c4a982cf03f201cc5368244859f0e3c48184b108ba249c5018b9d014d0b163a988c327e201ca0a3c2832e92003c49684b50962240c1c78165014e3f9c2538147058a230c166d37f036d06ee0dd802684e309c449f42cb850e04b210acddb042a0b0e24080aa839f16fc0e742c187e601f215fc38f07850adea4c812c84d3120413442b18bce559c158934e807b149c28e86912a1a0094142800b2b1e00f2009c01309a101fe009807e855b004c24540ef802603ba155c01307010a9e00983aa8517004c31f40a180260282055c013015500e600980388513004c311428180260bf2104c013041106fe00981be804f004c01340b9802602e213dc013158d09de00987fe84cf004c2ed425780260ffa127c013061d091600982668487004c2d0421b8026086a01ac0130069090600982d6846f004c3ce422b8026165a10fc0130b0508660098766840b004c4ca40838026020a071c01301c507fe009854683fb004c29941fb8026142a0fbc0130a1107ce009870083db004c28c41dd802632b20edc0130e9107460098f9e839b004c7d441cb80263bd20e4c013097106de009849680db004c03641b380265baa0d7c013090d06a60098956834f004c4da41a580265f0a0cdc0132f4106560098194831f004c833418d802640720c1c0131a91060600996fa82d3004c49b416780260c720a8c0131051052600982e88287004c160413180261772096c01323e904a60098b648247004c64f41198026316208ac0131909043e0098bc88213004c6b341058026380207fc0131a6103f600981fc81f7004c0ed40f3802606ba075c013172903960098ce481c3004c68640df8026369a06ec01319dd03660098da081a7004c6ce40cd8026323a065c0130319031e0098d228187004c67f40bd8026319a05dc01319ed02de0098c88815f004c5aa40ad80262dca052c01318bd028e0098d98813b004c5e0409980262f3a04bc013190102560098cd6811b004c6d4408b8026384a044c0131c3901d60098c9080e3004c67540699eae1e2c1b6875880c7004c4e640378026069a018c33b05b500a60098858804b00940678029008a032c322815c805300940678045002a0a0c0ae93d3096200a41b98369064602747794029a7a600a47ab809c8053004cb888030804b00a4012815c805f004c27a4025804a14ac293827f005e00dc030c691064500de012852b0a4e09fc0178029006e002c01ec013072d00de00980250a4e0a0c018c86109e900be00980d3012a0d043148313005e580c16c8f4314da29c42cb402f80261a441b9836914da165c12182e0804b004c0178739001619ec3468a831a1e00a413f815f006247d41bd8145006e0a6c1e98237004a138c1688181086610844144037802652dc2cb4031805e53ec68780290fd20f5cabb8f1700460fe2017c02902b900ae0098490805309fc014802b131a149c68794fb005e004c04093c10c520e3c2cb971d298e46a2017c0130056149ca7d883f00161a34014898d018209fc0af8081101e003c0aa8629095a5c74091811f005e47d414d86be805f1e2c25581b30b5e0ff42da402b8056031408493c08057004c0df802904fe057c14191f5005614ac0838341062604241ed86210c52341c01884a90606580c01789bc806327140e680be805f04c4271402b802647d4687802b036223742cb80d3039653f2015c0130e722a0c02f8629012e0c4c084960303be13d2014c01302be022481c854d0bba016c42c8013107e149c3468d0f0b6a1e2c2cb4025856e17f4114401f970a02fa00dc0131a925c2c24084c08027009401594c1055a004c01580250036114c0148a6b16423a5421080850102105c01880230146037400f81d1005d007e00d802b00520094229801f1d2a5814315807d00f240ac238884d109621dc9a5803700c212dc270806312f100de014801b00561084815802508a6020403e8417010a007c74a9605164211646088a6b09524f5c3a18e3d11ce159c70589db05c60b84a0e9457022649a2009c02b00360094229801f1d2a58140098149006e045c014887b0c5610840428081082e1ba401880230872018401e807900fa11c4425934b00c74d544f44061805200ac00d801f1eea38f201ec01b029200a420b941306c2087c014916d01c100c600d802914d6) (ReplayFast.packedGroup 6 0xbc2198379016501ee017919f012a120401781f700da177c674802b017e187c67982af0f0607ec59f816b084601ea04ac02b017e07dc017806d0526187c2ef82b3027602543c782af233e07ec26e84ba812b01b401781f7005602fc04f83510129027e2c5838f016615b41e14095805602fc0fb802f00da1a3c14a861f0566177c09d86f705261e041bc8371055e0a7c1dd81f107aa1a944208839233e20dc44a81fb09ba18bc2734087afe60764a4a402b805e07dc0368087005600bc03685df02760a4c04a8511233e07ea04ac02f012a149c01582950d361aec2b0806d0bbe04ec14992f30c66027c44688c50d96198c41f409f805e02c4bc881fa812b00ac14a869b0d761584017806d0bbe04ec14982b305de1bdc04a809f0c1e088caa2847507de108c205848d014e07ec7148ece814f0614294842722ed027e017806d0bbe0bbc09d809f0a524bca04fc2b30dee0a4c0fd81eb0a6a2e1c1e0809f09b90256015802f00da177c09d82b30dee0bbc14a869b0d761584149877b012a1c848cf940d03f60abc2cd81d5013f0a8c11140958ef618cc31786cb140e232c0da888f085500ae017806d0bbe01b40fb802f0056021e1fd964d00a328d40078418805700ac2408ce9005e1dec8cf81fb02d6014403dc3cb089e114c228850d01522f34650405199d2108c59f8cf300770094a60402b805e467c157848119c633a40fd81e702d600ac5388c9d054604f401d8c56809f08c4027807a8007000c02840798ca213e2039c04700e612ccad6804680e701cc0238b5710a21fb403e8f4b00064c9c002800b138901ce0238b5710a21fb403e8f4b10964d2c31989cb084a58cc90a8e772495011e00180470016101420b8003004e470403e804100e609fc73b908709ee00f2039d1c123ae465a023c00300fa470c78791a3008e0b8c0398415062e06fa039c00300fa470c78791a3008247042c283eb109a21dc03c86eb1ca2138425b8f1f0291011e00191c300fa01048e0858507d621243cc884d116201e402391bf1ca2577c2aa86330b81011e001807d23863c3c8d191c10b0a515c8dd865f05820434040804107d6211c4298415037e46dc0c984b72116134a01ec0410b0a081a00cc0f50259000e001803d00e65124ac7800b05c6006403e884702c2011c03e800b20560a0c4a88191031612a473d90ab04c242f2023c2e32052499a01ec2830006164ca24803d0d7601cc04f82e3008e08dc9a083a9120629c42a29429298e10c4470823901b6118c04a800f0a4612a4a7d84a3014e5c2c002822d0d92021a053c6bb014e0d9450080b50d92078c5c740b59b064bc42df80ea814f009c0538d8304d1029e35d86c909b6277c5a08005074e300a023c003001609f4023944900e600f414180810752103407682a3278207e402c8a0307ba1d5405380b501e22dc41ae8b4481e3426c120835d049a33f469b83af000902d6364800504820d7467e8d37075e2dc2053c0ed000651240fc83dd0eaa240c023838f050602043098a0300e60a8c02c93c10752002c01e820d014e28ac05a8a1501e2136c0b340f181e206ec0d7824d213503c600290df22de062c0d740b58d761564110828f03ea090c05a40a7800651244818047071e0a0c13e808101da07e422e80a707ba1d540ad81370c26280c03993c1081a0ea4005803d0cc603c420b83ef036e07bc51584590a1a051c2a4847d111a1cf443888c509921b2c61985bf0209051e3648005039206bc1d7821a81e3011c29f8b6081db00f435d816909da12049a1409fab1e000a039ce37000500f60018e370006011cac6867f000651244818047071e0a0c01e827d03f211740538b790c260f7415180590016164c0398661028501ce04a8228807b000c023958d0506164ca2483a9120601cc2a29409028a50a4b578237136e290c9a08349298e23841a58095001e027c01e94fa813f04341718d4b0935025621f8e3c80e746a40394087a05249ca039c0032892011c1c7958d0b2604b4122867f05710066815933700f9003635d815f003d000e13e8283008e0034040892d107e006404a809f02a60cdc3d68001096a157428d93bd01da007c001812d00e65a4419c81b100723a72039c12d000209dc1bd80870072050a001ca4d045a0004151800316f229c425580bf1ae60bdc0209207248a1d2c2a7848123ad007e0398b79003d03b641f8337096a146c9de8001008e1eb414180ed00e6000c07881470d8244bc88e88ff22e1051e8bd911f11fe44c2078c00106123c3c0ee80f1250e0e0c85a40f18d8216fc748928081db0cdc2ae80470f5a001411680ed00061b04787927281db20fc14186bb04ee0004096837b010e539401c80ed1d39027e0238283001a020400c8095107e24b418f94511e5e027c50181f92645027e1418047001a020400c8095001e10d418f826500d9025614197490962059478f971119963bcc2f6821d12060e3c101834c8033020402395eb0bd61034a7483a12e921d74386801915c6025410e857d282608a204ac04701025d2400c800d0a7e20fc141892d28a202540d781c9076e01b204ac6c3028500660008f430686087a006c283125a020413e8047096a0034af586290a5d00360a3828304fa0b542588001037e24b499f8019001a001452686330129003600081bf10f6011c16281e5013e)))) (q (q (ReplayFast.packedGroup 6 0x74a03ac0bf16f20d4400c835f00e902fe1a880bf0016027c043801921ae347a05fc045217204c40a8954501b10026141802b001201ec0ae90390d69002600480bf012d0026065888102aa40e400780d31c0e2184004830505da44ca069ca890495032e01983052009030e1aa802a817f0c1488940938126211c425931926963ad41d69566816f54e473c408794e2021a014c527005102d628a81eb0cd202d408480c306ae110a05ac66902da039c26d80fe815f06ec0d340979496000cbc240759f8600aa017d0ff2222091c801401d81ca04b40698373005600dc1b680c5012e02d400e883f00ca2d34075802f18f5019606f8b26803b04b404b80e501a60dcc015803707b20db41a881f9018a02d433180b700ea096caca81ad0caa5bfc7a084a10046007407b8e0b199e02fcbfd9259082e1ae4286846f00ca1c5407080cb015e0edc0f58c930886321a070c005045a5e1489480410afd032e64683b716a502fe096837303f2032205bc0e501be038203ac12d012e03940698373005600dc05a8cbf01d601d40a185bf019602dc23e811480eb07e42bc837300560db401b85df024e108420b8051010a03bc07887af0a4e01d462e85bf017d03c62b780650952113a077c5eb026a227c032845281db092488240eb98f216fc05540e5801604b4069837300560db40728003164d039606980370352002c09681f9012e52dc4df888681c331d4161820081b32de409640d381a604b40ae8087800607e41ee8a0300ce003c9828086815f02bc113848116a5034e09680cd828a07e40ad40bf819a12040e140978442025c2408c7e816b2f5c05f8290814735940be409f82ba000c00580b5037e10541978f1e806b063c13e80350541015602a9762812b001400181f906e600ac65f80c9060e4672046c35100cd021e07280a680770d442894019810e07f4077809f010e025400c848101a5006601d80ed010e02540f7819503fe120406c868f011a028c37b80191e3e12c4a04848901c25d1c1df86a5027a21f441b80eb113221c406a860b2bba132a075c0a302d63c7c258940909120384ba3813d10ad00660ff803b0d0e19dc00c83c2812b025404f8138812b025407581b8812b021c0fe818509ca03b401d80ef03fe1a3c04a84dd0d1615f204ac03b010e03b40ca815701de03f40ff868f02fe03c411786f70a1e166c46c95310e5218bc33180fb037a399c1b880950ce61baa07dc3bf0d4a2262078c6f70a1e03f41de83af0b3620b446c93792a620ad4317940911321a940de40ed8076021c077861f03f903ae078808681bf000c21040db800200aa06cc1fd233e115204fc08703fe0adc0fe408781de07fc01d808702be3692043c03b010e0f2409380db001e050404f85eb01b20ff41569405296a0dc404a40d984b2105c20484450f8e12940b2832a813f00ec16e80870056027c0c280d90792036c38b86bb04f204ac06f85d1033603b206fc74b1f39036e2ef8d9b0d1e365c01580db1a8e05741a883711efa342a06dc68f084211140d593d31e3e0e7a043c03b1652552c1bb838f0ba2066c2c0403b83fe036c06c80df03fa041407580fb01b2177c0698511010e00ec04640fb81b6037c06c81fd03fe03bc01580fb0056036407e81ef0bbe263409381cd00a2028c22186630af903ee06d80d903fa037c0ff80ef06a203ec0b4410581b60364078d19f03f9036e078848102de036c0fe81ff0bbe467c09c81b90a22021c01d815681b700ac08280db01e212040b785bf03fa1e040ff80ef023206f434e919f131a06e4093815700a205fc26d81e11289046601580f103fa07fc077836901f50416078848102de07f40ff80ef01b60d441b184ed005603eeb57977d02ba0afc3498f1f00060702078c1ff01de036c6d180f106a24d0c1b1977d028a00ac164812d01b60d8c01583c903fe551423a84ef043a0d8c01583510d261e1a078c2dd0792368c0c080db0b7e07fc077812d2f6e365c34d80f10d9a198c78f883f06462842078c1ff08ea108c1e494991b36232c41b94a700763692076d54502590396b9c80b881c7000c81c80bc81bb3e9409640db981e06ec60640d78afa00aa05fc481004d02f64ac812c81771a2c01540b98636077c01540b586424bfc01540a5864600aa03ac0cd00ea02f40b680a480cb11ac03240b396f204c2058d12110d6458a053c9c5064a00aa043c6f7076e0fc49f4402f876e0012015c02b005d01c6012928880db4f6c0058ae2805f029c09183bf010e02cc3be86bb00da07dc01780fb0bbe467c0388129024e014407280e31c0604f405a80d7016202e2028c3fb00a102d628880fb2da2035c7ed811905460aba053c08701661df435d806d03ee00bc2ef919f2efa01c409480e32c22224c4218a71014e0aba059c0bf01662de415740b3817e057c05d802f016a0ed405940b5817e057c05d806d005e021ca4688410bbe467c094859b00e102ce8cf812881630a8c08c40a98e0e14749dd40a79632009a04ad4090d5a05341698094813f057c5e681751955025607a8347078602142e88420810f00ac06e407b80e60572015c095090201b404f847518ae035c307802b017e07dc0438ce300f600bc30f85df08a633cc2278ce90eea1bdc29481fb03ce05ac29b8c9d019e049c1b788cf0ce628f204fc02b017e01ec3c7806d03ee) (q (ReplayFast.packedGroup 6 0x284c2549018800f002400b802b00020a14348801b062a5da401d89710682190c80d8387201a0dfc018805914ce001c1f440598cba12a4bd58d5e806300244b883eb108e058408d870e803700ac0008017062a5da401d82850062034418a93d30736263400d40318056005c18a8691006100ee004822d28824692018c37703464f4c1cd84211232072c0024017802e00be1b9802a802f00ac09680010b2a00ec1914009802e0024ad6402386ee00aa004c02f001200fcae080232fb1002601880090842306a017c0232fb200bc01f82551db100c600b803100b200fc011832280b3008c106802b00b200fc430405980f600aa018c03100121082018c0172b5e00c402c837902be00ac0f680cf018209fc0118009041a04b44e7805d006600fc12382f5029655140a84059805604c403d4031802e56bc0118009041a00ac018803f08220c1c0ce80bd2ea6091c17a403180b2057c10a820d050a00dc151826d2afa00c202cc02b041a0a1400481312ed20164151826d034615dc0184059825a00ac098805900460024062836d2ea60174176807700fa1274820407d8046075c12a920e80ef04b403b8e0b047d01ee0118ed91dfa00ba02cc30700630174ba9402f80460024019830505da3fea011c059005e002c1069753004600c403180a6806300bcba9805900f5008e02c802f00462de403e8031005e083400580a680fb0164017807b8056002c004820d060e08b4185894a80633e5c0188233088a07ca02cc02f0016008c004820d002e0dcc1b493d3296e3accb23826d2a720a143ad875d04564e8430484d70af900be02c802b002e008c00482a300325d4c01793a100623ca40ba815f00ba0ec41d9841d175101760048100805f00bc02cc023002e083418a8595001200ee1b494b727a60a8cba484b102ca3bcc15c96470746037425385b30476422a011c017025a096c011802b0012083401d800b060e08b4ba99683129500ee00b812d04b6008c017c02b0012083401d83052ea600bc12a82628077002410697632ea5008e00b83730259005e0ae8009aea60024005802305750026ad7802b004600ec00b812d0012083403e830500af25645ed403b802e00ec00c835f00562ca4128403b802e008c00c807b06be56b2011d5af002e04b40aa8009041a008c01d80850102015c1bd8f29067e016414b876508bd016610680090509015e0968371050a0a5c0e3889e807700ac00b820d0086005c011857b025a002410682e52c05008e01580230016005c0968009041a25641068cbf049200ec18280b0807708b4176803a8047005c1068042802f08340fc95ad05c6005c011836d082202ac02b80c9197e0a8cac18633080d015e011836d2b5a08345934023802e15ecad682e3004616dc124825300fa0c2c17980cd00ae04cc90f4057ab5a0b8c06680170af6015c736940480af0a8c02c4023802e56b4249807d060a02cc0024017ab5a0b8c00b807b04a60b9c17f830100161edc8984017ab5a08341b68017004600140058b26804708340fc95ad06da0de41ec808d002e083c10882e300120c14183800b1db24444152916f22f6388c24a81ad0caa56547a083eb004645a41be8847268e214c88f8929052e0e548ac805d08de085a00bc0092b5a08340fc836d06f20f6404685b705460a143b2800f021a024c0a98081010a0b8c00b830505da00ec2078d612b2a17cc8d983952ff6065c32c8416802f56b410785b7041a07e41b6837907b2023410883eb10a2002415182850eca003c086809304be00741e0824902a60d44040808505c6025c00b977b045a00f41798189030e481c2078d612b2a03542f991b3072a0a34bfd81971006201c32c8697103a07147d09221066a015c09f4093841a0c1cbb78097002e3bac116408d81020214171829d13ca560ca0288e90536156c2b3889f114a1a540bd86110f5d020e00c84c1030611fc051403b81da3b62004c03b001201ec022808102a60234ad68009007601ec440800f02aa025400582e3010604b4049829b023e478c03ac0750959024e041812d0032083c10882e301a2002401d807b1102003c04a800b04fe083482c83e9004a337c05f89f70db226b404980e109ba11fc0d940bf80f60dec70595611c7902c6179920681070a8c01d800900f60db4ac1820f042222040078155012a002c13f83e90106047c2f9845b07be024a041c2110012083c1f4884b26960a8c01d807b06da560c1ec82e31102003c0a9815501020254005827f016203dc04186e51db20924203857f269217842f4844b23f902c6108820f07d2116c1e3809390964d2c4239313041a038418280b1012609249b34093a23e024c8b040958076002403d8881041a0554007809500860c1c43082a3045a0484069812500ba0c2c22d97fb2ede48bc6f48ecb257d0256004803b00f62204007802b2e920c8a046c3db018a0b4409680f5036d01d620b844d1d91016e1e695f30511002601d806f00b602cc055807506e60234124863300110236059809480eb019c02dc12d207258e402d822b0c4e054201dc35104a602fc01d96392072016c00282f9005601d4096822b04e21894128841b0dcd01d6046803b817e094c1a8820d00ea032c00c803b06ca347c1ac827f07b6001405c80c1001e05e4163921b1a01032e06580c507b5032e0fc8351008a) (ReplayFast.packedGroup 6 0x45c007805704de026c01340298032249473c40258002057200fc0090002011c210401b80320d7c057401782220062000c017018a001c00b80010032006c1d980710429006e00480070156006c00c8783002e05dc0c2800300de00041a883cf107a1fcc40b825d0b76010c11686630a06044c18640178036001c0aa848300060004171801706f2007c02580c9197e0a8c01281cb2a261284480401f8012001c00d801706da0de405581550006000417182150546560c00f80c9197e08141db918701d207b200fc01b00062c9c0004017802e006c09680070af6000c00082e3008600a400f9602805302ac21485770099005e004800700020b8c716801b0156000c00b401b8036031400d8031000e0f5c4df94b7005202a43d7403180360de401e827d00020b8c00d836d0342001c14180ab07ae00c42c98e0b04e626fc9e98d5703da1e5c0028033172e295c2dd896a806300f413e801b0002001c1eb836d042a02ac17193d3296e00c402a80050c66293201ec01b018a00f2025c2e314da01a4430403d80360de400383d7000226fca5b81590282012c014803c809b002400b403d8002001c1bc804b06da02ac1ec83d705c64eec6879439018600f4732404b801202ac10a8031000a472c01ec21909021622018c3b705162e8a00dc1a300364f4c096827d0506001c000803106e20a9a018c2e300624fb42bb80052982072a018c0ab1c5a001410c81ed0902073a00fc12d004a0b9200dd76912e252dc9e980070002006c00f804f005a15da00fc0250179006e0048007015600041718e2d002f02448e840078036031400d83d70842000c00082e306a2054c1b683790af202140188017110209fc0128079001e0a8c0328cdf021a02bcab89769007a116c20b8051000e0ad47a0959524b211ac1be850d01c2013400f83b700a6012c319809901e602b40cf809c80a7002428190fe803f1d0400f404d8012478446b91a0803f00248f982b123bd001e004845b00065da41718e65197e10341f28847262603c43d7810723b2012c003801e807b337c001844b01c206bc1db81c8802f006c1bc836d07b20f5c210800300020b8c593803d050a1d9400780170caa3d04aca8125072a15ccbfd91b30fa6105a00bc0090842000c01e82850eca006c057800106da2c9c58f803106f20b8c02687a32b6a1784ab884570e2e005c9a791d0809b002400780030bd6148c2548459002e013201ec2a3003500c600d842106da0a8cac1401b884204b40aa81530af2021400d892d05a203d4018401b80b210840a98155025a000c472800f0002010c00c8351003609fc012807920b2337c01e89f70db226b405780e10766072201ec2e3017d006e210815302aa04b400188e5001e00040218287050a099c14b829904da227c08e811f0dca058c65f8b1f27be211c98588690036057c3f2401b8012000c65f8e6500320eec171835106f6006c19391a5211208b48c391d12392016c01e8235118e12f442081e900a6071202cc42102a60554096800311ca003c0428579017a0a6c4f282d1023e053c03a8078809f0024027800480ab047424f404f8066461c1fb83ea8097012c2df8bd2809702241db810e805b04b413683a10eba0372013c00923a2466418c91c680370e941d8824e800f16fc26d807f016a022a000c02b000e0dcc00d8377022e04b400c802706d200041a8802d01c605dc5f8821312ee20f440e847f183a18b46ca8bff057a013a016c02b000e0dcc00d815302aa04b4000808501022394016810d009609fc0bc804f00aa4164018802501050156096829b05a2009473c404f800a03e4a0e822c809700ac00383730036054c0aa812d000223940428081005a0a14496826d052e047c08e803b00c239e201dc009000a03e4081401b8346001c015800127a6009c096801b0552042a00dc03b000e00ac9e994b706d20004012827f025a0a1c4b8841d17f20a8400d875d016d00ee015812d000e00047f28287050a2564136801b1cf226340d3401b80120014019804f230d005e004801d0b7222e43fe82251a4a16fc063400780560dcc0158007002e0ddc000812d2ed2006c3b2827f052e227c025805500761a4419187390c0e5e0c290800f039501561cc80ab0b7e0a0201dc02b0002001c1bb9769002e04b400d827f009609b41b4804503a20c5401d404b801222e44a890fe808b3acc191401b805600041b4828520b201140188025003500c606881b68037416401580012ed2006c18a803b010623440bc8f9a8037002482c976900560c8c2ca820b01063bcc081401786d2017c5fc8643082e038a003c02b0002001c13f80a12036005c1e582a306ea0d9c004895f2ec64f5442887b9106a006c53395b506fa10841dc80ab117203a43fe401b8012257cbb18fe5011e3c0428388b908e61ff200bc0170056001c13f80a1025a09b4345802b0002257c80d93d510a21a4401580012ec6068c00481d1117204bc87f401780560004003827f0142406c7f28055009618342f84007801200ac0008285002e0c54bb489710076006c1518367000e00c480d8387201a0fa42f48847269e4c64bd585ab089a299a018d255047a16b49d2923702a1001e004802b00360d9c1ec83d705460f2c0008017062a5da401d8691000e06144b1869f20360e1c806837f0bd200c41dc88311156))) (q (ReplayFast.packedGroup 4 0x360ae8007800e00140088003007e00341b68b268023001c5bc8005000e004406d8f31002a0f6413d803f137e130a008c00d000e001401f886103520f5c1b6803a801b00bc003c005007e001c0068023001f000c021400d800a001c0b98199082a01bc1a885b700320b2c0ed8047107a1fcc00f4007800a05cc002800700363cc400a8011001e012401f8ebb0d760dc4a5b93d325f600b401c800d004201040198d730b0a09ac25b876c8037001401f800f0dc6001c4308037000a17440b2974900a200f4222804a80270dc4593400f800e0014a5b93d3001e095c0c68244801f00fc430804f035200fc0169749001d001ea5b93d3000a00fc0528025059600ac0098029005a035c3ad806b297100160028007010e0572002c00500020574039801b009900ae022802a803b00d400e400d85c60032029c2e3093101461719710806f0a1c01b404f85c6018a026cb290055012e1718274808f0aac00e404185c609e201ec2b9003900ee17191da806306940154029aa720072013d545003900961b4802a801300248df402185c60b6200fc00904b9005e00491c0801f0b8c16f4005800a000c0124005804a007c00b802b00020ea409680051a0e005c01580190052008453783b51a762922002c00901720a1c002822d239600ec02086c9024a) (q (ReplayFast.packedGroup 2 0x14004800716f20b2c2bd800100da240c01480528013000405380bb000f00040028067000a02ac00080a7001609440048633002d0006000800b000a1044018800f0002001420882cb000e52dc00e400780020014098800b002600c2002c007000a021c0064005800e00340398005013e105416580270411) (ReplayFast.packedGroup 0 0xa000c0004005800a0006000815c800b)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37312 : (runProg 6 (evenMask 217) (s37312,get4 s37312 0) p37312).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1.H1 := by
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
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
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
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
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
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
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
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
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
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
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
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
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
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
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2513 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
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
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3958 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4221 := (m.poolC true [19, 38] [16] 0 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4237 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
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
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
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
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5902 := (m.poolC false [24] [30, 46] 0 1 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5985 := (m.poolC false [3, 29] [30] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6057 := (m.poolC false [5, 29] [30] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6121 := (m.poolC false [9, 27] [30] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6161 := (m.poolC false [9, 53] [30] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6165 := (m.poolC false [9, 57] [30] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6189 := (m.poolC false [17, 29] [30] 0 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6243 := (m.poolC false [18, 24] [46] 0 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6521 := (m.poolC false [29, 51] [30] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [18, 20, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [18, 29, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h34 h36 h38 h40 h74 h76 h84 h86 h88 h94 h98 h104 h106 h108 h112 h118
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have good : Claims4 f s37312 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3536,(R (R Z6743 u74 74) u108 108),(R u1 Z3 1)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4548,Z7304,(R u49 (R u1 Z830 1) 49)⟩,⟨Z1799,(R (R Z5249 u38 38) u84 84),Z1799,Z1799⟩,⟨(R Z2775 u22 22),Z5825,(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨(R u76 Z176 76),Z3739,(R (R Z6899 u74 74) u118 118),(R u76 Z176 76)⟩,⟨(R u86 Z1108 86),Z4760,(R (R Z7625 u108 108) u118 118),(R u86 Z1108 86)⟩,⟨(R u40 Z2050 40),(R Z5478 u38 38),(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨Z3002,(R Z6112 u74 74),Z3002,Z3002⟩⟩,⟨⟨(R u40 Z371 40),Z4008,(R (R Z7051 u74 74) u118 118),(R u40 Z371 40)⟩,⟨Z1303,(R Z4863 u36 36),Z1303,Z1303⟩,⟨Z2339,Z5596,Z2339,Z2339⟩,⟨(R u63 Z3140 63),(R Z6250 u94 94),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z660 79),Z4340,Z7173,(R u79 Z660 79)⟩,⟨Z1454,(R Z5134 u112 112),Z1454,Z1454⟩,⟨(R u49 Z2545 49),(R Z5716 u36 36),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u63 Z3272 63),(R Z6522 u94 94),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3578,Z6764,(R u65 Z27 65)⟩,⟨(R Z914 u84 84),(R Z4598 u38 38),(R Z7344 u94 94),(R Z914 u84 84)⟩,⟨(R (R (R Z1870 u98 98) u104 104) u108 108),(R (R Z5272 u36 36) u84 84),(R (R (R Z1870 u98 98) u104 104) u108 108),(R (R (R Z1870 u98 98) u104 104) u108 108)⟩,⟨(R u127 Z2847 127),Z5890,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u65 Z237 65),Z3799,Z6933,(R u65 Z237 65)⟩,⟨Z1181,(R (R Z4780 u84 84) u112 112),(R Z7662 u108 108),Z1181⟩,⟨(R u106 Z2115 106),Z5520,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u63 Z3031 63),(R Z6158 u74 74),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4122 u84 84),(R (R Z7080 u74 74) u118 118),(R u65 Z449 65)⟩,⟨(R Z1338 u74 74),(R Z4890 u112 112),(R Z1338 u74 74),(R Z1338 u74 74)⟩,⟨Z2382,(R (R Z5621 u38 38) u112 112),Z2382,Z2382⟩,⟨Z3195,Z6302,Z3195,Z3195⟩⟩,⟨⟨Z712,Z4410,(R Z7200 u118 118),Z712⟩,⟨(R Z1497 u94 94),(R Z5152 u36 36),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2619,(R Z5747 u112 112),Z2619,Z2619⟩,⟨Z3325,(R Z6610 u108 108),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z3618,Z6815,(R u34 (R u1 Z44 1) 34)⟩,⟨(R Z966 u84 84),Z4646,Z7396,(R Z966 u84 84)⟩,⟨Z1917,(R Z5301 u84 84),Z1917,Z1917⟩,⟨(R u49 Z2917 49),(R Z6022 u118 118),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u86 Z283 86),Z3854,Z6978,(R u86 Z283 86)⟩,⟨Z1259,Z4821,(R Z7706 u94 94),Z1259⟩,⟨Z2198,Z5541,Z2198,Z2198⟩,⟨Z3085,Z6186,Z3085,Z3085⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4170,(R Z7114 u74 74),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1375,(R Z5067 u84 84),Z1375,Z1375⟩,⟨(R u40 Z2465 40),Z5655,(R u40 Z2465 40),(R u40 Z2465 40)⟩,⟨(R u63 Z3234 63),Z6416,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z737 15),Z4464,(R Z7236 u118 118),(R u15 Z737 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5180,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R Z2668 u36 36),(R Z5765 u36 36),(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3395,(R Z6679 u108 108),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3665,(R (R Z6876 u108 108) u118 118),(R u65 Z118 65)⟩,⟨Z1037,(R Z4716 u112 112),(R Z7480 u108 108),Z1037⟩,⟨(R u40 Z1981 40),Z5443,(R u40 Z1981 40),(R u40 Z1981 40)⟩,⟨Z2961,Z6068,Z2961,Z2961⟩⟩,⟨⟨(R u15 Z318 15),Z3882,(R (R Z7029 u108 108) u118 118),(R u15 Z318 15)⟩,⟨Z1287,(R Z4840 u38 38),(R (R Z7789 u108 108) u118 118),Z1287⟩,⟨(R (R (R Z2266 u12 12) u36 36) u42 42),Z5564,(R (R (R Z2266 u12 12) u36 36) u42 42),(R (R (R Z2266 u12 12) u36 36) u42 42)⟩,⟨Z3112,Z6220,Z3112,Z3112⟩⟩,⟨⟨(R (R u76 (R Z617 u74 74) 76) u108 108),(R Z4221 u84 84),(R Z7149 u74 74),(R (R u76 (R Z617 u74 74) 76) u108 108)⟩,⟨Z1407,Z5109,Z1407,Z1407⟩,⟨(R u113 Z2528 113),(R Z5683 u112 112),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3256 127),Z6462,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z755 79),Z4510,(R Z7270 u118 118),(R u79 Z755 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5225 u36 36) u84 84),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2700,(R Z5788 u36 36),Z2700,Z2700⟩,⟨Z3467,(R Z6710 u118 118),Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3543,Z6748,(R u1 Z8 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R Z4556 u36 36) u38 38),Z7324,(R u113 (R u65 Z856 65) 113)⟩,⟨Z1810,(R Z5256 u84 84),Z1810,Z1810⟩,⟨(R (R Z2779 u22 22) u38 38),Z5835,(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩⟩,⟨⟨(R Z190 u84 84),Z3758,(R Z6906 u94 94),(R Z190 u84 84)⟩,⟨Z1141,Z4766,Z7631,Z1141⟩,⟨Z2083,(R Z5503 u112 112),Z2083,Z2083⟩,⟨Z3006,(R Z6122 u74 74),Z3006,Z3006⟩⟩,⟨⟨(R u88 Z391 88),Z4018,(R (R Z7057 u74 74) u94 94),(R u88 Z391 88)⟩,⟨Z1307,(R Z4867 u36 36),Z1307,Z1307⟩,⟨Z2345,Z5600,Z2345,Z2345⟩,⟨(R u127 Z3154 127),Z6270,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z682,Z4358,Z7180,Z682⟩,⟨Z1465,(R Z5138 u36 36),Z1465,Z1465⟩,⟨(R u49 (R u34 Z2549 34) 49),(R Z5723 u38 38),(R u49 (R u34 Z2549 34) 49),(R u49 (R u34 Z2549 34) 49)⟩,⟨(R u127 Z3292 127),(R (R Z6527 u94 94) u118 118),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3593,(R Z6774 u108 108),(R u65 Z31 65)⟩,⟨Z924,(R (R Z4606 u38 38) u112 112),(R Z7349 u94 94),Z924⟩,⟨(R (R Z1892 u33 33) u38 38),(R (R Z5276 u36 36) u84 84),(R (R Z1892 u33 33) u38 38),(R (R Z1892 u33 33) u38 38)⟩,⟨Z2855,(R Z5960 u74 74),Z2855,Z2855⟩⟩,⟨⟨Z247,Z3813,Z6945,Z247⟩,⟨(R u88 Z1217 88),Z4799,(R Z7679 u108 108),(R u88 Z1217 88)⟩,⟨(R u106 Z2168 106),Z5526,(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R u127 Z3049 127),(R (R Z6163 u74 74) u118 118),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z465,Z4138,(R Z7098 u74 74),Z465⟩,⟨Z1343,Z4896,Z1343,Z1343⟩,⟨(R u106 Z2392 106),(R Z5628 u112 112),(R u106 Z2392 106),(R u106 Z2392 106)⟩,⟨Z3200,Z6316,Z3200,Z3200⟩⟩,⟨⟨(R Z721 u94 94),Z4418,Z7221,(R Z721 u94 94)⟩,⟨Z1504,(R Z5156 u36 36),Z1504,Z1504⟩,⟨(R u113 Z2624 113),Z5751,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3353,Z6620,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3633,(R Z6824 u108 108),(R u65 Z67 65)⟩,⟨Z974,(R Z4680 u112 112),Z7422,Z974⟩,⟨Z1922,(R (R Z5307 u84 84) u112 112),Z1922,Z1922⟩,⟨(R u49 Z2927 49),(R Z6032 u74 74),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u86 Z289 86),Z3862,(R Z6986 u94 94),(R u86 Z289 86)⟩,⟨Z1265,Z4825,(R Z7720 u94 94),Z1265⟩,⟨Z2214,(R Z5546 u36 36),Z2214,Z2214⟩,⟨Z3091,(R Z6192 u94 94),Z3091,Z3091⟩⟩,⟨⟨(R u79 Z550 79),Z4178,(R (R Z7119 u74 74) u94 94),(R u79 Z550 79)⟩,⟨Z1389,(R Z5071 u84 84),Z1389,Z1389⟩,⟨Z2477,Z5660,Z2477,Z2477⟩,⟨(R u63 Z3239 63),(R Z6432 u108 108),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4474 u36 36),(R Z7242 u94 94),(R u79 Z743 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5187 u112 112),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2679,(R (R Z5775 u36 36) u112 112),Z2679,Z2679⟩,⟨Z3417,(R (R Z6684 u108 108) u118 118),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3697,Z6882,(R u65 Z129 65)⟩,⟨(R Z1048 u22 22),Z4724,Z7572,(R Z1048 u22 22)⟩,⟨Z2015,Z5453,Z2015,Z2015⟩,⟨Z2978,Z6088,Z2978,Z2978⟩⟩,⟨⟨(R u79 Z334 79),Z3886,(R Z7036 u118 118),(R u79 Z334 79)⟩,⟨Z1291,(R Z4849 u36 36),(R Z7811 u108 108),Z1291⟩,⟨Z2312,(R Z5577 u112 112),Z2312,Z2312⟩,⟨(R Z3120 u108 108),(R Z6226 u118 118),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4238 u84 84) u112 112),(R Z7160 u74 74),(R u15 Z621 15)⟩,⟨(R u76 Z1423 76),Z5114,(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨(R u113 Z2532 113),(R Z5698 u112 112),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3260 127),(R Z6474 u108 108),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z761 15),(R Z4520 u38 38),(R Z7284 u108 108),(R u15 Z761 15)⟩,⟨(R (R (R u34 (R Z1735 u33 33) 34) u36 36) u38 38),(R Z5232 u84 84),(R (R (R u34 (R Z1735 u33 33) 34) u36 36) u38 38),(R (R (R u34 (R Z1735 u33 33) 34) u36 36) u38 38)⟩,⟨(R u49 Z2707 49),(R Z5793 u38 38),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3493,Z6715,Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3560,(R Z6753 u94 94),(R u65 Z19 65)⟩,⟨Z879,(R Z4572 u36 36),(R Z7330 u118 118),Z879⟩,⟨Z1815,(R Z5262 u84 84),Z1815,Z1815⟩,⟨(R u63 Z2821 63),Z5860,(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R u1 Z211 1),Z3763,Z6914,(R u1 Z211 1)⟩,⟨(R Z1153 u24 24),(R Z4771 u84 84),(R Z7637 u94 94),(R Z1153 u24 24)⟩,⟨Z2102,Z5507,Z2102,Z2102⟩,⟨(R u106 Z3010 106),(R (R Z6128 u74 74) u94 94),(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨(R u1 Z411 1),Z4032,(R Z7065 u74 74),(R u1 Z411 1)⟩,⟨Z1314,(R (R Z4872 u38 38) u112 112),Z1314,Z1314⟩,⟨Z2352,(R (R Z5608 u36 36) u38 38),Z2352,Z2352⟩,⟨(R u127 Z3165 127),Z6282,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z691,Z4370,Z7185,Z691⟩,⟨Z1471,Z5143,Z1471,Z1471⟩,⟨(R u113 Z2571 113),Z5729,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨(R u127 Z3299 127),Z6572,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3602,Z6778,(R u1 Z36 1)⟩,⟨Z940,(R Z4618 u38 38),(R Z7372 u108 108),Z940⟩,⟨Z1899,(R (R Z5283 u38 38) u84 84),Z1899,Z1899⟩,⟨Z2870,(R Z5985 u94 94),Z2870,Z2870⟩⟩,⟨⟨(R Z269 u38 38),Z3823,(R Z6966 u108 108),(R Z269 u38 38)⟩,⟨(R u88 Z1228 88),Z4810,(R Z7685 u118 118),(R u88 Z1228 88)⟩,⟨(R (R u106 (R (R Z2186 u74 74) u98 98) 106) u108 108),Z5531,(R (R u106 (R (R Z2186 u74 74) u98 98) 106) u108 108),(R (R u106 (R (R Z2186 u74 74) u98 98) 106) u108 108)⟩,⟨(R u127 Z3057 127),(R Z6167 u74 74),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R (R Z483 u12 12) u42 42),(R Z4150 u36 36),(R Z7104 u74 74),(R (R Z483 u12 12) u42 42)⟩,⟨Z1361,Z4901,Z1361,Z1361⟩,⟨Z2401,Z5640,Z2401,Z2401⟩,⟨(R Z3224 u118 118),Z6336,(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u15 Z727 15),Z4428,(R Z7225 u118 118),(R u15 Z727 15)⟩,⟨Z1512,(R (R Z5161 u38 38) u112 112),Z1512,Z1512⟩,⟨(R u113 Z2635 113),(R (R Z5756 u36 36) u38 38),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3372,(R Z6656 u108 108),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3641,(R Z6835 u94 94),(R u1 Z92 1)⟩,⟨Z984,(R Z4694 u112 112),Z7431,Z984⟩,⟨(R (R Z1972 u98 98) u104 104),(R Z5311 u84 84),(R (R Z1972 u98 98) u104 104),(R (R Z1972 u98 98) u104 104)⟩,⟨(R u113 Z2943 113),Z6040,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u86 Z293 86),Z3868,(R Z6991 u94 94),(R u86 Z293 86)⟩,⟨Z1273,Z4830,(R (R (R Z7725 u94 94) u108 108) u118 118),Z1273⟩,⟨(R Z2236 u108 108),(R Z5550 u36 36),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3095,Z6204,Z3095,Z3095⟩⟩,⟨⟨(R u79 Z557 79),Z4186,(R (R Z7125 u74 74) u94 94),(R u79 Z557 79)⟩,⟨Z1394,Z5094,Z1394,Z1394⟩,⟨(R u49 Z2513 49),(R Z5664 u36 36),(R u49 Z2513 49),(R u49 Z2513 49)⟩,⟨(R u127 Z3248 127),Z6440,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z747 79),Z4482,(R (R Z7246 u94 94) u118 118),(R u79 Z747 79)⟩,⟨Z1629,Z5191,Z1629,Z1629⟩,⟨Z2687,(R Z5780 u36 36),Z2687,Z2687⟩,⟨Z3451,(R Z6695 u118 118),Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z147,Z3719,(R Z6886 u74 74),Z147⟩,⟨(R u86 Z1053 86),Z4732,(R Z7579 u94 94),(R u86 Z1053 86)⟩,⟨(R Z2024 u104 104),(R Z5465 u36 36),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R Z2990 u42 42),Z6098,(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R u79 Z343 79),Z3980,(R Z7041 u74 74),(R u79 Z343 79)⟩,⟨Z1295,Z4854,(R Z7843 u108 108),Z1295⟩,⟨Z2319,(R Z5582 u112 112),Z2319,Z2319⟩,⟨Z3124,Z6232,Z3124,Z3124⟩⟩,⟨⟨(R u79 Z645 79),(R Z4244 u84 84),(R (R (R Z7165 u74 74) u108 108) u118 118),(R u79 Z645 79)⟩,⟨(R u76 Z1430 76),(R Z5123 u112 112),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u113 Z2537 113),Z5706,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3264,(R Z6488 u118 118),Z3264,Z3264⟩⟩,⟨⟨(R u15 Z768 15),Z4532,(R Z7288 u118 118),(R u15 Z768 15)⟩,⟨Z1783,(R (R Z5237 u36 36) u84 84),Z1783,Z1783⟩,⟨Z2724,(R Z5804 u38 38),Z2724,Z2724⟩,⟨Z3508,Z6728,Z3508,Z3508⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3572,Z6760,(R u65 Z23 65)⟩,⟨(R Z889 u22 22),(R Z4580 u36 36),(R Z7338 u108 108),(R Z889 u22 22)⟩,⟨(R (R (R Z1866 u98 98) u104 104) u108 108),(R Z5267 u84 84),(R (R (R Z1866 u98 98) u104 104) u108 108),(R (R (R Z1866 u98 98) u104 104) u108 108)⟩,⟨(R u127 Z2837 127),Z5867,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u65 Z226 65),Z3773,Z6926,(R u65 Z226 65)⟩,⟨(R u88 Z1159 88),(R (R Z4775 u38 38) u84 84),(R (R Z7641 u94 94) u118 118),(R u88 Z1159 88)⟩,⟨(R (R Z2108 u33 33) u42 42),(R Z5511 u36 36),(R (R Z2108 u33 33) u42 42),(R (R Z2108 u33 33) u42 42)⟩,⟨(R u63 Z3019 63),(R Z6148 u74 74),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u1 Z421 1),Z4042,(R Z7070 u74 74),(R u1 Z421 1)⟩,⟨Z1329,Z4877,Z1329,Z1329⟩,⟨(R (R Z2370 u38 38) u42 42),(R Z5614 u36 36),(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨Z3182,Z6290,Z3182,Z3182⟩⟩,⟨⟨Z695,(R Z4386 u38 38),(R Z7191 u94 94),Z695⟩,⟨Z1493,Z5147,Z1493,Z1493⟩,⟨(R u49 Z2597 49),Z5740,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3320,Z6592,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3614,Z6790,(R u1 Z40 1)⟩,⟨Z961,(R Z4636 u112 112),(R (R Z7390 u108 108) u118 118),Z961⟩,⟨Z1907,(R Z5290 u84 84),Z1907,Z1907⟩,⟨(R u88 Z2903 88),Z6006,(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z3842,Z6970,(R (R Z273 u22 22) u38 38)⟩,⟨Z1239,(R Z4816 u36 36),(R Z7701 u94 94),Z1239⟩,⟨Z2191,Z5536,Z2191,Z2191⟩,⟨Z3068,Z6174,Z3068,Z3068⟩⟩,⟨⟨(R u15 Z524 15),(R Z4156 u38 38),(R Z7109 u74 74),(R u15 Z524 15)⟩,⟨Z1366,(R Z5061 u84 84),Z1366,Z1366⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5650,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R (R Z3228 u94 94) u118 118),Z6348,(R (R Z3228 u94 94) u118 118),(R (R Z3228 u94 94) u118 118)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4454 u112 112),Z7230,(R u15 Z731 15)⟩,⟨(R Z1521 u22 22),Z5166,(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨Z2656,(R (R Z5760 u36 36) u38 38),Z2656,Z2656⟩,⟨Z3380,Z6670,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3647,(R Z6851 u108 108),(R u1 Z104 1)⟩,⟨(R Z992 u24 24),Z4706,(R Z7440 u94 94),(R Z992 u24 24)⟩,⟨(R (R (R Z1976 u98 98) u104 104) u118 118),Z5428,(R (R (R Z1976 u98 98) u104 104) u118 118),(R (R (R Z1976 u98 98) u104 104) u118 118)⟩,⟨(R u113 Z2953 113),Z6054,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u15 Z309 15),Z3878,Z7024,(R u15 Z309 15)⟩,⟨Z1282,Z4835,(R Z7729 u94 94),Z1282⟩,⟨Z2241,(R Z5557 u38 38),Z2241,Z2241⟩,⟨Z3101,(R Z6214 u108 108),Z3101,Z3101⟩⟩,⟨⟨(R (R u76 (R Z613 u74 74) 76) u108 108),(R Z4210 u84 84),(R Z7142 u74 74),(R (R u76 (R Z613 u74 74) 76) u108 108)⟩,⟨Z1399,Z5103,Z1399,Z1399⟩,⟨(R u49 (R Z2524 u33 33) 49),(R (R Z5676 u38 38) u112 112),(R u49 (R Z2524 u33 33) 49),(R u49 (R Z2524 u33 33) 49)⟩,⟨(R u127 Z3252 127),Z6448,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z751 79),(R Z4498 u112 112),Z7264,(R u79 Z751 79)⟩,⟨(R u88 Z1650 88),(R Z5219 u84 84),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R Z2696 u84 84),(R (R Z5784 u36 36) u112 112),(R Z2696 u84 84),(R Z2696 u84 84)⟩,⟨Z3460,(R Z6703 u118 118),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3733,(R Z6892 u74 74),(R Z164 u36 36)⟩,⟨Z1069,Z4756,(R (R Z7586 u94 94) u118 118),Z1069⟩,⟨Z2029,(R Z5471 u36 36),Z2029,Z2029⟩,⟨Z2995,(R Z6104 u74 74),Z2995,Z2995⟩⟩,⟨⟨Z353,Z3994,(R Z7047 u74 74),Z353⟩,⟨Z1299,Z4858,(R Z7852 u118 118),Z1299⟩,⟨Z2328,Z5586,Z2328,Z2328⟩,⟨(R u63 Z3128 63),Z6243,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z656 79),Z4326,(R Z7169 u74 74),(R u79 Z656 79)⟩,⟨(R u76 Z1439 76),Z5127,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2541,(R Z5711 u36 36),Z2541,Z2541⟩,⟨(R u63 Z3268 63),(R (R Z6514 u94 94) u108 108),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R Z4540 u112 112),Z7294,(R u79 (R u76 Z790 76) 79)⟩,⟨(R (R Z1789 u33 33) u36 36),(R Z5245 u84 84),(R (R Z1789 u33 33) u36 36),(R (R Z1789 u33 33) u36 36)⟩,⟨(R u113 Z2744 113),(R (R Z5812 u38 38) u112 112),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3517,(R Z6732 u74 74),Z3517,Z3517⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3539,(R Z6745 u74 74),(R u1 Z4 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4550,(R Z7305 u118 118),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1800,(R Z5252 u84 84),Z1800,Z1800⟩,⟨(R (R Z2776 u22 22) u38 38),(R Z5828 u112 112),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩⟩,⟨⟨(R u76 Z178 76),Z3741,(R Z6900 u74 74),(R u76 Z178 76)⟩,⟨(R u88 (R u86 Z1114 86) 88),Z4763,(R Z7626 u108 108),(R u88 (R u86 Z1114 86) 88)⟩,⟨(R u40 (R (R Z2051 u36 36) u38 38) 40),(R Z5479 u38 38),(R u40 (R (R Z2051 u36 36) u38 38) 40),(R u40 (R (R Z2051 u36 36) u38 38) 40)⟩,⟨(R u106 Z3003 106),(R Z6118 u74 74),(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R Z374 u24 24),(R Z4012 u36 36),(R Z7052 u74 74),(R Z374 u24 24)⟩,⟨Z1304,(R (R Z4864 u36 36) u112 112),Z1304,Z1304⟩,⟨Z2342,Z5597,Z2342,Z2342⟩,⟨(R u127 Z3151 127),(R Z6252 u94 94),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z669,Z4350,Z7175,Z669⟩,⟨Z1455,Z5135,Z1455,Z1455⟩,⟨(R u49 Z2546 49),(R Z5717 u38 38),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u63 Z3273 63),(R Z6523 u94 94),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3579,Z6766,(R u65 Z28 65)⟩,⟨Z917,(R Z4600 u38 38),(R Z7345 u94 94),Z917⟩,⟨Z1871,(R (R (R Z5273 u36 36) u84 84) u112 112),Z1871,Z1871⟩,⟨(R u127 Z2849 127),Z5902,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z238 65),Z3800,Z6934,(R u65 Z238 65)⟩,⟨(R u88 (R u86 Z1210 86) 88),(R Z4781 u84 84),Z7664,(R u88 (R u86 Z1210 86) 88)⟩,⟨(R u106 Z2116 106),Z5521,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u63 Z3036 63),(R Z6160 u74 74),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u65 Z450 65),Z4130,(R Z7081 u74 74),(R u65 Z450 65)⟩,⟨(R (R Z1339 u74 74) u94 94),Z4891,(R (R Z1339 u74 74) u94 94),(R (R Z1339 u74 74) u94 94)⟩,⟨Z2383,(R Z5622 u38 38),Z2383,Z2383⟩,⟨Z3196,Z6304,Z3196,Z3196⟩⟩,⟨⟨(R (R Z718 u74 74) u94 94),Z4412,Z7215,(R (R Z718 u74 74) u94 94)⟩,⟨Z1499,(R (R Z5153 u36 36) u112 112),Z1499,Z1499⟩,⟨(R u113 Z2621 113),(R Z5748 u112 112),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3326,(R Z6612 u108 108),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),Z3619,(R Z6816 u118 118),(R u34 (R u1 Z45 1) 34)⟩,⟨(R Z967 u84 84),Z4648,(R Z7397 u118 118),(R Z967 u84 84)⟩,⟨Z1918,(R (R Z5303 u84 84) u112 112),Z1918,Z1918⟩,⟨(R u49 Z2920 49),Z6026,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u86 Z285 86),Z3858,Z6979,(R u86 Z285 86)⟩,⟨Z1260,(R Z4822 u112 112),(R (R Z7707 u94 94) u108 108),Z1260⟩,⟨Z2199,(R (R Z5542 u36 36) u38 38),Z2199,Z2199⟩,⟨Z3086,(R Z6189 u94 94),Z3086,Z3086⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4172,(R Z7115 u74 74),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1376,(R Z5068 u84 84),Z1376,Z1376⟩,⟨(R u40 Z2468 40),Z5657,(R u40 Z2468 40),(R u40 Z2468 40)⟩,⟨(R u63 Z3235 63),Z6426,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z739 15),Z4466,Z7237,(R u15 Z739 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5183 u112 112),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R Z2670 u36 36),(R Z5766 u36 36),(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3397,(R Z6680 u108 108),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3668,Z6878,(R u65 Z126 65)⟩,⟨Z1038,(R Z4718 u112 112),Z7487,Z1038⟩,⟨(R u40 Z1983 40),Z5446,(R u40 Z1983 40),(R u40 Z1983 40)⟩,⟨Z2965,Z6078,Z2965,Z2965⟩⟩,⟨⟨(R u15 Z320 15),Z3883,Z7031,(R u15 Z320 15)⟩,⟨Z1288,Z4844,(R Z7796 u118 118),Z1288⟩,⟨(R (R (R Z2268 u12 12) u36 36) u42 42),(R Z5573 u112 112),(R (R (R Z2268 u12 12) u36 36) u42 42),(R (R (R Z2268 u12 12) u36 36) u42 42)⟩,⟨Z3115,Z6222,Z3115,Z3115⟩⟩,⟨⟨Z618,(R Z4224 u84 84),(R (R Z7150 u74 74) u118 118),Z618⟩,⟨Z1409,(R Z5111 u112 112),Z1409,Z1409⟩,⟨(R u113 Z2529 113),Z5684,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3257 127),Z6464,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z757 79),(R Z4514 u36 36),(R Z7278 u108 108),(R u79 Z757 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5226 u38 38) u84 84),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2701 49),(R Z5790 u38 38),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3488,(R Z6712 u118 118),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3553,Z6749,(R u1 Z9 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4560 u36 36),(R Z7327 u108 108),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1812,(R Z5257 u84 84),Z1812,Z1812⟩,⟨Z2806,Z5836,Z2806,Z2806⟩⟩,⟨⟨Z194,Z3759,Z6908,Z194⟩,⟨Z1142,Z4767,(R Z7632 u118 118),Z1142⟩,⟨Z2095,(R Z5504 u112 112),Z2095,Z2095⟩,⟨(R u106 Z3007 106),(R Z6124 u74 74),(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨(R Z401 u104 104),Z4020,(R Z7060 u74 74),(R Z401 u104 104)⟩,⟨Z1308,(R Z4868 u38 38),Z1308,Z1308⟩,⟨Z2347,(R Z5604 u112 112),Z2347,Z2347⟩,⟨(R u127 Z3162 127),Z6272,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z688,Z4360,Z7182,Z688⟩,⟨Z1467,(R Z5139 u38 38),Z1467,Z1467⟩,⟨(R u49 Z2550 49),(R Z5724 u38 38),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u127 Z3294 127),(R (R Z6528 u94 94) u118 118),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3594,Z6775,(R u65 Z32 65)⟩,⟨Z935,(R (R Z4608 u38 38) u112 112),(R Z7350 u94 94),Z935⟩,⟨(R (R Z1893 u33 33) u38 38),(R (R Z5277 u38 38) u84 84),(R (R Z1893 u33 33) u38 38),(R (R Z1893 u33 33) u38 38)⟩,⟨Z2859,Z5968,Z2859,Z2859⟩⟩,⟨⟨Z249,Z3814,Z6959,Z249⟩,⟨(R u88 (R u86 Z1222 86) 88),(R Z4803 u36 36),(R (R Z7680 u108 108) u118 118),(R u88 (R u86 Z1222 86) 88)⟩,⟨(R (R u106 (R Z2183 u98 98) 106) u108 108),(R Z5528 u112 112),(R (R u106 (R Z2183 u98 98) 106) u108 108),(R (R u106 (R Z2183 u98 98) 106) u108 108)⟩,⟨(R u127 Z3050 127),(R (R Z6164 u74 74) u118 118),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z476,Z4142,(R Z7099 u74 74),Z476⟩,⟨Z1350,(R Z4898 u112 112),Z1350,Z1350⟩,⟨(R u106 Z2393 106),Z5629,(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨Z3201,Z6328,Z3201,Z3201⟩⟩,⟨⟨(R (R Z722 u74 74) u94 94),Z4420,(R Z7222 u108 108),(R (R Z722 u74 74) u94 94)⟩,⟨Z1506,(R Z5157 u38 38),Z1506,Z1506⟩,⟨(R u113 Z2632 113),Z5752,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3355,(R Z6624 u118 118),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R (R Z87 u74 74) u98 98),Z3635,Z6826,(R (R Z87 u74 74) u98 98)⟩,⟨Z978,Z4684,(R Z7423 u94 94),Z978⟩,⟨Z1923,(R (R Z5308 u84 84) u112 112),Z1923,Z1923⟩,⟨(R u49 Z2932 49),Z6034,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u86 Z290 86),Z3863,(R (R Z6987 u94 94) u108 108),(R u86 Z290 86)⟩,⟨Z1267,Z4827,(R (R Z7721 u94 94) u118 118),Z1267⟩,⟨Z2215,(R (R Z5547 u36 36) u112 112),Z2215,Z2215⟩,⟨Z3092,Z6200,Z3092,Z3092⟩⟩,⟨⟨(R u79 Z551 79),Z4180,(R (R Z7120 u74 74) u94 94),(R u79 Z551 79)⟩,⟨Z1390,(R Z5072 u84 84),Z1390,Z1390⟩,⟨(R u49 Z2509 49),Z5661,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3240 63),Z6434,(R u63 Z3240 63),(R u63 Z3240 63)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4476 u36 36),(R (R Z7243 u94 94) u108 108),(R u79 Z744 79)⟩,⟨Z1606,(R Z5188 u112 112),Z1606,Z1606⟩,⟨Z2681,(R Z5776 u36 36),Z2681,Z2681⟩,⟨Z3418,(R Z6686 u108 108),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3703,(R Z6883 u118 118),(R u65 Z130 65)⟩,⟨Z1049,Z4726,(R Z7573 u108 108),Z1049⟩,⟨Z2016,(R Z5454 u36 36),Z2016,Z2016⟩,⟨Z2983,Z6090,Z2983,Z2983⟩⟩,⟨⟨(R u79 Z335 79),(R Z3934 u36 36),(R Z7037 u74 74),(R u79 Z335 79)⟩,⟨Z1292,(R Z4850 u38 38),(R Z7817 u118 118),Z1292⟩,⟨Z2316,Z5578,Z2316,Z2316⟩,⟨(R Z3121 u108 108),(R Z6227 u118 118),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4240 u84 84) u112 112),(R (R Z7161 u74 74) u118 118),(R u15 Z622 15)⟩,⟨Z1424,Z5115,Z1424,Z1424⟩,⟨(R u113 Z2533 113),Z5699,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3261 127),Z6480,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z762 15),Z4522,(R (R Z7285 u108 108) u118 118),(R u15 Z762 15)⟩,⟨(R (R (R u34 (R Z1736 u33 33) 34) u36 36) u42 42),(R Z5234 u84 84),(R (R (R u34 (R Z1736 u33 33) 34) u36 36) u42 42),(R (R (R u34 (R Z1736 u33 33) 34) u36 36) u42 42)⟩,⟨(R u49 Z2712 49),(R Z5794 u38 38),(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3495,Z6718,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3561,Z6756,(R u65 Z20 65)⟩,⟨(R Z886 u22 22),(R (R Z4574 u36 36) u112 112),Z7331,(R Z886 u22 22)⟩,⟨Z1817,(R (R Z5264 u84 84) u112 112),Z1817,Z1817⟩,⟨(R u63 Z2824 63),Z5861,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u1 Z213 1),Z3764,(R Z6915 u118 118),(R u1 Z213 1)⟩,⟨(R Z1154 u24 24),(R Z4772 u84 84),(R (R Z7638 u94 94) u108 108),(R Z1154 u24 24)⟩,⟨(R (R Z2104 u33 33) u42 42),Z5508,(R (R Z2104 u33 33) u42 42),(R (R Z2104 u33 33) u42 42)⟩,⟨(R u106 Z3011 106),(R Z6136 u74 74),(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4034 u112 112),(R (R Z7066 u74 74) u118 118),(R u1 Z414 1)⟩,⟨Z1316,(R Z4873 u38 38),Z1316,Z1316⟩,⟨Z2358,(R Z5611 u36 36),Z2358,Z2358⟩,⟨(R u127 Z3166 127),Z6284,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z692,Z4374,(R Z7186 u118 118),Z692⟩,⟨Z1490,(R Z5144 u112 112),Z1490,Z1490⟩,⟨(R u113 Z2576 113),Z5730,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨(R Z3316 u112 112),Z6580,(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3603,Z6780,(R u1 Z37 1)⟩,⟨Z941,(R Z4620 u38 38),(R Z7375 u118 118),Z941⟩,⟨Z1900,(R Z5286 u84 84),Z1900,Z1900⟩,⟨(R u40 Z2871 40),(R Z5986 u94 94),(R u40 Z2871 40),(R u40 Z2871 40)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z3830,Z6967,(R (R Z270 u22 22) u38 38)⟩,⟨(R u88 (R Z1233 u84 84) 88),Z4811,(R Z7687 u118 118),(R u88 (R Z1233 u84 84) 88)⟩,⟨(R u106 (R (R Z2187 u74 74) u98 98) 106),(R Z5532 u36 36),(R u106 (R (R Z2187 u74 74) u98 98) 106),(R u106 (R (R Z2187 u74 74) u98 98) 106)⟩,⟨(R u127 Z3061 127),(R Z6168 u74 74),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R Z484 u42 42),(R Z4152 u36 36),(R (R Z7105 u74 74) u118 118),(R Z484 u42 42)⟩,⟨Z1362,Z4902,Z1362,Z1362⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z5647 u112 112),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R (R Z3225 u94 94) u118 118),Z6338,(R (R Z3225 u94 94) u118 118),(R (R Z3225 u94 94) u118 118)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4434 u38 38),Z7226,(R u15 Z728 15)⟩,⟨Z1513,(R Z5162 u38 38),Z1513,Z1513⟩,⟨(R u113 Z2636 113),(R (R (R Z5757 u36 36) u38 38) u112 112),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3375,Z6660,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3642,(R Z6836 u94 94),(R u1 Z100 1)⟩,⟨Z985,(R Z4696 u112 112),Z7433,Z985⟩,⟨(R (R (R Z1973 u98 98) u104 104) u118 118),(R Z5312 u84 84),(R (R (R Z1973 u98 98) u104 104) u118 118),(R (R (R Z1973 u98 98) u104 104) u118 118)⟩,⟨(R u113 Z2946 113),Z6042,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z295,Z3873,(R Z7004 u108 108),Z295⟩,⟨Z1274,Z4832,(R (R Z7726 u94 94) u108 108),Z1274⟩,⟨(R Z2237 u108 108),(R Z5553 u38 38),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3096,Z6210,Z3096,Z3096⟩⟩,⟨⟨(R u76 Z599 76),Z4188,(R (R (R Z7126 u74 74) u94 94) u118 118),(R u76 Z599 76)⟩,⟨Z1395,(R Z5098 u112 112),Z1395,Z1395⟩,⟨(R u49 Z2514 49),(R (R Z5668 u36 36) u112 112),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3249 127),(R Z6442 u118 118),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z748 79),Z4490,(R Z7247 u94 94),(R u79 Z748 79)⟩,⟨(R Z1630 u24 24),Z5192,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2690,(R Z5781 u36 36),Z2690,Z2690⟩,⟨Z3452,(R Z6696 u118 118),Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z153,Z3722,(R Z6888 u74 74),Z153⟩,⟨(R u86 Z1057 86),(R Z4751 u84 84),(R (R Z7583 u94 94) u108 108),(R u86 Z1057 86)⟩,⟨(R Z2025 u104 104),(R Z5467 u36 36),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R Z2991 u42 42),Z6100,(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R u79 Z344 79),(R Z3982 u84 84),(R (R Z7042 u74 74) u94 94),(R u79 Z344 79)⟩,⟨Z1296,(R Z4855 u112 112),(R (R Z7844 u108 108) u118 118),Z1296⟩,⟨Z2321,(R Z5583 u112 112),Z2321,Z2321⟩,⟨(R u63 Z3125 63),Z6234,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4246 u84 84),(R (R Z7166 u74 74) u108 108),(R u79 Z646 79)⟩,⟨(R u76 Z1432 76),Z5124,(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨(R u113 Z2538 113),Z5707,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u63 Z3265 63),Z6490,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),Z4534,(R Z7290 u118 118),(R u79 (R u76 Z785 76) 79)⟩,⟨Z1785,(R (R Z5238 u38 38) u84 84),Z1785,Z1785⟩,⟨(R u113 Z2738 113),(R (R Z5807 u38 38) u112 112),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3510,(R Z6729 u118 118),Z3510,Z3510⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3574,Z6761,(R u65 Z24 65)⟩,⟨(R u86 Z907 86),(R Z4584 u36 36),Z7340,(R u86 Z907 86)⟩,⟨(R (R Z1867 u98 98) u104 104),(R (R (R Z5268 u36 36) u38 38) u84 84),(R (R Z1867 u98 98) u104 104),(R (R Z1867 u98 98) u104 104)⟩,⟨(R u127 Z2840 127),(R Z5869 u112 112),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u65 Z227 65),Z3792,(R Z6927 u108 108),(R u65 Z227 65)⟩,⟨(R u88 Z1161 88),(R Z4776 u84 84),(R Z7642 u94 94),(R u88 Z1161 88)⟩,⟨(R u106 Z2110 106),(R Z5512 u38 38),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u63 Z3024 63),(R (R Z6150 u74 74) u108 108),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u1 Z426 1),Z4044,(R (R Z7071 u74 74) u94 94),(R u1 Z426 1)⟩,⟨(R (R Z1335 u74 74) u94 94),Z4881,(R (R Z1335 u74 74) u94 94),(R (R Z1335 u74 74) u94 94)⟩,⟨(R u106 Z2379 106),(R Z5615 u36 36),(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨Z3183,Z6292,Z3183,Z3183⟩⟩,⟨⟨Z696,(R Z4388 u38 38),Z7194,Z696⟩,⟨(R Z1494 u94 94),(R (R Z5148 u36 36) u38 38),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u49 Z2598 49),(R Z5743 u112 112),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3321,(R Z6596 u118 118),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3615,(R Z6791 u118 118),(R u1 Z41 1)⟩,⟨Z962,Z4638,Z7392,Z962⟩,⟨Z1911,(R Z5291 u84 84),Z1911,Z1911⟩,⟨(R (R Z2906 u104 104) u118 118),Z6016,(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩⟩,⟨⟨(R u86 Z276 86),Z3847,(R Z6971 u94 94),(R u86 Z276 86)⟩,⟨Z1242,(R Z4817 u38 38),(R Z7702 u94 94),Z1242⟩,⟨Z2192,(R Z5538 u112 112),Z2192,Z2192⟩,⟨Z3071,Z6176,Z3071,Z3071⟩⟩,⟨⟨(R u15 Z529 15),Z4158,(R Z7110 u74 74),(R u15 Z529 15)⟩,⟨Z1369,(R Z5062 u84 84),Z1369,Z1369⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5652,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R (R Z3229 u94 94) u118 118),Z6402,(R (R Z3229 u94 94) u118 118),(R (R Z3229 u94 94) u118 118)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4456 u112 112),Z7232,(R u15 Z732 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5168 u112 112),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2660,(R Z5762 u36 36),Z2660,Z2660⟩,⟨Z3392,Z6672,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3649,(R Z6858 u108 108),(R u65 Z115 65)⟩,⟨(R Z995 u24 24),(R Z4710 u112 112),(R Z7441 u94 94),(R Z995 u24 24)⟩,⟨Z1977,Z5430,Z1977,Z1977⟩,⟨(R u113 Z2955 113),(R Z6057 u94 94),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u15 Z314 15),Z3879,(R Z7025 u118 118),(R u15 Z314 15)⟩,⟨Z1283,Z4836,(R (R Z7730 u94 94) u118 118),Z1283⟩,⟨Z2248,(R Z5558 u38 38),Z2248,Z2248⟩,⟨Z3106,(R Z6216 u108 108),Z3106,Z3106⟩⟩,⟨⟨(R (R u76 (R Z614 u74 74) 76) u108 108),(R (R Z4216 u36 36) u84 84),(R (R Z7143 u74 74) u118 118),(R (R u76 (R Z614 u74 74) 76) u108 108)⟩,⟨Z1401,Z5104,Z1401,Z1401⟩,⟨(R u113 Z2525 113),(R Z5677 u38 38),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3253 127),(R Z6452 u94 94),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z752 79),(R Z4500 u112 112),(R Z7267 u108 108),(R u79 Z752 79)⟩,⟨(R u88 Z1652 88),(R Z5222 u84 84),(R u88 Z1652 88),(R u88 Z1652 88)⟩,⟨(R Z2697 u84 84),(R (R Z5785 u36 36) u112 112),(R Z2697 u84 84),(R Z2697 u84 84)⟩,⟨Z3462,(R Z6704 u118 118),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),Z3735,(R Z6895 u74 74),(R (R Z165 u12 12) u36 36)⟩,⟨Z1075,Z4757,(R Z7587 u94 94),Z1075⟩,⟨(R u40 Z2038 40),(R Z5472 u36 36),(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨(R u106 Z2997 106),(R Z6106 u74 74),(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R u40 Z357 40),Z3998,(R (R Z7048 u74 74) u108 108),(R u40 Z357 40)⟩,⟨Z1300,(R (R Z4859 u36 36) u38 38),Z1300,Z1300⟩,⟨Z2329,(R Z5589 u38 38),Z2329,Z2329⟩,⟨(R u63 Z3136 63),Z6244,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u79 Z657 79),Z4328,(R (R Z7170 u74 74) u118 118),(R u79 Z657 79)⟩,⟨(R Z1442 u84 84),(R Z5128 u36 36),(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨(R u49 Z2542 49),(R (R Z5713 u36 36) u112 112),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u63 Z3269 63),(R (R Z6516 u94 94) u108 108),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z811,Z4542,(R Z7296 u94 94),Z811⟩,⟨Z1796,(R Z5246 u84 84),Z1796,Z1796⟩,⟨(R u113 Z2745 113),(R (R Z5813 u38 38) u112 112),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3521,(R Z6735 u74 74),Z3521,Z3521⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3540,(R (R Z6746 u74 74) u118 118),(R u1 Z5 1)⟩,⟨(R u113 (R u65 Z847 65) 113),Z4552,Z7320,(R u113 (R u65 Z847 65) 113)⟩,⟨Z1808,(R (R Z5254 u84 84) u112 112),Z1808,Z1808⟩,⟨(R (R Z2777 u22 22) u38 38),(R Z5833 u112 112),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩⟩,⟨⟨(R u76 Z182 76),Z3746,Z6901,(R u76 Z182 76)⟩,⟨(R (R (R u86 Z1127 86) u94 94) u118 118),(R Z4764 u112 112),Z7627,(R (R (R u86 Z1127 86) u94 94) u118 118)⟩,⟨(R u40 (R (R Z2053 u36 36) u38 38) 40),Z5485,(R u40 (R (R Z2053 u36 36) u38 38) 40),(R u40 (R (R Z2053 u36 36) u38 38) 40)⟩,⟨Z3004,(R Z6120 u74 74),Z3004,Z3004⟩⟩,⟨⟨(R u88 Z385 88),(R Z4014 u38 38),(R Z7055 u74 74),(R u88 Z385 88)⟩,⟨Z1305,(R Z4865 u36 36),Z1305,Z1305⟩,⟨Z2343,(R Z5598 u36 36),Z2343,Z2343⟩,⟨(R u127 Z3152 127),Z6260,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z671,(R Z4354 u112 112),Z7176,Z671⟩,⟨Z1456,Z5136,Z1456,Z1456⟩,⟨(R u49 (R u34 Z2547 34) 49),(R (R Z5721 u38 38) u112 112),(R u49 (R u34 Z2547 34) 49),(R u49 (R u34 Z2547 34) 49)⟩,⟨(R u63 Z3274 63),(R Z6524 u94 94),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3589,Z6767,(R u65 Z29 65)⟩,⟨Z922,(R Z4602 u38 38),(R Z7347 u94 94),Z922⟩,⟨Z1885,(R (R Z5274 u36 36) u84 84),Z1885,Z1885⟩,⟨(R u127 Z2850 127),Z5938,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u65 Z239 65),Z3803,(R Z6935 u94 94),(R u65 Z239 65)⟩,⟨(R u88 (R u86 Z1211 86) 88),(R Z4782 u84 84),(R Z7673 u108 108),(R u88 (R u86 Z1211 86) 88)⟩,⟨(R u106 Z2119 106),(R Z5522 u36 36),(R u106 Z2119 106),(R u106 Z2119 106)⟩,⟨(R u63 Z3037 63),(R (R Z6161 u74 74) u118 118),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z452 65),Z4134,(R Z7095 u74 74),(R u65 Z452 65)⟩,⟨(R (R Z1340 u74 74) u94 94),(R Z4894 u112 112),(R (R Z1340 u74 74) u94 94),(R (R Z1340 u74 74) u94 94)⟩,⟨Z2384,(R Z5623 u38 38),Z2384,Z2384⟩,⟨Z3197,(R Z6306 u94 94),Z3197,Z3197⟩⟩,⟨⟨(R Z719 u74 74),Z4414,(R Z7216 u94 94),(R Z719 u74 74)⟩,⟨Z1501,(R Z5154 u36 36),Z1501,Z1501⟩,⟨(R u113 Z2622 113),(R Z5749 u112 112),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3351,Z6616,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3620,Z6817,(R u65 Z62 65)⟩,⟨Z972,Z4676,(R Z7412 u94 94),Z972⟩,⟨Z1919,(R Z5304 u84 84),Z1919,Z1919⟩,⟨(R u49 Z2921 49),Z6028,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u86 Z287 86),Z3860,(R Z6983 u94 94),(R u86 Z287 86)⟩,⟨Z1262,Z4823,(R Z7708 u94 94),Z1262⟩,⟨Z2210,(R Z5543 u36 36),Z2210,Z2210⟩,⟨Z3087,(R Z6190 u94 94),Z3087,Z3087⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R Z4174 u112 112),(R (R Z7116 u74 74) u118 118),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1381,(R (R Z5069 u84 84) u112 112),Z1381,Z1381⟩,⟨(R u40 Z2469 40),Z5658,(R u40 Z2469 40),(R u40 Z2469 40)⟩,⟨(R u63 Z3237 63),Z6428,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z741 15),Z4470,(R Z7239 u94 94),(R u15 Z741 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5184,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R Z2671 u36 36),(R Z5767 u36 36),(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3412,(R (R Z6682 u108 108) u118 118),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3690,(R Z6879 u118 118),(R u65 Z127 65)⟩,⟨(R Z1045 u22 22),(R Z4720 u112 112),(R Z7488 u118 118),(R Z1045 u22 22)⟩,⟨Z1989,(R Z5450 u112 112),Z1989,Z1989⟩,⟨Z2966,Z6080,Z2966,Z2966⟩⟩,⟨⟨(R u79 Z328 79),Z3884,(R Z7032 u118 118),(R u79 Z328 79)⟩,⟨Z1289,(R Z4845 u112 112),(R Z7803 u108 108),Z1289⟩,⟨Z2295,Z5574,Z2295,Z2295⟩,⟨(R Z3118 u108 108),Z6223,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u15 Z619 15),(R Z4234 u84 84),(R Z7151 u74 74),(R u15 Z619 15)⟩,⟨Z1412,Z5112,Z1412,Z1412⟩,⟨(R u113 Z2530 113),Z5686,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3258 127),Z6470,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z758,(R Z4516 u36 36),Z7280,Z758⟩,⟨(R (R (R (R u34 (R Z1733 u33 33) 34) u36 36) u38 38) u42 42),(R Z5227 u84 84),(R (R (R (R u34 (R Z1733 u33 33) 34) u36 36) u38 38) u42 42),(R (R (R (R u34 (R Z1733 u33 33) 34) u36 36) u38 38) u42 42)⟩,⟨(R u49 Z2705 49),(R Z5791 u38 38),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3489,(R Z6713 u74 74),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3557,Z6751,(R u1 Z12 1)⟩,⟨Z864,(R Z4565 u36 36),Z7328,Z864⟩,⟨Z1813,(R (R Z5258 u36 36) u84 84),Z1813,Z1813⟩,⟨(R u63 Z2814 63),(R Z5853 u112 112),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u1 Z200 1),Z3760,Z6911,(R u1 Z200 1)⟩,⟨(R Z1150 u24 24),(R Z4769 u84 84),(R Z7634 u94 94),(R Z1150 u24 24)⟩,⟨Z2096,(R Z5505 u112 112),Z2096,Z2096⟩,⟨(R u106 Z3008 106),(R (R Z6126 u74 74) u94 94),(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨Z406,Z4028,(R (R Z7063 u74 74) u108 108),Z406⟩,⟨Z1310,(R Z4870 u38 38),Z1310,Z1310⟩,⟨Z2348,Z5605,Z2348,Z2348⟩,⟨(R u127 Z3163 127),(R Z6276 u108 108),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z689,Z4364,(R Z7183 u108 108),Z689⟩,⟨Z1469,Z5140,Z1469,Z1469⟩,⟨(R u49 (R u34 Z2551 34) 49),Z5726,(R u49 (R u34 Z2551 34) 49),(R u49 (R u34 Z2551 34) 49)⟩,⟨(R u127 Z3295 127),(R Z6530 u94 94),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3595,Z6776,(R u65 Z34 65)⟩,⟨Z936,(R Z4612 u38 38),(R (R Z7351 u94 94) u118 118),Z936⟩,⟨(R (R Z1894 u33 33) u38 38),(R (R (R Z5281 u38 38) u84 84) u112 112),(R (R Z1894 u33 33) u38 38),(R (R Z1894 u33 33) u38 38)⟩,⟨Z2860,Z5980,Z2860,Z2860⟩⟩,⟨⟨Z258,Z3816,(R Z6960 u94 94),Z258⟩,⟨(R u88 (R u86 Z1223 86) 88),(R Z4804 u38 38),(R Z7681 u108 108),(R u88 (R u86 Z1223 86) 88)⟩,⟨(R (R u106 (R (R Z2184 u74 74) u98 98) 106) u108 108),Z5529,(R (R u106 (R (R Z2184 u74 74) u98 98) 106) u108 108),(R (R u106 (R (R Z2184 u74 74) u98 98) 106) u108 108)⟩,⟨(R u127 Z3051 127),(R Z6165 u74 74),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R (R Z481 u12 12) u42 42),Z4146,(R Z7101 u74 74),(R (R Z481 u12 12) u42 42)⟩,⟨Z1355,(R Z4899 u112 112),Z1355,Z1355⟩,⟨Z2394,Z5630,Z2394,Z2394⟩,⟨Z3209,(R Z6330 u108 108),Z3209,Z3209⟩⟩,⟨⟨(R (R Z723 u74 74) u94 94),Z4422,Z7223,(R (R Z723 u74 74) u94 94)⟩,⟨Z1507,(R Z5159 u38 38),Z1507,Z1507⟩,⟨(R u113 Z2633 113),(R (R Z5753 u36 36) u38 38),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3357,Z6628,Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z88,Z3637,(R Z6830 u94 94),Z88⟩,⟨Z979,Z4688,Z7426,Z979⟩,⟨Z1959,(R (R Z5309 u84 84) u112 112),Z1959,Z1959⟩,⟨Z2935,Z6035,Z2935,Z2935⟩⟩,⟨⟨Z291,Z3864,(R Z6989 u94 94),Z291⟩,⟨Z1268,(R Z4828 u36 36),(R (R Z7723 u94 94) u108 108),Z1268⟩,⟨Z2229,(R Z5548 u36 36),Z2229,Z2229⟩,⟨Z3093,Z6202,Z3093,Z3093⟩⟩,⟨⟨(R u79 Z555 79),Z4182,(R (R Z7122 u74 74) u94 94),(R u79 Z555 79)⟩,⟨Z1392,(R Z5092 u36 36),Z1392,Z1392⟩,⟨(R u49 Z2510 49),Z5662,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3241 63),Z6436,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4478 u38 38),(R Z7244 u94 94),(R u79 Z745 79)⟩,⟨(R Z1627 u24 24),(R Z5189 u112 112),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨Z2684,(R Z5778 u36 36),Z2684,Z2684⟩,⟨Z3420,(R Z6687 u108 108),Z3420,Z3420⟩⟩⟩,⟨⟨⟨Z139,Z3704,(R Z6884 u74 74),Z139⟩,⟨(R u86 Z1051 86),Z4728,Z7575,(R u86 Z1051 86)⟩,⟨Z2019,(R Z5460 u112 112),Z2019,Z2019⟩,⟨(R Z2988 u42 42),Z6092,(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨(R u79 Z340 79),(R Z3958 u112 112),(R Z7038 u74 74),(R u79 Z340 79)⟩,⟨Z1293,Z4851,(R (R Z7835 u108 108) u118 118),Z1293⟩,⟨Z2317,Z5579,Z2317,Z2317⟩,⟨(R Z3122 u108 108),(R Z6228 u118 118),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u15 Z630 15),(R Z4241 u84 84),(R (R Z7163 u74 74) u108 108),(R u15 Z630 15)⟩,⟨(R u76 Z1426 76),Z5116,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u113 Z2534 113),(R Z5702 u112 112),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3262 127),Z6482,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u15 Z766 15),Z4524,(R Z7286 u108 108),(R u15 Z766 15)⟩,⟨(R (R (R u34 (R Z1737 u33 33) 34) u38 38) u42 42),(R Z5235 u84 84),(R (R (R u34 (R Z1737 u33 33) 34) u38 38) u42 42),(R (R (R u34 (R Z1737 u33 33) 34) u38 38) u42 42)⟩,⟨(R u49 Z2717 49),(R Z5795 u38 38),(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3496,(R Z6720 u94 94),Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3563,Z6758,(R u65 Z21 65)⟩,⟨(R Z887 u22 22),(R (R Z4576 u36 36) u112 112),(R Z7332 u94 94),(R Z887 u22 22)⟩,⟨Z1854,(R Z5265 u84 84),Z1854,Z1854⟩,⟨(R u63 Z2826 63),(R Z5863 u112 112),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u65 Z221 65),Z3765,Z6920,(R u65 Z221 65)⟩,⟨(R u88 Z1156 88),(R Z4773 u84 84),(R Z7639 u94 94),(R u88 Z1156 88)⟩,⟨(R (R Z2105 u33 33) u42 42),Z5509,(R (R Z2105 u33 33) u42 42),(R (R Z2105 u33 33) u42 42)⟩,⟨Z3013,(R Z6140 u74 74),Z3013,Z3013⟩⟩,⟨⟨(R u1 Z415 1),(R Z4036 u112 112),(R Z7067 u74 74),(R u1 Z415 1)⟩,⟨Z1318,(R Z4874 u38 38),Z1318,Z1318⟩,⟨Z2364,(R Z5612 u36 36),Z2364,Z2364⟩,⟨Z3175,(R Z6286 u118 118),Z3175,Z3175⟩⟩,⟨⟨Z693,Z4378,Z7187,Z693⟩,⟨Z1491,Z5145,Z1491,Z1491⟩,⟨(R (R Z2593 u98 98) u118 118),Z5731,(R (R Z2593 u98 98) u118 118),(R (R Z2593 u98 98) u118 118)⟩,⟨Z3317,(R Z6584 u108 108),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3604,(R Z6782 u94 94),(R u1 Z38 1)⟩,⟨Z943,Z4628,(R Z7388 u108 108),Z943⟩,⟨Z1901,(R (R Z5288 u84 84) u112 112),Z1901,Z1901⟩,⟨(R u40 Z2873 40),(R Z5988 u94 94),(R u40 Z2873 40),(R u40 Z2873 40)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z3835,Z6968,(R (R Z271 u22 22) u38 38)⟩,⟨Z1235,Z4813,(R Z7697 u94 94),Z1235⟩,⟨(R (R u106 (R (R Z2188 u74 74) u98 98) 106) u108 108),(R Z5533 u38 38),(R (R u106 (R (R Z2188 u74 74) u98 98) 106) u108 108),(R (R u106 (R (R Z2188 u74 74) u98 98) 106) u108 108)⟩,⟨(R u127 Z3062 127),Z6170,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R (R Z485 u12 12) u42 42),(R Z4153 u38 38),(R Z7106 u74 74),(R (R Z485 u12 12) u42 42)⟩,⟨Z1363,(R Z5059 u84 84),Z1363,Z1363⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z5648 u112 112),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R Z3226 u94 94),Z6340,(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R u15 Z729 15),(R Z4436 u38 38),(R Z7227 u94 94),(R u15 Z729 15)⟩,⟨Z1516,(R Z5163 u38 38),Z1516,Z1516⟩,⟨Z2645,(R (R Z5758 u36 36) u38 38),Z2645,Z2645⟩,⟨Z3376,Z6664,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3644,(R (R Z6837 u94 94) u118 118),(R u1 Z102 1)⟩,⟨Z986,Z4700,(R Z7436 u94 94),Z986⟩,⟨(R (R Z1974 u104 104) u118 118),Z5419,(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨(R u113 Z2947 113),Z6050,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z300,Z3874,(R Z7011 u108 108),Z300⟩,⟨Z1277,Z4833,(R Z7727 u94 94),Z1277⟩,⟨(R Z2238 u108 108),(R (R Z5555 u38 38) u112 112),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3097,Z6211,Z3097,Z3097⟩⟩,⟨⟨(R u76 Z608 76),(R Z4198 u84 84),(R (R Z7127 u74 74) u94 94),(R u76 Z608 76)⟩,⟨Z1396,Z5099,Z1396,Z1396⟩,⟨(R u49 Z2515 49),(R Z5669 u36 36),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3250 127),(R Z6444 u118 118),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z749 79),Z4492,(R Z7260 u108 108),(R u79 Z749 79)⟩,⟨(R Z1631 u24 24),(R (R Z5213 u38 38) u84 84),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2694,(R Z5782 u36 36),Z2694,Z2694⟩,⟨Z3456,Z6700,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3726,(R Z6889 u74 74),(R Z162 u12 12)⟩,⟨(R u86 Z1058 86),Z4753,(R Z7584 u94 94),(R u86 Z1058 86)⟩,⟨(R Z2027 u104 104),(R (R Z5469 u36 36) u112 112),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z2992,(R Z6102 u74 74),Z2992,Z2992⟩⟩,⟨⟨(R u79 Z346 79),Z3990,(R Z7044 u74 74),(R u79 Z346 79)⟩,⟨Z1297,Z4856,(R (R Z7846 u108 108) u118 118),Z1297⟩,⟨Z2326,Z5584,Z2326,Z2326⟩,⟨(R u63 Z3126 63),Z6236,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4250 u84 84),(R Z7167 u74 74),(R u79 Z647 79)⟩,⟨Z1433,Z5125,Z1433,Z1433⟩,⟨(R u113 Z2539 113),(R (R Z5708 u36 36) u38 38),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨(R u63 Z3266 63),(R Z6500 u94 94),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z787 79),Z4536,Z7291,(R u79 Z787 79)⟩,⟨(R (R Z1786 u33 33) u36 36),(R (R Z5243 u84 84) u112 112),(R (R Z1786 u33 33) u36 36),(R (R Z1786 u33 33) u36 36)⟩,⟨(R u113 Z2739 113),(R Z5810 u38 38),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3512,Z6730,Z3512,Z3512⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3575,(R Z6762 u118 118),(R u65 Z25 65)⟩,⟨(R u86 Z908 86),(R Z4590 u38 38),(R Z7341 u118 118),(R u86 Z908 86)⟩,⟨(R (R Z1868 u98 98) u108 108),(R (R Z5269 u36 36) u84 84),(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,⟨(R u127 Z2841 127),(R Z5870 u112 112),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u65 Z232 65),Z3793,Z6928,(R u65 Z232 65)⟩,⟨(R u88 Z1162 88),(R Z4778 u84 84),(R Z7655 u108 108),(R u88 Z1162 88)⟩,⟨(R u106 Z2112 106),(R Z5517 u112 112),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u63 Z3025 63),(R (R Z6152 u74 74) u108 108),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u65 Z446 65),Z4046,(R (R Z7077 u74 74) u108 108),(R u65 Z446 65)⟩,⟨(R Z1336 u94 94),Z4882,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R u106 Z2380 106),(R Z5616 u36 36),(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3190,Z6298,Z3190,Z3190⟩⟩,⟨⟨Z697,(R Z4406 u112 112),(R Z7197 u108 108),Z697⟩,⟨(R Z1495 u94 94),(R Z5149 u36 36),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u49 Z2609 49),Z5744,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3322,Z6600,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z3616,(R Z6807 u94 94),(R u34 (R u1 Z42 1) 34)⟩,⟨(R Z964 u84 84),Z4640,(R Z7393 u118 118),(R Z964 u84 84)⟩,⟨Z1912,(R (R Z5299 u84 84) u112 112),Z1912,Z1912⟩,⟨Z2912,Z6018,Z2912,Z2912⟩⟩,⟨⟨(R u86 Z281 86),Z3848,Z6976,(R u86 Z281 86)⟩,⟨Z1247,Z4818,(R (R Z7703 u94 94) u118 118),Z1247⟩,⟨Z2193,Z5539,Z2193,Z2193⟩,⟨Z3074,Z6182,Z3074,Z3074⟩⟩,⟨⟨(R u15 Z531 15),Z4166,(R Z7112 u74 74),(R u15 Z531 15)⟩,⟨Z1370,(R (R Z5063 u36 36) u84 84),Z1370,Z1370⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z5653 u36 36),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3232 63),(R Z6406 u94 94),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z734 15),Z4458,(R Z7233 u108 108),(R u15 Z734 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5169,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2662,(R Z5763 u36 36),Z2662,Z2662⟩,⟨Z3393,(R Z6676 u108 108),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3661,(R Z6869 u108 108),(R u65 Z116 65)⟩,⟨(R Z996 u24 24),(R Z4712 u112 112),(R (R Z7442 u94 94) u118 118),(R Z996 u24 24)⟩,⟨(R u40 Z1978 40),(R Z5439 u112 112),(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R u113 Z2956 113),(R Z6058 u94 94),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u15 Z315 15),Z3880,(R Z7027 u108 108),(R u15 Z315 15)⟩,⟨Z1285,Z4838,(R Z7731 u94 94),Z1285⟩,⟨(R (R Z2263 u36 36) u42 42),(R Z5562 u112 112),(R (R Z2263 u36 36) u42 42),(R (R Z2263 u36 36) u42 42)⟩,⟨Z3108,Z6218,Z3108,Z3108⟩⟩,⟨⟨(R (R u76 (R Z615 u74 74) 76) u108 108),(R (R Z4218 u38 38) u84 84),(R Z7144 u74 74),(R (R u76 (R Z615 u74 74) 76) u108 108)⟩,⟨Z1403,(R Z5105 u36 36),Z1403,Z1403⟩,⟨(R u113 Z2526 113),(R Z5678 u38 38),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3254 127),Z6458,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z753 79),Z4502,Z7268,(R u79 Z753 79)⟩,⟨(R Z1655 u94 94),(R Z5223 u84 84),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R Z2698 u84 84),(R Z5786 u36 36),(R Z2698 u84 84),(R Z2698 u84 84)⟩,⟨Z3464,Z6706,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u36 36),Z3737,(R (R Z6896 u74 74) u108 108),(R (R Z167 u12 12) u36 36)⟩,⟨(R u88 (R u86 Z1103 86) 88),(R Z4758 u36 36),(R Z7607 u108 108),(R u88 (R u86 Z1103 86) 88)⟩,⟨(R u40 Z2039 40),(R Z5473 u38 38),(R u40 Z2039 40),(R u40 Z2039 40)⟩,⟨Z2998,(R Z6108 u74 74),Z2998,Z2998⟩⟩,⟨⟨(R u40 Z366 40),Z4002,(R Z7049 u74 74),(R u40 Z366 40)⟩,⟨Z1301,(R Z4860 u36 36),Z1301,Z1301⟩,⟨Z2330,(R Z5594 u112 112),Z2330,Z2330⟩,⟨(R u63 Z3137 63),Z6246,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4334 u38 38),(R Z7171 u74 74),(R u79 Z658 79)⟩,⟨Z1447,(R Z5129 u38 38),Z1447,Z1447⟩,⟨(R u49 Z2543 49),(R Z5714 u36 36),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u63 Z3270 63),(R Z6520 u94 94),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4544,Z7299,(R u49 (R u1 Z821 1) 49)⟩,⟨Z1797,(R Z5247 u84 84),Z1797,Z1797⟩,⟨(R Z2750 u118 118),(R Z5814 u38 38),(R Z2750 u118 118),(R Z2750 u118 118)⟩,⟨Z3522,(R Z6736 u74 74),Z3522,Z3522⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3542,(R Z6747 u74 74),(R u1 Z6 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z4554 u36 36) u38 38),(R Z7321 u94 94),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1809,(R Z5255 u84 84),Z1809,Z1809⟩,⟨(R (R Z2778 u22 22) u38 38),(R Z5834 u112 112),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩⟩,⟨⟨(R u76 Z185 76),Z3756,Z6905,(R u76 Z185 76)⟩,⟨Z1129,Z4765,(R Z7630 u118 118),Z1129⟩,⟨(R u40 (R (R Z2056 u36 36) u38 38) 40),Z5498,(R u40 (R (R Z2056 u36 36) u38 38) 40),(R u40 (R (R Z2056 u36 36) u38 38) 40)⟩,⟨(R u106 Z3005 106),(R Z6121 u74 74),(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨Z390,(R Z4016 u38 38),(R Z7056 u74 74),Z390⟩,⟨Z1306,(R Z4866 u36 36),Z1306,Z1306⟩,⟨Z2344,(R Z5599 u38 38),Z2344,Z2344⟩,⟨(R u127 Z3153 127),Z6264,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z676,(R Z4356 u112 112),(R Z7177 u94 94),Z676⟩,⟨Z1464,Z5137,Z1464,Z1464⟩,⟨(R u49 Z2548 49),(R Z5722 u38 38),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u127 Z3291 127),(R (R Z6526 u94 94) u118 118),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3591,(R Z6768 u94 94),(R u65 Z30 65)⟩,⟨Z923,(R Z4604 u38 38),(R (R Z7348 u94 94) u108 108),Z923⟩,⟨Z1886,(R (R Z5275 u36 36) u84 84),Z1886,Z1886⟩,⟨(R u127 Z2852 127),(R Z5958 u74 74),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z244,Z3810,(R Z6944 u118 118),Z244⟩,⟨(R u88 (R u86 Z1212 86) 88),(R Z4783 u84 84),(R Z7678 u108 108),(R u88 (R u86 Z1212 86) 88)⟩,⟨Z2135,(R Z5523 u38 38),Z2135,Z2135⟩,⟨(R u127 Z3045 127),(R (R Z6162 u74 74) u118 118),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R Z455 u74 74),Z4136,(R (R Z7096 u74 74) u94 94),(R Z455 u74 74)⟩,⟨Z1341,Z4895,Z1341,Z1341⟩,⟨(R u106 Z2391 106),Z5626,(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨Z3199,(R Z6308 u94 94),Z3199,Z3199⟩⟩,⟨⟨(R (R Z720 u74 74) u94 94),Z4416,Z7218,(R (R Z720 u74 74) u94 94)⟩,⟨Z1503,(R Z5155 u36 36),Z1503,Z1503⟩,⟨(R u113 Z2623 113),Z5750,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3352,Z6618,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3632,(R Z6818 u94 94),(R u65 Z64 65)⟩,⟨Z973,(R Z4678 u112 112),(R Z7421 u118 118),Z973⟩,⟨Z1920,(R Z5305 u84 84),Z1920,Z1920⟩,⟨(R u49 Z2926 49),(R Z6030 u74 74),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨Z288,Z3861,(R Z6984 u94 94),Z288⟩,⟨Z1264,Z4824,(R Z7709 u94 94),Z1264⟩,⟨Z2212,(R Z5545 u36 36),Z2212,Z2212⟩,⟨Z3088,(R Z6191 u94 94),Z3088,Z3088⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R Z4176 u112 112),(R Z7117 u74 74),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1388,(R Z5070 u84 84),Z1388,Z1388⟩,⟨(R u40 Z2471 40),(R Z5659 u112 112),(R u40 Z2471 40),(R u40 Z2471 40)⟩,⟨(R u63 Z3238 63),(R Z6430 u108 108),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z742 79),Z4472,(R Z7240 u94 94),(R u79 Z742 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5185,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2678,(R Z5774 u36 36),Z2678,Z2678⟩,⟨Z3415,(R (R Z6683 u108 108) u118 118),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3696,(R Z6881 u118 118),(R u65 Z128 65)⟩,⟨(R Z1046 u22 22),Z4722,(R Z7567 u94 94),(R Z1046 u22 22)⟩,⟨Z1990,Z5451,Z1990,Z1990⟩,⟨Z2976,(R Z6082 u108 108),Z2976,Z2976⟩⟩,⟨⟨(R u79 Z331 79),Z3885,Z7035,(R u79 Z331 79)⟩,⟨Z1290,Z4848,(R Z7809 u108 108),Z1290⟩,⟨Z2300,Z5575,Z2300,Z2300⟩,⟨Z3119,Z6224,Z3119,Z3119⟩⟩,⟨⟨(R u15 Z620 15),(R (R Z4237 u84 84) u112 112),(R (R Z7158 u74 74) u108 108),(R u15 Z620 15)⟩,⟨Z1421,Z5113,Z1421,Z1421⟩,⟨(R u113 Z2531 113),Z5695,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3259 127),Z6472,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z760 15),(R Z4518 u38 38),(R Z7283 u108 108),(R u15 Z760 15)⟩,⟨(R (R (R (R u34 (R Z1734 u33 33) 34) u36 36) u38 38) u42 42),(R (R Z5231 u84 84) u112 112),(R (R (R (R u34 (R Z1734 u33 33) 34) u36 36) u38 38) u42 42),(R (R (R (R u34 (R Z1734 u33 33) 34) u36 36) u38 38) u42 42)⟩,⟨(R u49 Z2706 49),(R (R Z5792 u38 38) u112 112),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3491,Z6714,Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z3559,Z6752,(R (R u1 Z18 1) u33 33)⟩,⟨Z878,(R Z4568 u36 36),Z7329,Z878⟩,⟨Z1814,(R (R Z5259 u38 38) u84 84),Z1814,Z1814⟩,⟨(R u63 Z2815 63),(R Z5857 u112 112),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u1 Z201 1),Z3762,(R Z6912 u108 108),(R u1 Z201 1)⟩,⟨(R Z1151 u24 24),(R Z4770 u84 84),(R Z7635 u94 94),(R Z1151 u24 24)⟩,⟨Z2099,Z5506,Z2099,Z2099⟩,⟨Z3009,(R (R Z6127 u74 74) u94 94),Z3009,Z3009⟩⟩,⟨⟨(R u1 Z408 1),Z4030,(R Z7064 u74 74),(R u1 Z408 1)⟩,⟨Z1311,(R Z4871 u38 38),Z1311,Z1311⟩,⟨Z2351,Z5606,Z2351,Z2351⟩,⟨(R u127 Z3164 127),Z6280,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z690,Z4366,Z7184,Z690⟩,⟨Z1470,Z5142,Z1470,Z1470⟩,⟨(R u113 Z2569 113),(R Z5728 u112 112),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u127 Z3297 127),(R Z6532 u94 94),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨Z35,Z3596,(R Z6777 u118 118),Z35⟩,⟨Z937,(R Z4616 u38 38),(R Z7352 u94 94),Z937⟩,⟨(R (R Z1896 u33 33) u38 38),(R (R Z5282 u38 38) u84 84),(R (R Z1896 u33 33) u38 38),(R (R Z1896 u33 33) u38 38)⟩,⟨(R u40 Z2862 40),Z5982,(R u40 Z2862 40),(R u40 Z2862 40)⟩⟩,⟨⟨(R Z268 u22 22),Z3817,Z6965,(R Z268 u22 22)⟩,⟨(R u88 (R u86 Z1224 86) 88),Z4808,(R Z7683 u118 118),(R u88 (R u86 Z1224 86) 88)⟩,⟨(R (R u106 (R Z2185 u74 74) 106) u108 108),Z5530,(R (R u106 (R Z2185 u74 74) 106) u108 108),(R (R u106 (R Z2185 u74 74) 106) u108 108)⟩,⟨(R u127 Z3056 127),(R Z6166 u74 74),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R (R Z482 u12 12) u42 42),Z4148,(R (R Z7102 u74 74) u108 108),(R (R Z482 u12 12) u42 42)⟩,⟨Z1356,(R Z4900 u112 112),Z1356,Z1356⟩,⟨(R Z2398 u112 112),(R Z5639 u112 112),(R Z2398 u112 112),(R Z2398 u112 112)⟩,⟨Z3215,(R Z6332 u108 108),Z3215,Z3215⟩⟩,⟨⟨(R u15 Z726 15),Z4426,Z7224,(R u15 Z726 15)⟩,⟨Z1510,(R Z5160 u38 38),Z1510,Z1510⟩,⟨(R u113 Z2634 113),(R (R Z5755 u36 36) u38 38),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3359,(R Z6654 u108 108),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3639,(R (R Z6834 u94 94) u108 108),(R u1 Z91 1)⟩,⟨Z980,Z4692,(R Z7429 u108 108),Z980⟩,⟨(R (R (R Z1971 u98 98) u104 104) u118 118),(R Z5310 u84 84),(R (R (R Z1971 u98 98) u104 104) u118 118),(R (R (R Z1971 u98 98) u104 104) u118 118)⟩,⟨(R u113 Z2940 113),Z6038,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u86 Z292 86),Z3866,(R (R Z6990 u94 94) u118 118),(R u86 Z292 86)⟩,⟨Z1271,(R Z4829 u38 38),(R (R Z7724 u94 94) u108 108),Z1271⟩,⟨Z2230,(R Z5549 u36 36),Z2230,Z2230⟩,⟨Z3094,Z6203,Z3094,Z3094⟩⟩,⟨⟨(R u79 Z556 79),Z4184,(R (R (R Z7123 u74 74) u94 94) u108 108),(R u79 Z556 79)⟩,⟨Z1393,(R Z5093 u38 38),Z1393,Z1393⟩,⟨(R u49 Z2511 49),(R (R Z5663 u36 36) u38 38),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3247 63),Z6438,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z746 79),(R Z4480 u38 38),(R Z7245 u94 94),(R u79 Z746 79)⟩,⟨(R Z1628 u24 24),Z5190,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2685,(R (R Z5779 u36 36) u112 112),Z2685,Z2685⟩,⟨Z3430,Z6692,Z3430,Z3430⟩⟩⟩,⟨⟨⟨Z141,Z3718,(R Z6885 u74 74),Z141⟩,⟨(R u86 Z1052 86),Z4730,Z7577,(R u86 Z1052 86)⟩,⟨Z2022,(R (R Z5464 u36 36) u38 38),Z2022,Z2022⟩,⟨(R Z2989 u42 42),(R Z6094 u118 118),(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R u79 Z341 79),Z3978,(R Z7040 u74 74),(R u79 Z341 79)⟩,⟨Z1294,Z4853,(R Z7842 u118 118),Z1294⟩,⟨Z2318,(R Z5581 u112 112),Z2318,Z2318⟩,⟨(R Z3123 u108 108),Z6230,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4242 u84 84),(R (R Z7164 u74 74) u108 108),(R u15 Z634 15)⟩,⟨Z1427,(R Z5118 u38 38),Z1427,Z1427⟩,⟨(R u113 Z2536 113),(R Z5704 u112 112),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3263 127),(R Z6486 u118 118),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z767 15),Z4530,Z7287,(R u15 Z767 15)⟩,⟨Z1765,(R Z5236 u84 84),Z1765,Z1765⟩,⟨(R u49 Z2719 49),(R (R Z5803 u38 38) u112 112),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3498,(R Z6726 u108 108),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3566,(R Z6759 u108 108),(R u65 Z22 65)⟩,⟨Z888,(R Z4577 u36 36),Z7335,Z888⟩,⟨(R (R (R Z1865 u98 98) u104 104) u108 108),(R Z5266 u84 84),(R (R (R Z1865 u98 98) u104 104) u108 108),(R (R (R Z1865 u98 98) u104 104) u108 108)⟩,⟨(R u127 Z2834 127),Z5866,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u65 Z225 65),Z3769,(R Z6921 u94 94),(R u65 Z225 65)⟩,⟨(R u88 Z1158 88),(R (R Z4774 u36 36) u84 84),(R Z7640 u94 94),(R u88 Z1158 88)⟩,⟨(R (R Z2107 u33 33) u42 42),Z5510,(R (R Z2107 u33 33) u42 42),(R (R Z2107 u33 33) u42 42)⟩,⟨Z3018,(R Z6146 u74 74),Z3018,Z3018⟩⟩,⟨⟨(R u1 Z420 1),Z4038,(R Z7069 u74 74),(R u1 Z420 1)⟩,⟨Z1323,(R Z4875 u38 38),Z1323,Z1323⟩,⟨(R (R Z2369 u38 38) u42 42),(R (R Z5613 u36 36) u112 112),(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨Z3177,(R Z6288 u118 118),Z3177,Z3177⟩⟩,⟨⟨Z694,(R Z4384 u36 36),Z7190,Z694⟩,⟨Z1492,Z5146,Z1492,Z1492⟩,⟨Z2594,(R Z5739 u112 112),Z2594,Z2594⟩,⟨Z3318,Z6588,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),Z3613,(R Z6788 u108 108),(R u34 (R u1 Z39 1) 34)⟩,⟨Z960,(R Z4634 u112 112),(R Z7389 u108 108),Z960⟩,⟨Z1905,(R Z5289 u84 84),Z1905,Z1905⟩,⟨(R u88 Z2892 88),Z5996,(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z3837,(R Z6969 u118 118),(R (R Z272 u22 22) u38 38)⟩,⟨Z1236,Z4815,(R Z7699 u94 94),Z1236⟩,⟨Z2189,Z5534,Z2189,Z2189⟩,⟨(R u127 Z3063 127),Z6172,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z512,(R Z4154 u38 38),(R (R Z7107 u74 74) u94 94),Z512⟩,⟨Z1364,(R Z5060 u84 84),Z1364,Z1364⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z5649 u112 112),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R (R Z3227 u94 94) u118 118),Z6346,(R (R Z3227 u94 94) u118 118),(R (R Z3227 u94 94) u118 118)⟩⟩,⟨⟨(R u15 Z730 15),Z4450,Z7229,(R u15 Z730 15)⟩,⟨Z1519,(R Z5164 u38 38),Z1519,Z1519⟩,⟨Z2647,(R (R Z5759 u36 36) u38 38),Z2647,Z2647⟩,⟨Z3378,(R Z6668 u118 118),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3645,(R Z6838 u94 94),(R u1 Z103 1)⟩,⟨Z990,Z4704,(R (R Z7439 u94 94) u108 108),Z990⟩,⟨(R (R Z1975 u98 98) u118 118),(R Z5427 u112 112),(R (R Z1975 u98 98) u118 118),(R (R Z1975 u98 98) u118 118)⟩,⟨(R u113 Z2952 113),Z6052,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u15 Z308 15),Z3875,(R Z7022 u108 108),(R u15 Z308 15)⟩,⟨Z1280,(R Z4834 u112 112),(R (R Z7728 u94 94) u118 118),Z1280⟩,⟨(R Z2240 u108 108),(R Z5556 u38 38),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3099,Z6212,Z3099,Z3099⟩⟩,⟨⟨(R u76 (R Z612 u74 74) 76),(R Z4206 u84 84),(R (R Z7140 u74 74) u108 108),(R u76 (R Z612 u74 74) 76)⟩,⟨Z1398,Z5102,Z1398,Z1398⟩,⟨(R u49 Z2518 49),(R Z5671 u36 36),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3251 127),Z6446,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z750 79),Z4494,(R Z7263 u118 118),(R u79 Z750 79)⟩,⟨(R u88 Z1649 88),(R (R Z5218 u84 84) u112 112),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R Z2695 u84 84),(R (R Z5783 u36 36) u112 112),(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3458,(R Z6702 u118 118),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z3729,(R (R Z6890 u74 74) u94 94),(R (R Z163 u12 12) u36 36)⟩,⟨(R u86 Z1059 86),Z4754,(R Z7585 u94 94),(R u86 Z1059 86)⟩,⟨(R Z2028 u104 104),(R Z5470 u36 36),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u106 Z2994 106),(R Z6103 u74 74),(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨Z349,Z3992,(R Z7045 u74 74),Z349⟩,⟨Z1298,Z4857,(R (R Z7848 u108 108) u118 118),Z1298⟩,⟨Z2327,Z5585,Z2327,Z2327⟩,⟨(R u63 Z3127 63),Z6242,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z648 79),Z4322,(R (R Z7168 u74 74) u118 118),(R u79 Z648 79)⟩,⟨(R u76 Z1436 76),Z5126,(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨(R u113 Z2540 113),(R Z5709 u36 36),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u63 Z3267 63),(R Z6512 u94 94),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),(R Z4538 u112 112),(R Z7292 u118 118),(R u79 (R u76 Z789 76) 79)⟩,⟨(R (R Z1788 u33 33) u36 36),(R Z5244 u84 84),(R (R Z1788 u33 33) u36 36),(R (R Z1788 u33 33) u36 36)⟩,⟨(R u113 Z2743 113),(R (R Z5811 u38 38) u112 112),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3515,(R Z6731 u74 74),Z3515,Z3515⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3577,Z6763,(R u65 Z26 65)⟩,⟨Z910,(R Z4592 u38 38),Z7342,Z910⟩,⟨(R (R Z1869 u104 104) u108 108),(R (R Z5271 u36 36) u84 84),(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨(R u127 Z2846 127),(R Z5871 u112 112),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u65 Z233 65),Z3794,Z6929,(R u65 Z233 65)⟩,⟨Z1167,(R Z4779 u84 84),(R Z7658 u118 118),Z1167⟩,⟨(R u106 Z2113 106),Z5518,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u63 Z3030 63),(R Z6156 u74 74),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u65 Z447 65),Z4048,(R Z7079 u74 74),(R u65 Z447 65)⟩,⟨(R (R Z1337 u74 74) u94 94),Z4889,(R (R Z1337 u74 74) u94 94),(R (R Z1337 u74 74) u94 94)⟩,⟨(R u106 Z2381 106),(R Z5617 u38 38),(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨Z3194,Z6300,Z3194,Z3194⟩⟩,⟨⟨Z706,(R Z4408 u112 112),Z7199,Z706⟩,⟨(R Z1496 u94 94),(R Z5151 u36 36),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u49 Z2610 49),Z5746,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3324,Z6608,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3617,(R Z6813 u108 108),(R u1 Z43 1)⟩,⟨(R Z965 u84 84),Z4644,(R Z7395 u118 118),(R Z965 u84 84)⟩,⟨Z1913,(R Z5300 u84 84),Z1913,Z1913⟩,⟨(R u49 Z2914 49),Z6020,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨Z282,Z3849,(R Z6977 u108 108),Z282⟩,⟨Z1248,Z4820,(R Z7704 u94 94),Z1248⟩,⟨Z2197,Z5540,Z2197,Z2197⟩,⟨Z3079,Z6184,Z3079,Z3079⟩⟩,⟨⟨(R Z536 u12 12),Z4168,(R (R Z7113 u74 74) u108 108),(R Z536 u12 12)⟩,⟨Z1371,(R (R Z5064 u38 38) u84 84),Z1371,Z1371⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z5654 u38 38),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3233 63),(R Z6408 u94 94),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z735 15),Z4462,Z7235,(R u15 Z735 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5171,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2665,(R (R Z5764 u36 36) u112 112),Z2665,Z2665⟩,⟨Z3394,(R Z6678 u108 108),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3663,(R Z6875 u108 108),(R u65 Z117 65)⟩,⟨Z1023,(R Z4714 u112 112),(R Z7443 u94 94),Z1023⟩,⟨(R u40 Z1980 40),Z5440,(R u40 Z1980 40),(R u40 Z1980 40)⟩,⟨(R u113 Z2958 113),(R Z6060 u94 94),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u15 Z317 15),Z3881,(R Z7028 u108 108),(R u15 Z317 15)⟩,⟨Z1286,(R Z4839 u36 36),(R (R Z7732 u94 94) u118 118),Z1286⟩,⟨(R (R (R Z2264 u12 12) u36 36) u42 42),Z5563,(R (R (R Z2264 u12 12) u36 36) u42 42),(R (R (R Z2264 u12 12) u36 36) u42 42)⟩,⟨Z3110,Z6219,Z3110,Z3110⟩⟩,⟨⟨(R (R u76 Z616 76) u108 108),(R (R Z4220 u38 38) u84 84),(R (R Z7147 u74 74) u108 108),(R (R u76 Z616 76) u108 108)⟩,⟨Z1405,(R Z5106 u38 38),Z1405,Z1405⟩,⟨(R u113 Z2527 113),(R Z5679 u38 38),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3255 127),Z6460,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z754 79),Z4506,Z7269,(R u79 Z754 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5224 u84 84),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2699 u84 84),(R Z5787 u36 36),(R Z2699 u84 84),(R Z2699 u84 84)⟩,⟨Z3465,Z6708,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3738,(R Z6898 u74 74),(R u76 Z172 76)⟩,⟨(R u88 (R u86 Z1105 86) 88),(R Z4759 u38 38),(R Z7624 u108 108),(R u88 (R u86 Z1105 86) 88)⟩,⟨(R u40 Z2040 40),(R (R Z5477 u38 38) u112 112),(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R u106 Z3001 106),(R Z6110 u74 74),(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨(R u40 Z368 40),Z4006,(R Z7050 u74 74),(R u40 Z368 40)⟩,⟨Z1302,(R Z4862 u36 36),Z1302,Z1302⟩,⟨Z2338,Z5595,Z2338,Z2338⟩,⟨(R u63 Z3138 63),Z6248,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4336 u38 38),(R (R Z7172 u74 74) u118 118),(R u79 Z659 79)⟩,⟨Z1452,Z5130,Z1452,Z1452⟩,⟨(R u49 (R u34 Z2544 34) 49),(R Z5715 u36 36),(R u49 (R u34 Z2544 34) 49),(R u49 (R u34 Z2544 34) 49)⟩,⟨(R u63 Z3271 63),(R Z6521 u94 94),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4546,Z7303,(R u49 (R u1 Z827 1) 49)⟩,⟨Z1798,(R (R Z5248 u36 36) u84 84),Z1798,Z1798⟩,⟨(R Z2774 u38 38),(R Z5824 u112 112),(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3524,(R (R Z6737 u74 74) u94 94),Z3524,Z3524⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37312 ok37312)
