import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s32140 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375457) (lf 107759387836452) (lf 57349)) (node (lf 1826967) (lf 918829986595848208) (lf 1826967) (lf 1826967)) (node (lf 120410416439435) (lf 7896125307828606435400) (lf 120410416439435) (lf 120410416439435)) (node (lf 16443662547) (lf 115455097012306) (lf 16443662547) (lf 16443662547))) (node (node (lf 10268778631) (lf 112163272884240) (lf 891806191956049962) (lf 10268778631)) (node (lf 164933992218636) (lf 7379508360984463310872) (lf 164933992218636) (lf 164933992218636)) (node (lf 133605361377491) (lf 9150593986731289870426) (lf 133605361377491) (lf 133605361377491)) (node (lf 8389615723) (lf 103363220275208) (lf 8389615723) (lf 8389615723))) (node (node (lf 5570224147) (lf 918829992434565166) (lf 16376103028) (lf 5570224147)) (node (lf 11437512780695877238806) (lf 8855247889082935050268) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 843877) (lf 9932890132) (lf 843877) (lf 843877)) (node (lf 1056889) (lf 7231925394598193938444) (lf 1056889) (lf 1056889))) (node (node (lf 10330428900450345582600) (lf 927853686511222860) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 1728707) (lf 9150485879449511854132) (lf 1728707) (lf 1728707)) (node (lf 136905372803301) (lf 1004418177570586674) (lf 136905372803301) (lf 136905372803301)) (node (lf 3457327) (lf 801722104780570644) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1335431) (lf 3309929) (lf 127550597431332) (lf 1335431)) (node (lf 15100813465) (lf 1116992771199516688) (lf 15100813465) (lf 15100813465)) (node (lf 59929625468941) (lf 8265123239698251857992) (lf 59929625468941) (lf 59929625468941)) (node (lf 136905641320629) (lf 16375513183) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 11476885643) (lf 878301993096364056) (lf 882803390747803698) (lf 11476885643)) (node (lf 1966254) (lf 7379535382582227583000) (lf 1966254) (lf 1966254)) (node (lf 103367511432038389123694614) (lf 891817738707189768) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2072701) (lf 882780301003620360) (lf 2072701) (lf 2072701))) (node (node (lf 10182836931263069331474) (lf 963877534721294388) (lf 1044942872938086468) (lf 10182836931263069331474)) (node (lf 3825639449) (lf 7600977378459460927516) (lf 3825639449) (lf 3825639449)) (node (lf 1892515) (lf 108864469516324) (lf 1892515) (lf 1892515)) (node (lf 3293443) (lf 1098981672567603212) (lf 3293443) (lf 3293443))) (node (node (lf 10537361547) (lf 1080977171206242382) (lf 10537361547) (lf 10537361547)) (node (lf 56630687948871) (lf 9150548929844295155764) (lf 56630687948871) (lf 56630687948871)) (node (lf 16846250155) (lf 127550328922168) (lf 16846250155) (lf 16846250155)) (node (lf 3408193) (lf 909808495837659156) (lf 3408193) (lf 3408193)))) (node (node (node (lf 2483200005) (lf 3424633) (lf 108862791794726) (lf 2483200005)) (node (lf 10847144907794593103878) (lf 1080976068271767568) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 16040714443) (lf 8265105227498765598796) (lf 16040714443) (lf 16040714443)) (node (lf 8121147507) (lf 7453115184498247565320) (lf 8121147507) (lf 8121147507))) (node (node (lf 112710479093893) (lf 1080947480969109528) (lf 945863679390810168) (lf 112710479093893)) (node (lf 6863008549520194945170) (lf 8855355973274968883224) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1126021967331868874) (lf 122604942032908) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 140754468896956) (lf 81373255860236) (lf 140754468896956) (lf 140754468896956))) (node (node (lf 99516339626117) (lf 1008906383028650038) (lf 14093746258) (lf 99516339626117)) (node (lf 138001260109979) (lf 9150666010240467468316) (lf 138001260109979) (lf 138001260109979)) (node (lf 7852564517) (lf 134153237332004) (lf 7852564517) (lf 7852564517)) (node (lf 3293461) (lf 9395994636) (lf 3293461) (lf 3293461))) (node (node (lf 103914386186381) (lf 1135026965952036954) (lf 103914386186381) (lf 103914386186381)) (node (lf 8486466154191170060422) (lf 8265042165009354391606) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7449960527) (lf 1004413780731969604) (lf 7449960527) (lf 7449960527)) (node (lf 3293511) (lf 882798990016725028) (lf 3293511) (lf 3293511)))) (node (node (node (lf 11208302727) (lf 10939293712) (lf 1044928579018096682) (lf 11208302727)) (node (lf 90068884532267569981440010) (lf 1135043453861691408) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 131955221430472) (lf 8855401038958056620110) (lf 131955221430472) (lf 131955221430472)) (node (lf 66528306077753) (lf 891787497707962376) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 13892706443) (lf 927848736091652124) (lf 7248511032) (lf 13892706443)) (node (lf 103915996995733) (lf 9150566928849641881624) (lf 103915996995733) (lf 103915996995733)) (node (lf 12839366271999406604316) (lf 105012756447244) (lf 12839366271999406604316) (lf 12839366271999406604316)) (node (lf 2056431) (lf 846767998806310924) (lf 2056431) (lf 2056431))) (node (node (lf 12282159251) (lf 981894675969933347) (lf 12282159251) (lf 12282159251)) (node (lf 1564859) (lf 9150503890549486485550) (lf 1564859) (lf 1564859)) (node (lf 16577781959) (lf 12819185706) (lf 16577781959) (lf 16577781959)) (node (lf 3326245) (lf 909808493555646484) (lf 3326245) (lf 3326245))) (node (node (lf 221199) (lf 837753097467133968) (lf 221199) (lf 221199)) (node (lf 13490495625) (lf 8265042167208377647162) (lf 13490495625) (lf 13490495625)) (node (lf 13577380161132323242088) (lf 108858027245638) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3539279) (lf 458788) (lf 3539279) (lf 3539279))))) (node (node (node (node (lf 548869) (lf 3490145) (lf 108858899480612) (lf 548869)) (node (lf 2214830105) (lf 819754091852234768) (lf 2214830105) (lf 2214830105)) (node (lf 8634058123378647646346) (lf 9150503904843137646664) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16846315731) (lf 122609640243282) (lf 16846315731) (lf 16846315731))) (node (node (lf 13490135177) (lf 119857706909712) (lf 93465736871978) (lf 13490135177)) (node (lf 1360147563759845390) (lf 8855247886883911794712) (lf 1360147563759845390) (lf 1360147563759845390)) (node (lf 16443400341) (lf 9298240000213807661152) (lf 16443400341) (lf 16443400341)) (node (lf 8255332411) (lf 74772965163016) (lf 8255332411) (lf 8255332411))) (node (node (lf 12013707411) (lf 1008913530592428078) (lf 108864805060676) (lf 12013707411)) (node (lf 135801968320663) (lf 8043600157037493141532) (lf 135801968320663) (lf 135801968320663)) (node (lf 942183) (lf 81371108990996) (lf 942183) (lf 942183)) (node (lf 17249050873) (lf 103363488710668) (lf 17249050873) (lf 17249050873))) (node (node (lf 720660063086346376) (lf 981896882039767116) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 97926681079912863791333380) (lf 8043699249423435006004) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 136905372803273) (lf 1044940128856637490) (lf 136905372803273) (lf 136905372803273)) (node (lf 3195187) (lf 81371108671508) (lf 3195187) (lf 3195187)))) (node (node (node (lf 1597579) (lf 3375473) (lf 846770199574429734) (lf 1597579)) (node (lf 319523) (lf 1135009369000722448) (lf 319523) (lf 319523)) (node (lf 13758980293) (lf 9150593976835685220424) (lf 13758980293) (lf 13758980293)) (node (lf 139104933028069) (lf 7248535644) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1155085) (lf 918823944382414872) (lf 11946131506) (lf 1155085)) (node (lf 32439284424723) (lf 7527172385566955733016) (lf 32439284424723) (lf 32439284424723)) (node (lf 135804116066455) (lf 12818907144) (lf 135804116066455) (lf 135804116066455)) (node (lf 68727329366109) (lf 909801898767892488) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 86321931657363) (lf 1008913530995081268) (lf 13288308806) (lf 86321931657363)) (node (lf 1531963) (lf 8855355975473992138780) (lf 1531963) (lf 1531963)) (node (lf 1990851) (lf 115461539381284) (lf 1990851) (lf 1990851)) (node (lf 3211529) (lf 882782498953134092) (lf 3211529) (lf 3211529))) (node (node (lf 14698111123) (lf 981902379597906006) (lf 14698111123) (lf 14698111123)) (node (lf 98531217821732469624815622) (lf 9150566944242804670516) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 68726792478797) (lf 107764756766788) (lf 68726792478797) (lf 68726792478797)) (node (lf 3522881) (lf 9932996628) (lf 3522881) (lf 3522881)))) (node (node (node (lf 10000343173) (lf 3187075) (lf 945847188461338662) (lf 10000343173)) (node (lf 15503581351) (lf 981897974504865808) (lf 15503581351) (lf 15503581351)) (node (lf 8781650092016033906830) (lf 8265123241897275113548) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7986667575) (lf 8559919828922833928200) (lf 7986667575) (lf 7986667575))) (node (node (lf 112160656171146) (lf 1135014318682636312) (lf 107759387836472) (lf 112160656171146)) (node (lf 8929061901273685835922) (lf 8043708241229526974488) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 9224371956382669815962) (lf 1004396184787566604) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1007727) (lf 765688905285795852) (lf 1007727) (lf 1007727))) (node (node (lf 6641530511650192507012) (lf 1135007172595253302) (lf 16375513180) (lf 6641530511650192507012)) (node (lf 9224227824150620029082) (lf 8855247898978539700270) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 16443547845) (lf 11140849702) (lf 16443547845) (lf 16443547845)) (node (lf 3490073) (lf 1044912086343974924) (lf 3490073) (lf 3490073))) (node (node (lf 103914386137229) (lf 1117015865977405536) (lf 103914386137229) (lf 103914386137229)) (node (lf 40136939708425) (lf 8043699250522946633782) (lf 40136939708425) (lf 40136939708425)) (node (lf 16175194343) (lf 107758515617860) (lf 16175194343) (lf 16175194343)) (node (lf 3162443) (lf 93464662720548) (lf 3162443) (lf 3162443)))) (node (node (node (lf 11208417415) (lf 89620666875920) (lf 891816091721449514) (lf 11208417415)) (node (lf 129205167022219) (lf 7600761203478323494936) (lf 129205167022219) (lf 129205167022219)) (node (lf 1728595) (lf 9150566958536455831630) (lf 1728595) (lf 1728595)) (node (lf 13872528070710259515448) (lf 1098953083654012936) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 927837190347636870) (lf 1008895937198424092) (lf 909834889485434948) (lf 927837190347636870)) (node (lf 103366241173652) (lf 9298167903037351002136) (lf 103366241173652) (lf 103366241173652)) (node (lf 778327) (lf 76973062479884) (lf 778327) (lf 778327)) (node (lf 2023647) (lf 747674511205515276) (lf 2023647) (lf 2023647))) (node (node (lf 14429905047) (lf 1008916278633300040) (lf 14429905047) (lf 14429905047)) (node (lf 21475885112) (lf 9298167915131978907694) (lf 21475885112) (lf 21475885112)) (node (lf 1908841) (lf 93464864456746) (lf 1908841) (lf 1908841)) (node (lf 3260711) (lf 81371108507668) (lf 3260711) (lf 3260711))) (node (node (lf 10551960966120767406094) (lf 963853888912556048) (lf 10551960966120767406094) (lf 10551960966120767406094)) (node (lf 50033081294923) (lf 8043699252721969889338) (lf 50033081294923) (lf 50033081294923)) (node (lf 1657395039200706664) (lf 945866978798223434) (lf 1657395039200706664) (lf 1657395039200706664)) (node (lf 3277139) (lf 134148203675684) (lf 3277139) (lf 3277139))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195235) (lf 111057922768932) (lf 77978150488493595035746308)) (node (lf 2214797329) (lf 963869282075574288) (lf 2214797329) (lf 2214797329)) (node (lf 59928551710789) (lf 8265069196502723313736) (lf 59928551710789) (lf 59928551710789)) (node (lf 2007157) (lf 1826908) (lf 2007157) (lf 2007157))) (node (node (lf 5033271307) (lf 131952334995472) (lf 103366038847538) (lf 5033271307)) (node (lf 16040452267) (lf 7527091320773662916632) (lf 16040452267) (lf 16040452267)) (node (lf 16376283284) (lf 860264503768612872) (lf 16376283284) (lf 16376283284)) (node (lf 16980599003) (lf 882808890184990728) (lf 16980599003) (lf 16980599003))) (node (node (lf 12013756563) (lf 837768497676632116) (lf 909834884116725828) (lf 12013756563)) (node (lf 1107989974220062870) (lf 7527172387765978988572) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1892581) (lf 105014769303588) (lf 1892581) (lf 1892581)) (node (lf 17249018081) (lf 1044912086343680012) (lf 17249018081) (lf 17249018081))) (node (node (lf 87971199090824) (lf 1080976073842098252) (lf 87971199090824) (lf 87971199090824)) (node (lf 112713432342661) (lf 9298077846437966217268) (lf 112713432342661) (lf 112713432342661)) (node (lf 9150666052579048063176) (lf 122608700391480) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3359031) (lf 107762072190996) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1089541) (lf 3482023) (lf 11140530214) (lf 1089541)) (node (lf 1400995) (lf 1008916274136809488) (lf 1400995) (lf 1400995)) (node (lf 112713499443340) (lf 9298276015816687157320) (lf 112713499443340) (lf 112713499443340)) (node (lf 136905641205941) (lf 5460866824533992112136) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 15944059559941) (lf 927848735823216664) (lf 1044932977333436466) (lf 15944059559941)) (node (lf 92487031319405306755432466) (lf 8265042148516679974936) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1108007568553853078) (lf 1044940126038065160) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 14020102025498824900700) (lf 9127690248) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 10537312403) (lf 1116991671687995444) (lf 1044943972449714246) (lf 10537312403)) (node (lf 1414197357163397146) (lf 8043708243428550230044) (lf 1414197357163397146) (lf 1414197357163397146)) (node (lf 7315726437) (lf 1826852) (lf 7315726437) (lf 7315726437)) (node (lf 3408145) (lf 108861046964236) (lf 3408145) (lf 3408145))) (node (node (lf 8043618171440365453450) (lf 1117010368419266646) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 127008023060679) (lf 9298167918430513791028) (lf 127008023060679) (lf 127008023060679)) (node (lf 7584194637) (lf 122609640898642) (lf 7584194637) (lf 7584194637)) (node (lf 3227973) (lf 765703198936973348) (lf 3227973) (lf 3227973)))) (node (node (node (lf 13221666949) (lf 3473789) (lf 801734195918815274) (lf 13221666949)) (node (lf 8486322024707295297670) (lf 981902372551442448) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 15101190345) (lf 8855446073854818779212) (lf 15101190345) (lf 15101190345)) (node (lf 16712130743) (lf 666607515399782408) (lf 16712130743) (lf 16712130743))) (node (node (lf 1140973579) (lf 878300893853155356) (lf 111056849027128) (lf 1140973579)) (node (lf 64325255864371) (lf 9298086838244058185752) (lf 64325255864371) (lf 64325255864371)) (node (lf 68725718605901) (lf 891817738975625228) (lf 68725718605901) (lf 68725718605901)) (node (lf 909407) (lf 909804095509135372) (lf 909407) (lf 909407))) (node (node (lf 3691192343) (lf 1008908582051905594) (lf 127550597431388) (lf 3691192343)) (node (lf 139100906021045) (lf 7527172397661583638574) (lf 139100906021045) (lf 139100906021045)) (node (lf 7047274535) (lf 801734198536060970) (lf 7047274535) (lf 7047274535)) (node (lf 3522845) (lf 1098955282677858316) (lf 3522845) (lf 3522845))) (node (node (lf 846764701413228684) (lf 1135039058432458864) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 1477237857281687560) (lf 8265069186607118663734) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 16040943791) (lf 122608700719172) (lf 16040943791) (lf 16040943791)) (node (lf 3293515) (lf 97860293378084) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1122313) (lf 98966985670672) (lf 103365502402602) (lf 1122313)) (node (lf 1053944578863022218) (lf 6641611576436974796824) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 12470512453668972421186) (lf 9298167932724164952142) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 1153058410315284712) (lf 846770197561163784) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 1224988445433233416) (lf 1116982328255512604) (lf 13289095238) (lf 1224988445433233416)) (node (lf 1499191) (lf 7379481341585722294300) (lf 1499191) (lf 1499191)) (node (lf 1827031) (lf 122605478903828) (lf 1827031) (lf 1827031)) (node (lf 9445859000902036996286) (lf 7305676342096147333132) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 31337759301653) (lf 1080973869248479299) (lf 31337759301653) (lf 31337759301653)) (node (lf 1597507) (lf 8855256909476329340980) (lf 1597507) (lf 1597507)) (node (lf 66528037642313) (lf 1098983323848310826) (lf 66528037642313) (lf 66528037642313)) (node (lf 3244331) (lf 93468420816916) (lf 3244331) (lf 3244331))) (node (node (lf 1564833) (lf 1116976278524854288) (lf 1564833) (lf 1564833)) (node (lf 99740291233316286277107722) (lf 9298077849736501100602) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 1990771) (lf 111057050501194) (lf 1990771) (lf 1990771)) (node (lf 3490135) (lf 12617220132) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 1335429) (lf 3342691) (lf 884772) (lf 1335429)) (node (lf 6509830161) (lf 1116991671687872528) (lf 6509830161) (lf 6509830161)) (node (lf 59928551710733) (lf 8043744296414825070664) (lf 59928551710733) (lf 59928551710733)) (node (lf 13724918087124272316468) (lf 1564780) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 11476770955) (lf 138551552344080) (lf 97863783088178) (lf 11476770955)) (node (lf 96218744414351) (lf 8264961083723387158552) (lf 96218744414351) (lf 96218744414351)) (node (lf 12618104422856248672326) (lf 765686709819359240) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 16846250203) (lf 103363220701192) (lf 16846250203) (lf 16846250203))) (node (node (lf 1220629) (lf 918833290969448500) (lf 13154222148) (lf 1220629)) (node (lf 66524279136309) (lf 8265042150715703230492) (lf 66524279136309) (lf 66524279136309)) (node (lf 1876131) (lf 122607492284452) (lf 1876131) (lf 1876131)) (node (lf 3187075) (lf 12617613324) (lf 3187075) (lf 3187075))) (node (node (lf 3959644179) (lf 981897979403911246) (lf 3959644179) (lf 3959644179)) (node (lf 13758931077) (lf 8855364995867386429492) (lf 13758931077) (lf 13758931077)) (node (lf 7181262891) (lf 1564728) (lf 7181262891) (lf 7181262891)) (node (lf 3473723) (lf 108861583835156) (lf 3473723) (lf 3473723)))) (node (node (node (lf 4630585349) (lf 3277173) (lf 103365233967142) (lf 4630585349)) (node (lf 10773348927598900822020) (lf 927853678659469328) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 12322848423038629232654) (lf 8855365009061525962828) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 16980549813) (lf 630578718380752904) (lf 16980549813) (lf 16980549813))) (node (node (lf 5167521805) (lf 981891931351760920) (lf 12617351224) (lf 5167521805)) (node (lf 102816485367955) (lf 7600977376260437671960) (lf 102816485367955) (lf 102816485367955)) (node (lf 67626072629275) (lf 860268902083624972) (lf 67626072629275) (lf 67626072629275)) (node (lf 1153060609606975676) (lf 666609713080860684) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 10537345173) (lf 918834390481076278) (lf 134153975529546) (lf 10537345173)) (node (lf 103916399583387) (lf 9150566931048665137180) (lf 103916399583387) (lf 103916399583387)) (node (lf 7852630117) (lf 127556167467044) (lf 7852630117) (lf 7852630117)) (node (lf 3522833) (lf 909804096717406220) (lf 3522833) (lf 3522833))) (node (node (lf 10478164982626875818004) (lf 1080983768276009050) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 127007486173319) (lf 7379535399074901999670) (lf 127007486173319) (lf 127007486173319)) (node (lf 7584211051) (lf 127556168155240) (lf 7584211051) (lf 7584211051)) (node (lf 3162439) (lf 91266713174052) (lf 3162439) (lf 3162439)))) (node (node (node (lf 4764803079) (lf 3383707) (lf 801734199408476202) (lf 4764803079)) (node (lf 1908873) (lf 1135026961187029008) (lf 1908873) (lf 1908873)) (node (lf 16174915785) (lf 9298239989218691383372) (lf 16174915785) (lf 16174915785)) (node (lf 16577781943) (lf 765686706262540296) (lf 16577781943) (lf 16577781943))) (node (node (lf 3154239499) (lf 918823944650850332) (lf 753720) (lf 3154239499)) (node (lf 31339638464533) (lf 9150548914451132366872) (lf 31339638464533) (lf 31339638464533)) (node (lf 53332555702301) (lf 1004418175020449804) (lf 53332555702301) (lf 53332555702301)) (node (lf 2105583) (lf 1044912086343516172) (lf 2105583) (lf 2105583))) (node (node (lf 10268893331) (lf 918844286085726280) (lf 10268893331) (lf 10268893331)) (node (lf 138551150198964) (lf 8855337970971087274030) (lf 138551150198964) (lf 138551150198964)) (node (lf 15638257863) (lf 891817740988891178) (lf 15638257863) (lf 15638257863)) (node (lf 3178789) (lf 81367618846740) (lf 3178789) (lf 3178789))) (node (node (lf 270359) (lf 702645106632753168) (lf 270359) (lf 270359)) (node (lf 110514274869385) (lf 9150593966940080570422) (lf 110514274869385) (lf 110514274869385)) (node (lf 8855513644349823500462) (lf 945864786217418822) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3359055) (lf 97863783039012) (lf 3359055) (lf 3359055)))) (node (node (node (lf 40133315338245) (lf 102265520603152) (lf 8560172049193664806954) (lf 40133315338245)) (node (lf 7315218445) (lf 8043564126041450856472) (lf 7315218445) (lf 7315218445)) (node (lf 14698602707) (lf 9298140915524447191126) (lf 14698602707) (lf 14698602707)) (node (lf 140754200477928) (lf 8560054936911655288840) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 1204243) (lf 878300895061114926) (lf 14094401618) (lf 1204243)) (node (lf 30239992635415) (lf 7379508363183486566428) (lf 30239992635415) (lf 30239992635415)) (node (lf 12987084341976450695200) (lf 909808494965243924) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 8658067553) (lf 8560054939110678544396) (lf 8658067553) (lf 8658067553))) (node (node (lf 10330320810210796666888) (lf 1135017070347386952) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 680003) (lf 7527172400960118521908) (lf 680003) (lf 680003)) (node (lf 136905372803303) (lf 1004410480989077554) (lf 136905372803303) (lf 136905372803303)) (node (lf 3457325) (lf 7231925398996240449556) (lf 3457325) (lf 3457325))) (node (node (lf 1564827) (lf 918820090991050768) (lf 1564827) (lf 1564827)) (node (lf 113813212455051) (lf 9298167921729048674362) (lf 113813212455051) (lf 113813212455051)) (node (lf 8255332403) (lf 122609103372362) (lf 8255332403) (lf 8255332403)) (node (lf 3178845) (lf 891820483057057828) (lf 3178845) (lf 3178845)))))) (node (node (node (node (node (lf 90117) (lf 3408225) (lf 1098986069003108388) (lf 90117)) (node (lf 1826959) (lf 981880382318559248) (lf 1826959) (lf 1826959)) (node (lf 8634058124478226456770) (lf 8043699260418551283784) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 16443662515) (lf 1044950569250971730) (lf 16443662515) (lf 16443662515))) (node (node (lf 13490004103) (lf 113260637044752) (lf 127554758180906) (lf 13490004103)) (node (lf 1433647) (lf 7527082313574408159256) (lf 1433647) (lf 1433647)) (node (lf 8929206034056095482002) (lf 9298167939321234718810) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8389615707) (lf 882780298319167496) (lf 8389615707) (lf 8389615707))) (node (node (lf 5570453523) (lf 918841538044854318) (lf 12617351260) (lf 5570453523)) (node (lf 100617327796375) (lf 9150395794262824747036) (lf 100617327796375) (lf 100617327796375)) (node (lf 876645) (lf 14966489108) (lf 876645) (lf 876645)) (node (lf 8657969249) (lf 7305712370893166362636) (lf 8657969249) (lf 8657969249))) (node (node (lf 84122774184073) (lf 963882481382768716) (lf 84122774184073) (lf 84122774184073)) (node (lf 1613893) (lf 9298059832039456702516) (lf 1613893) (lf 1613893)) (node (lf 136904835899593) (lf 12819251250) (lf 136904835899593) (lf 136904835899593)) (node (lf 3506479) (lf 103364025581588) (lf 3506479) (lf 3506479)))) (node (node (node (lf 1597575) (lf 3342697) (lf 134148204101668) (lf 1597575)) (node (lf 123156108116120) (lf 1135007169977434128) (lf 123156108116120) (lf 123156108116120)) (node (lf 12249124496039062568972) (lf 8855419050058031251528) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 16980549875) (lf 16376389748) (lf 16980549875) (lf 16980549875))) (node (node (lf 13624369291) (lf 900803493189935128) (lf 108863597101106) (lf 13624369291)) (node (lf 1466419) (lf 7600896311467144855576) (lf 1466419) (lf 1466419)) (node (lf 135804116164807) (lf 891787499385962504) (lf 135804116164807) (lf 135804116164807)) (node (lf 68727732084845) (lf 108860778528776) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 10182836929063844724740) (lf 981883685752750132) (lf 111063962566726) (lf 10182836929063844724740)) (node (lf 8120639541) (lf 7896125283639350624284) (lf 8120639541) (lf 8120639541)) (node (lf 1990891) (lf 111063492804644) (lf 1990891) (lf 1990891)) (node (lf 3318163) (lf 7305793435686459179020) (lf 3318163) (lf 3318163))) (node (node (lf 12550643867) (lf 1117005970372755534) (lf 12550643867) (lf 12550643867)) (node (lf 98531217821735768226848834) (lf 9298122882434240004148) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 15772246187) (lf 12818677816) (lf 15772246187) (lf 15772246187)) (node (lf 3440961) (lf 115458653700116) (lf 3440961) (lf 3440961)))) (node (node (node (lf 4630683653) (lf 3449251) (lf 891803992932794406) (lf 4630683653)) (node (lf 10847144912192639614982) (lf 1117004865827602448) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 13893197967) (lf 8855401037858544992332) (lf 13893197967) (lf 13893197967)) (node (lf 8121147479) (lf 7748263089678137262088) (lf 8121147479) (lf 8121147479))) (node (node (lf 85771370446980) (lf 1080971123154092056) (lf 13153894456) (lf 85771370446980)) (node (lf 8929061901273753084066) (lf 9150503878454858579992) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 999919527894007962) (lf 860278797688422412) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 1056891) (lf 8559955859918876213260) (lf 1056891) (lf 1056891))) (node (node (lf 10537312389) (lf 1008913531129298998) (lf 134154512400466) (lf 10537312389)) (node (lf 138001260044443) (lf 9298275991627431346204) (lf 138001260044443) (lf 138001260044443)) (node (lf 6778560549) (lf 134155384815652) (lf 6778560549) (lf 6778560549)) (node (lf 3326229) (lf 127552744914956) (lf 3326229) (lf 3326229))) (node (node (lf 88521223348365) (lf 1080987066810892384) (lf 88521223348365) (lf 88521223348365)) (node (lf 8486466157489704943750) (lf 8855337975369133785142) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7449927759) (lf 13154902084) (lf 7449927759) (lf 7449927759)) (node (lf 3342663) (lf 891806189405683748) (lf 3342663) (lf 3342663)))) (node (node (node (lf 13355786375) (lf 123156241842243) (lf 93465736577066) (lf 13355786375)) (node (lf 102816082649227) (lf 6641530511643681980440) (lf 102816082649227) (lf 102816082649227)) (node (lf 131956429406412) (lf 9150548944137946316878) (lf 131956429406412) (lf 131956429406412)) (node (lf 70926621024313) (lf 9127100424) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 11745222791) (lf 963877533110681628) (lf 127550597431352) (lf 11745222791)) (node (lf 134702859460787) (lf 9298140881439586730008) (lf 134702859460787) (lf 134702859460787)) (node (lf 1826911) (lf 76972190040076) (lf 1826911) (lf 1826911)) (node (lf 2056415) (lf 7231871351402665394188) (lf 2056415) (lf 2056415))) (node (node (lf 14429642899) (lf 981894675969933379) (lf 14429642899) (lf 14429642899)) (node (lf 1564855) (lf 8265069182209072152622) (lf 1564855) (lf 1564855)) (node (lf 16577781927) (lf 11409285162) (lf 16577781927) (lf 16577781927)) (node (lf 3162407) (lf 9932406804) (lf 3162407) (lf 3162407))) (node (node (lf 188431) (lf 900803493189845008) (lf 188431) (lf 188431)) (node (lf 15638012041) (lf 8855337977568157040698) (lf 15638012041) (lf 15638012041)) (node (lf 1657386792662171752) (lf 1044943978019749958) (lf 1657386792662171752) (lf 1657386792662171752)) (node (lf 3162451) (lf 6174474276) (lf 3162451) (lf 3162451))))) (node (node (node (node (lf 155655) (lf 3514795) (lf 1098987168514752548) (lf 155655)) (node (lf 2214830097) (lf 900818886352863248) (lf 2214830097) (lf 2214830097)) (node (lf 8634058124478159274122) (lf 9298077857433082495048) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16846315699) (lf 1099000918718709842) (lf 16846315699) (lf 16846315699))) (node (node (lf 900803497552822404) (lf 119859854393360) (lf 1044928579286925354) (lf 900803497552822404)) (node (lf 11142328842320922066958) (lf 9150395792063801491480) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 16443285653) (lf 9298276029010826690656) (lf 16443285653) (lf 16443285653)) (node (lf 8255135803) (lf 1044909887320424456) (lf 8255135803) (lf 8255135803))) (node (node (lf 14161191059) (lf 1116999921649516590) (lf 891820485607211076) (lf 14161191059)) (node (lf 855784546461073558) (lf 8264961085922410414108) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 942187) (lf 122605479493652) (lf 942187) (lf 942187)) (node (lf 17249050865) (lf 882782497342423052) (lf 17249050865) (lf 17249050865))) (node (node (lf 87971199107220) (lf 1008918477656555596) (lf 87971199107220) (lf 87971199107220)) (node (lf 11953940559313576148996) (lf 8265060178308352278580) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16712081641) (lf 105015306715186) (lf 16712081641) (lf 16712081641)) (node (lf 3277107) (lf 12617678868) (lf 3277107) (lf 3277107)))) (node (node (node (lf 1335443) (lf 3408241) (lf 93469628776486) (lf 1335443)) (node (lf 352291) (lf 918844280247222288) (lf 352291) (lf 352291)) (node (lf 13758980237) (lf 9298167929425630068808) (lf 13758980237) (lf 13758980237)) (node (lf 16980582645) (lf 127556167499880) (lf 16980582645) (lf 16980582645))) (node (node (lf 15944059559947) (lf 918841536568459288) (lf 127555295051826) (lf 15944059559947)) (node (lf 63225878437907) (lf 7600959361861928157208) (lf 63225878437907) (lf 63225878437907)) (node (lf 1108007568553951430) (lf 9127583752) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 14020102025499227619436) (lf 115457848393736) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 99516071190675) (lf 1080962877555081268) (lf 127556637229126) (lf 99516071190675)) (node (lf 1414162721943142426) (lf 9150503880653881835548) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1990819) (lf 122609640030244) (lf 1990819) (lf 1990819)) (node (lf 3293449) (lf 8560172032700990390284) (lf 3293449) (lf 3293449))) (node (node (lf 12550627467) (lf 1008923975214694486) (lf 12550627467) (lf 12550627467)) (node (lf 98531217821735768159698950) (lf 9298140896832749518900) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 68727060930661) (lf 108864470483014) (lf 68727060930661) (lf 68727060930661)) (node (lf 3547567) (lf 134150351650836) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13221568645) (lf 3219847) (lf 11140825126) (lf 13221568645)) (node (lf 12282290311) (lf 1008919572671741968) (lf 12282290311) (lf 12282290311)) (node (lf 13893214409) (lf 8855419052257054507084) (lf 13893214409) (lf 13893214409)) (node (lf 16712130803) (lf 630578721870413832) (lf 16712130803) (lf 16712130803))) (node (node (lf 918820095354028164) (lf 783715955829489692) (lf 13288128568) (lf 918820095354028164)) (node (lf 1482805) (lf 8265069170114444247064) (lf 1482805) (lf 1482805)) (node (lf 53332555817037) (lf 860285394758287372) (lf 53332555817037) (lf 53332555817037)) (node (lf 1007711) (lf 76969572335628) (lf 1007711) (lf 1007711))) (node (node (lf 1237015) (lf 1135014320695902262) (lf 15570141288) (lf 1237015)) (node (lf 9224227824150619963546) (lf 9150395804158429397038) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 134155989721284) (lf 14966636582) (lf 134155989721284) (lf 134155989721284)) (node (lf 3391773) (lf 76973062455308) (lf 3391773) (lf 3391773))) (node (node (lf 6936696433977169445004) (lf 1135030262339436640) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 57729259986953) (lf 8265060179407863906358) (lf 57729259986953) (lf 57729259986953)) (node (lf 16175194319) (lf 1044942878508122180) (lf 16175194319) (lf 16175194319)) (node (lf 3195211) (lf 1044928579017981988) (lf 3195211) (lf 3195211)))) (node (node (node (lf 13355901063) (lf 107212852920336) (lf 12617859114) (lf 13355901063)) (node (lf 837765199679471754) (lf 8043483061248158040088) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 63228026216531) (lf 9298140911126400680014) (lf 63228026216531) (lf 63228026216531)) (node (lf 13872528070710259417144) (lf 91268592222216) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 9346855575561) (lf 1008913529384468508) (lf 13154877508) (lf 9346855575561)) (node (lf 134153036538034) (lf 9150666008041444212760) (lf 134153036538034) (lf 134153036538034)) (node (lf 778319) (lf 122604942622732) (lf 778319) (lf 778319)) (node (lf 2023615) (lf 6567806579146423091212) (lf 2023615) (lf 2023615))) (node (node (lf 7896026202252887867526) (lf 1008916274136809539) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 175930450837536) (lf 7379517383576880857140) (lf 175930450837536) (lf 175930450837536)) (node (lf 66528037642343) (lf 1044940128319766570) (lf 66528037642343) (lf 66528037642343)) (node (lf 3309863) (lf 747678908178284564) (lf 3309863) (lf 3309863))) (node (node (lf 1319067) (lf 981868287690473488) (lf 1319067) (lf 1319067)) (node (lf 99740291233317385855918146) (lf 8265060181606887161914) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 1974511) (lf 13557555274) (lf 1974511) (lf 1974511)) (node (lf 3342675) (lf 107764756545572) (lf 3342675) (lf 3342675))))) (node (node (node (node (lf 1106053) (lf 3228003) (lf 14093533220) (lf 1106053)) (node (lf 270361) (lf 981883680853491728) (lf 270361) (lf 270361)) (node (lf 42336231399437) (lf 8855365006862502707272) (lf 42336231399437) (lf 42336231399437)) (node (lf 68727597867123) (lf 15570821224) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 5033517067) (lf 136350381572112) (lf 882803388063350834) (lf 5033517067)) (node (lf 11745419407) (lf 7600878297068635340824) (lf 11745419407) (lf 11745419407)) (node (lf 134154513055892) (lf 666607518017028104) (lf 134154513055892) (lf 134154513055892)) (node (lf 16980598971) (lf 891816089439748104) (lf 16980598971) (lf 16980598971))) (node (node (lf 14161240211) (lf 900818886352863267) (lf 115461874925636) (lf 14161240211)) (node (lf 9076653868811560468630) (lf 7600959364060951412764) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1925349) (lf 93464864047140) (lf 1925349) (lf 1925349)) (node (lf 17248952545) (lf 76973062160396) (lf 17248952545) (lf 17248952545))) (node (node (lf 1269787) (lf 1117004868713644108) (lf 1269787) (lf 1269787)) (node (lf 15369576645) (lf 7896134304032744914996) (lf 15369576645) (lf 15369576645)) (node (lf 1925227) (lf 111057050353720) (lf 1925227) (lf 1925227)) (node (lf 3424567) (lf 882786896999645204) (lf 3424567) (lf 3424567)))) (node (node (node (lf 872488965) (lf 3506545) (lf 91266713321510) (lf 872488965)) (node (lf 1466531) (lf 1080973869248479248) (lf 1466531) (lf 1466531)) (node (lf 1695823) (lf 7896134317226884448332) (lf 1695823) (lf 1695823)) (node (lf 16712114357) (lf 630578717038575624) (lf 16712114357) (lf 16712114357))) (node (node (lf 1140957189) (lf 963853888912646168) (lf 107764756545592) (lf 1140957189)) (node (lf 102816619602099) (lf 8855337958876459368472) (lf 102816619602099) (lf 102816619602099)) (node (lf 9076798001593970114710) (lf 1044909887320743944) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 139105067245757) (lf 134149546344456) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 12147925139) (lf 1135006073083625524) (lf 13556744266) (lf 12147925139)) (node (lf 103916399648939) (lf 8265069172313467502620) (lf 103916399648939) (lf 103916399648939)) (node (lf 7852597349) (lf 12818546724) (lf 7852597349) (lf 7852597349)) (node (lf 3440913) (lf 8560181039900245147660) (lf 3440913) (lf 3440913))) (node (node (lf 1286173) (lf 1135024766928781398) (lf 1286173) (lf 1286173)) (node (lf 118210990497927) (lf 9150666023434607001652) (lf 118210990497927) (lf 118210990497927)) (node (lf 8389501005) (lf 1540191) (lf 8389501005) (lf 8389501005)) (node (lf 3260741) (lf 103365233393700) (lf 3260741) (lf 3260741)))) (node (node (node (lf 882786900221427845) (lf 3506557) (lf 846774597889441834) (lf 882786900221427845)) (node (lf 1368201) (lf 1008923970718318608) (lf 1368201) (lf 1368201)) (node (lf 16174932169) (lf 9150593979034708475980) (lf 16174932169) (lf 16174932169)) (node (lf 16577880279) (lf 7231790284410349322248) (lf 16577880279) (lf 16577880279))) (node (node (lf 1140973575) (lf 837759151358033948) (lf 111057922768952) (lf 1140973575)) (node (lf 29140480991253) (lf 8043744270026546003992) (lf 29140480991253) (lf 29140480991253)) (node (lf 51133398229021) (lf 909832137485139980) (lf 51133398229021) (lf 51133398229021)) (node (lf 14093889000144529899614) (lf 945832893064970252) (lf 14093889000144529899614) (lf 14093889000144529899614))) (node (node (lf 5838675991) (lf 1008913531397734458) (lf 5838675991) (lf 5838675991)) (node (lf 139100906021021) (lf 7600959373956556062766) (lf 139100906021021) (lf 139100906021021)) (node (lf 6912794663) (lf 105014769418282) (lf 6912794663) (lf 6912794663)) (node (lf 3359007) (lf 747678904554389524) (lf 3359007) (lf 3359007))) (node (node (lf 846763051944411276) (lf 1135039060579942512) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1477237857281671176) (lf 9150512902146787754038) (lf 1477237857281671176) (lf 1477237857281671176)) (node (lf 16040911055) (lf 1098986074036666436) (lf 16040911055) (lf 16040911055)) (node (lf 3342667) (lf 103366038798372) (lf 3342667) (lf 3342667)))) (node (node (node (lf 13745036271623) (lf 107214463729680) (lf 1098981674580869162) (lf 13745036271623)) (node (lf 8633913991695749628042) (lf 6715398552731947221016) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 12470404365078690807826) (lf 9150666037728258162766) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 1153058410315284712) (lf 7231889363602151653384) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 1224996691971784716) (lf 1116999920441557020) (lf 1044943977818423366) (lf 1224996691971784716)) (node (lf 31339772796967) (lf 7527055294175667142684) (lf 31339772796967) (lf 31339772796967)) (node (lf 1827023) (lf 860280997248581652) (lf 1827023) (lf 1827023)) (node (lf 2105473) (lf 7453250294686092181516) (lf 2105473) (lf 2105473))) (node (node (lf 31338296188949) (lf 1080973874818842696) (lf 31338296188949) (lf 31338296188949)) (node (lf 565315) (lf 9150404814656219037748) (lf 565315) (lf 565315)) (node (lf 13282196226605860044900) (lf 105015306289202) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3326251) (lf 8560054943508725055508) (lf 3326251) (lf 3326251))) (node (node (lf 1826977) (lf 1134990677302771728) (lf 1826977) (lf 1826977)) (node (lf 99740291233317385788735498) (lf 8265069188806141919290) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7852679251) (lf 1044946177043005514) (lf 7852679251) (lf 7852679251)) (node (lf 3359067) (lf 127555966140452) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1597573) (lf 3178857) (lf 16375513124) (lf 1597573)) (node (lf 794657) (lf 1135006070465789968) (lf 794657) (lf 794657)) (node (lf 59929625468997) (lf 8265105225299742343240) (lf 59929625468997) (lf 59929625468997)) (node (lf 13724936101522781798452) (lf 884831) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 13624254603) (lf 878287699444989976) (lf 1098981675117740082) (lf 13624254603)) (node (lf 131403384971431) (lf 8855256894083166552088) (lf 131403384971431) (lf 131403384971431)) (node (lf 12617996332616565440534) (lf 860285394489851912) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 16846250171) (lf 7453367386077380771848) (lf 16846250171) (lf 16846250171))) (node (node (lf 15944596496403) (lf 918841538447507508) (lf 134153572876356) (lf 15944596496403)) (node (lf 3825655833) (lf 8855337961075482624028) (lf 3825655833) (lf 3825655833)) (node (lf 1925351) (lf 12818251812) (lf 1925351) (lf 1925351)) (node (lf 3195139) (lf 103363489005580) (lf 3195139) (lf 3195139))) (node (node (lf 6107127827) (lf 981897981551394894) (lf 6107127827) (lf 6107127827)) (node (lf 8412634141899923931268) (lf 9150512901047276126260) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16040943819) (lf 778296) (lf 16040943819) (lf 16040943819)) (node (lf 3506491) (lf 891794097328144404) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1409392645) (lf 3309941) (lf 7453367402570055188518) (lf 1409392645)) (node (lf 1368103) (lf 963882476215304208) (lf 1368103) (lf 1368103)) (node (lf 12322920488879339945998) (lf 9150512914241415659596) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16443547829) (lf 846753704886501384) (lf 16443547829) (lf 16443547829))) (node (node (lf 1946263557) (lf 1008889885857439768) (lf 134153036005432) (lf 1946263557)) (node (lf 133603213615283) (lf 7896125281440327368728) (lf 133603213615283) (lf 133603213615283)) (node (lf 104576584825608357357961242) (lf 1004384090159480844) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1153060609606975676) (lf 6272559594774731063308) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 99516071190661) (lf 927848737836482614) (lf 111057922916426) (lf 99516071190661)) (node (lf 138001394393259) (lf 9298140883638609985564) (lf 138001394393259) (lf 138001394393259)) (node (lf 7315693637) (lf 127550328922148) (lf 7315693637) (lf 7315693637)) (node (lf 3178773) (lf 8560199054298754662412) (lf 3178773) (lf 3178773))) (node (node (lf 10478164982626875817996) (lf 1080983770423492698) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 8486466157489772093634) (lf 7527109351664846848054) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7584211047) (lf 12819333228) (lf 7584211047) (lf 7584211047)) (node (lf 3211591) (lf 801734195516096548) (lf 3211591) (lf 3211591)))) (node (node (node (lf 4765048839) (lf 3408255) (lf 103365501976618) (lf 4765048839)) (node (lf 15570616456) (lf 1117015860944044048) (lf 15570616456) (lf 15570616456)) (node (lf 16175079629) (lf 9298276018015710412876) (lf 16175079629) (lf 16175079629)) (node (lf 16577650871) (lf 74770549080072) (lf 16577650871) (lf 16577650871))) (node (node (lf 3154239495) (lf 918820090991370268) (lf 15570108472) (lf 3154239495)) (node (lf 64325255864357) (lf 9298122867041077215256) (lf 64325255864357) (lf 64325255864357)) (node (lf 68725987057693) (lf 12818939916) (lf 68725987057693) (lf 68725987057693)) (node (lf 2105567) (lf 76973061996556) (lf 2105567) (lf 2105567))) (node (node (lf 10268893319) (lf 927851485340483656) (lf 10268893319) (lf 10268893319)) (node (lf 1135011022429913244) (lf 9150485876150976970798) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 15638257831) (lf 909832139498405930) (lf 15638257831) (lf 15638257831)) (node (lf 3195173) (lf 103364025417748) (lf 3195173) (lf 3195173))) (node (node (lf 270351) (lf 783709901133381648) (lf 270351) (lf 270351)) (node (lf 15638012103) (lf 9298167919530025418806) (lf 15638012103) (lf 15638012103)) (node (lf 1974385) (lf 13289119814) (lf 1974385) (lf 1974385)) (node (lf 3440975) (lf 12616925220) (lf 3440975) (lf 3440975)))) (node (node (node (lf 40133852274697) (lf 109962102112272) (lf 882798992701292586) (lf 40133852274697)) (node (lf 7315169293) (lf 8264925054926368129048) (lf 7315169293) (lf 7315169293)) (node (lf 16309215443) (lf 8855446079352376918102) (lf 16309215443) (lf 16309215443)) (node (lf 140754200461544) (lf 765686710691774472) (lf 140754200461544) (lf 140754200461544))) (node (node (lf 3422724115) (lf 878301994572759086) (lf 1540188) (lf 3422724115)) (node (lf 65424633159703) (lf 7527082315773431414812) (lf 65424633159703) (lf 65424633159703)) (node (lf 12987084341976450695200) (lf 1004413777510744084) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 1056893) (lf 765688909715030028) (lf 1056893) (lf 1056893))) (node (node (lf 10330428900450345598996) (lf 927853678659469347) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1614019) (lf 7600959377255090946100) (lf 1614019) (lf 1614019)) (node (lf 136904835915977) (lf 891817741525762098) (lf 136904835915977) (lf 136904835915977)) (node (lf 3506477) (lf 7305712375291212873748) (lf 3506477) (lf 3506477))) (node (node (lf 1826971) (lf 1008892084880637968) (lf 1826971) (lf 1826971)) (node (lf 129207314784459) (lf 9150666026733141884986) (lf 129207314784459) (lf 129207314784459)) (node (lf 7718199347) (lf 14094426194) (lf 7718199347) (lf 7718199347)) (node (lf 3244381) (lf 909834881834975268) (lf 3244381) (lf 3244381)))))) (node (node (node (node (node (lf 155653) (lf 3440993) (lf 13288128548) (lf 155653)) (node (lf 8191210140627507527822) (lf 1008901980485435408) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 8043708269824413548682) (lf 8265060189303468556360) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16577880275) (lf 115461539594322) (lf 16577880275) (lf 16577880275))) (node (node (lf 10268778629) (lf 117658683621392) (lf 11409391658) (lf 10268778629)) (node (lf 1360112928808026126) (lf 7600869289869380583448) (lf 1360112928808026126) (lf 1360112928808026126)) (node (lf 16443400389) (lf 9298276025712291807322) (lf 16443400389) (lf 16443400389)) (node (lf 8389615675) (lf 891787497708126216) (lf 8389615675) (lf 8389615675))) (node (node (lf 10134659219) (lf 927848737299611694) (lf 127555966173288) (lf 10134659219)) (node (lf 135801968418983) (lf 7379517370382741323804) (lf 135801968418983) (lf 135801968418983)) (node (lf 942181) (lf 81370236551188) (lf 942181) (lf 942181)) (node (lf 1056881) (lf 97865930522636) (lf 1056881) (lf 1056881))) (node (node (lf 88520954912905) (lf 963882483530252364) (lf 88520954912905) (lf 88520954912905)) (node (lf 11953940561512800755778) (lf 7600977391653600460852) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 16712016101) (lf 11946156082) (lf 16712016101) (lf 16712016101)) (node (lf 3522863) (lf 9932570644) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1204363) (lf 3244397) (lf 6567806593440074252326) (lf 1204363)) (node (lf 1335331) (lf 900822184887795728) (lf 1335331) (lf 1335331)) (node (lf 12249124504285601153036) (lf 9298140907827865796680) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 139104664576181) (lf 127556167467100) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 13624500363) (lf 900803493190197272) (lf 111062620389426) (lf 13624500363)) (node (lf 32439284441139) (lf 8264979098121896673304) (lf 32439284441139) (lf 32439284441139)) (node (lf 118211661586583) (lf 909832137216704520) (lf 118211661586583) (lf 118211661586583)) (node (lf 68727732084829) (lf 891787500258377736) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 10182836931262867980292) (lf 981891933230809140) (lf 909835983628353606) (lf 10182836931262867980292)) (node (lf 66524279119897) (lf 8043699236229295472668) (lf 66524279119897) (lf 66524279119897)) (node (lf 1925315) (lf 111057050353700) (lf 1925315) (lf 1925315)) (node (lf 3350935) (lf 7453367388276404027404) (lf 3350935) (lf 3350935))) (node (node (lf 14698127515) (lf 1135020366734786638) (lf 14698127515) (lf 14698127515)) (node (lf 98530627489893313900199942) (lf 8265123228703135580212) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1126030764498567338) (lf 134155384815672) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3473729) (lf 9932865556) (lf 3473729) (lf 3473729)))) (node (node (node (lf 4630814725) (lf 3506553) (lf 909818391442309158) (lf 4630814725)) (node (lf 12282355879) (lf 1135019264605519888) (lf 12282355879) (lf 12282355879)) (node (lf 16040714439) (lf 9150548943038434689100) (lf 16040714439) (lf 16040714439)) (node (lf 8121147447) (lf 76974940848136) (lf 8121147447) (lf 8121147447))) (node (node (lf 918820095354028164) (lf 1116999920173121560) (lf 107758314094648) (lf 918820095354028164)) (node (lf 8929043885775664726162) (lf 9298077831044803428376) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1126021967331868826) (lf 860280996711710732) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 1056879) (lf 666609717912698892) (lf 1056879) (lf 1056879))) (node (node (lf 12147990677) (lf 1080971125167358006) (lf 15570108508) (lf 12147990677)) (node (lf 7010609527555859234970) (lf 6715425586424339398702) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 16443580645) (lf 860280998456541222) (lf 16443580645) (lf 16443580645)) (node (lf 3375385) (lf 9396125708) (lf 3375385) (lf 3375385))) (node (node (lf 103914654638229) (lf 1080987068958376032) (lf 103914654638229) (lf 103914654638229)) (node (lf 1646665) (lf 9150485880549023481910) (lf 1646665) (lf 1646665)) (node (lf 7449731119) (lf 13154115652) (lf 7449731119) (lf 7449731119)) (node (lf 3424585) (lf 909820588183601188) (lf 3424585) (lf 3424585)))) (node (node (node (lf 11208351879) (lf 89620398407696) (lf 1098971775351849002) (lf 11208351879)) (node (lf 129205167055019) (lf 6715317487938654404632) (lf 129205167055019) (lf 129205167055019)) (node (lf 131956429406408) (lf 8265123242996786741326) (lf 131956429406408) (lf 131956429406408)) (node (lf 13872528070710259515496) (lf 1044909887320260616) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 13892706439) (lf 981874339434151964) (lf 134148204101688) (lf 13892706439)) (node (lf 134702322573461) (lf 8855446045267516456984) (lf 134702322573461) (lf 134702322573461)) (node (lf 794719) (lf 1044940126306500620) (lf 794719) (lf 794719)) (node (lf 2056383) (lf 7305658327697637818380) (lf 2056383) (lf 2056383))) (node (node (lf 12282159239) (lf 981894683016511560) (lf 12282159239) (lf 12282159239)) (node (lf 1564847) (lf 8265123225404600696878) (lf 1564847) (lf 1564847)) (node (lf 15503777959) (lf 14966669354) (lf 15503777959) (lf 15503777959)) (node (lf 3211559) (lf 81370034765844) (lf 3211559) (lf 3211559))) (node (node (lf 778263) (lf 918817891967762448) (lf 778263) (lf 778263)) (node (lf 1044945627757707400) (lf 9150485882748046737466) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1657395039200723052) (lf 108864469827654) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3195219) (lf 127550328602660) (lf 3195219) (lf 3195219))))) (node (node (node (node (lf 155659) (lf 3539297) (lf 13556596772) (lf 155659)) (node (lf 270365) (lf 918833285130780688) (lf 270365) (lf 270365)) (node (lf 1679437) (lf 7896134315027861192776) (lf 1679437) (lf 1679437)) (node (lf 16309182643) (lf 1564764) (lf 16309182643) (lf 16309182643))) (node (node (lf 1138699) (lf 123156241842192) (lf 9003056036550084984874) (lf 1138699)) (node (lf 11745452199) (lf 9297969744653746339864) (lf 11745452199) (lf 11745452199)) (node (lf 16376283332) (lf 9298276037806919712880) (lf 16376283332) (lf 16376283332)) (node (lf 16980599027) (lf 74774038904840) (lf 16980599027) (lf 16980599027))) (node (node (lf 12013723795) (lf 1135014320159031342) (lf 111063828348996) (lf 12013723795)) (node (lf 1107989974220161190) (lf 9150404801462079504412) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 942115) (lf 1099000914557960212) (lf 942115) (lf 942115)) (node (lf 17249050849) (lf 891789696731381772) (lf 17249050849) (lf 17249050849))) (node (node (lf 84122707067016) (lf 1008918479804039244) (lf 84122707067016) (lf 84122707067016)) (node (lf 11953940561512599404548) (lf 8855355988668131672116) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16175145161) (lf 1099000916571226162) (lf 16175145161) (lf 16175145161)) (node (lf 3309875) (lf 1098981673104474132) (lf 3309875) (lf 3309875)))) (node (node (node (lf 1597587) (lf 3441009) (lf 765703203366191142) (lf 1597587)) (node (lf 417827) (lf 927851479636181008) (lf 417827) (lf 417827)) (node (lf 112713566560397) (lf 9150666034429723279432) (lf 112713566560397) (lf 112713566560397)) (node (lf 139104933028021) (lf 1099005865245966440) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1140957195) (lf 927825091356811288) (lf 11946262578) (lf 1140957195)) (node (lf 92484965266054652776169490) (lf 7896107267041817853976) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 999917328870719638) (lf 14966390792) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 14020102025499227619420) (lf 9127559176) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 10268876947) (lf 1080971125033140276) (lf 13288439878) (lf 10268876947)) (node (lf 1414197357163462698) (lf 9298077833243826683932) (lf 1414197357163462698) (lf 1414197357163462698)) (node (lf 8929278100447367282850) (lf 1564708) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3326217) (lf 882782500026875916) (lf 3326217) (lf 3326217))) (node (node (lf 14698111115) (lf 1008923977362178134) (lf 14698111115) (lf 14698111115)) (node (lf 118211393167559) (lf 8855446060660679245876) (lf 118211393167559) (lf 118211393167559)) (node (lf 68727060930637) (lf 122609104027722) (lf 68727060930637) (lf 68727060930637)) (node (lf 3178821) (lf 81371108966420) (lf 3178821) (lf 3178821)))) (node (node (node (lf 10000375941) (lf 3391869) (lf 127554489745446) (lf 10000375941)) (node (lf 15503646887) (lf 1117005965339246608) (lf 15503646887) (lf 15503646887)) (node (lf 15101190349) (lf 9150566957436944203852) (lf 15101190349) (lf 15101190349)) (node (lf 16712130791) (lf 9002641686692668473352) (lf 16712130791) (lf 16712130791))) (node (node (lf 112160656171140) (lf 878297595318222876) (lf 1044943972181000248) (lf 112160656171140)) (node (lf 31339638579237) (lf 8855364980474223640600) (lf 31339638579237) (lf 31339638579237)) (node (lf 68725987057755) (lf 1004400582834143244) (lf 68725987057755) (lf 68725987057755)) (node (lf 974959) (lf 882782497342259212) (lf 974959) (lf 974959))) (node (node (lf 1677910035) (lf 900827140340645946) (lf 134155988795496) (lf 1677910035)) (node (lf 9224227823600260169882) (lf 7379517380278345973806) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1892455) (lf 105014501408806) (lf 1892455) (lf 1892455)) (node (lf 3473693) (lf 1044912086612508684) (lf 3473693) (lf 3473693))) (node (node (lf 720662262378037388) (lf 1135030264486920288) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 57729259970569) (lf 8855355989767643299894) (lf 57729259970569) (lf 57729259970569)) (node (lf 16175194287) (lf 107764958199876) (lf 16175194287) (lf 16175194287)) (node (lf 3244363) (lf 93465736462372) (lf 3244363) (lf 3244363)))) (node (node (node (lf 13356032135) (lf 95668450738192) (lf 103365502271530) (lf 13356032135)) (node (lf 1053944579064422562) (lf 8855139800492854706200) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 63227757748243) (lf 8855446074954330406990) (lf 63227757748243) (lf 63227757748243)) (node (lf 136905775554793) (lf 747672312182259720) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 10035172900632860393480) (lf 1080953531236483100) (lf 1044942878306795588) (lf 10035172900632860393480)) (node (lf 134152566751380) (lf 9298239960631389061144) (lf 134152566751380) (lf 134152566751380)) (node (lf 1843423) (lf 105013292859412) (lf 1843423) (lf 1843423)) (node (lf 1958111) (lf 765688906225369100) (lf 1958111) (lf 1958111))) (node (node (lf 1253401) (lf 1008916280780783688) (lf 1253401) (lf 1253401)) (node (lf 21475885088) (lf 7527091336166825705524) (lf 21475885088) (lf 21475885088)) (node (lf 66527500755017) (lf 105014769844266) (lf 66527500755017) (lf 66527500755017)) (node (lf 3326247) (lf 747678909252026388) (lf 3326247) (lf 3326247))) (node (node (lf 1319063) (lf 1008889885857349648) (lf 1319063) (lf 1319063)) (node (lf 99739700883462732043010058) (lf 8855355991966666555450) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1974505) (lf 13556768842) (lf 1974505) (lf 1974505)) (node (lf 3359063) (lf 111063291478052) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1138821) (lf 3260771) (lf 753700) (lf 1138821)) (node (lf 6509830169) (lf 1008905279020367888) (lf 6509830169) (lf 6509830169)) (node (lf 59929625469003) (lf 9150512912042392404040) (lf 59929625469003) (lf 59929625469003)) (node (lf 68727597867061) (lf 15570108511) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 9597722763) (lf 136352529055760) (lf 11945836594) (lf 9597722763)) (node (lf 16040452263) (lf 7896026202248525037592) (lf 16040452263) (lf 16040452263)) (node (lf 16376168596) (lf 105012487553032) (lf 16376168596) (lf 16376168596)) (node (lf 16846315739) (lf 12617580552) (lf 16846315739) (lf 16846315739))) (node (node (lf 14161436819) (lf 900818886352986164) (lf 13154091076) (lf 14161436819)) (node (lf 3825655861) (lf 7896107269240841109532) (lf 3825655861) (lf 3825655861)) (node (lf 1990885) (lf 122606955348004) (lf 1990885) (lf 1990885)) (node (lf 1157563659344281824) (lf 882808890453426188) (lf 1157563659344281824) (lf 1157563659344281824))) (node (node (lf 3959660571) (lf 1135019267223158860) (lf 3959660571) (lf 3959660571)) (node (lf 13490495621) (lf 8043708256622689763380) (lf 13490495621) (lf 13490495621)) (node (lf 7315742795) (lf 122609103093816) (lf 7315742795) (lf 7315742795)) (node (lf 3359035) (lf 8560172037099036901396) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1409359877) (lf 3539313) (lf 891816091453014054) (lf 1409359877)) (node (lf 3557072901) (lf 1117002666804314128) (lf 3557072901) (lf 3557072901)) (node (lf 61028197556295) (lf 8043708269816829296716) (lf 61028197556295) (lf 61028197556295)) (node (lf 16980549861) (lf 6124949611188743929864) (lf 16980549861) (lf 16980549861))) (node (node (lf 1946296333) (lf 963859940656201752) (lf 1540152) (lf 1946296333)) (node (lf 100617462112403) (lf 9150485864056349065240) (lf 100617462112403) (lf 100617462112403)) (node (lf 51133398278219) (lf 105012488142856) (lf 51133398278219) (lf 51133398278219)) (node (lf 141304224719037) (lf 74774039199752) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 86321931657349) (lf 1135014320561684532) (lf 127556905664586) (lf 86321931657349)) (node (lf 103916399648923) (lf 8043744272225569259548) (lf 103916399648923) (lf 103916399648923)) (node (lf 7047258181) (lf 6376095780) (lf 7047258181) (lf 7047258181)) (node (lf 3457297) (lf 891789699281633292) (lf 3457297) (lf 3457297))) (node (node (lf 51129237020685) (lf 1008926174237950042) (lf 51129237020685) (lf 51129237020685)) (node (lf 127008023109831) (lf 9298239976024551850036) (lf 127008023109831) (lf 127008023109831)) (node (lf 110016824881924623630630988) (lf 1827004) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3293509) (lf 882796790993436708) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1105927) (lf 3539325) (lf 7231925411090868355114) (lf 1105927)) (node (lf 1908903) (lf 1117010363385823248) (lf 1908903) (lf 1908903)) (node (lf 16175079631) (lf 9298167931624653324364) (lf 16175079631) (lf 16175079631)) (node (lf 16577880247) (lf 81372987424776) (lf 16577880247) (lf 16577880247))) (node (node (lf 3154255887) (lf 900827138327379996) (lf 14093533240) (lf 3154255887)) (node (lf 64324987412517) (lf 8265105198911463276568) (lf 64324987412517) (lf 64324987412517)) (node (lf 68725718605853) (lf 1004413776973873164) (lf 68725718605853) (lf 68725718605853)) (node (lf 2105595) (lf 9395535884) (lf 2105595) (lf 2105595))) (node (node (lf 5838659603) (lf 1080966176089964602) (lf 5838659603) (lf 5838659603)) (node (lf 139100905971869) (lf 8043681231726390607918) (lf 139100905971869) (lf 139100905971869)) (node (lf 16040927463) (lf 93464864161834) (lf 16040927463) (lf 16040927463)) (node (lf 3473695) (lf 765693303332306964) (lf 3473695) (lf 3473695))) (node (node (lf 846764701413179532) (lf 1135043456478969976) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 13490512069) (lf 8855401025763917086774) (lf 13490512069) (lf 13490512069)) (node (lf 16040911023) (lf 1099000917779185732) (lf 16040911023) (lf 16040911023)) (node (lf 3391821) (lf 11945787428) (lf 3391821) (lf 3391821)))) (node (node (node (lf 40133315338247) (lf 100066497314832) (lf 7305793452179133595690) (lf 40133315338247)) (node (lf 2885984269) (lf 7379481339386699038744) (lf 2885984269) (lf 2885984269)) (node (lf 12470512451469747699730) (lf 9298276019115222040654) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 140754200477940) (lf 7305676339897124077576) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 1224996691971784712) (lf 1134996726765027356) (lf 13557530698) (lf 1224996691971784712)) (node (lf 31339772796951) (lf 8043564128240474112028) (lf 31339772796951) (lf 31339772796951)) (node (lf 1843297) (lf 1004400583371014164) (lf 1843297) (lf 1843297)) (node (lf 8658067577) (lf 93467883945996) (lf 8658067577) (lf 8658067577))) (node (node (lf 31337759285257) (lf 1117002671837872200) (lf 31337759285257) (lf 31337759285257)) (node (lf 581699) (lf 9297978767246163886132) (lf 581699) (lf 581699)) (node (lf 13282160193960349040712) (lf 122607492333618) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3375405) (lf 765693307761541140) (lf 3375405) (lf 3375405))) (node (node (lf 1269911) (lf 810733698323546128) (lf 1269911) (lf 1269911)) (node (lf 120410416455883) (lf 9150512904345811009594) (lf 120410416455883) (lf 120410416455883)) (node (lf 7852679219) (lf 111063493083210) (lf 7852679219) (lf 7852679219)) (node (lf 3391835) (lf 12617351204) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1138823) (lf 3211625) (lf 127550328897572) (lf 1138823)) (node (lf 10805813401) (lf 900819985864507408) (lf 10805813401) (lf 10805813401)) (node (lf 51132458639373) (lf 8855401035659521736776) (lf 51132458639373) (lf 51132458639373)) (node (lf 139104933028083) (lf 1826924) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 11476787339) (lf 783715955561054232) (lf 107764085456946) (lf 11476787339)) (node (lf 8781505959233624260750) (lf 9150404799263056248856) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12618104422856248672278) (lf 882810539452432392) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16846119099) (lf 107761266884616) (lf 16846119099) (lf 16846119099))) (node (node (lf 29139004497941) (lf 927840484519739427) (lf 1044942872669552708) (lf 29139004497941)) (node (lf 8120639543) (lf 9150485866255372320796) (lf 8120639543) (lf 8120639543)) (node (lf 1990887) (lf 107764957872164) (lf 1990887) (lf 1990887)) (node (lf 3219847) (lf 1044938477039058956) (lf 3219847) (lf 3219847))) (node (node (lf 6107389979) (lf 1008919577168183374) (lf 6107389979) (lf 6107389979)) (node (lf 1630279) (lf 9298086853637220974644) (lf 1630279) (lf 1630279)) (node (lf 16040943787) (lf 1826872) (lf 16040943787) (lf 16040943787)) (node (lf 3350935) (lf 111060607123476) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2483134469) (lf 3252619) (lf 107763280150566) (lf 2483134469)) (node (lf 10846928735012479320070) (lf 981896874993221648) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 12322920488879339913230) (lf 9298086866831360507980) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 9298276040563618513076) (lf 7231754255613330292744) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 5167620109) (lf 1008889885857701912) (lf 891820483057057848) (lf 5167620109)) (node (lf 102816619585683) (lf 8043699234030272217112) (lf 102816619585683) (lf 102816619585683)) (node (lf 104576584825608357357895706) (lf 105012755988492) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 140754468946108) (lf 6567707499954620760076) (lf 140754468946108) (lf 140754468946108))) (node (node (lf 10268876933) (lf 963877534855512118) (lf 1044946171472969802) (lf 10268876933)) (node (lf 138001394393243) (lf 9150593952646429409308) (lf 138001394393243) (lf 138001394393243)) (node (lf 7315693605) (lf 12818677796) (lf 7315693605) (lf 7315693605)) (node (lf 3195157) (lf 909804097791148044) (lf 3195157) (lf 3195157))) (node (node (lf 86322065875085) (lf 1117012567442522202) (lf 86322065875085) (lf 86322065875085)) (node (lf 7896134315035445444742) (lf 7527172402059630149686) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7584211023) (lf 891820491177246788) (lf 7584211023) (lf 7584211023)) (node (lf 3227975) (lf 93462246801444) (lf 3227975) (lf 3227975)))) (node (node (node (lf 9597689991) (lf 3506559) (lf 882798990016839722) (lf 9597689991)) (node (lf 1400875) (lf 1135030259721961488) (lf 1400875) (lf 1400875)) (node (lf 16175079625) (lf 8043744299713359953998) (lf 16175079625) (lf 16175079625)) (node (lf 9150697582724241866934) (lf 103363220111368) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 5301985295) (lf 918841536836894748) (lf 884792) (lf 5301985295)) (node (lf 64325255864341) (lf 8265123213309972791320) (lf 64325255864341) (lf 64325255864341)) (node (lf 68725718491165) (lf 9396019212) (lf 68725718491165) (lf 68725718491165)) (node (lf 2105535) (lf 1098955282677268492) (lf 2105535) (lf 2105535))) (node (node (lf 12282175639) (lf 927851487487967304) (lf 12282175639) (lf 12282175639)) (node (lf 138551150198940) (lf 9298059828740921819182) (lf 138551150198940) (lf 138551150198940)) (node (lf 16040911047) (lf 1004413778987139114) (lf 16040911047) (lf 16040911047)) (node (lf 3260709) (lf 882786895388770324) (lf 3260709) (lf 3260709))) (node (node (lf 778273) (lf 810731499300257808) (lf 778273) (lf 778273)) (node (lf 13490512009) (lf 9150666024534118629430) (lf 13490512009) (lf 13490512009)) (node (lf 62129856946281) (lf 13288333382) (lf 62129856946281) (lf 62129856946281)) (node (lf 3457359) (lf 107756703383588) (lf 3457359) (lf 3457359)))) (node (node (node (lf 9740205138888510980100) (lf 109964249595920) (lf 108863060230186) (lf 9740205138888510980100)) (node (lf 1351139264657915916) (lf 9150368770466037219352) (lf 1351139264657915916) (lf 1351139264657915916)) (node (lf 14430134419) (lf 9150666042126304673878) (lf 14430134419) (lf 14430134419)) (node (lf 2056315) (lf 801715504221143048) (lf 2056315) (lf 2056315))) (node (node (lf 5570207763) (lf 900815593925050414) (lf 15570796648) (lf 5570207763)) (node (lf 11437512781245968695318) (lf 7600869292068403839004) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 1585337444088922144) (lf 1004418175557320724) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 8658034801) (lf 9002776796880513089548) (lf 8658034801) (lf 8658034801))) (node (node (lf 10330428896601853558792) (lf 927853684363739212) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1630403) (lf 8265042163909842763828) (lf 1630403) (lf 1630403)) (node (lf 16712016103) (lf 1004413779524010034) (lf 16712016103) (lf 16712016103)) (node (lf 3359023) (lf 97866467393556) (lf 3359023) (lf 3359023))) (node (node (lf 1237135) (lf 1116978477548142608) (lf 1237135) (lf 1237135)) (node (lf 120410282221707) (lf 9298276008120105762874) (lf 120410282221707) (lf 120410282221707)) (node (lf 16577896691) (lf 14093639762) (lf 16577896691) (lf 16577896691)) (node (lf 3277149) (lf 13153894436) (lf 3277149) (lf 3277149)))))) (node (node (node (node (node (lf 286725) (lf 3473761) (lf 1044943972181000228) (lf 286725)) (node (lf 1318945) (lf 1135002771930857488) (lf 1318945) (lf 1318945)) (node (lf 8634004080183119200394) (lf 8855355999663247949896) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16577880243) (lf 115455969452114) (lf 16577880243) (lf 16577880243))) (node (node (lf 13490004101) (lf 117660831105040) (lf 1044928579018391594) (lf 13490004101)) (node (lf 1360147563759878158) (lf 8264952076524132401176) (lf 1360147563759878158) (lf 1360147563759878158)) (node (lf 14161584277) (lf 9150666047623862812768) (lf 14161584277) (lf 14161584277)) (node (lf 8255332443) (lf 9127264264) (lf 8255332443) (lf 8255332443))) (node (node (lf 10403094675) (lf 1008901984982138926) (lf 134153036005484) (lf 10403094675)) (node (lf 135801968418967) (lf 7527091322972686172188) (lf 135801968418967) (lf 135801968418967)) (node (lf 876647) (lf 105013293449236) (lf 876647) (lf 876647)) (node (lf 1056865) (lf 8560090967907697573900) (lf 1056865) (lf 1056865))) (node (node (lf 720660063086346376) (lf 981896879892283468) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 11953832472922519257092) (lf 7896125296833490157620) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 15638241481) (lf 14966734898) (lf 15638241481) (lf 15638241481)) (node (lf 3162419) (lf 1044916484390191124) (lf 3162419) (lf 3162419)))) (node (node (node (lf 1335435) (lf 3285391) (lf 765703199876530214) (lf 1335435)) (node (lf 303139) (lf 1008908577555300368) (lf 303139) (lf 303139)) (node (lf 12249124504285601103884) (lf 8855446071655795523656) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 16443662517) (lf 12818677852) (lf 16443662517) (lf 16443662517))) (node (node (lf 7453250302387237781643) (lf 900827138058944536) (lf 115460666966066) (lf 7453250302387237781643)) (node (lf 32439150206995) (lf 8855274908481676066840) (lf 32439150206995) (lf 32439150206995)) (node (lf 135804116164759) (lf 945830694914506760) (lf 135804116164759) (lf 135804116164759)) (node (lf 70926889492573) (lf 111059801817096) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 10182836931263069331460) (lf 1008905283517022260) (lf 115462009143366) (lf 10182836931263069331460)) (node (lf 8120639513) (lf 8265060165114212745244) (lf 8120639513) (lf 8120639513)) (node (lf 1925283) (lf 122609103093796) (lf 1925283) (lf 1925283)) (node (lf 3178761) (lf 107761535320076) (lf 3178761) (lf 3178761))) (node (node (lf 12550627475) (lf 1135020368882270286) (lf 12550627475) (lf 12550627475)) (node (lf 98531217785703672605851654) (lf 8855419039062914973748) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 68727060930667) (lf 107764958855236) (lf 68727060930667) (lf 68727060930667)) (node (lf 3506497) (lf 127553281785876) (lf 3506497) (lf 3506497)))) (node (node (node (lf 9463472261) (lf 3539321) (lf 115459861659686) (lf 9463472261)) (node (lf 11745419399) (lf 963883575726948368) (lf 11745419399) (lf 11745419399)) (node (lf 13893165199) (lf 9298122895628379537484) (lf 13893165199) (lf 13893165199)) (node (lf 7986896983) (lf 630578720796672008) (lf 7986896983) (lf 7986896983))) (node (node (lf 112159649513604) (lf 1134996726496591896) (lf 1044942872669356088) (lf 112159649513604)) (node (lf 8929061900174174208146) (lf 7896134288639582126104) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1126021967331803290) (lf 765688908842614796) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 1056863) (lf 747674506507878412) (lf 1056863) (lf 1056863))) (node (node (lf 12147925125) (lf 1116999922186387510) (lf 884828) (lf 12147925125)) (node (lf 9224227824150620029098) (lf 7379508373079091216430) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 15638241477) (lf 765703202493775910) (lf 15638241477) (lf 15638241477)) (node (lf 3424537) (lf 134149814779916) (lf 3424537) (lf 3424537))) (node (node (lf 103914654638221) (lf 1117015863829921888) (lf 103914654638221) (lf 103914654638221)) (node (lf 57729259987013) (lf 9298059833138968330294) (lf 57729259987013) (lf 57729259987013)) (node (lf 16175194347) (lf 14966882372) (lf 16175194347) (lf 16175194347)) (node (lf 3539273) (lf 11408850980) (lf 3539273) (lf 3539273)))) (node (node (node (lf 13355835527) (lf 107212584452112) (lf 882808892466692138) (lf 13355835527)) (node (lf 129204361715851) (lf 7526974227183351070744) (lf 129204361715851) (lf 129204361715851)) (node (lf 131956429390024) (lf 8855419053356566134862) (lf 131956429390024) (lf 131956429390024)) (node (lf 113643749955258445950943288) (lf 74774038741000) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 13892968591) (lf 981891931620196380) (lf 891820490975920196) (lf 13892968591)) (node (lf 134702859460757) (lf 9150593950447406153752) (lf 134702859460757) (lf 134702859460757)) (node (lf 778331) (lf 105012756578316) (lf 778331) (lf 778331)) (node (lf 2023663) (lf 91268860657676) (lf 2023663) (lf 2023663))) (node (node (lf 14429642887) (lf 1008916274136809507) (lf 14429642887) (lf 14429642887)) (node (lf 21475295264) (lf 9150593962542034059310) (lf 21475295264) (lf 21475295264)) (node (lf 9076870068535266164902) (lf 105014769713194) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3227943) (lf 1044916484390027284) (lf 3227943) (lf 3227943))) (node (node (lf 778255) (lf 927825091356721168) (lf 778255) (lf 778255)) (node (lf 1663051) (lf 7600977394952135344186) (lf 1663051) (lf 1663051)) (node (lf 1657395039200723048) (lf 1098987173548294214) (lf 1657395039200723048) (lf 1657395039200723048)) (node (lf 3227987) (lf 7248216100) (lf 3227987) (lf 3227987))))) (node (node (node (node (lf 286739) (lf 3162467) (lf 1044946171204288548) (lf 286739)) (node (lf 6509830173) (lf 927840484519739408) (lf 6509830173) (lf 6509830173)) (node (lf 51132458688581) (lf 8043708267617806041160) (lf 51132458688581) (lf 51132458688581)) (node (lf 9224480056519836713138) (lf 778332) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 2885787659) (lf 123158389325840) (lf 1098971775352274986) (lf 2885787659)) (node (lf 11745452175) (lf 7379517368183718068248) (lf 11745452175) (lf 11745452175)) (node (lf 14094467220) (lf 12818571300) (lf 14094467220) (lf 14094467220)) (node (lf 16980599019) (lf 1098953083654176776) (lf 16980599019) (lf 16980599019))) (node (node (lf 14161207443) (lf 878301994975412276) (lf 909834883042984004) (lf 14161207443)) (node (lf 1107989974220161174) (lf 7527109337371195686940) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 106994141370981130044981282) (lf 105014500835364) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 17249018097) (lf 9395699724) (lf 17249018097) (lf 17249018097))) (node (node (lf 87971199107208) (lf 1080976071694614604) (lf 87971199107208) (lf 87971199107208)) (node (lf 13758963909) (lf 9150503893848021368884) (lf 13758963909) (lf 13758963909)) (node (lf 16712016073) (lf 107764957872184) (lf 16712016073) (lf 16712016073)) (node (lf 3326259) (lf 7453367392674450538516) (lf 3326259) (lf 3326259)))) (node (node (node (lf 7158066364012550996100) (lf 3457393) (lf 801732000385220646) (lf 7158066364012550996100)) (node (lf 1368227) (lf 981894675969933328) (lf 1368227) (lf 1368227)) (node (lf 13758931085) (lf 9298239987019668127816) (lf 13758931085) (lf 13758931085)) (node (lf 16712114405) (lf 134153237332076) (lf 16712114405) (lf 16712114405))) (node (node (lf 42333143932939) (lf 927825091357073432) (lf 134152364916786) (lf 42333143932939)) (node (lf 92487031301390908245950482) (lf 8043681219631762702360) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1108007568553951382) (lf 74773166784520) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 14020102025499227553884) (lf 127552476479496) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 99516339626131) (lf 1116991671687872547) (lf 108858899660870) (lf 99516339626131)) (node (lf 1414197357163462682) (lf 7896134290838605381660) (lf 1414197357163462682) (lf 1414197357163462682)) (node (lf 1876069) (lf 778276) (lf 1876069) (lf 1876069)) (node (lf 3375377) (lf 9002893890470824935436) (lf 3375377) (lf 3375377))) (node (node (lf 14698373275) (lf 1080981571400237142) (lf 14698373275) (lf 14698373275)) (node (lf 127007486189767) (lf 9150593965840568942644) (lf 127007486189767) (lf 127007486189767)) (node (lf 8389533805) (lf 115461338161234) (lf 8389533805) (lf 8389533805)) (node (lf 3195205) (lf 1044916484659019796) (lf 3195205) (lf 3195205)))) (node (node (node (lf 13221601413) (lf 3416479) (lf 11140956198) (lf 13221601413)) (node (lf 127005875364007) (lf 1135020364117164048) (lf 127005875364007) (lf 127005875364007)) (node (lf 16174932173) (lf 9298140910026889052236) (lf 16174932173) (lf 16174932173)) (node (lf 16712130775) (lf 666607514057605128) (lf 16712130775) (lf 16712130775))) (node (node (lf 1171471) (lf 810737553593761820) (lf 13556596792) (lf 1171471)) (node (lf 31339638579221) (lf 9150512885654113337368) (lf 31339638579221) (lf 31339638579221)) (node (lf 53332555816989) (lf 882782499154460684) (lf 53332555816989) (lf 53332555816989)) (node (lf 974943) (lf 891789696731217932) (lf 974943) (lf 974943))) (node (node (lf 1677910023) (lf 918836589504331834) (lf 16375513196) (lf 1677910023)) (node (lf 103916399665309) (lf 9150404811357684154414) (lf 103916399665309) (lf 103916399665309)) (node (lf 7047274567) (lf 860285396771553322) (lf 7047274567) (lf 7047274567)) (node (lf 3490077) (lf 9003056020057410568204) (lf 3490077) (lf 3490077))) (node (node (lf 846764701413228692) (lf 1117024662070427760) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 1477220814650114056) (lf 9150503894947532996662) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 16040943823) (lf 107759388057668) (lf 16040943823) (lf 16040943823)) (node (lf 3260747) (lf 1098971775351734308) (lf 3260747) (lf 3260747)))) (node (node (node (lf 7305658333200028598407) (lf 107214061027344) (lf 1044938479052324906) (lf 7305658333200028598407)) (node (lf 1053937981793255562) (lf 9150287705672744402968) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 63228026183699) (lf 9150593980134220103758) (lf 63228026183699) (lf 63228026183699)) (node (lf 141303956283625) (lf 765686707202113544) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 10035172900632860393480) (lf 1080971123422527516) (lf 107764756873284) (lf 10035172900632860393480)) (node (lf 134153036538004) (lf 9298275989428408090648) (lf 134153036538004) (lf 134153036538004)) (node (lf 1827035) (lf 81370236092436) (lf 1827035) (lf 1827035)) (node (lf 1958079) (lf 7231889365801174908940) (lf 1958079) (lf 1958079))) (node (node (lf 13745439023113) (lf 1080973869248479267) (lf 13745439023113) (lf 13745439023113)) (node (lf 175930450837536) (lf 8264961099116549947444) (lf 175930450837536) (lf 175930450837536)) (node (lf 66528037642341) (lf 122606955888682) (lf 66528037642341) (lf 66528037642341)) (node (lf 3162411) (lf 7231889370199221420052) (lf 3162411) (lf 3162411))) (node (node (lf 1319055) (lf 1080947480969019408) (lf 1319055) (lf 1319055)) (node (lf 99740291179273090748661770) (lf 9150503897146556252218) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2105585) (lf 14966931530) (lf 2105585) (lf 2105585)) (node (lf 3424599) (lf 1540132) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1204357) (lf 3309923) (lf 15570108452) (lf 1204357)) (node (lf 270353) (lf 1080962874132037648) (lf 270353) (lf 270353)) (node (lf 51132458688525) (lf 9298086864632337252424) (lf 51132458688525) (lf 51132458688525)) (node (lf 13724936103172250681444) (lf 15571083368) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 10403029131) (lf 138549404860432) (lf 1044932977064607794) (lf 10403029131)) (node (lf 16040452239) (lf 8043600154838469885976) (lf 16040452239) (lf 16040452239)) (node (lf 1761367) (lf 860280996443275272) (lf 1761367) (lf 1761367)) (node (lf 16846315707) (lf 1044938476770623496) (lf 16846315707) (lf 16846315707))) (node (node (lf 7748434236364146507923) (lf 900827139937992756) (lf 127556503011396) (lf 7748434236364146507923)) (node (lf 31339772813337) (lf 8043681221830785957916) (lf 31339772813337) (lf 31339772813337)) (node (lf 1876163) (lf 105015306240036) (lf 1876163) (lf 1876163)) (node (lf 3162371) (lf 909830488217698316) (lf 3162371) (lf 3162371))) (node (node (lf 6107144219) (lf 1135019269370642508) (lf 6107144219) (lf 6107144219)) (node (lf 15369609413) (lf 8265069185507607035956) (lf 15369609413) (lf 15369609413)) (node (lf 7315742763) (lf 122609640030264) (lf 7315742763) (lf 7315742763)) (node (lf 3391803) (lf 882786898073387028) (lf 3391803) (lf 3391803)))) (node (node (node (lf 2483101701) (lf 3178869) (lf 12617826342) (lf 2483101701)) (node (lf 6778429477) (lf 1135017065582231568) (lf 6778429477) (lf 6778429477)) (node (lf 43435743043599) (lf 8265069198701746569292) (lf 43435743043599) (lf 43435743043599)) (node (lf 139104664461493) (lf 6272523563778688778248) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 42333143965709) (lf 963877532842246168) (lf 12617220152) (lf 42333143965709)) (node (lf 133602945179827) (lf 9298059816646293913624) (lf 133602945179827) (lf 133602945179827)) (node (lf 51133398212635) (lf 1098983321566609416) (lf 51133398212635) (lf 51133398212635)) (node (lf 140754468946164) (lf 1044909887589253128) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 99516339658901) (lf 900827140072210486) (lf 13556875338) (lf 99516339658901)) (node (lf 138001394393267) (lf 8265123215508996046876) (lf 138001394393267) (lf 138001394393267)) (node (lf 7047258149) (lf 14966030372) (lf 7047258149) (lf 7047258149)) (node (lf 3490065) (lf 9002902897670079692812) (lf 3490065) (lf 3490065))) (node (node (lf 10477894764999764770828) (lf 1008926176385433690) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 118211393151111) (lf 9298276004821570879540) (lf 118211393151111) (lf 118211393151111)) (node (lf 1957999) (lf 12617244764) (lf 1957999) (lf 1957999)) (node (lf 3342661) (lf 11140382756) (lf 3342661) (lf 3342661)))) (node (node (node (lf 2617319431) (lf 3359103) (lf 8560090984400371990570) (lf 2617319431)) (node (lf 15637733513) (lf 1008926169741606928) (lf 15637733513) (lf 15637733513)) (node (lf 15101173961) (lf 9150666036628746534988) (lf 15101173961) (lf 15101173961)) (node (lf 16577781975) (lf 666607518889443336) (lf 16577781975) (lf 16577781975))) (node (node (lf 5301739535) (lf 918820090991108124) (lf 115455969345592) (lf 5301739535)) (node (lf 64324987412501) (lf 8855401009271242670104) (lf 64324987412501) (lf 64324987412501)) (node (lf 68725987057741) (lf 945860934504169484) (lf 68725987057741) (lf 68725987057741)) (node (lf 2105591) (lf 76971988254732) (lf 2105591) (lf 2105591))) (node (node (lf 5838921751) (lf 1135009371618508858) (lf 5838921751) (lf 5838921751)) (node (lf 103916332548252) (lf 8265042160611307880494) (lf 103916332548252) (lf 103916332548252)) (node (lf 16577798375) (lf 882810541734133802) (lf 16577798375) (lf 16577798375)) (node (lf 3490079) (lf 801722100888141844) (lf 3490079) (lf 3490079))) (node (node (lf 270363) (lf 1135043458626453624) (lf 270363) (lf 270363)) (node (lf 128106595147973) (lf 8265123229802647207990) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040714415) (lf 909835989198389318) (lf 16040714415) (lf 16040714415)) (node (lf 3490125) (lf 1044932977064558628) (lf 3490125) (lf 3490125)))) (node (node (node (lf 13745036271621) (lf 107214597963792) (lf 107763548586026) (lf 13745036271621)) (node (lf 7315218469) (lf 7527055291976643887128) (lf 7315218469) (lf 7315218469)) (node (lf 12470512453668770955282) (lf 8265123247394833252438) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 136905708437736) (lf 93467615510536) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 1224996691971768328) (lf 1135014318951071772) (lf 111063291756618) (lf 1224996691971768328)) (node (lf 31339772698647) (lf 8264925057125391384604) (lf 31339772698647) (lf 31339772698647)) (node (lf 1585337444088922204) (lf 891817739512496148) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 8658067569) (lf 765688908641288204) (lf 8658067569) (lf 8658067569))) (node (node (lf 84626873552489231146975240) (lf 1135017065582231619) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 614467) (lf 9150422829054728552500) (lf 614467) (lf 614467)) (node (lf 13282196222757368004680) (lf 882810542271004722) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3391789) (lf 801722101290909716) (lf 3391789) (lf 3391789))) (node (node (lf 1269903) (lf 900805692213133328) (lf 1269903) (lf 1269903)) (node (lf 129206509478091) (lf 9150566947541339553850) (lf 129206509478091) (lf 129206509478091)) (node (lf 7986896947) (lf 111057922941002) (lf 7986896947) (lf 7986896947)) (node (lf 3490139) (lf 134153036005412) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 1204359) (lf 3260777) (lf 7248511012) (lf 1204359)) (node (lf 15100813469) (lf 1008906378532012048) (lf 15100813469) (lf 15100813469)) (node (lf 59928551661581) (lf 9298122893429356281928) (lf 59928551661581) (lf 59928551661581)) (node (lf 16712114419) (lf 16376127604) (lf 16712114419) (lf 16712114419))) (node (node (lf 13624270987) (lf 878300893584719896) (lf 8560172053591711318066) (lf 13624270987)) (node (lf 1974447) (lf 9297978751853001097240) (lf 1974447) (lf 1974447)) (node (lf 12618104422856248573974) (lf 882780300131205128) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 9298289549712696230074) (lf 8560172030501967134728) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 83417800140907063963435012) (lf 927848737702264884) (lf 107759388033092) (lf 83417800140907063963435012)) (node (lf 66524279136281) (lf 9298059818845317169180) (lf 66524279136281) (lf 66524279136281)) (node (lf 1892547) (lf 107758515421220) (lf 1892547) (lf 1892547)) (node (lf 3285391) (lf 103363489136652) (lf 3285391) (lf 3285391))) (node (node (lf 10537361555) (lf 1008919579315667022) (lf 10537361555) (lf 10537361555)) (node (lf 47834058006599) (lf 8855401024664405458996) (lf 47834058006599) (lf 47834058006599)) (node (lf 16846250187) (lf 127556167467064) (lf 16846250187) (lf 16846250187)) (node (lf 3375425) (lf 909808494763917332) (lf 3375425) (lf 3375425)))) (node (node (node (lf 4630618117) (lf 3375481) (lf 882796793678037030) (lf 4630618117)) (node (lf 10847144912193109418018) (lf 1008918473160097808) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 13893198023) (lf 8043744298613848326220) (lf 13893198023) (lf 13893198023)) (node (lf 2023543) (lf 7305541231908302716936) (lf 2023543) (lf 2023543))) (node (node (lf 112710479093899) (lf 1008913529116033048) (lf 909834881834975288) (lf 112710479093899)) (node (lf 133603213631667) (lf 8265060162915189489688) (lf 133603213631667) (lf 133603213631667)) (node (lf 104576584825607806998102042) (lf 76972189581324) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 139105000128700) (lf 7231790286609372577804) (lf 139105000128700) (lf 139105000128700))) (node (node (lf 12147957909) (lf 981891933365026870) (lf 14093615186) (lf 12147957909)) (node (lf 138001260109995) (lf 9298167905236374257692) (lf 138001260109995) (lf 138001260109995)) (node (lf 7852564549) (lf 14966161444) (lf 7852564549) (lf 7852564549)) (node (lf 3277077) (lf 115458116829196) (lf 3277077) (lf 3277077))) (node (node (lf 103914386186389) (lf 1135026963804553306) (lf 103914386186389) (lf 103914386186389)) (node (lf 8486430125394151096454) (lf 7600959378354602573878) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7584210991) (lf 909834883244310596) (lf 7584210991) (lf 7584210991)) (node (lf 3260743) (lf 103365501861924) (lf 3260743) (lf 3260743)))) (node (node (node (lf 10134560903) (lf 3539327) (lf 11408965674) (lf 10134560903)) (node (lf 3959808043) (lf 1117024657037197328) (lf 3959808043) (lf 3959808043)) (node (lf 123159128408264) (lf 8265105228598277226574) (lf 123159128408264) (lf 123159128408264)) (node (lf 2039929) (lf 882780298319003656) (lf 2039929) (lf 2039929))) (node (node (lf 11745222795) (lf 927831143905607708) (lf 16375513144) (lf 11745222795)) (node (lf 64324987297813) (lf 8855419023669752184856) (lf 64324987297813) (lf 64324987297813)) (node (lf 12839492374438441861196) (lf 14966423564) (lf 12839492374438441861196) (lf 12839492374438441861196)) (node (lf 2056439) (lf 6272640659568023879692) (lf 2056439) (lf 2056439))) (node (node (lf 14429659287) (lf 963880284506996808) (lf 14429659287) (lf 14429659287)) (node (lf 138551150149788) (lf 8265060175009817395246) (lf 138551150149788) (lf 138551150149788)) (node (lf 16040911015) (lf 1004418177033715754) (lf 16040911015) (lf 16040911015)) (node (lf 3309861) (lf 891794094777729044) (lf 3309861) (lf 3309861))) (node (node (lf 221207) (lf 819738698689216528) (lf 221207) (lf 221207)) (node (lf 15638012101) (lf 9298276005921082507318) (lf 15638012101) (lf 15638012101)) (node (lf 70926084186217) (lf 14966898758) (lf 70926084186217) (lf 70926084186217)) (node (lf 3490127) (lf 108856349229092) (lf 3490127) (lf 3490127)))) (node (node (node (lf 9740205143286557491204) (lf 112161125400592) (lf 8560181056392919564330) (lf 9740205143286557491204)) (node (lf 164933992267788) (lf 6715425574329711493144) (lf 164933992267788) (lf 164933992267788)) (node (lf 16309248211) (lf 8855446081551400173658) (lf 16309248211) (lf 16309248211)) (node (lf 8389615731) (lf 97865662087176) (lf 8389615731) (lf 8389615731))) (node (node (lf 3422740499) (lf 900827139535339566) (lf 1540204) (lf 3422740499)) (node (lf 11437512781245968597014) (lf 8264952078723155656732) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 140752589668512) (lf 12819005460) (lf 140752589668512) (lf 140752589668512)) (node (lf 8658034785) (lf 846774595876175884) (lf 8658034785) (lf 8658034785))) (node (node (lf 10330428900450345598984) (lf 927853678659469379) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1663171) (lf 8855337974269622157364) (lf 1663171) (lf 1663171)) (node (lf 15638257865) (lf 945860937054306354) (lf 15638257865) (lf 15638257865)) (node (lf 3408175) (lf 8560090972305744085012) (lf 3408175) (lf 3408175))) (node (node (lf 1564823) (lf 900815587817930768) (lf 1564823) (lf 1564823)) (node (lf 129207314800843) (lf 7600977402648716738632) (lf 129207314800843) (lf 129207314800843)) (node (lf 16846332147) (lf 14966997074) (lf 16846332147) (lf 16846332147)) (node (lf 3318163) (lf 1044942872669356068) (lf 3318163) (lf 3318163)))))))
set_option maxRecDepth 524288 in
private def p32140 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x57c0c751c18bce466e8cd87d8819b1a3c346852c8193032400a80cca37f026c20351bd83c203ca8ddc6910d7946e62df85e6a36f1e9c404c80b101146d60268009005d4696345819d065d467e1b0869b2327171c378518989da13fa8bac4ef06c21a743784fc580a20e6a0eac60d022a0b120e9c1d303d60752425c53704711ca62a9805b07511c8e3ad86c190961ca233dc6c10ebe1c8c3da867b21b6151c86183731fc20114297838d0cf6436c2a390c321ba1c6620d90d88d8319ec86d854721863f8402282270a8a437c86e852f0a32144c11c827722ea467a33dc5690e32096c7f090dd0a32144c13b91750d82417a33bc67b0dae19da3b1c70b0d6d1c7e8ca87ac8e33437438c8fe0870b0dcc1c24719a2ea464c86f852f0a32145c3b18fe11f8a1c64861804b21ba00bc8c48f85008246d412990310e3e46928dac5f30bea435408a9094a35f1aa430d5189a326437c3b18fe11f8a1c64861804b21ba09ec78791a121691c7e3ae871f1072462430d4fc58a32145c16f82d51f0a42540248109005d1c667e28719008e1cfe787841d21b11c668da875f0e461ed43ae871f0e7e3f8402283730ec614bc28c8517005e03e438c8f850716048c1e2816d01151c6607c875f0e461ed43ac87190fc60dcc8c990df0a5e0424085909521aa17d423a838b092e46ba8dacfe1008a089c2978238a367011c0634fc59fc201141b982272326437c29791b300923e1416f8fc50f6a1c8c3af8238a3673f8402282270ec6464c86f852f0a32145c01791b10f6a1c8c3af823905be0b547c28109212946c61b9838ca35f145c28883c5078e0f0486551a9843a062a3b1c7631fc200f478791a9216946b606181bd03860812412c83d10491d8e3b18061234a40c28d4c05f00ba004c6cc8d9d235146ae0e380c2a353030c0e381c104094696114919321be14bc28c85131fc2437411c8277233f0b548cf905e8ec73f8486e917f0a26146403190cb0a9e018481887590e321d8c02a822904820a0c1375193a1ba464c8d251a7843a0d5a8d2d1831fc215248618045044e437429785190a2609ec13b8f0f20be42d41388333212a08e41698f85234701348d0c1c90185467e13890b5066642528c9c75f0e461ed47f08549218601141b9852f2326433c208838ca3273f842a490c3008a0dcc2a290db0a5e145c288838b078a0f1c1e690cb1d0e10fc03183bea3231c7c41c861aa31b196c0b4830e9fe3025c7f847c98f9221243d651898d5243628c1d0dd22ea3f828c0c27b1e1d45d68ba8f0f013245fe13b905ea2eb09ec86e4ff1803a005404a808b1fdb06140c182049f8b14fc021838c9ecf196c0b484ae9ecb04947b0c75d1ea7209c39f4af18cda19bc3784845809e0e6a3e5c66b0f771d2440588448f731a44262476d8132030a3b2c37f0b460294203471d81321b06146826e820b052401280c28013041c08282048003000400486c1006e10bc01a8031019a3da40e48ff48d8300e401b900080f315448c9857723221d8a004c03700663b6a000d17501aa01e403b80d7019e460c00086c10eda46342178531006e00d401880c70132026c7e28f610eca3d4c5788f5f0a9e46243dc87bb0e321c7440d87cb0aea16c40044af1803a10bc1bd83d50aca0f047ad809b1ec2025c6788ced038e3d94102841502be2aa23b6c0010d8200dc2178031019a031c0e4809b09161afc3b683d51ece3fb457880089f6b13cc2eb84489ecf1f2c38e87bb23124012578cfed082a3fc23b6c139155216cc55b46c1807200dc7fe4001806e00d401880010d8245dc7b346c1800200dc018842f019a07248bb8ff28d7f1afc36a86c0800300e401b8fff1f6a00dc01c8fff006a3d7411d80011ff20f6c578825d0eda45fa8adc23305ca456a7dac2551f692bc601c8037006a3d7468e8feb03922bc458985d705391db60e48fea8013002400191808ecb14c400480030aa2464c3b187650e321c7440d87cb0aea16c41f747258e4a1db2000c009000e00042a98241074e46763b587c18ffe1f028cdc859105146663b2884b0f95465e42487c8a32b1c643dc5193800e00042a88240a323212440d4fc58b2e16547e2476f90921dba8c7d1850f954636018842f0199462e0af82048fd31c7c3f45189801200048c3c54f074d207638e881ca2ef151c8bb478b8e3e1e2a8c2c71d0f75460e01b80331da946062ca83eea2ff00e401b803122fe03340618099085e3f028bfc039006e00cc01a80310012001400191731d723b3476c837b07be0e6c243848b081a10a47698ed71dba3b4476d85f3096a16541f7847722fb1f3441e87e6a2f71d944258788a2f3212c3b2517786f60f7c217839a8fa31c8c3e85175836600e401b803300623b54066842f1ff945ce76685471db145c642487628ee320f43b8516f8aa215da8b6c0f722d7201c39ac8310e6945a60b18167005d459e0b28161005d45960ad8159005d458e06a80f4a2c302d4076515f86460c541908a9ca2bb0f0422583c2a2b7042430182c4a1d3107c8745159878e0f34751509ba2b2456c7fb82cd2135456e16882db1fa545667ed909105aa42ea8abc321064623128aac06500d208121c3c373070d38c68aa8e31006600dc75c4e31a2aa393c01e8e30a2ab00d401d80411c653d067a08f45083a451a7a0c41f08363d028a9c21b06d5) (ReplayFast.packedGroup 6 0x49a634884c6a4cf16f41cf843ca4cb1b0c1b652638f5220d2930c7490f4d497e0f08330a4bb03d407b80d7016e2e6c2268b8ea4b713e492cc8091065495e8f480f4a4ab1f6439752538b8a0a22928d1e90bcd1d3639a874ca49f1fa43d948378fc620da926c683097547768ee86aea49707f40c7524989f21abc923c839100549168b580f4a487035c5cd52418f6a1d5291fc02f025a062a919c721100145b610c80b922da13e2907c05d00be0812904c0110ea946f68de81baa3e707a440b51eb81e617948f4c7391069475e10e9232a39f02fc01751af875a12c28d6cb9b2357035c07a519384ba0cc28c3c1150c1a0b1a8b0c6ad0a721aba8aec233241d3ce602691ac90bf0dfc79c485d8796482242dc6f723ad216629c91ae90af082c8b0484f883247aa426c41f23d1212e01c91f290931a3c8c9438d86e60e32421c373239d20f61ba91869063089c425480b808e46aa38ec2310e390ab611682ac84c308ac13043f386ee0fca3ffc21722c50e8e1ba83a287530dd41d442438452090a11fc229047d09061148240847b08a411e43ef86ee0fba11cc22704710ac611682b08fef0df48ae438986e60e223d5c043070d11d61bc8474874b0dd41d243a786ea0e9a1d5c375075511c61bc847088e70de423944bd89ce12f221dc4eb08751ea63d587a88f0b1eac3c247398f561ce20f4c80b03d11d3e405874e8faf202c3eb47df90161f7a3cec80b0fed1cde40587368e93202c3a447618f3a1d82396c79d0e591e3e3ce878e80231ffc008482f906220ba3eec8310fb91e0641887808ef320c43bc47ef90861fba3e2c8430f8920e6427884c8feb213c3fa47d5909e1f523cbc84f0f2d1dde4278776902b216440a472190b21c823f9c8590fe51fb642c87ec8fb321643ec479590b21e523c8c8590f21209e41388388ffb209c3fe47fb907a1fea3e6c83d0f99203e424880e8e2f212438b47e390921f8a369c85f0da5206642d86d2902f2174369481590ae1b4a287c8150a1d204e409850e90232044287480f901e143a3abc8190a1d1d5640b850e83d31d5c0f447538eaa07a2390c75303d1004639080108e371c6c00847178e2e004225fc4e7097d12ee27384ba893313a424c449d89d21272250c4e90941126e274849a893f13a424f443989d610e221ec4eb08790fb61bb83ec87e30ddc1f843eb86ee0faa23bc37908ed13e627284f889ef139427b52278436489a910c36124411ee627787b889ff13b427f51ed89e247b290ac2312429482e1b0920aa47b086427d51538e0e454a8e5c37f239547361bf91cca3a718348e9523b843e46228dfc37f237d1ca61ba87289f8b0dec7e2484586f6211214ec36505391126279844884d708c4135426f846209ba136c23104d90e6e1bd839a898313bc260440b86fe102a202c37f0809100e1bf8402861b0d8c186431186c60c42189c36306250d361b0834c868f0d841a3434586c20d12128c22f04a109c61188270858308cc16042c584660b12241c38109050f061be83c0896713c425944b189e212c2257c4f1095d0c2e1b1830a861f0d8c18742c984660b22161c23305850b1e11982c684e708c413943c386fa0f0a1dfc37d077d0eee1be83ba877b0df41de440786fe101a204c37f081112ae27884aa895b13c425644c989de1322262c4ef0989130e27784c2898f13bc263522b86fa48aa900c23124013d9e2788f6683ab08cc0ea518d86c646328bbc04f22ed48e62a2863ca46f05ec91ac8050e8f210c3a3523382720622918c043071548be28e863c906f20dc30c47f190161fc23c9c8430f2520ee30c87b5107548b6030806d07c948ae03685650785038e07180df005d0e2e1b9838aa4530d8c328815d061d489e272870709f14896107880d03721d463d58750a447086c8db52218d260d1a27ec4e509f9487e2e485c70a5948761b1815d0615486e40288419086210290cc6d70dbe1ada8f1c3730086048c8f1838aa42f13c432b83b1096146de272870709f246dc1b6521586fe168c2965213809a1db21a4c361069113fe11084fe8ee71e743b95211a41a08740fa81cea41f0b24017826303560d2a2b1c5630abe1bc2157c22d055d483610e8186a4171a4c1a451938e16464a904c54f00b215dc03f920790421cae3ff872aa40b0354144434b86c20d2a901c3610d260d2a0e8c1a303a148062d180a504e147fe37a86150d5947f629a8576a3f717542e8852ca3f328ac05a8b10a3ef47dc88b83cb221147de1e683c9225547d652d80b5167947c653780b513e13ca678781751d813c9679291f11e5210447a551f19e4a47c42078f2ca3e70f3429a838aa3e310547924f398882102a792cf3d1e72106c7924a7fa2be29fc18d832716e529fe8af8a8b063a29fa8f7c6df0daa19e28f6c15f095d47ae20b8413223d47a601f838ca3cf07ac0fa8188871b14ec1c647b58ffe1ed28f2c1eb03ea063a3a0c7ff0e81478e3db87438f3a1d0a8f0c5bf01aa0a1a8efc6f70d0616b426886af0bca4776426884f1055476e37c91d984360db28ebc5bf0b5e17928eac6fb06d513ee272870309f51e1e4248786832316bc2d88c54831b06340f68190a3a7045424151d18d821eba8e7c0390711473604d8404a39706940d08404a39313c48b4802f033e08128e3c79f0efb21643be51c590061d2e427874aa387)) (q (ReplayFast.packedGroup 6 0x45ac079413d8e0608645b9412d825a04f401747538ea603ca9adc21926b34b4c07a5357808e030a9aac479095d48ce2728153246613f29a4d34903520b029a9c05704854d4603d817ea69307549a482c2a69f1684138534d823a08240dc52e5841e4b929a5c6830d5d4d2630584c4a68f0124045534582c20c2a3eec7dd100d469615291a4a6870424160534182d212c299fc15f0961491e27c92470d594cf61088b72a4931be4924533b87020dfc26153398346073a8e7c1f502b6056492f92df239d4cde32482fca66b0ff4999c1ad098d48fe91f818f031a04f48b2523f810202148b2923e9263007c0a447db92621f6a998c07101e94cbe92a80f497ef1a143418bf6a65b1d440dd532b809a030a994c81d102106660cc832ea64f15dc40e87aea64b0124907802ea647491c27c53218e8e1e8c1b7531f8ac20f02946c69125194c760ae818aa55309bc13585a325514c6e3f78804a6334a0c21d47f58fea200a98bc79d09794bae1b692e783762ede3a787a69737035c0794b8fa5ae0e2a5b9c5bd01ae47aa581c8350f524a0250cc19f034200ba3e3c15102fd0a0650c8b0316e60a0422d8455171e2e6c10b80d7017203cc39787d926022edc97386c516ed1ce639c87c69767087c497428197664bac5c785b1050243fa98ac20506060a723a9c7350ea54c4e41485e4a623068c901530f8272062a986c7072617086427e5279843249e28d6c21923594c263e4838aa60f122c2185305873a10f28ddc5bf01aa2004403877d0e6a20bc8f091bb01e54c0e36b86df0d794c0637d8b76a5ff1c3497c51ad8e0e46b297ec6530de14bee1f492f78b8a10ea303c6070de149762e28286a37709e42f251ada4ee476a5d7c577175320743ad4b4b8d360d2a581ca19160646b45c78baf24ba17bc22a8b9b17520a7c5a54ba9841602dc06b80f30e6a1e9439787d90502171421d83e917524a5c8dd8bb6a4bb2ecc5d78a19160646b497b925d176d4be634986bca5ef2e3c5d985ad14322c0c05b828125eb032478f52f3832a06ea941d25501e52ebe50c8b03235a2e3c1059283175d0f4640287c507a14bc606a80f2a35b46b458152e589b61be427c51ad94324b9422d8bb304161c148d652e59432082c5d7870725ca0a7c5a580b525694b9650c8bb3175e1c1c10592e4a5df06543428330a31713c48c552ed8df6490a140ca1905022dca921c36d0d5e2e8641c87a08503085c140924308b611545c78b9b01ae2e8436286fb176e02e4079872f0fb24b9e21d83e707d22ea4968c69125292e86140845b171e11545cd8b8181ae2dde10b80b925612dce93e8bae826b04d4094802e9517097c19849318fde127a497c70d23110a0650c92eb171e2ecc9218931125e2a2c1a98b770e0a085c2d880b925024b4495887a70f3e1e843d28b4b019e078406980d101ae1cdc3ca8777105e2e6c07b827f050217942f185d70002097441886c9053a1d6419782450e2e0aa45b94a8ba5d62e3c92192e7043e13b45d98bb70dee16b410b92810f461e9c3d087a50fde1cdc41c882f0bca178c36686c90b7a16fc35786ab17362d2c268861101ce0d945d481a5040a2e8454592ed00f611445c052ed842e2ecc94087a70e6e4bac5c780b901ed2e860a5925f0272057c05484911742114407b846917020f2c25052eba5ce2ecc50c8705042e46b68d69280a57301ec07a51ad8f4a20bc3d387df0e6e113495c91aca5cf2ecc5d7870325cd4ba609c818ca5cf086c972d27725014b8e34892e1834a4a3291ac4fd246a05fa96fc0c102860732921d2e11766286414f8b4b01aa2c0c106835f06ae02d49218baf256a03cc362872f0fb2116c5c792df08aa2e6a96fc69325bd4b8650c8b0306be490c5d7925d8e1a4972921cb03041e490c5d9829f14322d2c05a87072569490e50c8b030e060d7c9428b8f041e4b842678ba90d2202d492152e1a38a2c0a957c705255d4a4e3489292a5bf10ec1f383e925522ea296ec17f25b71d1c39952ab83c24ac2921c35725624aac92152d984724b5e3b087b6a5ab03dc969d16b09f94b4606a825f01e64784967c77d0e5d4b361b5926102fd4b2e8b38310a593037421e525da50e1e9441787a70fbe1cdc382820d24ba4ae45c780b72562035c5cd8451170201ec27f8a8aa58f16bc8f552c5a3d203ca961c4db23894b0610684db236d132634e84c8a38b083c05a923d238a201c0f0873501e54afe1cf92bd8c92055c24f52bb82ba0c3a936c5bd24d94ae622b844d17022e6c2de92b781ae10f41e585e6a56b035495852b3809a0312958c36d24fe03ca957d287255b498c2f252ab87ea4aa60d784c68ea31d4442a52a7833a1a2c1984ef59dea09ec84252a583761d363a680f2a547188c35b52a183de07f40c4529f82ba0c4294ec26f06994a6e93f836ca533054c0bf52978df60db294ac1a5098d4a4e23c84c0a52316f421d528f8aca0f028c9c79523254a361fa84c6a38b083c8e2525f843a04e40e6485b8d0a216c2df825f10521df43ca925f050d4a2e3be8286a5130fd42f4c1af0d3a131a2f1c5e90d8a178a943c20d25014a16107928389b246da940c70506d949fe39b87a6a4fb086c93dc70724f30db493bc7a7101213f293ac36d050249ce3bc87a4a4e31c1c1b6526f81520f9c21851c5a47a47140dd526d81ae10ea935c82f0bcd) (ReplayFast.packedGroup 6 0x325a67bc5f719a3094c64a45f7a7d60d842fb8dbd1a42379402283cd1a66375c20883890f6e1d8441882cb05a609ec67b8dab1a8a3342699d3eb1bd635c22fbcdc31a3a323c69e85f90bee348a2fcc0390a9e0f2c02c8375045a10442ca83890f5a1edc3d79195101e1cb46c145f78072323c2a783cb00b20dd41168deb1a22165c98c88210eaa15d42bb85fb0bf217dc37e85dd102e1fc469983890f5a1edc8ca872d07524e1403f4d33883634ca98cc0390796384e3da838a9b7700e41e5875f0f6a210c20f84111b75370e6e18e1f0796384c4214e1f8a9e0f2c1b287af103a15d42ed82a09c2700dc2a783cb00b20dd442587ad0f6e1ebc8ca872d103a20f403f807d0aea15dc706c21101ae02e437e85b10b7a47aa6ddc54f079601643ac875f0eb64654395881d107a01fc03e85750422035c2ee93189a0f0d84418827505960b4c6738d071a8a36ea6f5c36106ca168c05282729b07207441e83a90bf617e42fb807f0aea15dc2de93850dfa1fc440b4d67806e0b5441848598a9e0dd470940af99864fac057852f0a8e15241b283630a22094403083610a2600741398515003e0b246f580551ace21646908de51ae309dc6ac4d679a7238ac6a7c2771ad521661b0836504e6360c6888d711a9e35b401b8e0d05aa359c41893b710b1360e69683cb006e360c13b8e2e9b0708ac2a783751c1a360c16a88310eb2384e8ca880f107a16642cb8433080e37d2706c5f51b0537ae65a8c951bb709dc64b4d7fa65215da67fcba90ae932a612a8cc2815f02bc0f8c1f11985207e2cc83ee83e3094c65440af815e330c36e83630dd601c440f83df03e235fc67f86791b3205d4548831d158535fe03881f109161b74375867106c636649f38cb995860c6c5e7481f80e24fac1b0836306ca3f14422839b0026005400b803104a2146c28e855b04e60b2465c8e131bb634b467f8d611b060dd402c82270a6e023c16980fb0e2e1d6411c46178a36101a0f8c1ff03e206246bf8fc4815f330c129881f195202bc1cd83df0c2e37ac67f8059078a384c70f854f27e214cc41193e70aed37ae1ef8059078a4fb467f8e131c1a4fc43e1883d08664f8c6f584151c314fc601a872d00fe05d46cc4dfb8fd21efa5d7c537175e20c240fccc327d6376a30bc0af07360f149f5848b090e376c0f886dd231207e437284c50dd619c47098e1f1c1a37ec2a785f327ce14cc2bb881f104e185c26b84d119014d0e01b88309aff4fac0ff836103e20d8c0b68189091604fc9a18ddb19520f1402c8e131c3e360c69682d5006e35fa9f7c5411ec30b5411c4d7f90621c8e391807e9ab70c744ef4cf384d6353a672c26d1a9d32f607d82d31ec102be9f5836106c60d940098015002e00c4028804b009e094428d851d0a9a156c13982c9197202bc6ac82751a4102be1b0836504e602bc676827519e502be1b0836504e602bc64a8275192d02be1ba836106c60b241b2827300b202bc2048d5b082e02446998cbd0796389265ec22700b20dd41b0836305924fc48ca8717075203f407d8497090635fa057d3ed1b0634b411382d301f602bc41882390a8238b2057c7590ebe1c5c3a080af024932e61b0836504e6339465c8cd11996324465e93ef07960b4c02c8407106210cc3ac919510794fc639380b900f9356e6ad82751a454fbe6728cb919a2332c6698c91197a33141ba822d05a603ec02c8093106200443af53ed8dca07e424284c4a7d70d8c1b293e98aca01b412853e79b32387c3308e12a7cb162433853e386c60d94201840527c3146c00e8250a7bf022c00e80c4a7bb0b2c96c91b0a7b72edc0dc43a38a9e0e8a9ecc06307814f5e049859907e14f561b0836327a7045430682c8a7a3012c1cd53cf8bda0a829e6c7850da535361b08365279535160e483569a1f180c1614cc39a1e0d841b28d4d04ee09ec6a28cc3279702641354f6182463d8441853c98796153c9e3c05907514f16020812327873d8411c53c1891619d29dfc3c70a9e47f29dec55907814eee5b5831b15014ee630c93b7904e1d729dac5bf0bc94ece3428814a763055c32482a5062a0bf48ea87910f3d4ebe38292b1842e4ac29d6c7a90da5181e30586068d5f1a1435753ab8a9221129d4c6230c6a47ea9d3c22102be4e968c493a38dae12c29d0c6430cc94bde06e92f6a73f057c0c4539d8d8a4c2a9cdc0370a820b6c9ccc07f0e4608e29cbc17b0e8e201427e5395835e1a7426253938e1218ac33a52478df2491a9c8c7110ce94e3e388923aa71b49fc1b7538b8e2246229c4c21917354e1e324815705fd4e160a98643093920663cb8818a7071d843ab53818a860e2a9bfd167005e0ad4187537d8b7a17928dac099046246d29bdc31f02a2191417f5379832232242d98c50a27705a4259510f8c8619a2089cf25109e443c20f913a821f044c08782049677135c26c84cb16754dde23c84aa9e833d0488a5235842a48d29bac1a3069e072a9b9c6fb0d061344921537186c2068c102536f83460d2a9b6c07b0f8d4dae122829ca66f055c99b536984be4a9a9b3c59104b54d960e28008a6c70cc49b0c7970f414c9e9938388a623471c143527186a64c423bcc21b24e11dd612f827f0eea1de43be87a5050e1b141b6535f8346482a9aec3151441074610f81d0a627205498951bd84161cdc3a791bc96e7))) (q (q (ReplayFast.packedGroup 6 0x13c42778dca9c5f0f542474e2d86660d5a715c41d2361389e31c86ba9c4b0c3c18882b7049a14b270fc145039d381606e925c9beb1b8c36d8df38c721ada6f5c0dd0b8a4c426f3c0fd0be648226f2c7050b7a085c6f1cdd706dd376e92c85e690331a2c40c91a49bb31c141b44dd7a4d61e926e9cba10d5936f63db872d1b7a17da6e6c10b090533361698ccc9b970e048e94dc385be08e26dec7af103a1edc39687ad232a153c6ab80590aea4cf403e4dbb80c60ef2358c6f90d6136e626e80b704161bdc95592ea9b57190c0a98701064e0dbc3d187470fde21040bf849f079619aa1a5c69d035e0d2a6d3c6fb0d06490a6d1c06d251d367e1a8920a9b1f1c3c33c4d8b80b60902377c091082e1bba6c4c2751cf5360e2ac83be9af70b1c29182709aef0ccc9004d739bf611c26b8c33304e135b634884c09ad7168c2044d678aa2015c1204d5986660b1a1f7c0910b2a0fba6abc54f079601641d34d4f879644b26a2d1790e350fbe20c83ee9a831d0c0914d3d883e0e2269cc65b227534ce2898511087e0efc00e840683a30d4c0e84d29807a00dc71e4d23a49e46c2690d1790eb534762a18d1b808a08e268bc8470cd1335e3c387588a03335c3ac82390a0a1404157917b047d335e8b8878719ad344694b8d078e421e7a67bc20d25d533ce08185fb08ed211e3d4884699cf084c1b74ce58e0219a442387a906dd3386380836e8e4b1c943db4cd7847e334e28482ae999718e41ae4cc58e2e1cea661c3db0b2132de00b8025018d32d600e80c69953011c9ef4c9d8f6a46c264dc4e908e9325e2ac8c9094e70c741938a72992317b42c8427380ae01fa0f8c017003e022a057c017004a031202accc31a5a32a429b81f1006e01540578d9f059620c43af87b5196e3272057c055015e34b465485371986326c1658ce480ab34b40578055085e09cc6c5827b199509ce02a8429085e34b40f8803719521034661836106c60d949ea8d9f059620c43ac919719220b24012801f04a2146c1394c919a5a07c401b8ca91986367c16588310eb2465c9ea8055085210bc206836106c60d9428e852304a20074139c273192209ec7028df51c4e35b404885990ddd32466738cd719a63384662859501261bbe25a83f0815f34b466180af0dde324413a827b1ad9324666180af1a5a331413b8ce68ddf33dc66182531922327466180af1a5a32a429b8055081a4fac377838919e6325c13b8cb499e71edc3b08cc3015e32446968ca90a6e4fac70f8d5904ee341a64eccc3015e34b46ab82771b99324666182531a5a00dc01e804500aa32742178c90995332a47158d2d1952330c13b8cf299ef10bc02a4cf3815e35aa676c09107dd32de696803700aa103465b838899a3153c2ba4cb79952330c9f583cd0792378a658c23925ae0e2202accc304aa0152652c2db0471328601c838b23a201f264ac7c10ea9323e3d6838a975346443df4b8f8e5a01fa377c3c7079a3282057c36106c60d9413693e104d5015605780550dde14dc29a8d1c8ddf372c2a18d3880ab02bc02a8cc28dcb1eec0bd45f9808a17e411c45f780b201fa2d4c04102ea4e62116c5230c7901562fb80550596367c2d4822d1a720b546c4422d8596367c9f586e51a4234f468b85f504591b961658d9f05aa0b6c6b945a99a3a0b546bb40558bee4fac02a8dbd1b9634742a78253193a0f2c01b82390eb620742bb86611b1d165e5d4857280ab17dc9f580550bea32c42d48d211bca165c1e68d331ace375c3af84110f6a210a2cbd3eb1bca35143728ca50b2e37ac6ac45a9996216a469e80451b4608e433085f98eb620749df45a9996217d465b822d84a63254647854f045a0dcc2fc8d231bd634442cb93190ea901562fb80551a7238ac02282390ebe1ed467b838c80ab0dcc9f580551a4235ec6f28227008a4f546ec85f304721d643af875d0f6a209c425838d0c361bbc2d4880e80ab0f1c64d80551a7a21660228b8e80ab4f541e3854f06e60d841b18365196e34a42f9805504a2146c28e82c9004a04241398ced1a22010c115859724820e2a02ac3c706e60d841b1836500aa007400f806105923254291884b04e61eb4688822b10b132de02283c7171f2e3c11c45f7a7d60d841b185f71a9e35c467282cb1936334400f80610592180c6e98de7196e350471780391b7608e2668cce50596326c6c1836106c60d94128851d0592042407c82cb19e633b48f18d1b02ea3342679c045171e20c264dd3eb1aee35ec68b8d8b008a326c4184ce586c20d946cf8d171b1633cc28d827719c9326e6dd8253193533ce1b0836306ca094400e827719e5367e1b0836306ca0b0c160851d003e09426c1c36106c6374c6bb860305860b8c6d34d71a7d635c46de83cb1b0535c69f583c7079a35c26a7c36106c638b46c4860305860b8c6dc45f78bee372c658cd391c56094c65893eb1bc60f240228d4f1be6104442187b70ec208e41668d9e9aa702641394d4f9bd6353a67bc41b1c4917de2fb8d5319ed360e1298c9c9aa7354c1298cb49aa735146a98ca584a632926a9cdeb04a6376a372c04506e61bbc11683610eae1d8441882cd04ee1b949008d529a8b0f9c37246efa7d60d8c1b2854d0a9e09440308ca08dcb1b941b086ef06c60d946a2851b0b4a094400e826a9ae3094c6504d4586c20d9413b826d04a6) (ReplayFast.packedGroup 6 0x362aa54c1eb09891f6e3ed843ca94f0c9c18d8bdc8bc308542f04fa79f223e641e38fa6a46b054491a54a583ea0c4a38dc15128591b06360871aa9470e7ca50c643093d527e38184fca3ef078c21e4eafa3ee3abaa4ed1d517424d2a7fcc3cd07963fe2a4dc54f175d526602291b0a40f01649038cd0a92f0bb415c835c8bc31c0c2f084fca92b0e4ca49c63b0a95524637d92cca91f18ec1cb854a8d471a8c40a548d8aa60eaaa45c411071946fe21591be8f7705fc3dd86689a43348411c548982d20c42a43d08b20f60f1c84054859e9a3cb41e38f34a9073d3472583cb1e6944c675b9121079244c26c5c5531b1544f689e8f4d0826448219ac1110669520610691d4a8ff065c996934aa8fb3ac488c83c92259060619982ec82fb06040ec817ca8f72aa41938c08a8f30ccc1ae54778e024b326acc2e31ab151d68718e8d079a4322a39cad7073e2b32966c2132599517604b945ca8e3012c045546fa0023b6c2099010a5d71bfc975546d8c8a4eb2a35c1af069951a691d80c88f9719143e5936ca2b30dac423866a9d5f3abc8ac8e9c866b0cd416354678dea185433454658c8a05448f954638dfe518610a84fca34b004c8d254579fba515c72d545fa04240241e39000a8bb0704061545b8822210a082c04d02091ca63b587c10e5150fe20c843aa0170054a1f4e699cd20f2480554599cc63ff41e49004a8af0f247ef5455867209c293bc21324ed514e1cf849ea8a3086c93b46878d0e0fc2a27c109058951360048148a8970f2c1e6910aa4ef1c1c8a9d27722a5481e903807ca89319848a7410583920412975d2eb09f9511e1228310a88b091494f54438c8a19aa90dd21b09f951060d183488bc3201c41785e09e2f3c5c2088f149ff751047fd84191d99510620f84111da133162098f1e824b3314092543f803a022a8dfc441237d50f603183be90a71bec4295233842a48ca42fc59b10bd505e10b9416997b010465e45f98a6a17e22d4c2d90b514db6108936ca39f07b48e752b5842e4ad20ddc4cf03754fee02093fa8b2714d42c952fb81ba4beaa1dc21725e146de10c91b6a86f150ca1b541982ca5062694c0451a5150e61069296909b08848e1437386e62132425c373109550de0228388a86b08cc118943386b20d7ca18c1a306994d0632d9340a85f15542ab86f0a85b191417e542b88f250a60d284c4a84f44a489384b52245509616c82dd1cd1508e28f85170b21508603583bca83f07d40f681cca83b15741df541b80ce0812a0cc24b0621505e1b391c7240922de30382c682f7084c0bd48b5916a22dc2965415841a085c10989d8a8271fec3f352b78b7a035c3d387a50e6e1f7c41792b701e9173e2e7852ca82316bc37b85e4a81f035c2de843ca81b026413853ed8db21b8435b53df8e1219c298bc4cb2479214e268868326964dcc42981d7262d4f0e31986768377065c10781baa3a70c7418d8ae68e9b083405a80d70e9a4bca68cc6ff221d2cc616f82d71a31164e1e39230801f4f0c0f981fb09de15a42c9848523a6337c6ff800f0232073470881b516624f7c6f793e3a486359413c8e1ca7bf12d420b8b24966315a40078e11036a13c427784f3071e10a45988deea3a7164c2428dff0916340c70885491c3a10b46f784b5040207cc2778415085e493c0c48cad157a05d46ce4593a7860dd49f684ef09e615a49ef8dc70a6a474c0078d030912503466f8d311c3a37fc6c38227008a17ec2c9880f0f5a0e242068411239a37ba2c9c5930b2a4f8c6f7540da3a6340c9948d311c3a09dc6dacdb506663592a05c0fd01f63602a04c4f109de501e3008482a3a7371c9e193df0a6a010c1c587b70ec2046424784f109de0e048e98d871a620b4c11c540581fa4f12a01c6030c793d960208f65047150060e49212a7ff0ccc13553fd86664ca29fdc2d904714fe6012801701854fde08c849299ff33fc11c4dc38082370a9fac62b06bd1cf6360873ca7e7010409153f18112063a9f6c5510a9e4f0a9f5d1710e4d4f9e04c826ea733015c9cc53e389de13cc04d840a885b13bc279842d23994f8604c80c6a7bf0f1c6e34cc99992490c66a53d583920d7a704c2c50699365625a8d949adf0c8469fd32102f534566fc84b51c11003e69f8d6f001e490c13c8d149a7f34fc6b7c00f248635ba715c025029135be13d82751add11be38b846f101d003e0078d029a6f2cac2678c52801f384469b8e2b1bde121c70b8e230a6637fc2f98e1727aa4f0c2a8800ea7ab153c007c00f0b2a38729adce230cc23672377c0d726b5003e25a83770dde1f3c3e887e90eaa003c23b4e2b9b8e34dc7088e170a6a00fc71587b70ec2388c698883105aa49746c353c389e213cc6a5922b1bbd373627884ef1b994ede08482c6a67b0a341284d379a6e342e99e8d0a99e712d4679533d84f633c2994c60302120b941634d378912122c70e8dc7265209ec69b532986e621343d691971bde1654377827b1a554c66023808aa623016c2a983a6966312d45988b35073e2c5a975d21b0cd548de0a982150df248dc27c52ab882216543f387e90f9a1ecc1f8800307194a3e1ee8dbaa4d72e2c57d84cf1711497673d848ca49f0f849e84d419a821eda921c4ef09e6490605285a30815478e30182c6a34b0074061519197421aaa8bdc33306b144ee9e1811e9cf7)) (q (ReplayFast.packedGroup 6 0x4c3c031813503154c3e1be80bf018204dc8b29591286a019c09a41378a425382094c6d9017e03040948137031607f4acd9165046208bc0c4c29d054104a636b933f0dba4c3cac981290a3200ac29584830c7a1232094c0bf018245940c494350252038c15055938a2e14a431e94eea86b02fc79c8188a61f1b7436a930f017e0304acc81f50306564ca1a91652b370e042475599817e3ce40c555978b7a3922acad29b01ed4c3e0fe930eab273fb40e75591a73e50840c4547f841602d4a3f42fd8b3e100a0efc7a30f3e1e4c3ca81df05f9563e31586be9bb71bf46ed558d84a6061aac5c6390d7d454e380821b22a5562670292f7280b1f7c3c14deb9bd61de2007c00f1c2d4ab638292ad06d1049e2a194048243049c0028120aaf7150cabd54cd8caa533238dc31f0e35530632994c0a5931714964447f8d2a11faa44c65b291146fe2cd91bea6bf0d4c9af4dbd879636f2237c37908dd4c561b293149f833c4478683c71e153ef613d8fbc9a6f34dc6264eef9dde09ec13c8fc09ddf3bbc13b8eccab0f166c201508ba042422c7a64e5984f639622aac5550bb156161d69340ab0705fc9308366ab0307d426250858ff61ec2658c543008a32c277acef52109418e8318f12a4b71c0c92d85e4aab35564a9550639f7a09e47654f139fce3c4c13a90629cb309e47df4e379cb238da77acef51f8e09e476a4e5984f209ec72c5085a10a3d1413a9018aaff157422285d89c9355649404e3f9c7e0f1c7244dab842636aaaacd2632ab1207e049881eaafb3c647f7827520d5482602d9208aaf714ec29a9020aaf314dc29e8543224155de3d6919707e138de71b82771c6555d618e8a92a11709d48454d899c9636247334ef584ee3bd2ab9c53d0a62405a14dc29b29f555c67b181751fc155be8b2818e9dcb016402b8ee4aadb016402b90429ca70104729556b8a7a08e2737ce6f04ee396a82ed05d04ee3f72ab4c6370a95559e1938abe9baf1c146eb9286aaa330b418e8bc294cb438c13d8fe48dcb0c7c372479994ca55423c0d36904be1e643c08e049fe73c7413d8ff294cb0c9c5325565863a0c9c54d554f84be38126edd49f0ae2376a8e9c5710bcd251e8e9954f064e2a62450c8a1128d558e25a8964aac30c741938a9091430c9c4505259a4b2178a799c3c91e65557e0a282eeaabb15445d7555b8c5a19d2712cf991c49556638285e4aaaf2fac12f8b5eaaab0df41bd83e4aaa71a0c0cb84d509755546586831b14dd553e8e98bd8928f251c462554d95de0c6c5ef554b8dfe486c68c511187923c9a792c1f503fa029c8b2432fa85a077e0ef832e909f069492f41139e4a044c4278421083a4442423c84728cd48ce0cb9232aa93016c121554780f605f2aa2c14503a5550e274864323e552ce0f6918890471d0c4114b6381ae03545b152a3a9664a8c90f5541908e443a17fc14b05fd42467c1909105a63f6aa9fc21b09f954eea9d953d86420c8c4f8553b85020c9c4ee4b4586460c745a25539862a2d3a9aed35d06460c74504535da6ba0a02906c13724195236322831d22b1356e02d948c944328841938d5a944327c418d8a20aa6f0edc037553582161232a99cf3107963d0a951c6e10db24a8a145c0dd051554c61e38cd094cb0c7453248a1863a2282a97cf63007a3b02a96d0cb21b60f1c86149478636251aa95c70506d554a602280411f21549e2ae83c2aa4b180c16251598e024562a91c31d1535548602c80572081547e616832715652f56321864517a95476a0c937eaa37445475683c92251546687e90eb079a3a52a8bc5450ba554562ae83baaa27008400e80130496459c0375511a00a398c1e5901695632ac41938c28aa1f0c9c60a5157a2ae0a04193889eaa0b1c04a82550d8aa2410269fc1531a7d542e1938323150154261918bc4aa0f1c043828c2caa0b1bec64554dd89ba13546244bb7841a53745db81b6aa07025c04a8204aa03013c06154ff80ce0efa8fbc643073e47dc24f54fd86ba0ba2a7dc59d04dd53e60508204a9ef0224a6f54f5843a04dc90881cf010a02040cf81a1005e08cc1744d9f8566367c0fa830ea9e74e142349394a9e3123c24a86010c7953be1c0837b091953b61e68e448ea31a0c26a81970ea12e2626b84cd171153ae2ce826ca9d31fc43d354e780be05aaa72c5af0b622e429f2c6d90dce4f92a71c7df0f4d538601083bea9bf04fc0c654dd841a0daa3a8c1b90ea247fa372c1510c8a1b92a6dc32105014ece9d9879ea9b311a43f79384a9a7534c18954d78c664e42a6ac4ab090a0f92a69c1f5069953460268148a1ef18e49f64f99845e08cc18645d38aaa16422e7c5d30b9d331687b8cc521dd032e00d8029019539567c88f990792395240cc705103111fe23f9428a99f4ea49f64d3f842634faa66c245299934fe08e8d3ea99b0adc18654cb895e12ac0b383bea9930e041be84aaa98f08cc1c0860d0a5953162c78678a9871f7c9335443863a510a803d00707923ffaa60c47b095552fe0d281cca97b03a410254bb82be4d52a5cc4211e4d1f6e06e81570fb54b360a992cc865b1a1419654b7864e475293bc32724ed1f6e1cf86490fb552d607e8f64a96718d49f646e58dca19a2a58c33304d952be37f84fca95b0acc8c6532382d20c4a358d3230d6152ae0ab849ca44b489427c47298e52) (q (ReplayFast.packedGroup 6 0x26cab3ad1ab120921ae91184db099a21aab39c21901e52dce10c8b7309f159be0af966e9383239c4e088f6ace3086492d566f86fa0e04256496586fe0e044a684c912c959b61be838102a2054c4a1888b9a7226b2435c86b2c96222ab2fc5290a2e0dec1c0848f2cbe12324e0c9c1139959ae36a84c09383133c4e048e791ce135426d89b691cf23ac26688e6acd31c4c91d5667816e4bcab32c1450925598e15982eaacc314a428b938f2cbf051431e565d891a123c31c8148aaab163caaa565b82be12b2b2cc2212715595e39a88072b69532632794c8acab1c3427f565386fe0e046b656518bae0df41bf80e70891593e0fa81ed039d59361be837f0b961122b25c1a5267559269c492cf1c093ed60738fb4a0f70acc83d5647853e09ba8f1d1e3230e04443dc45898b12578ab22c18105dd51be10e93709ff73feca3754bf843a52fab21c6310ced59061919450ac7f158432d93d8a44b083c2679224a493136c1079248ac7b158432793d89a6710a469954bdaa0652f2b1ac2db220108b6289822c822b4c8c08a8f66ac6758cc18d9634ac770b6442c557b8dce1b6433c5579aaf255ec80085311ffd58e680b866120355126a24914aac6f1b5c2575635862a2a22b19cb7106422a6ab18c1c929a158be2fa82b090b3150c42c562da30e4632b15c15f2c53193c25747dd81ae499c3ee95b487a30f44a4f54af843252baadec5f505a256f2991c65b264511b602c8379232a1c5c23693c89ae735cc9e456278aca46341285625887e5082b11cd57233a359ab10c43f2b91587e05285a304dd587604f84430809145628e85150b2134ce699843f0736004c00a8617077d565610695952a554fc6110815d27e1586e328929eab2b1e9c39b821701ae02d40794e19842e02d4aca4d61a4fe03c236ec6430db91f1e18d87c69a5b18ac35b4cdb9c32586c6b08d4d19b609ec696561b84ee34b297ec4f125f9586630382c8ac2f02f467b410ba94e2baa07bc049021503c607881db01ed56c637e87a30f4a210441795b10cd558560fa8348ac271bec0cb84d519ed584606b93aea65f085c3fac0d7265e503a25ec4f90fea12f29b1d287032a4d8aa7cc26b013a53e2b07c62d0ced46ee328867891571c0c8dd95b4915322ac454802eac1b5834a6d8ac2ac1b0c8c1938a82a643084c99055cf8206573ab05c57d0b0a14b2b04c5210a321642b03c5430a6e431a429c3e910a558162d885b31919580e28883c0ac03146c2898590ab4308c4ad055ff8b16363a83dc651061d0ad615a830a9e5b02240c64eef9dde41ec80082751e5935166a28240abfb45c411e55fb8426085c4f647db8b8a1f6aadec55105e615dc40d91710f0e090c00582aea41308a490454679b9a123296cc42f27550e3696c838c907f1bec2d795bd25591ac637c86b0865f17cc23b431986320a943228685065e20fca33432f8f221e5419755f989b6083c92355f7834a087c0e755f58c9e12aaaf9c62f0c3e14b2af8c3650baa1bc2af7c2e3231906b62ac83ba835306b40d455db808e576a42ac8550d5557b605a8a4aa65b4cb43564a97864e0c7454b55eb8d2a14b41ff84c6a99713a42268b228bff17fc300942890ab21543d4836ca35f193c8d7517da2fa0fb20d4c1a9005d120634a848107f614b2240c4810ca6532a1fdc3fb09811f2e18f87ca899306bc26446958d2a1a6429655e988f23122af3c4791869579627584e7012616641f947f987d61fe426f55e38e1e56daaf0c09b2365577e16f934287db13ac27383ecabbb17cc27384e908e1137e27384e509bd576e04d802e89bf1aa426f55d98fd257526fdcdfb2ba90fae27584e70b2a0faa1d1c4eb09d20e8a1f6c09107d9504e0da95d528261382aebc1b509c1575627384e901fa11caae9c3ed0ff3465c3fc410b821600baae8c0590749573e2fd82aeab9b16541f8531ba93e4c6c24f53cd81ba4f32ae5c3630ca21bc26b5c0a51ad5572603695c8a2ab0d5435f45798b0215e429650758032009c0635007a2aa0942739d07520f20f2c73940ef83c603ba7fccf271e620f1c7a14e619cc23fe480355c98aca0efa730ce651cbe0f1c73055c78cae12c29a7c33b269d31ae7d68f97081e3e82612cc25073e31aa304c6090c0a1bc22fec5ff0bfa1bc2aa0c2170e0255041b755c58d260d32ae1c1310286038a929c12f0282038a6cec0dd24a536666ce8d9904095706326864b0a5946e638287ff23d246e2adfc36f03c61e8c3a39350a6db085c18d932126d956f636486aaa71b085c9c655bb8d9a474aadcc6430cd556de3278670a71b4e3407a54a182a652829a8c21126a14986930952aab6b1c0c985440188021122ad9c7090d6d56c636685e6ab5f129403583c0ab5b193c25855ab869e4dbaad4c3bb2a2a569e2b086f0ab4b50bc2c855a3a3ce0732ad0c22f0539567e900829cab3b085c72441298252087cacdc1392b21501e24a9407091d566603383bcab23507c0c554e1842e0db2a1ac2170e0a4adc1b651d38dfa474aa02c25f2b114f362e292f7280a0a228fbc4eb0b8a4f34144482d8b7a1bf42b885e7105a20cc3f791f6a6cf4e34079513b808244ea987c22f0a4214649b351f78fbe47da076c217253603b236ec5710cd504a605f80c108b6087c276918917661b5436e8711089a115c217842b252a04a41be813722ca) (ReplayFast.packedGroup 6 0x16664758e19111d0dc613d8fee856308d41b8832306e21664014852506fe0e0448d900d2026405420781030bf612d423b87eb0fce1e3c3e682b127ae0ca41388fc692370dec1c0894d091e25d4014837b06fe468c0898431123525364a682e712e92626022854319ad25d6022854306fe0e04679437186f63f848618543008a346a11ac37b1312430c7f0823506fa25d4a968858846f4e3c494423586e208dc11a89891a370dec1bf8381218643548678cd721b133ce87c90f521f6335e2078d2319e50dc61c0901306fe40341bd83711ff926261bd837f070226241668ffd201a404c1b8d01506e233cc95590189313166418b89891a36094c66b4d1b9312166418b837d04b2346c3ac881b1a3a40149df90169a370df41c091710f0e1cacae7912693130c5c1798253131209648264cd787023edc82385432b9e335c68d478985ce0d7a2ccc31706f61e2417985988f130dec1c0911306fa442418b95cf0f1245e43958598993b194418649cfa2e21caa4c4c37b06fa3edc81e85f9208125e687883c721f925d612c831692cb14a428b8903a71e18f246ad09505aa437a3a9c37f070242a485384b521491666129903c871b05d47c8437186fe0e0480684b520250c5e294802d06f60df418b8eaf04aa516446a82f106e23a8c86591092082166401b854305e6428c9ee82c486e30dec1be831728fa2354178837b06fa0c5c757807d0bda51641138255284614a4016837106fe0e0429e838d006e0f248869113218640f42ca82f30aa6427416282cb2ad61d6440785f30c66446a1c6c37b06fa0c5c75794590a7a235417882550a5200b474e8e871cd6240c3a982f31cfe0b14165838c91ab0dec1be83171d5e516412a88d512ea51f44b287531d3925d61be837b062e51f446a837b06fa0c5c757945904aa14f44b28e9d1cd6240c3958c9d0ed5259629e802906f60f24861903d0e5645c43ac827b27f63c9c7c891a321d523561bd837d062e3abca2c82551d46442482085430b3244b41be837f224616541bd910900720e048939427255646c43d69171232e4d4c1f88509001a11da2ccc37b06fa44241bf9123062e1044a3e4317862e0b2c46a88590b31242e39b943a8b3323541bf8599201a103c80a459986fe166480648dd85660c3418586df2c29166603e80290a4a0e0480990150b3212d4138832912c91d4e1bf875291ab0dec18b90c306f63ff403e88dd06360c9c49b88d512e923761bd8e9d06fa442402c807d114e4e6c0c6911b05ce43aa46ac37b0ca2024caff897912e616bc88c431780fa0dec1be8917062e442474e8ffd006e08dc86183210646217488b837b04aa2374861431780fa0df418b90051216240c48b8fe10642237419182552cea405a18bc07d1216240c48b831711aa0b341698029003642d47c290dd04f64684787495f8ca257fa18bc07d1206242c18b891712be0a7c47f887d139e1e9c4c488090d8a17144ae84552a7e25b24e7c87d042e0d9c46e832304aa0c146c78974931303543d3879f0e6e1df414382752875257e03e890312160c5c48b897305425944122895d10fa2374b0885bd04f64ab246ac94d06fa428c1c090a706fe4294016801b12be17dc0b681492c96558c8544317922e14a4016837d126e0b1446a90a312be17dc18b909492bf0dfc85285430e5a1edca2d90ac929b0e041bd848e91ab24dc48b837f07020b4c152896511aa3e747d184b51f49235649b8917054a259416a837f0702235489c9143096a452246ac937122e0a944a6896505a60b5416685290a86145c1be837f07020e2ca1387b70e5a26244bc863d0d0653244af88d502725984453896d099a48da46ac02d003623540a495f9132359644b649898a5200b4162801b26be05240b685f69217398c743837f1d4e0e04755807d122e14a401682cd1cfe0b1c1948965096a3ab2481c039008a398a46ec321062a0c8c45389372c3625d240fc53b28b51f0674e87539d4e104475845e1920659444c041d1aca2242a080c6df0daa19d2049c7092ab501f61be837b07ca00a4292801b00fa024c13780c71de9024e2f68525003615a41e2802906f60dfc1c082832ca2095406384631dea044c138899111ba13240e88989228212d489b407d881a0df41bd83e50bda0f1401485250b1e09542f0826f0b3201f483b8277223101f61e2859906fe0e04a1b87ad232e01f47558e771d4e3ab425a93d680fb50dc3db872d0f5a465c8b880451962089c1b8837d0702548403e807f04221f0413a827720565794049881f27ae273c38b80d7227e066c0808752a0570dfc89b49cf8422465c1b895e50126207c9eb871701ae12dc0a687528f83417c83e902b062e1cae2a995488b330dec1bf838120263ff480690151cc63f1c25a8039070e024c2cc95768bc310341e2837b06fa0a0c2f090051ffa3edc7318d8b00721c941c345e18506115c206837d06f60f942b483c506fe412c88490c3221a40f474e805b1b1600dc3b591710f821cac3ac931100fe10d419083272ad6273c2f089c8a09750dc65880450f5a1edc8b8872d2cf2362c818904b1cd559e675190cb20975484190807e91bb0dec1be9129222a40548258d8b0e4a50da0e8c5b10b5e26044cb85bd03a2375c46e56778dbe1ae2b3ac53510b9593610b967501ea033cb2656758ffe59d24a5c94b1a72))))) (q (q (q (ReplayFast.packedGroup 6 0x32ca64893d02a61e4499780f5073e1cbc49b87d90e42221c21d863f0972205210ac321046e21cc06586c10ca2535c06582b3193a091483d81f50ca2367c1c0837f099208544db829b1382488a10ac0cb0ca2367c1598c9d048a41ec0fa814b07020dfc264837d1a7225b41098215139a0a6c40b88ea853700a4292886e842b032c3288d9f1f3a085211bc0cb0d820c84109816d053608dc4028433019619441be83811a72008c00d8921053e24b41b587050ea620cc2f38569112a01c404580f5110e1cd4494880726152256122825a8ea7032c40487df2b6a499c4948887122d08de14d86c1064208dc06582b3193a08ec3288d9f112a3e743a9930b10021df46ce91ad12191d4e06586511b3e3e741598c9d047624246ce877d0ea52256065865129ad221e38894c4846f032c47c82370e0a257c496423781960e041bf84c906fa34e44b6892102a624943288887032e234444a8e050f06202411b489584ba49c444a4237a61608da44ac935112a46b44944895819625949c8488784261c843a9c79f29c10a6e36083210ea60a6c47c891f112a538444387a6912b1c1c38289a31251221e40487372a7e1ffc494807b08a2245a14dc0cb00520df41bf907b056607d40fe8c9d110e0a6c224488781960acc83d81f5029619446cf838106fe13241be8d3912da084c01485251336269c40b88e110df0d3c66b4817832e34423a9c0cb2ca2205a360c3210636032c36096510ea6035c49d8817900a247a3a9c31b10ee0c6c19086c101961d4c402c2b3048a32723a9c32110e51b0606586c10ca220143a98d9f10e5201606780cb005214941be837f01aa035c47c890520f60acc402475391321b0406780cb005214941be837f10d621bc439907b05661d4c402c1f508921b8494e47538196194406e899f29ae247a14dc6e105360d32360c8fb01aa21da340c651062119a6340867f1021147e322831d0cd1145e0cb84d32c2d0dae49685bd123d0746360807e82fb084ca9540cb82fa032c0e88817139107460be851703a20daa28bc17d112a035c4eb89c906d705f41b588c50196594c4de837d07021c1ca2888a122ae34e467989b1246623ca1b5c17d0196595493e89c8842b54fc40687a923b105f60be966f13ae0dac10a889f110d0ac649b807b10ed05f618b807106fa0e040be8d3913ae0dac37f80cb2ca60dec247848d22b618e4158875322ae22e491a893e82fb0c5c292851f042a145c29488b513ae0dac065837b070201c4a3188050e8e123c24681190c7205f4192892091371034014837b06fe226a4ebc0cb102f5954016837b00360e045d9965c86d70854065836b13591d161a9881686d759bc45f837d070234e44a1831f02a2594c4db888f04220dac3a2817f0f2301c418b436b911e275c27387910e42345ca16819d05464d7c4a9421581960854b2a8d19111e0dac49483232a821844a774d198dfe49e4065821506d65904439489fa95e20343d4877886d70dec1c08639027e124a10ac21506d6227c065863929dd345e475888f032e275c3904215842a1d1c3d18ce7864e1c0467342158196085431c815306f60e0419393f702f5233606b80d511c259444664ba98a662ea441e4215842a006c0168149092e032c016837b2ca6501a10ac36b019633cc44f9157019633cc10a8bb3125108560a9837b07021bfc10a954b272e18449fb4cf386f60e0431c966486d70b2c8ab836b19e6514445f4cf399e62ecc0654cf3859600b41bd801b07020524247436b82a6190c1b548178e164be21b5c2130e020c941bd838106d635bc3d181191082205c33448ab843222aa4d1c4551259032eac9837b0702032c09f848e8df31be48ed87a7101254fa4a5c9a72ca2243240bc611092513de44789d7131a4c044e640cb89ee205c065965f11d523be11d8d9c902f032c40b894b0596239c1e289a30b5e597c47749a386f6406442c911883a322544d180d503a126a61a7933892db13a427389a89297117447348e38036022c18b48178196597c47b40cb89ee06cc40b89cd11c6032c4cb48e388ae239a40bc4f711c6252c45f89c9131a223cb3689d7102e33dc4e2832728ee01ec22c896c91170c9ca4048178dea0824b36837d06fe0e0440b89b7267613040c981f50dbe19f425995431359205e37a82092cda0df41c084e70d06065c0f49465102e250c321888a93af035c06a8cf29297238c18b807111ce1bec22b8e191101239e18b80230036022a471c1b3019710341bd837f0196044a0cdc19b24991ab6322871b2c5e19a227bd4ef0c2213dc46489d728c6201442083270d59226e8d981128d5b1bfc1be83810cd23464322894a89ef13dc30886ad0df213d41be837f0702136c473889b11e64cec260821503ea1b7c25988e30c8652dc1938d168d5b0dfc1c0821b244e491c401880d0cfa1a0c41c87a9098240ac45c44f78c22592c27b84cd137a49dc45c44f78df213dcb2586f91006203441c87a90d5a0854815d4b7129a26f2356d64b11721a0c3564fc788ae22a27d2c58b04b53e8e06b92b09f3b1c1c37d89cc9d5b08740e58eab83ea062a753c0892aa93a8e2c786769cd71bec9c64d23873e4b2268dc7050bcd33de2de85bf19e7267cb2889088bc3035c06a85e099af09bc1a24975a7b653820dcc20d032e06e24a6c6830df61ab248dc0b519ed) (ReplayFast.packedGroup 6 0x229e37086bc9143006401380c3046608bc11884ff2caa1b5436c829d03ee0d341ae957c913f116c22b80210032022c9874895846608c40f581ef069a1b84ad0402b899200ac14f8894913b07f414e489b8a5614644814899842e565a44ac5270d16009c2039075112a226444e8bb3113e02e444d489f90d202f444dc5b10d163cf444f83e91106085c44d93ae913f1a2c4cc96111111227638686910226130424286b691331c342938027080e08cc1188891134248ec49788ed03d649a4ae289b912aa134c3a648958d16225434585b1113202e444e96111349227698082171137033c72485b72b41226644188970b7a4abc8ef8e4910d22224109929510ca1b5427f4895912226844e880d7260100ae264802b053e1a2c230402b90fe1324015889511b21324345897d01ae02d49d7402b8d1600ac44ac45d131d1a2e07385d72b4100ae43f80270a4e101c4be84eb0b7a035c44a802b110e5682015c233045e4c8c4c1802b0042009c118801903ee07f4189863f0dae1b7c32884ff252a0d344c988a9130e253c37e815304221a2c0ce91f2912b25f42de84eb043e21fc119822f046224e4443829d03ee46245d9938f0de61b544ca8993069a191410b831d06de4ecc4a748878db248ea264c4c9054121b61cd8112899321b410b84c924f6241a264c4c9120221b405c88870a32009c2938231003211742f6845511fa0e6c09b84071dde3feca42841104ee3bca443d07509930a84264888724f5223e22782a0910f084c10d820d113a241c09488ca9103116c150487d89aa06e243bc14505d121ce26a894c90d7163c12d48678dee16bc3554819827e0bb2264c45b120d06be0d784c88fbb08cc118835124411f6e2e8829c8f231c049c6475d843e07323a9c39f0fb21fb421e86cd28a51c861a483450df316849f346c181364aca30ccda30bf358fc94f45e18aa214dc2bb45998c9a159a2bcc6fb1ba60da2294c01b0d2e1a6c2bc44f78aa64822264c23304621a741a640f7803607f407080e5031e03dc0c5437fa82a0d9a1bec7051bc50dee1bd8e91079643b21bdc3c9078e3a5a18bd2b72a55032e03d938c805b084c930817a80370c5c016801b0196197c1bd837d04b213da03ecfe122fe4372016c02d101a1ea403e801b1bb100b626480cb2cb200b41bf81b300fa0c5c03887050b310dfe03e820f293d00b603e802d0b5e006c86e402d805a132400d88f706fe51444e6437f82520c5c44d8996805b132400d80cb005a5144b2c88ea805b032c384801b06fe4b445d99451005a0e061a992f8805b032c2648529059600b41639229070258ac4b6807d19ee26b44db89531286192440c44c98992178445f801b28a11786264807d0036032c1bd83810e0a51441098cf72cda35bc72481190b5e273431584928993006c06594c911ce0c5c038889b08ae11443608981130a22040a9821125ba46aa235c3cb217908d678883c71e1901f603e801b0196197c294802d06f60dfc1c094c9046a0b2416284c90596178486a8fe12186162c2a18045047226bc4dd875d0c6611ac413861921bd08d6065865f046a006c84a45e18036032c32f837b06fa0b2c27bcfe12186432c2fc90da88773a141e38e8a842b0f241e690cc83b739bc746407d80fa076c461837d070234e44d78153062e01c400d80cb0ca24e4ca4889d283b7257c065407d8196257c18b807d011225ca03ec3170196586c1be801b06f6095ca9640298ca24e4a00dc1db003621cc7ce807d01960e04014962b042a273444c89b313a61f74455894a842b10eca7087a70f4a2024417930d138a33dca0841db90e6006c0ed927d1399076e43981db10d6223a0edc0cb0702076cb15801b10e63e7403e94e10f4e20243ef930d135a13dc227899f073e4b2414f890883b721cc00d8215117e1be44644029842a219c46488c3042e16bcacb87531161008e724883303b6530a00dc72100520dec00d837f10e60c5c0388023018e044c2f04023862e21cc3c887db089e008a3edc21724f62712011c87300fa0f14065802300360e04038808b2c56094c14f961b2c9a1cd4403930d135a24244a187db133d178610b898d0bc24914986487380fa0f14065802300360c5cb2c808a8f231c1439082170f222ecc43787a70e6e0c5c03880f51c322332437c70529c1201621884608f23176c03e83c508ca1d4eb2882a08e4310ec10a80cb2cb2219a21dd27d111d01f610a807d114e0c5c03880cb132221f410b870709fa10ec403895d0e6a59443ff88fe80fb032c753807d042a1b0445f8071042a219c10c87210896116445888c30e0610ea390c02d004600a41bd801b06fe22a406381128d83032c01680230052006c18b8ea711363f1a10ac215062d1496387858b0ce508561298259042a032c294802d06421b0464e8525058d1b06294802d0592032c32f837b06fa08d484e8fd5215617e48514525819612e612c93c28877035c9ac42b19c6e362214dc3cd20fd08de38782a0842b0dfc1c084c906360c843608215127e243c43b823711f60a6c4a1870708760ac4985916b0ffd10ee065836b8b1e4f0a14dc21506361b041c0837f099224fc190890f046e0a6c22e82a08537008c0b688e2846f594449d8237053e251211bc87701961c142de823712864c2c403882f0bce15a49e1423790ee16f438284e70426)) (q (ReplayFast.packedGroup 6 0x56dc36a942a8a4f0d1c010852708aa220c44696411125220e01083470a4e49f401580d508aa113c4e3898b11031c045bb4527868e008401583a108aa113c293927d1282262c10b831501720d9c93f92f090db0874acd46c38b5a556228cc20b09ba599a27ec47909590bee3d388092b69008601580210bb60d12010c51909fa0bec010927d0d851e0639a87a50ef11b0e01580d512a223a44d386f30df61c044e589c70d2634b228cc4fd05f60084434888d10f206bc44484cf244513f628c82fb004200ac4348883111a083c0ca825f1c0a1e0c3bf88090f2e2a2c36184fc8a330bec010802b0a322674474825f041602d470292cf25e1146601580d505f6146446f8707134d1466015825f1bd50bee28c802105f6149e93e888c85f704dc01582fb24fa272c4ce835312a2097cac48e0507ce1dfc968879726d226d217dc2fb24fa00ac4ce86fb29c21e9c39b87df0ffe4b24117823312824c8c4d5839f12d201c42c6825a85f700ac93e899d0df613ac2e292b529c21e9c3cf87a10fbe1df441c92f71c0a149c4a88895035e19f44da8279102a4d2c25b82fa8a4f097c0154519804249f44e14021868e1e0400c845b0a3211741cd80210a420efc01380c3005608cc11885ed1dde149c4be887f11b2256406e80b50416269ca1d94850e021cbc39a89930efa1f643d283a11c0a36749648367127209dc1e382f31fad149e2938027080e044a3c0c02b050622044a790750a4e009c203856900560a0c01085190a4208c400c82a10f0211741cd83bf022625644369485290e09d4a2f494f80560a0c28c80270a4e08c400c89b7080e41d4150878108ba17b41cd908b1dde21b4208841f1e7521b6015897d10fe265445a86fb0f3e4ad43be82791c091e062938027080e04dc015835325a221b44be894f0f02261a436c0190a32117443649b780560a0c440485b90b621e22c1c06b283515ee2c1857b0a5926ce26a947e936302dc8de49af8dee185419186ab174237624d6c62b0e12238a4d3c0b5256126964b981cc8c7b16f431e446f88de323a4d1c0e5005d05fe0f1817e93430c74670499f8df616cca4e465389564d0432982c48e4701143918d1c874f32541d3428b8b8a0a2a4cdc6f70b5a4d2a4ccd18903da4d524cbc21100f6495c8e9455d8aba569a1d5c3ab132346746c5498f84aa0a72423c323108e475200dc01b2c15263600d95f2930b006caed4481803612024c1c01b2bd51a5600d86948353006c0d449818036570a4b9c01b143125b600d95c092cb006c929495d80364b2a4adc01b2add254e00d8f249297006c712494980364a8a4a2c01b2a25250e00d951c927f006ca7a45cf8036173a49ec01b299d24ee00d93a8926f006c9bf4135803604d2096c01b025924d600d91b4925b006c8fd49298036473a492c01b2649248600d923e923f006c90f491780364572487c01b2391033600d80cc921b006c8b3490980364592483c01b22d100be00d802e8a5b006c296490580362bc42d095f29207106420f903a920308cc117921c91ff09dc13d8ede91fb3b1c13c8fb091f740b413a8ee891f3084cac148f78462418a479c63305d91abe37d86ae91d716fc68d48e780da589a36ec6fd0db9238e34886b691c314dc65247298e021ca2468c53727f521ee10d95fa856b058415a487781324d3a431c3d51a65038e00d82830056038a394c3271a7d1a9e193947686631c04a214137846200ac198825f068e17b4837957d015241d422d8459089e10bc09b906720d20f1c43d89692c92256a198c02b05060a84198823104664884abe907508b62544054887900561a2e38392b48c7b16c4724452b817216c48f542898ef2471c144434780560d1614182a0866314ac118802b068a097c1a38331050655f483880a90d4e0a8422c844f0bda10bc09b906f20ce41a41e392b510f514ae118852a868b00ac1a283310df608c4abe80a9256a21e21a3c34506620d1c88185af0b6625544a7845b24462542295d0752af90d1e015823104be41b21a2c23304620d140d180270032030cabe4331912e00ac11980d5068e255c12f868b12920e844ea870129c21e7c3be8795050e1b24198819511ea21dc0158231068e255c12f868b12920e847df823320a614ac28c863d12660b54839468b805608c41a3895704be08cc829822f20520bcc82d4347842e00ac06a8233004e08bc1188019035e0d141a381a3137e064c4a480c311ea139c05a8ee11dfe0bcc17c8d0706cd132626a934c85f71e7c3be87a701aa085c90282fb03d10e86119822f19390d1e119822f04620d1c1a286df29490a9e8148fb304ee40e2015c4c9053e00ac93e89c30e0a1324345899d0b7a218c1198225045e08c444682172c223924a1a94e1016602d4056827b04f216bc72c87a711d23ec47dd89cb0e6e1f7c9af83552356503c4a8892700ae1ca41d082a6919b057cad648cb8c5619da464c7030b7a49449c448c59ed20b3c7ec48c3871e10c245fc63922a922e6ae28356916b1beca7048b181ae4e32455c145039922561198231286100ae015845b08ae225409480210032022c11788ab04b50c5e10b8705062d0a9e1538d4491571464290938f0b2122a62b88dd69143035c3c8489f842e54aa44ac02b0992009c11880190186227c9c581ef112a568437394d706ae55f244fc8a1113d) (q (ReplayFast.packedGroup 6 0x80c10081f303f63664698883b8916456c0ce840d1b8e361c3eec543059a1d2a271c203040207cc0fd84e28e6301240a441ad89e213cc0d646ed833a10bc70e827b19bd194e2bf852c886f194c2f8819d081a388c6e384371a611b8e27784f10dda372c3988cfc865f5734006832e885b387436d86e30d6e388c0ce838f09de13cc3548d03090e1f746128879085a22423eec19d09e213bc63c842910f11d2ea4c92d71a3918c629a80432361138e6cc8cad02ea340a25fcd1d0a864b5ca4c449b81ae16f496344378a7e20eca4c43a181ae22d410b8d0685131714144419d87421b8c36d84ed24fa18c45c58df324fa13b41d08631171621843a58e7b08d213bc62487dd18aa05141a78beb033a10dc4388abe886f13b42778c490d0613cc61b84f11882080427186e902a6084c21b91d506360c3c5e544378f461e9c3f7879d03d2126c21b84be90c307cc0fd88611c3e1f72430c6e30db6389a3a5c74b24fa13b41d086311bea2e2a3a5d27d09da0e843188b8b09de312410081f303f61ba427987dd028a073c0e691cd09220b8c3198c53061e2f2c18e8d951b2d18c627784f10e96372c27683a124fa312431884f31122473468a888904ee224c25a8dad10c23572449c4ef09e2372c6d88d5f10c30ccc04c829f04d51d2e43081f303f61d2c4498489281232dc0e6489389da13bc1d0927d1892224c448c89127c6345413d888891271d2c27684ef074249f462484f3239a222444984b51b6236040e482d319f9224e6d68d7d03920b4c67d489199d6330466c8277096a33223a5c4ed24fa0e843ee862b18a61b8c36d86bd059607ec448874b24860d341ab4891a4fa0e842768b2709125024057889311223302449c1b51a1522466668cba8e9713b427783a124fa312444484ed09de0e8493e8c491a2a09ec59381970dc61b6c3ee86bd05960c8c3808bb705a61d2c25a8d7c9113349c25a8d2a90c334c44308e22910b122443ccdef096a37fa43ac29f15e521c610081f3031521a69218e1d04ee3592432c48b0d6d218616a8d8690b734c46e38d871bfe26246f74857a4fa2c9a3eec3a109da13bc3cd8c5518921354593479b8f1a2cb42668b248f1b133c26d8c4e8eeb02ec5c8474b86ae1d2c1698d81066609dc6af474b874213b4277926a8e63382c16f8d2a8ddb1bb46868cf105aa33d2376cb311b1a0b4c6a14653a8ce1252318c4ed09e6118a1d0c4ef09e60e842018def082a3872310c0131969149e73d8d7887431bb437183a10b4a149c31086311bf2103c6e84631883610546e04621809e4f82293c52719d6105c6fc45278842105466a43a189de13cc8e68e1d0842337a1a5c62b24310d1e32494aa85f33d4413a908e85ef18c4310852c85eb071c3b642258086103c1c341af81c2039409640ff85920b14171834a81b3194c0b184ac81772e245c584d11749008629381370056216c010889710e21f741aa887910d208340ca80bb0f361e9c9328a8a817700ac07f80d901b600842938871026e216c44b835510d21f7443c819504be08340138019018621841198225045e08c43a787f1035e0bd405d82a9020621d4991890107422214432938511250bd6010885b112e149c438802b0fba21e412f823304623eec13d905881770894010885b112e04dc293887106aa21a4118823310c2009c00c80c3041a00ac3ee887904be065407f80db01b206bc05d80110f1a1dac38b8759045e0bd417b82390a0a0abc78982f320590bde293802110e2216c44b802b0fba21e412f82311f990bd6117823104f63ec447b82f319a6090a0d7cec91dd606dc02080fb0e2e3bec3ac956a81ff00842938871026e216c44b835510d21f7443c8195111200ac12f820d046608bc11880ff10ea06bc8128d5120a20bdc0f441af845e08c40d781e905f20bd481341af845e08c46a382f31aa903fe010852710e204dc42d889706aa21a43ee8879032a22241068233045e4c8c1858885029613a40f4402190b6149c01080ff126606bc38287071256115449341af80560354a70879f0f2a06bc4d388ce835f00ac06a813706a624449b4892325c62ddc48c40ff805603540108137035e1f741aa80ff11a6097c1a394e10f3e1df43ca828726d21b244728a8b03264a345bb88d8868f04dc1aa87050e0223b4478858b2c1d06ee12f80d50f061e9c44840ff835e1f7410b802101fe0d1c0dd87a6868f1de4940895108aa25520ddc0b5121600aa07fc0b50a4e04dc0d78355004e0064061821700560354119823104be06543ba8ec91dd6331c444853d0e9e1cdc0f481b710ae03fc0b793c4835f085c42d802100560a0c09b834712ae06bc1a782a1137e23d40cb80b509ce00ac06a873110ae01c43a587a70e9e07a40db81bb02de272c463888d8e2613fa3a5c22f29c21c047d289d48e6326fc47a80b50e621d2c0dd845513950d1e42d802b01aa008412f8347111a1cbc39a877d0f4a224614386c529c12236015844f25e202e44ca48898056097c3c1879b10ff0a1c3648a8a90b700844a0885b068e115443f927d131521fe01586fb256a253c49c485b805621fc44688910b7e477c44481af10b5223643f802108aa253c44649598b1619da4a7c4d7244525061a3844f004124e605c898a91d30b7c7bb48df8c9e19d244ac279204515e634184d50af113260cb84c89107) (ReplayFast.packedGroup 6 0x2a8418c8a8e88f7183c087847b02d5341e34d852c992b32547584d039e52391267ec55d077d33ee32c86550a590d96141802b06ca098c19c8909040933de75b8e7904ee399254ac645152933d629182c899e732dc063816b1111167e2cf861a99e30b4c84c41818b46480417b818099d73f747f283c71fbd337e80b8ffd078e401266cce63202e0f347fe4cd7804a05aa303c61b069a181c32e4cd5867208125d2cf1d174a3c52095c1ef03fa04ac0c34c8f991e3a524a0c06b1281334e04e80e8999b42d487e866122012d3e5a7831b14f93326898944b1d420f1c752429b9ce6332414d8e7499930f1c1e48e78979702f405c89f686f70dec5e590e6998f3d0ca768f269983198429995bc9977159c066472181321c841354097812e030a65ac765022532b66de884a992b05d47d44c8f82ea3e2a63cce7702ea3dc243cc23b00aa08144868878984b07dc0f781ce97d70b649e24bd3809e10bc9f04bcba1e60f347494bb7a1760b7c7c14ba5879a38ea467c04726324d5c48488ce974311242314b89885e21125bbc2dd1fed29d653a832716b52cee44480c68b17162c38791ef12be158c1284b3192e60812592c109005d2c260cb868326592bc65788edb0a623b62578c5370a7a3d32545c1a3039928660fb81fd022d277e06686b693af16f46eb49d58c664fd2276c4ed1319274eb2c846493a324248d449cf943a0c7451a49cd890a12b24e5c31d050127261af947905d906a60d484c4938f1a5426049c585b20b7480d49c381f627061798500937f4f4c176410ba94e548c08549bd86362f4a4ddc6810622155c2c849b98a82370a41bc83708e926de18e8bc0936b17cc9dc4527931a149a4d5c0a3013e21824cac607058922ae1ac88ab06b925564aa89951e6a09d4840499584ee09ec77849938b3e102a1a1c34304e1262634a84c68a530d84294861a8a1f461c2f48dca865f14e42ca8377096a17cc409850f0f9a1fa4197498785a642ba4bececb1fc606d47ac495785a60b6484a49559d9e402413c8fc292a33f2476b8279203d069e0d581a7005d2506254931e826b3a541e490f0818b01340c18185111204d406281bd0de124e618d8327179d04ee1b1815d040904ae095813b01c524d609f863305dd0fee23c83fa92670ccc8c34135804222240268135018924c636b918892570884493c15f0315150e2a19498924b038c14e4923851a587a48cc06900ca0812488c53322dd241629f9230920306f410248f7920e050ca0f48f581420812478c63312b1101e20384050b3e1312476c64f0cf1160eab88e62801f003c2c1455d801e1572472c00f1209234e00794bc919f003ca3748c7801e53e245bc00f2c31225e00795f09127003c45b4891801e5692444c00f2a05182600786088bfb003c2fe4885801e56a243cc00f200d21a600795ca90c3003c7f6485b801e50ba303c00f0c0d212600793649077003c9b84827801e24d2087c00f021d1e6e00789248e97003c98a46f1801e483a376c00f1e711ba600788488ac7003c2b146e3801e2bc236dc00f233d18c60078ff08013003c004461b801e1bc2102c00f040917c610e95908a4f25b433a44f39faa0bcc7db44f1801e06f4a2644ef801e160c1df44ed801e167448244e396761e6a21bd61f0bd110b63018d5884e7002c89d4203832e4892100c037273107ee01b938123a200dc13941f3804a09c20d6c0131261067618a89de801f38443748201035a07cc007823b062221840ce41f383e610b471182db1a6107ce0d68e1726b61bb421b419d833a124473d8469035a1ba436d86731c2e1b8c176935b0501067621681ad1c2e003c6818203033a103427884f309c607cc6e388270c620bcc3d691710e564a3c6ef41f3835a1ba4100800f04760c4424281ad0db61ba433c8d03040610b40ce81f303f613bc2178429039a337c43c81b516720c7c5844203840608040f981fb1b321ba410081ad09da003c11d83111a62149c41d8d028a4f1ba410081ad09da003c11d83111c2e34c429b93fb05b24f143af80f90e825024a0585f10c06186a276c1ad1c2e34c429b819d081a1bb443484ed02320b6465e84930e96149a276c8690dda34c427884ef1a0613b416d82cd10b63632276c1ad1c2e34c443486ed0dd21b6c3398537033a103427684ef0e9637543308281027e05145378ae1099e2b9a434c6ed035a385c6988537033a10346c88da5008a52643db876124ba4fbc6ba485b9b961232376c6ed1a61209e2478e7b1b0d1eae1e688588e8708ec12d461ba7e603e4a0582e3058917c69f980fd1b610e1e0218d410f5506b6278819d035a0e3c27785f1280e03e442d8e7b085a0f142068dc71b0e340c1678043070e1edc3a1812304b2138a2f8c85b1cf610b40ce81ad071e0f1420684891b9a17c46e38d871c460b4429f83850f66209c30d86a91c39216e0ce81ad071e0f142068d311b8e50dc3d6919710d21234247819d081a216c6f7888526524f5c6da442d840608040f981fb1b3106b6101820103e607ec6cc8255035a377c6a5842d1a62387468182d90082016c114837509e213bc29e956b0eb21d7c8b887410e560bcc6c38dcb1bfe03f47b281230e2e06cc0da84e3011a4d5c66f4871939e1d62216c11904aa06b46ef86e904020c440ce840d1a6220ec71182db0a821d2c2168dc690c3)))) (q (q (ReplayFast.packedGroup 6 0x42561408327150d41ee1918ae69d17425483d841b1d15425e09881bd001e00ba84ad0c921c2103c869508f89aa320282ed05d219142062f6825aa0ff2ae49648a76a0fb188c31a852ca0f7431420a90be9d1f432486284211e15394674782df1ca104d609a90eaa0ef1c4ca34469f8b421a7a532ca651e21412eae4904aa0eb175c2314fbb9f7642d2839c05112b541c64a08448a0df0b2c1af506d8ab21122835c35f0691239611888e49a9b1b7c3258e748ddb08c402680991a9a2424376506983de492a831d27d1851416e1708e2ca0b30f6c037426784ce0a72829c5d71f6a039cacf505199f60c42825d489077650842b08310a08f587c0894f2784f63c9a803c5d7200d410607d82ac9a830f0400e8d40a0770c344a0830aa06b1044899502ba34a032422783bea0533fbc87f827720d5409e13b9076a04b452c6a7cd4f1d61401e073829c9a830eec1e0844f1a810e362c18cb1071a3a727fdc14509293fce21580c69f0f09947c34fcf99f60c3244acedd112a3f3a7f8c5af15dd3fb62ce85a10dc53f960e480c89fc72acc2d78ab69fbf38241644fdb8c721252737c2ef002e39ba39ec73d02412e3e9be919b281d26ce2d786f713650e1e1c387b700162e3a6aac1471aa902be0e480ae9faf503c06b92829fa3255c7c24fc9852253ea27dd25909f53f1e3d2882f1f793f0e3278d8e9f7f1c3c4344fbd8b5e178a7ddd6351fdd2ede5db8fda9f6738241634fb19e123f6c13d90b89f4b1c046434f9d80f255726f7cf431bde452a7cccff322090dc687f83711e313e260238253124933fe29b855119fd3e1e07187da99774fb465d4f77a02617ec7ea4f71a6c24a9a7b2c5d72a4d3d860e381c1040935463738d509eb314449174e09821a38227a8c5c90acd3cf638891ba9e771a4c42d4f399f0e3f9416990969c7f54943018111021a38fc1614f338b3e1022794d1ab23d24df2792c7051161167e2cd859e9e470c9ca6d403d808a00f278ec6c925d9185e21f861728793c5e0f784489e272ebc88b4ebf85ee35926bcc2ef1af20bb2688c03f1a2100f601e80411d7d3c3636f86d50ce13bfe1a782229df71b9c370860f0b9d3b863808ee09df333ec4ae4ef38df622c2778d52f00763b52776c0fb102d3bae01b8f60874313ac1d04ee1864e4b324cfc4d1133d03de0f780f68a1b08342864e1f8796387a6a5c1ff1a951e3626c878c933713444cd451f8e02147a07fc60301fd263e2eb898e87f71a641fd43418c160d0276fc08701063516010802e80ab08ec02a4975841625d240bc2291a891436273881688db14342364ec9843a568a49bcf99126d39d60108e749d8f027405088608ea308243a84db19b6208bc185428b8efa1f6414592f704ba0f9c2d24eb786160c441198cfa92bb3e644ae4ea986422ad2753cc31064e2ada74bc3152a113a4e629832317153a46193831d153d2a667488a87062a2a62748c31b06422dba547d3bb062a0c845474e8b88224342704c111040906ae01281ab1c113a1637d919123a939ee29185a11b9a186a73bc907095d39d648f8d989ce739cc72084111c9539ce20f84131d51346668c861a9ce31c2c35e4e6f85da0d4416440a381461012732c70728c104be0978141005d39663808368917322e41af4e1785c20c2a2b1c9731c2d015602a85628b8f17242e3436383ea029c486434186820444164431386c62434017820502220c4a06ec0dd23ed391616294329b2b0d7c1ae82b3257534460218eb882c7058c6ca46578cae3442294c96d0a5138fe1b082049c7318acad94d39839234e41af4e37a0b63f6c13b90b891f723ec7dc4e2786ba0d7c159834c9c4b09dc13d8ef89c3f14dc70f4e239cba09dc7384e1f806e481a70ec2e3280534e61708d389c2f069c1ae4e11921200bc004818a84db16841364e0b80b2015c81a44f786ea13da6ffce391cb609ec7464df984f643226facd3f10d137ae6f58f169bdf09ec80b4cd79db209e47e548c784d6335c4634deb883243a26f1d27d1715377e731827b1c8937567898dd504f23ef26eacecb04ee3bb26e9d0dd23023f826c0c26d04d6144c6c04dd184f634726e6c5570cb9371e00e8d829b871c2c35c4dc1978a2ad418e8a8e857b0af41ac4bc586360c9c5e24dbdaa1e2aaa6dad451180932e6ab08cb89b6333ec1874dad814251526d2c265066633ec1894d9f804a09aa6ccc5a50a59365e05082709b2b11f42564d918a8a1acc4484697869a1a5c6834d8d81361122586c323062a2c325a6c31d1699362672291111e61361e132835c824f05d40934d81802a0e6a6bec40f226d35e6159835c9aeb193c0494d6f813616926b2c6e70db219d26afc65b12851a6e34b869b00353576348835c9ab31564ae34d55826600ba6a8c6df1aa1335666a88c69a7f168469f4d518b4a33ea6a5c10d1329351e34e946a99e7071c67945c78b8e26349f24cd7803a335a6a1c1c11112234c6a0c013018d1d4608e87509a7f0cec1364d39869a0d72699d62d1ecd34c67a186611e8d34b600783c09a571b7c19b830e85af3fa47e882d71eb1347668e8e3f079a3cca678cfe719e23e22693c70910d102be05794d09a2b34547664d1d9e463cac1e58e3c81b3075406c4d19a5fa195c2964d17863a287a504c9dd0636282268acecf078e3b62688c3b10acd3436a998e449a17) (ReplayFast.packedGroup 6 0x3d068fc8f40a41f0c6c1908b6ca413430c6588fe0914f1b644535207a77a3b428fcd1f929724462901c143039a013c24751fba2d603c2839c18d044241ca8fcc41d08363d128fbc41b097d266623c899923121b7ca544f3b8a5a3ceca06512b80ba03a2826d04d2a1a44aa8f9c3b509611cf601a873ca3d72c6c4fb8899162547a69008430a3bf0e5402951db882640fa8ecc4312c3e3bd28eac26f04d61684a2051d18b4209ba8cfcf8b1e3206d487d46b9826e1c3435c518b8d9a4baa8b9c5470735443620a910ca2cb580c1cd51519636308cb098c2ea03b40748a85137986e38145af4437886e351a62bd60518b616bc62b46a398de38145b344d38d46134a826c54f0aa64132888cee90aa23d32197c229065d32ee35b92191975181630284308cbb1544121460591c6264c35b456189461584302865ca1e7365c14e4e738aba0f025d5ce731755428e04895cca10f30c418e8bc6a03b407413b90869e0349f46134ee39dc63304780508b85623bbc1e68cd6a0cf0b8c34b44b38dd612ca088c60302212f7618a832317b9272e4e58b709afb106c6be4f9f83aa123277ec3fd08613bae6bc835e9dbb0ac477783c912a937ae1a59392998b368c14e90072a29158e6f58cc483f73fd48778e9903f640e2037c06f0ac53b5e484812d03153b4e66b82b107962552768cda304b52c2e5ed8b0b09aa2f5a67ac33319ea52c2764c1391d911a669ca920104e21a642604ec78842105c89b4e258ae256c266bd08b19ae389484546a389ea467c69b45dd8bba1a8a74dce9b0d7d370e385829f1b863a6e1ab86930d6d370e6e1869304da40a271ed61d0146462a718c2771df9334e0f58696990709dc8334a958c862a5262fc41b08223e7a5d5cea11d36106471e4b43804a11f473b40d9a68203624cad0a313292866064804d21e505260df8148937b02540744897816a2d0a32cc659112d263e7a38f0505aa3b5205dc0bb22211dd627284e909d6317a128c05504a1045e08b81eb0315138e287848e81771dd405d84cb175511de23b84e3164e2cfc2688b368f1b459414046179d8e04b214cc29919a5160614e8a19124914a62c08528865f10541974507864e26f2278c1f909e1126e37b849a88ef1e3464143f187ba185a133c5411dd5037e38888ec8063037c133400781ce263a001c037006600e476680711c623b641ef848b1dba121c76985f3000a00c48b9839b08523b4476b84b508ee1fa42068003000e3b6c19785070f9e0fc2592c233164911ee0fe847a8d5b0c7c356460786c2181a0c0c2310301233e01088ce9cf7082c95243a786ea0e9a6d2c59d1cf514a638785289b231ad46c84b098462369243cc4d5161108be117887889e307ac2784c858b7216ec4074b3987b612c244ecc85167a2d0c2668b38856f0adc67d8311125a2272053c1f503fa029a847d44703fa4daa7e4c245124938ae00a8e2a9f073f2430d4c85a11e136c2678c849e133e0c85b81b51e11473e05e80b913f512a62548204a39332dc064927105911aee38686ba82230b14161811124051d0e2b480710e8546f612282a0a37702e44fa4ecb9e1621647654f8d852e0a827adc92505412ede1229488922319844884a7194e20a025bbcbb71f1a2ddc7ad46eb8dae1baa8dac08925d1134e59e84d3190146a623191a187b611228cfc4d909962ce27c6c2d905b63e328ceccfb1295466e186830b23231b5ca59517f83aa12428bcc6e7124945be1f28451078545a651080b70f31459e126831094e30c9c5385165864e298a8aec3271511320ea6e8c82a2af1b249564ba19742119a8aac335039945260d7844897430f545d0497992f243aa8a1c1c5037e1bc28a0c091102d44fe8848d8b20791eee32281510f75428e1b082c09cff39fc84e83c9214544e6246913909050c4e4a28312a12f070c84b4c8398aa134c641406780ce03a289cd53509291cf639e807ea11f423c64551339b463d9c9f4460d8c1a12324d1c0e1134544c62e78460920f1b5cb3b40a7814e241a305c60b26dd449ead8817ca24753a4a505101a20254aa889c15f095e346636b8d18a22302ec5d84d198dbe1b9c68c5105816e03c2880d2630bc51cae8ce872a8dd71b7c37386eb1a3143d61408327150943ce0e18b3a868702841a141f38b420cfc0f988b6936f26dc61450e9a1d22df2876cc15063a2efa874c3231851439e582831d1639438651f80b5164d2f66664827b1cc12dbe5ec8281063a2dba86fc32314b5199637f921b0dfe1992277c44709dd1ae606686b897b30c541918bd8977b2ef418e8c089d2f33ec94f4b6b9d2e2daa47ac09d11e92dae5b58280a1ab04ac14e4b6b863a2daa869c0c1017e24225e5c109112511ae5e591f888770f04696801d036106760ce8a08842b11ac10a843aa1a3085ca4650ab9d0e42ac86150cd958629dc533870101aa269a865d27d15314316664829b04ee39825d4c5f3175133ce06480c7003a33ca339c34b0ce542fe21586c0a17b2adc18d8bc690ab1bec42a4d4d8c9a3532711ce231d3103960b380e49d53542c75482809b1b02546c650ab8792432a072c0e52a6d26464c89310a15328d419389e2a12b02d43cc507bac3e10c2235d0c708d63a0a1b1c1fd06c526060f7898103993a3e84a832120f51cfe39f8e8e94f74bc453d50a7a4fa555a852d56718a5)) (q (ReplayFast.packedGroup 6 0x3ece66d8fb291cb336c4724fed99b63fb2799ccdb1e65382666d8e089ec3336c7b0459f99b6167a6d2ccdb1b49384666d8e109b23336c6c84d2d99b634b267eccdb19f9162e66d858a9233336c48c400f99b6003a2aeccdb0ab9234e66d88d2916f336c45b489399b6224a448ccdb1121222666d88888c13336c30445fd99b617f2442ccdb1109218666d886090b7336c42d484999b62122087ccdb021d1e6e66d879a8de3336c37846e999b61ba2487ccdb121d1b8e66d86e28013336c004461b99b6186a102ccdb040941ee9aa84792b012c1618e8b04a03f447c658901e9ef74f2c83d4f79859a0b647bf8f79078e3dea683c2db1f552d2ea0691e8926b02d458d452584224ae2014d61b245200a429293291a0e095c0c640298a4a48a415f80292c3600843178d070ab624d4296859d1696095c8f24d07ac3619446c791bc926b336c2ad8d070dc500a63288029046e4e4c6ca4029926a00a41ac518b846e0d6249ac93524520b8c292c6512c3614948de47c784261f1a75fc2170b7a035c90f889e8ba3174475f4ddf9bbe3ac26edcddb0ae2462a548c25d06592a0e541831515214b7633c85850a4d4b5e91d8462a5a7336c47a8e109663336c10e8b30a59f336c0c680851c214b361108920a59708840c54f25971a2e147928a0ca58f4fa47b3922aa0cf419c1ae52bb809e242295bd5ed16653fde319955e867f0cfc1364f219e423fdc13d91068e9302040c340ef80f61d2439b80ef26a126ce55e8ac114ce27944d98ac4a4c308449309350a56717acabf52abac723f8283ac081010a069a82cc3e320b117362e6907482f74c840bd45078a0e55d456752418a7a08028eec081010a00ba89ac535264d047e07d811e9cef216c33c4c83990643ba1bcc6eb1ced04961bc80fd024944762918408a03b10c422592409fd708346704c8399063faa485d4110b5e1bdc8ee41bb8172242c0dd4f49819a1af2287d1350832104420a911d0a1e3d22654c0c51951143e5e9901c81b30364287527b8bd6119a654c3e1268e32a40a284f0804f009c93d41f983ee07e2278ccdb09e14aa629a95309433336c50c4b43802e2d0a0f9c6d503e5031666d80c4904f336c41351d1a3a24aa2318ccdb0c614a8e38688e2870f012c1c350718dce41c2688c3831a21100607084008533019414c489b9766226a018c5d10061240602680c308f7070c66d890083ff07fc23d42b784660ada84bc04d212d07ce37081f28e571cac988529d83de4b7c4d146538b0e194a931c6fd0dee30c285dc5550541269610e89a498531c043838c28a16f08649699262a0db1c1437d8c589fe747bcabd85a490870bb4b2293d28e4b0f246c5872510853bee21780c70192363491d845e9d6b0b348574dab948627946d58a3a9d5b07dc0f781cc998b368c8039599198939ee06b8e7a9a97447c75a83c9225d242604d8ff28d133bec22445298ba641b42c8416582ca0c2a276cd5125750aae85d90b70d5242e20ccc689055606621b0c281063a2dd2134c24d1d2d072ea068d97039508de10e8139031604e40c684ed254604e40fe8361043a4c740d1825702023594134834d053a08dc6a54269810a04e41b081011d5a359495181fd043a0084484836504d214a41504ead80423ab494e936e89db0d8409c834f05dd0d869518139043a00840c5818d06c24dd402390d327c21a6cad54361827208740c5931d03fa38fc95181a3004215f42a2836109da1a5a951c139031a021410e813903164c7433b91ef03fa12a49518d8f0c9a008448492a584d22632951c139031a021409c821d0316063498e867723de07f425492a31d5a0d9415052a380424a7602390d327c112a60d195ab09513356834809d22551556146825a895338fc1a644458bda3fb44728445052215520fcc1f503f233520a4c4a90c35041e0838148a51f2ddc140528d85c20c32941d14d04c60acc37386e129a549ee296892d006149e6382831d0c8a4eb444f526b83fa286459d8047254149a62468fc50921346668c84aaa4cf07bc0fe818aa29b009400a826312490d8e1b18d51062132964738da2824f0b64093440f8a8200dc652438780c60f640454225881e00d41c3822489e306b402e801309e2070c37844ef838e13bc7b0511b808e51748d1809510c2402a759ceb322360f348a65265885603226b0cd61113d29f621f83e494e329c4191832114f940d681a91469b3303346cc526390f603ca92ec61d003549663808666a4a329fc6ea51558042005c00f8cb713493e4e8aa81d29f1f092414e4c6ba81a494262fcc6b18be3e4c20a8f8e987f13a42738c3e848f091c15052578542494e149825a8ce71adc339868f0d1a006a928cdad0399492e6b5844d2481421684291b0a48f473405181cca0e307f48385245a7161192768d3d91da134de024818a89a7134c69b52438432458a0a0c14100a548fe82982a0a1e707dc0d190f2a46f07549ca9348a46b46243898460a46709640c65231890e16362c683e4a45f084c321832719c9489e82593408d8716f43615127864e449a912c21100f61c0419395bf2719488606b91ab0ea61cba90fd5590f4e1cdc3ef943f01e53e0e1ed8d829e173f746fccdf91e153b169a78f829d770acc1384eb99d763b1413b8eb89a2300f4688521b864223e2475cb0311d547e610d8213157d) (q (ReplayFast.packedGroup 6 0x1efc3e185fb1842304460d89690bfe06944c185cf039a0ed478b45fba83e010c1ea89cd0eea112c2fd47c38746507c27584e709d2087c0e681a50f860f54228923b274631723e1c04309ce13a460c84852c6e48ea3dfc3a3283e010c27384e90852218c3df821f039a472c0d28451139a30623dfc8630746507c27384e909ca1efc61084fd18351efe4318429283e010c4e685fb99ba1b4427484e518821dd4210845318f65674529459399ba34d413d8e28874733741d18d01085210340218485071e164c0da8e011be245f4aea43a38086152466e924f0bf60f541ef84850f7e324c6518ca71bf60e8a3dfcd011bba1aa635487bf2bb237f22fdc0430a920e6c24280190bf6340438fc1b51c1d17ee021854909d6139c27484e516262c6458a8b171e760ed443189c68b2713ac2728b13089a2c6229cccdd1a3e122c02143a387461aa465944df8bf6040c64d4415878e1c7c2c940438a723374021842f1c421fe470d8e0f082a37b426f95e11955137e02188631bba137c6808e2109d6355c3e187612bbe34ba3fcc04322ee385226fc043085e32a48bb8e2109be32ac3fc8d3b2bba1fac3b0840f1b411fe6021842f1952137c6558e210be6139c27487f91ae637723fcc0431c42218c6f68e0f082a386a354c4eb09d2574226fcdfd090e010e35480430072388426f8e0e8d5338846e78dc9082a36fc29c8ccf092a42fc0e48da8808714e47108043199e373c6e48c9f082a38d46df4415882a1fe2098c05f00ba11ea021ccbf0042338c7148caf0086341469a80450d5237c404d90bf037a070c098879a808738a402186a91c6a37c2671cd2f1c42011426fc4df1c3532fe29c8ce3008a32fa29fc81d2551137e29f84de99c7388429f853919d2338c26fc41b210a137a623c0390086324a354c3eb0f92522a29cc6a91c42386c01f8539083e46c43d987fd1dad1f9e13c8d688d53386c77c8d1f0d5210a43fd46a99c363be43f387fb1c1e386c71084e90d52108413d82791a2635ac62392a31e051fee13d8d248fcf386c7108dfd2bba1f9c3fd8ed79dae3b9279dd3770dae2662563cbed158d3cde25691910955311e23c8c469df3388477c8e1a9e07139c27484e52bd2310277cc41909d60fbc3e787fd09be3b9613d8d349ab713ac2748d5a9cd3024427584e7082e574c7344ed78842137a68fcdcf04f6347a69ec71f1a79390627484e51d9e114c2288e4108f23102767c4eb09ce13a4af38c329c070f141d183a51c060f8c6534ec188f21dd2734c4e709ca105caeb4e4d8dd64dda38fc71f0745392e38888de9c8f0f1c1d14e438d3a4a52720c6d109ce07740f386c709ca312452b852b18fd0fc621583f09a7b14ec69e43a589d613a402c83c907490fae20883ea9c6b011c4844d7d8612420269bcd7d221a44625f8d03522292fb603d852525b605e25f4d4e5171a16cc5da4be790763eca470ce692005165e330859711c12cc65f48bf117ce2fbc5f6836909ce1a0c2de946c9327227ca71940e930f085c9b3494b804202140408b30924f008422380631661062eab6807e825304a4010821d247604e4493886d0daa1b640c6818b008e056c0ac8ed7130a4a54a0383e1246a45946c648e99f8e22d2303c15f043a2cc469b91c28b23184490c400f801e360a1cbc25d05390d8e2d7925a84834c0c2b38f4880c3409413d95108007116cb2a8457085e000a02ac2950541000e120859100c2000c1cb8bb30e1a462422681eb03da1acc01089d50c721214311889106ae096c02a95c9054246f4256892d0c0d0186001839700422ecc386804b011607c48c4863900c210a40f588b906c654922c8c00304822ecc3868591009646243b6845703da022c0f889d50c720184216830b14fe374a2c8c24100061acc1cb8bb30e1a115c4ea889121750906001839700421c3412093030d7a229c3478693019a09b4a068271002a37ac31c82491df229fc7d8424184821c34150832f0dc20a740f79188865f1c3435e4241872e008438682a104923d22001d655072e0084386800308b6277c150824919760e1c1204267a12a2882120c24904b508a675c827904f63d520f9cfa91d8209ec7b1400388b61c3422b83970042000c2be89de80071c3422694b3072e16442ad870d0ba61454b0080211766000c9fc8f3b009e3d6a001c3970b22156c38688910d221a4c2e980032402264c00a80251eb502368f482a080070e5c47486bf04b216442ac855b0a9a1c3444886910dbe14542b48bb305420a0c8c48d5903de47a476281f3011a00942418dd314421e6405a8003065e392a001c0031dca3b9c11482410ed645c43ac826706ea004479f81031e09099e7678f0304ce3cda474d21f072e1c3435b92190d1e252c38694b2865f38d47208e471c860cbc72642d785ae23a44c38faa91d30b54474522994162dfcb088b7aa43f1c3435b86930d7e2ecc1ab4ef99df20c340128892a3d317547c74e77a11e0a8266dccdb1ced3f7e66d8fde888b336c222414999b605224d5ccdb1355446e66d911aa287336c8a144ef99b613ba47accdb11e9447e66d926a9a87336c6a14d1999b63462762ccdb1d893cee66d8f3a9ce7336c7394e3d99b638f2463ccdb118d33ce66d8cf28c2f336c30b509799b6425a889ccdb22252f2e66d8bca8877336c21d4b3b99b62cea0f9ccdb03e5) (ReplayFast.packedGroup 6 0x1f340f2ce1b07d637b20c8c569074a356c0c841b59c3609642b480c51b8a06d4002853b04ae106c0f283850f5a46547208e0284af06d40028257188e0e2c3d69195074a32ba12bc043091238020f2c0cb01521b4427581dd03ce1b1c2728c0517fe11546038a2b258a179a0dac0c51b8a0f2465540c5808600142428dfc800b032c0218469000a1524245842f1712340492783c50d5232aa002cdc5000a1eb48ca81b4800b139c27481e52baa137c2398471000a14141c591b1078a0f2420680cb008634046558d85009a18c417280c509e22c920f2c7e5230a06d61d28d5b1c8e06466558d4904ae3852065c1e51a0206440da87bf03ca06440da85930196113466e84eb09d21c7c59741b58322386c0da8cdd24961c7c1d18cdd06e61ecc3fe841f09ce139427087e6819733741d18e1b083e064418c845501950c660f283a307063b3c24740cb99ba0e8c18c8e1b083e06440da8461087e032c66e83a31c36107c0c881e509d230fc621859307fa2c8a065c4e703ce1b1c9d393410f7e300c55e8bc9147a0c6c0654319836a064427584e908a2117422b87c31d9e218c61941b599ba0de40da83ed232e1eb40f283a30a861fe467741b586f207941d18cdd09ce13946f88cf9036a13843fe87b30a8634920c8c4e709ca064418c8b3719ba02d452b4191863213940c8841307f61f0c593441389ca1f0c51f43fb816a33720c8c1910632337427584e5089e4ada0c8c3a307060644209831919ba13ac2728b3318da0fec13c8ec10839064627584e50f8630dc27287c318a20c6459384791e0635b40c883fa88f313943e18319164e0ffc21f83fb26f213a42728c411316010c78186350f7207d4259441d89d6139418c8b330d964e549b18bf288270fd421843fd99ba1b440da8de10a72375a1fdc1e519ba34240da8e2886330c641fd8021089e112c20681e507460e0c02184e70d8e1394a0f8431088610fc1fa848107ee308463f8a57096256b49a086eb19022f5c2a285710f963abc4a58adc87f70c640f280430c221b3c27381dd03ce1b1c27484e5283e1f0c6248c41297e2afc51f836d0f4e1cdc2928c05235e314c8528ce48633139c27284eb18ca1dd40f283a3070611e424741e587f6079418c804309d2139424483790982130c36f81f526aa4c1c62043fb83ca0c6402184e709ca0de49838c4883cb010c27584e709d207941fd83fd091231748f684018dae13fa1fec1e50632010c244966b09fd0fee18c81190086114422683fb09120de41fe43fb889a0794094822119ba010c24485ff126247b20f2c3190232010c273848906f20fec22a8451089a0ff455e8c3f18963d9c0f2831b17910ff627484c10f7e1b5460087cf14750fee18c804306f2122408c84eb09d20fec3df8c33080217ea1fdc31906f213ac2738c3500860c64983437987463374209841d1be10c663e181190086184427381dd0d8e139424483790ff63d9c4318319087e57d4b2d84ab095a1b7c0fa84c517ae32043728adc86331f0c021848906f204643fd88631ece13ac27384e5186e2f44632899d272a0fec5f983fd063234621fec0430a8a1fa218cc4e509d61f0c021848906f204643fd886309ce31949ca8bf3186e0ff41fd899d1ece2f4445483b3076235544c6907d063122a63e1804309120de408c87fb10c611920f2c1e50059218e27584e71e6e10fc3df8c3518ce115c6078a4910c6462427f81ed159258a49128c6890c71b4427584e703ce1b5c38891ed18d2265c56447bf93321b5c3df47fb8da213ac27484810bf630cc6218c3f08a2300451d87cf0daa1c44a148c451152532a3e7c4e903ba07940f384ff17da2aea2fdc4eb03ba07940f384e908ae11346308a47181a17ec27f8ac68bf713a427584e718ba1b4436a87112852318c4548b2e8903139c27484e50eea31041fa8c7686f31f0c27484e506f21f3c200877507ea3102200c45b0e2617ea1bcc7c309d6139c1bc845b08aa1c4c4cc8c3486f30084021848909d6139c272840108b2113c63283fb06f2151424085591a310de627284eb0802113c021848909ce31949ca8bf307fa0fec7b38bd108b23044525802119ba386c13c87e922260de4565804900f6480464c47e9808613ac272948f0c5e18d418ccb9718de0c6463844018042010c24487c307460e0c27584e709ca30dc6248441087e100422983ff2cb613f468c816311ee30142a2863b0e623aba2fdccdd09d613a422a923b0bf51f3e27584e709d2139463b845518b91f0e1d18cdd083e1074714453999ba0e8c01f83c71a790e8e66e853907461034021848b085212143f487c304f61f3a3f4c4e709ca37c467c94131bd11f3e1f687cf0fd233bc73495d51c011fe669a8e691a490e8e3fc8539074633740218549078a4f442458d011956383c70a8e69079637b44318ddc8ff3010c29c83a3078a1fe4214917300321fec337866d0c3e167c00d47fb87460f1429c8cdd0ff210a48b980190086152424282590ad2122c2f688632c0234640c687fb1c1e108470d47fb89d2310c622912715751fe629c8043091633743fc87fb04f633bc7348d348ff3010c24587c39c5234247348df68f7f1b5483d45ff89ce13a459a8c3f016e29422fdcb2f186602dc5234593834a1d721d1c3a30a73347c66e43a38a72010c27584e709d213942a483a30b26)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x48f423b85910ad20f9424292188b2318fc2c886668c13596c918818c8bff2cac38089f9042e0dbc3d387df073a0eb459092c910e917ee1c989de8b9308842e4845508ba48d22e4c92b0b920c8c09f8afa8b932134038892b16521c044fc889f0b921e8c3d28b21108220bc2288b1123a615c436686672caa04fc596861515f5177659496590bba20343d4886f13f117764fc8b270c9e48f4a5d939308ed172610b80d7116246ac3c886c50e5e2cac3ec9305119905f62c78afb14ce0c84465817d0f4220e4596858f0cee184441f458b816e261a2bac1eb1d55150e02481052346517404a88608a731a9c544450b873a3ed2284c429089114165c185af16fd13be10b8ce489cb47eca57406997a61252021c29f0bda01a4310858b04b601a42f6895f1b1e1934021867700425784277433da8b2010472a4069867a01a421784e5089e11642f685050bd614242cc842b004213ba284c70f0132105414f964722563dec8e888cf0db608dc00f864f0982501a19ec069210106c67b093f904460814444833d1aba06c2282c42f085617b42f5854b053e1c3c33895e31a9a02648e884f1891a182489c44ef9fe626321bdc065137901a62f685eb0bde13942178459053e094c33b858b0c66007400f8069049601948d2899523ae3d848ea837b151e38da275c065052626f2274c701130d0f6e229845907ba420491583db012a0264064829f258e12947b0902887b71164064845307aa0f74840922b07b648b42f585ef053e4b1c07484a3094a3d84274861a89cb13ac2f684e509d617b47e18da289d717b4387845309d623b491544eb87ba4202274c6f92051139e2f5861a89cb363cb1e908089c7129424744e1869e551226fc05d089113068058191268e017448044b3830a4b4a256c61b0d2a3cca255c0371ca51206176834f116d11e68058047263211cea2e880b0de111c616c8d0686130c241024445844204ea20fc3df04b510761d28893004a0fec704441581324d5a209c6290c3a24b46934407800e48047da43fd81aa14921fbcd4b203d0fb6537832314c508ce171823302c20d5a119c23306663bd2161c659004d08ce161860305c605849fc82c506260ccc15086b50d661964119907d127649942d2431385861ad4119831304ae1b6c2e4907c8627058416193f90466180c17182c501920ccc21583fc8587180c171816127f20b1a0b0c60306260d541a982c702c20b0c2158cb685870c4c1a981612402180c1aa82c7002e007c01282c3230e4ca48f1833504663e4c4d281ef10be095c182829d05420fb4203908108b207c21f6c31306a64ca430183551f2607bc8f182c7004a058442f92010586095c182829d0542005c00f8233134a461c22981f107da151412d43ed846633ec1fb839b091d0586301831306aa0d4c16182c702c2007c01283ed196e3d84209825706220a547c6844f01d1104e18983530c060d541638025058605841f68f6107f608cc1fec6351aa10fee147826a87db0c4c301835506a60b1c00b82c302c2007c01293290d6a1acc3158233134a0fec218854907da230c1828d5103e209ac14f889104b50fee18983532652180c1aa8f9303de0b1c11982c302c200948c38bb30c6a0fb43738d5104d60a7c5d0848e87db180c11982570622247c02a43138c6a0c4a1c0c94b24190c4e189870b07020fb4ac58d0e87db0c4c38583812652593c119930322ce3d22189c37107da10bc1f682a1018202fc981823308560fec147828d07fa070c8ad8109037a1e6c84b831287fb0fb4150842b07f60a34453860304660ff4132852d1766180c31c841308ca3ed41da84e2882708cc329865709c50ff6ac59187091d0fee15088a70c0608cc9389329184a47a46cc43eda606180c1f6927127c2005c02682a12c9e562ca2382c487db4c0c30193292c9e0fb404c93e104d6005c146831105910fb6453930307d90fc606a90b687db180c73b91c887d70a0c015892c874b0a44a7543a3a422593c612894a800b001493c438b800a17721c2c005262507a600281e886f300143694319800a205212bc6b50d66186a0f3c355127d079638486728323017c9a34127a92e0d7a065c9a703c2246a062cd3717e1010e04c862123664cf4840400d8a8a17f4296400b838213ba002ce1b000a002c2ac8043001a111469782771ac500360028319001500160028ddc801700146ee81e504ae064470a8d2f1bfa366c0938d01079a01c4065800b013610fc21580c523ca101a005c3cd007213ac27384e903ce212c3d587ad0f6e1ebc8cb87e30e5a20742398471001a002c285850900fe0fcc8fe83251b25079e6f481e71c0d06466978e0f1b36095c0f280431c2a0f341bc8cb105b206421bcc41b1c3507966cd8cab04ae385429a80050196377469783dd03ca1f4c3b093fb1a02446c6d941e5819600146ee837903c9095e0218dc50a9200140658ddd04ae37121bcc09b07e10c6602185ed03b9095e1ea8b8883cf207c3e483ea83bb15142ac8cc2836b0b2c42c40c58a6a00e41c587af103a1ecc3fe87ad0fc6032c36884e703ba079c36384e909ca1eac16580c508e611c400580f90a123284b1894d10aea06cc29584e11b6d031606581051b5d00160628005008637f40c8c4891a0103160628191082a3852062c0c51b8906460628dc5019606d421581910f7a) (ReplayFast.packedGroup 6 0x24bc0f69217035a06e422e862b080a128c228965508ae17cc31c86a9176600142ce807107ca123c23e802120fa07bc8ef825520b200bc01893ce8b3b5834792811d158627944508ab8894706b4202848f125e07b490b81b9004218d4066832f046641f431c81eb0e1a2ecc251861b0b3a22e2354c1ad080a24bc0f692170372008431a80cd065e08cc31c862b08ae59543df8451231a1a6653f85fb8e7e47347454405925e07b490b81ad03720f5435441ad835a24bc0f6921700421c3431c89df24322ce4a4a41ad88ae24bc0f6921700421174b2a8bb30f7e114471581ad080a17ec31a848920fa033479b84af07ba3e0c37390bb0b4917ee49781ed242e0084386845113be48641c984b11f06152a2f9c92f03da485c0109655037218ac31a8639019a0cbc119918d08eb29fc7c241b980421c342fd849482370c9c7f587a110721e7c3ca87a70f3a1d3c3d188410f261c0424b85f30ea21354aa988730372584c9a584690c26046c7b384750fd61e3c13c85af25de1ab45e645f3864e3fac3d2882f0f4e1f7c39b870104121efc24b8c4b0be6300c2288c350b7a55642f38a3d0ad658448d5926d281e02ac9e3918f2b9917ce3df8c4b064e38947f544c998b650e43d387a10e9e1e7441c8c4d099213540dc955310e61a0c08d85f322c220da2adc51b0a26324200cc5ed0ab61a6438883df0a8e0e6c00c857d0a4e148c37582550da11bae1ef85470736006489846d187be156c2be86d108c2156c34c871107be151c1cd8fc511be00642938523002e4e2c24881eb1306120a368c3df0ab615f447286eb08c11a661ef84668ab70f7c2a3839b002a1b4464885592c023f14230855b279e101c7da96450812121434c455b87be11842a38c910ab61bae80393ce8dcb1c0437d8c8c845308a475c8f6904ea3dd236dcaeb185a01ec52f46d38e1a3a6a368d3cf0a8e45dc1ef8fc50736005423384610da232442ac85570ba658042038fb5081245d4386835f06e11b46648851b0b261d7420481f70a51182e90c835c85830b0430582c48d9f186c19b8892877f071c59d40e18c420efc06380c901c23d82365c2db1d691b1e42d855d07c91aa62428f368d4f02248f24695854209543ed4687a456128c9634095813202540464675a7f21db44924673866e0d72338c40d196919ae0fb89808cb32a5454e864915b1195e47f88fa8c5318a478783e10cf62e22314c0a91ba51876832827721c918266be82508bff0a3415045f5809e031a134c0210a22146c13445c986660b5a17ac333281a026429183fb058e3ecc00b82f489fb462c1af44f786be11ac0648f1888ef19b42cf800c807f00fc01c80451c65107e20f84711ca1107e72d94251c9d104e784800488030084313863b123d0ae66f582b883cb00840f2406180c234321a3c3e1083d0ae645f8bb3051349f4747424b8496059212fca73169d06560ca825f10fd03fe35085db0b5e0014a1c87a5105e1e843bb86fb13ca03244d980b526fa09fc78f8ab9054209741ae835f01ce175c6a380071baa4dac15c80ff0cee32e20becb6118b636748e388b4800b0a240029451164d00160028b2313f2085c1a3845d162205f4038840108262c1a200c17d000a1004533834708ba2c442f682890c3219ec927952c82fb05f43808289000a2c8c321840114ce27e410b836f0f4621041a3845d162219ac3f7822108ee0f2c24f814b031d11de1448e868827055c2ff4347851205f4380840114ce27e410b836f0f4621040028b2316521b7458893f1160e0014591828902fa1c044fc821706de1e8c3c99337270e210459486dd16221e9441787a70fbe1fbc3218ce50cd64af41a385f50a66040c2288b210826035c936937d130e1654048803309ed10060be870105120014591821302a648bc1b7817b0c221e8c08c87ef270a11a4248428982fa0c741938b0714ce49f459384fd16220a24594927d111a2c9a144d27d164e27e40ae817d05122bcc2009446851315c410b88ea800b05f4002832708ee299a002c17d000a454c593400582fa001458885c914ce48944fc400582fa0014593828924ee299a002c45d051250540be870114ce0c9c1b787a5105e1e9c3ef89f908a22c8406b849711ae236c59484130b7a4df49488de5281e261c2ca856b0ade0e749e4809126821ef48c28b070f9a204434380048bbb1a6c8f7417da4fa2cac59385dd02f917fe4fc845524422c822eed65914ce27e422e8b1100f6084422a8b2123561ccc3a38a6713f22c4403d87c712be2c1a209c9f916521c144588b2082fb2c9c5958b2913f2104c588858f2cb24f0c0be44138e0a5964533871111b217742ff8af326da2c1c79e86510afa161433a80cd08251776596965914ce1c142ff8af30bba4db458345dd8ca2511c2ee814b15f60c8493045ffacb2299c03d870501aa46e49c6856906363cf458345dd848a327415182b3161e22d4a1a879f16421e5454890068b23495469145898d92392227ec31d27e22c1a23bc4771656172442b44778c9e57fc2ee428981120a24595962b0bba1624244818c851327e40af85c9164e11dc18e8b072912196ca23958504762bcc59080d5051111de380865f13f2085c1b787a70fbe11dc1ce83ad0bfe2c84a078b2888ef1c044fc821706de1e9c40487a310821724593815f2cb64cfc27e86091652)) (q (ReplayFast.packedGroup 6 0x17ac2f783d52b92368c8998ca508aa111c0b4865b090a121c30d807d2c1a0acc1778d8103623bd20d4c253031a0f54243913281c3290c6298b61016a1a2a05dc5ed053e02ec12d804b070e018c1ec839b027e459428885130a920bbc176815f01c252c477a40bb8bda008412d804b070e018c1ec839b22ca14442a4943d0372181c6e182c6802f006400b83e1017619dc30f804f00864f8401086770a9255ec95d82a124ae3e3c7f9852c817700649e18019002e02ec79e83e10cee122c3a840bb8032005c1f093c30cee122c8f78021017615543a840bb8032005c33b848b07aa0f849e1848511960e541e28599004247bc32f87510ca250640d482fb01761dd217dc18d05f60c8403e42fba0da47e45608abf13ca0bec1b64751831a1d423bad0152252526c8a241d3856237540ba8228802f006433b8549091618cc9d593d10736005c33b818d0eea1b5c03e86010f1e507c0e9830f085a3bd23c7c00513aa467a3bad57b23de21a43a8c60100f91d0e04c95008e5b38ec72e827b1d311c86012809912491b1606a943b25621cbc362928a831740fc8858ea11b164fac0c5471f9e462bbc1918a8c8e330b647c546eb85ba0b6c7b44131808e1054a008131005d1b467918a8906462baa356d21d0caa4eda354cb452a720a02352cbdd13951a661b692810dc919ee1b692811f49193e106821713e918069078a828bff0c8453745fb9e9609d4844424f8a22146c1278fce8be71b7c695830f05c22f2a2e3c1b9089100fe01f8d291cbe00cc766459d84b219da0c8c18303211666a9780411de115e674d835e858f0d7c096403d804211941638466807700f4766803b1eb906563be8795032915562e38fbe8a5718cc5474509a34600849ab804713a211e20edc1db1d0214ac5e985088a570b2c17a8e7d05a650047c245098a1212fc74145099d063a2420d8e8c89d719444ae44df8c3e173c3714473803a004c23944c98182014a23ac515247104b61f08475025a13041b8412d826e020409686170c6255f223ac4c904b2012c1f0839b0a9211d2264c42f04b211d42428f8b21fe3fbc03e90f9233e55cc16c94b4894b45a449c402f826e484c04c81bd03862c940178721051e002223ac2ef08e9128e1408a891dc22e7a23acccd0cee4a3a208d57b0b3110164da89b888073e2c84882d9059e3f4a1d9c0811c210ec603184de85fb119423383f908910b1e4d18508837306bc93341418d4a0e1208ec025229a0b1a08dd1bb000901f608d8e872306374c8d9842f00fa430a08dcdd30cf6046c5c490c31ba601f686e8fe100fa42d4a008f8521b247dc16582f512ad046e08e90db023601f486190dd0e320f146e98fe124120b2c85a940105ea3f4208dc11b0031047686e8743206219ec08e8fe10282374c5c490c300fa248c04c828d04d642d486791a3066610447c289572411050608e867b079a430c5c48dd2823b43742b480710e8640c47f0811d07ca46045e9807c823b3f8486e827b1e1e0f6c2ff807c823710bc6e940af88520062053d38b08ea0f5422b83dd02820bf40538489273e3e2c62f811d2bde32e47c240a788a206b422e84571ece10148c486f30dae47b41d882fd08ea0f5430887bf092e3a2c05380050372046c26440a788ae11d417e845108ba3d9c20291890de61b5c8f684af03fa0ec40fa83b31f060f740108145240602bc85d80a6815f02bc4138e36876332e453f814509450bf623a845708ba06b43df84511c7a0bf4051958708064734b0e8149045a08143798169094a10140a282e71f62128c65c414188ea115c3df845102320504051961d040a129420241418762050423a83d501890506228845d08ae11d41ee8119273e02a408e82cb07aa06b43df83c509d628f45229613000a050420244eba0da02a42758fa3187113ae05484eb2c2230ec193920889d72b044f2961115710ec623a83d5022604641d8845708ea0f749cf811d07aa0f1427543b188ea0f7422b939f023a32e4af79545076113ae16592088237046c62c8c3d2b2a2912251c10b0946141a23acf37274a057c9a094c102c6115c22e81ad0f7e11442428489094e46249c586d509d648e434c847529aa01c42ce8005283e593c02393e11c8913ae8c486f32716122424293a502be4d0422b845d0f7e11441e282cb09d632e42958005019225f442c8df88a574d0422b938b274a057c22887bf035a1174242848923121bcc2758cb90c22507c05483690f4e1e8439b8839028201c40788a45107e29020a0c489090a0502275c15f0bf6042c28384a3248e0312251c5bd1442035ca0a852a88fb189c32943b188ae0014064919e828318cc31394df1352050422884570f7e491c8c486d90daa1bcc010845d035a15a40ee86532682169465c825d06d21e7c3d28795105e0ec49538c4f1f7a312a1d8cb31177505064d4845108ae1efc92384050042462436b8b430db21b54313863b29aa12941d983b10a5a169447a802f028215549e5411d835a114408e821f271e48ec44d86d70daa2d0c20284850c0248e41f284a508fa4634a448f9309d62f9a23ed60d07ca096c9f485551c8a38da202ce2f1e6d047622e8451023a4e2c32781ed09620ecc7c180de823b06b400286110f7e58340dc811d06be3e2a0dccac50af22af208ed06d092e0474264811b172106b65d984570192) (ReplayFast.packedGroup 6 0x2884230840d097e141c06b83d2880f07ec1188dc100f9062e1a8834f046209642f681dd04aa115c01093cf0192014c03784df04ca11f2037c1f503ee01ba022c2310a8a12ac2f6825500424f3c0228d910d6a1acc3128653233636943d783eb0b4901161ae821f0a8a08c42f6825503ba4f3c2038021059612ac0fd85690c4e48ec1f5919b091e1bcc36a80450afe115c329915509064a541f392150d2a033c03e85070dd2042a022c2310bda09540ee93cf080e0a0c0fd82590ab611843f290f3081a0734215818b097e409ca3e90c9192a01120c5c58328b23f8c0c544df8a8a15fc833447795ca2bac56b86430cc90f8e74a86bb1fde0f8c81b42318bda19bc010866d0afa4b74118858f279e1a5400381ef248908c62be866d0cde08c47f692dc874b20ac41c88668693039c8d041fba46609640fd85ed08ee00841a489d30dc2151426f43498bda0d2412a813924260e9223bc1fb0a8a17b412a81390692484c2e98259074b41a40c443498bda15141a481fb0ab2324412c818d0cda19bc01084ff0b3e119a1a4d23303f60d242f683a50dce4e4ca8b43a583f60d2412a80210a8a11dc74b915b074911de2ad868f0dc50e961a482590bda47940fd802124ba3644b2a8722869309648f2813903f617b412a86a72c3611dc370915b0f120d241d2957c88ef09640c685ed0d4e15f4337848b20d2008423b844910091c8e905846708ca101c44746a7827e11d20fdc7eb091607ea1f1ce0b24821c8c87741fb804215140fd857f04b241a42f683e30fd6122435381392caa188c83e88a70f721a549099215203a46a21f1c3e323c91a9e35387eb02720b9c0fd86b50d66216c006858f0a8a12ac45c400d80424f3c1ab829104ca00320fdc7eb02721e243f5858f0a8a1fc40b683c504aa096409f81fb243a17b403e86a50b5e0d823f8c2e52805167e4c6859f260d1fae1f1818c8fd340a49f3837088772b2c57385bd08751ba62de91c12521104e39f84128bcf4c0c374443b8dfa179a0edce5b03b637fa00fc01f087517062c2964286f31d1c3f788410f9e4a6402c83788a6711a492643798df656e4a50922f0c8614cc668854f0c26206c40e9195101e19a441e85c106f10f5e8f88a6f15c2584c57743c98a8e0f5c64b42dd883e11c447082dd1ebe0f247ae43f7a0a61192052c62b0bda3c343b1409d813a02942244225a7b24794696418b87ee011480090111cce08947b44045996201140c547e78f3201f23f2cb4b08c11f8e064862102524c623e9c42b08911f3e109912319c102ee09480ba8b43272417743438b420d0a3ddc371281a40a2398c89504f638c2394c1f1268e450c39846bb991e42d230fc3271859164626e89b0863f0c7c3dd457989a225322aac6390d75046e08d85550af10b5e16b859105b6187a277cff115d50766105872901a6035c1938ce70c863b843d187a709de456403d87ef03b22ea4a504445a3ca41a422247cb81323b123e4c34d199622e224ed5e1018907663f88737093a078c0ec80f28f871374973948080f3154403c91348f7b208c090458d87b616322fdc9510bf609dc13d8ef68d5b1ab4188436186c20c541918bde8f6f10fc21847af8a4637342cf47aba89201f23c8d419126d1ce612f89471442149638383f087a701ec292873907a51e3e7978ee31e551e161ed8d408eeb0f6c81547518d9623523a4c15b0e911c863268cda8a430054390403b9a2200ea127c521049d1b9638286e487f702741fd44ab84663872022c045095507e60f581f883ff07b40ff46cf838e350a0e5cc6b03950e2e2ef838a8d1707bc88f46178462185a333c2b3061517262e48b768c83265418286ce8c3f0b4416e8f568b8f52bc8b592428b233eac85782cf05ad15e605a8a0c8aab02f408d43d9817202f44fe43959e3a39221b1c29104e21a3c30d420f80f639ac0f19260837302ec1ca41a9841e136c2d783630d92492207fc641063102ee07f8aa903522b0405d8ac50b5e279444c8451157103fe05d8ac503522b044f288e90ae22b0c9c780fe817706a456083951766001494387a70e9e083405d8aa903721c144f280c9016a269c0f081b70232125400c921927be3d0c2b88ac2817702ec1cad27d157d06e631c861103522b0438281b91766001494387a30f4a2104417862b1586583405d8aa90ae256ec33340bb83522b045d98005250e1e94417870513ca114405d8ab8837318acb0681b883530e542f683d92c1a27940d488bf053e43320d4cac503522afc8d689e487b34f0c4af8600872b06a40dcd451157d06a60d489e501ae06e45618701134e59a400241b988ba17b422a8aa901be2aec14f8ab9073e29dc83f81b90fc201c417dc78504df23bc84041b993ca11543ff8591157106a622a8ab8817716f406b9411134e2b145d98004802f02ec0d4801700fa038693e90a4817702ec070804f019217ac2f791b51df5038614f80e1236a06e2070c5ef000a06a42f6829f002e09bc79694f701c2122c2bc8ccc84df0a7c0dccef52c3e06a405d80210bd6171c22f41a98e2651a427f8ef51ba617b400b845d28f632e4b0681a9053e02ec6c0834f295a00146d580b50372144c9278d0c837309bc8058d0c8363096c03891aa83530a7c00b8fb12afa583465c81a908ba36020d4d6630566122c17440bb853e02ec0d493e9002e))) (q (q (ReplayFast.packedGroup 6 0x33ec12d854505da0bac0a286b706b9090e12282b502ba511411086e70486005447a8fc884875114373824502ba199c15a91dd048643521f8c0cb048a3aa4a22921d0dce195408e92cd21d10bf61a788dc848709c42ad825a83f7032c12282b503ce51143738bb7010a18648ee80e305f9079e93e81e703f60a7c5ab41e7848607ec614821703ce01c494d9162874704e41d141e7848607ec61480d503ce032c0ae89a723ae49f458c424383f649f451841fb911a079e0f3947b053e29d485481fb18522ac405c83f083f742a410b81e728f6032c14f8a7505e211546de85c501aa17b42ed80b925e21cbc3be87d9240a0a1c964823b00b6154c121825d22e2206c12d87e315e2334466b41e788b611da076d48902d204e410e958c819f04fc96540cb8b46033c6e089cf16d6079c87380ed06a2488c29d89b701961d34a83845521d903b62d180ed1b822dac06781e7177a07ec0648f1a81db37045b580cf03ce439c07689ce8b47033c5b58dc10b46079c87345a3939e168c5de80ed81da035c876844d24fa26da2d1c0cf1b821364b2a89b681db273c0768c29134d03b62e980cf9b82273c10b8b6b210e168c06790e728721e9c39b80ed01aa4cc4a6f45bf80e20632076cb4d16b5033e6e0886d1b8204a44db802116d6033c2ff8380819f02a46e081390df6273c06792a100e203b22d1c6fb1b82273c5b585a3025226dc43680a90b7e181c906838100e2039c3778c148c0f37042d18129136e21b401085ffa1a6253c5de45a3853e55444e78bc50bfe26dc2d18b1d1b722ef4303844d1829181e37d821706da1e9c3ef87370b7a584444c91ab281e375c05885ab10b9168e6e089cf0b4616fa2ffd2c1160a4b0458e45f189ba3d2a2e9d6551b8116fe38089cf042e0db43d3873701e201c4a6f8b6a8b4702d4582459f848a41422cec0b7026d160610b88b524fe46aa2abc1090c81093628e824d289d04be17582ed025e0d72163c02101924c643458606857b0ad415e9344835f288c18d89f2829f239c915414d829a3cb42ab814d829a596423384650852053c24580210cee151c24381af2c561674344414facb2119c217818d0be2053c3158633058d05360a6810900a2596424584870cee3594b158581007a16762ac82248b0305342abc48b1d4510162a08404829b499c0a6814f8b3a06320a6d31d0c6638fa008c14d029e004229dcbe5063a2ee2298c2631d89147e58185e2812718b490c809289f716c427d44dfa4fa2ba2261c2ed2c8a367c67a44a584ba3bd223ecf3104f6401223bd27d156111d6a3e945904f63622236c0190e7d10ee79e8651001a4e4220dc50f22790dd647d865711f9066e09c82b880b316542a783750a62203c02c8375232e1c5c236819b2b99101e119917a87db210428f43e386462b3a1ebc5ef0e290f4e26e8394871b0d6c4bc437786ee45021a2c8c51fcd0cf613d8cf1064b0b641668f80830b02040c181850092094c15082d1125e1192168c02101ce4b4c8034231830a012401089ab088638420fdc9cf016e439a0eec5a30fb5062e7ea82d1203504de3c683ed064a17fa006c13707be003412c82310bda077412a8e95206e43fc87590f121f6106c29d83450e4906262df8990826f003409b917706e104de03e82310bda00340fd825903ba062409b807d046217b42a28c910a9a00340fd825903ba09540c582f105960f8c19e945928fa55ac3ac91712a3647dc74e9353207904de245807d046217b400681fb04b2077409b8639031704d47544137891601f411885ed0a8a156c006813703f609640ee82550fe23f3c0c4c1351b81003611885ed0a8a09540fd84ab001a0624b04855b1f9e01f493e89468313003411885ed04aa07ec2b483df0312522403e838d081a062a1c6c2310bda09540c4948903f601f453f800d07be077465c8f410192118c9e7834f20a5062e4a3810b144232e4381844b0a0e035c464926f0dd106260c4840d001a17b40c58462839719c477a418b84621514255807d001a07ec2f681dd04aa008493e8947061a0c2c7e786e703fa11242d18694831301f4006823103f6062422580e0831315a40fd82310bda003403e83df078a0964308887b031211dc36882cb05ce0e320c4c87b031220cc41a88090f52527c33d4189831216f468d4189a4fa31bc193843a801b08c42a284ab04aa07ec00682e700df466c022ca7f00f900360fd8255001a5224037818907be115c22880c9008a06e408987651de906260378545046217b412a800d291212ac0fd81dd0ad258242ad8c911b2239346ac835d03ea07b40fe91890daa0d34925852900fa042c3cc89d70a0d01be2a282310bda09540068bb3043e01bc2ad8c910ba611d46ac834f03fa072c0c4406f843e029a022c1fb04b208c468184a500f900361188545001a0f7c64885ed1b2200641cc84850aae0954255919b0ba65824057917703f609640ee86110ad24f3c03785810eba130c1ae87e7229a3b1437980450cb20f5ca0a86990f46210492c8a972742099c43c8ada808b07ec12c82311a06099c03e400d8462151402294f10462151425585ed1b221ad45d9857f23120d5c006802119a501161658045069e062c11885450bda582412a84ab0ab63f3c0fd825903ba15a4203945928fa42ac72a8e7f0a7a099c07d93c51a060f4c22680c887a7) (ReplayFast.packedGroup 6 0x234a12fc047121202a40af844f24fa03148538a3f0d8a2d7a121c0a900862dbc9ae878101e1073e01d821d01860734054807d02be01c412181cf0806010c5b7935d09ca0a020e7c2c1033e073a121c03b043a030c0e682e905de180c12186df26de3f7c0fb81ce8487073417782e90076087420085ef0c360d040e740c3808e1db404c80c282cb08cc35987c8818700ec09c802113a100ee01d81cd1dea00ec0e6819104860a7c129900b02be01c4135807d06e21ca4333825e8077090c14f82530bda402c0af85db00e2030c23c82a700fa079c12f948902ca55e401d8ef52c8e146c9ec8cdf1ff208e413d875b225a452c29f911882cb01c40af829f0486030c03e825f08f2094c805947102ca4ffc77a425f84be28844a3878124850a9e0f880c308f201f477a81f3138a0b64167842d1fa9030e121829f20160a9c1658b7700fa0dc43f4804701860ae411642a786e2090c03e807102be402c0f882a7053e00840548047018646cc21789090e72250c6af86df252a501a153c29f050201f45388e8f0b8e54ea121c0430bda07ec14f91d90bda257c0af93c3219618a2118c049096507ee0fd924f0a9219da0fdc1fb02be49ec22f80211b1e58f4121808104624522121cd8f2c7a057c387927b08be07ec93384490aea010c43691ef0e4219dc010829f2c3e123c12183ff1319090e6c7963d23de3f0c6e5834d11e2232c1c684f683f7010c4af8f41037201f49e1920e82bf116c0af924f0a261174446900b2c8e090a0afc71324760c1c2f6829f054e116c22e87e300fa115401082e502da02141108cd5010207ec96980250306057c0ae94211ff2337c1d9827b12f210b433883f7067a12fa1fbd121214232f47cb43b388e2046c1d8c4c305dd0b9617283070bda0a7c12982a708b611743f1807d08aa402cb23826b0a36144ca1e8ff919be099c4bc83b106661b2c185811b03220bb21d8c07d08ba116c3f189791ff2099c255919a85cb0c1c2f6829f054e117422a871312be19e47e186772c7a0b944ea8978860f17b414f82a708b6117403e84550e2600840f3895f0cf23f0c33b91ef0e42192c1728307010a088466a808103f64b4c0128183254a0b2446594fd09ed0c1e29581e685cb04a410f900b118e07c4a73912b10750a9e22d845d04871f8c77a41fb810a08841d941e982ea03ec5f541cd898204e4318935682e304c412d414185c645ea095c12b250a309a095d507146602dc95a92b116b2035c60984f5004204ac01583f0825728cc05b9507041a04ac0f08140825704ac51941418f865954617412b889a162c60340eb815203ac0e6819303d10286106836c80bb079ca8f40398056079c150402b828209640a0855b0196091493e80a102562ac4015803902e20174373928c8057032c12281410ab60284095828324fa2ac401582b311ba092c6aa805c82e349f406581410ab602840958ab1048a09c401c936b00ba07f470b412b848a0574a22812b0cce1b9c138936a8143032c1228141176e0a0c0f3801d250602849de83f68283032c122825b019605041218245056a0a0c93e802b03f64774558805d11ba09c40b841fb850600ac80580a103f5090e12282b504b6064402494470cce038c373936b04e2365c430900a8283032c12282b5176e0a0c93e802b0a36144c018814104b601c48ee819127b21304558830b0cce0b8417290530d723c846de8f991d4e19842c08a348283032c122825b0196091401882b5050649f401591dd156201740a0868f0aa905c606582830056090c0b8805d028218e41774171848a0ad412d9347009245e4a0c403981960a0c0508bb7048a156c12c800d04e20bac66282b70a5e151c01c41418196091402e88dd050602840158243176e079c7538141156a278c5598aa11fc6085c47486850cc221520a0c1e70c3e3a9c06588dd0b5e3e2c0ba81411b7a175c803905304e2480428d8e9907620f020a0c89921510176065824505060284015824303ce0bc4153830704b60e1ca38804b08f25064125805d0c7e1b9c15982e326d6480482982710a260e6c0018d790eba064c75384770c3e05c493185af1f563e6c7b68fa11f5a1cac21a814088ef278c5598aab1fc622620b8c17121520e846de4307848a0a0c015855b0a8e3f3c75d82b6854f0a0c050802b054e0a0c01580cb04860914a66825b08f20c1c15982e308ee1324847949307d51326373936b03ee1d743054477a402044c218947a860f0914186830b05da1b9c0fa81fd0c7618e43ae936b1b0e3f3a153c0cb03ce156c12c800d05da0acc138800705da0acc15381ed043e182ca2342a7848a0ad418394470dae1b7c3738fc926d607dc1538df31c4d0c1e0fa81fd121a1d2c36c86e121ee389c153c4c925ad0286065802b24fa0fc412194cd176e09140f3801d2016028437386d90dc2175c7b283eb288e0c3429781f504b60a442a3803905c243dc713875d017e4b5a01cc0cb05e20a9c6418e230072382c11e8e130ed5028606582450486402c0189283002a0ad42908fc9240202840f694470616167c12d8547060e0b842b18b4b28f50c1e006821f243235e2050c0cb048a090c8059283002a0ad47e4852100622edc47a830701960c3423b80a1201600740f3920704b60274006853b0eba35e229dc46100061f9223bc2e10f750c1e36b86df060e)) (q (ReplayFast.packedGroup 6 0x8448740cd80420332160c02112190ab6010852c854f083434c4287864243d213ac2df080909b630e8fe881bf037c725425f99e20c941a24243825a25e2118c3bd12561192104c5af00bb029402e41fb8b663a120f3d0e505aa42620b7c8950e620be2033c06703ce03242f38e710d260a7c6a9803b02de38da0f3c0671fca032401d818d03570ae403e41499112211422f84910a2256bc6c6406788b217b4227842f00ce0524ae4804104b50526738829f0bda1be498185e70d7e029401081fb04a63d4483e40678bda10bc05280670ec621dc02090c50bda010422795c904b5019e0f3842f08560294385844f053e1acc2fe81ab0e8a02fc0e381c104d6019c01d81fa80cf2214033814883f717b486241ab8d660c4c2f680a50e16469467e86350c720d5c757802108f24d5c20a84ed0355079e010894880c317b403041d9817e088c44441b182ba00ec8eb4177a8a228c2052c17712b2010c31586330c5e079c05281b109ee257c09c8fc5151e07620f3c45b271e13da0d8c5ed0c6602940fd895f031a2a3c03e40a58bda19dc2f6844f014a18cc4af927d146230445be8bc1042e0c540d841d98e7e36d20d8c5c506ce505c3d3823b0e6e06c2052c29f014a0a7c4ff8217116a1e9c39b81d916a202e44a78b9b16ae11545a941d98bb60a7c0ec845b16ad0766911805d053e07645aa84cd014b02945ae41d980ba0a7c0ec89ad16b9076602e829f235a27fa0bbc1e700f9037e00680de82df0ae40cd921082574d7c1a981610d7d01767808177180e05bca83812b1846017428b8b1a82ef28cc0b7805d1636541c2268c1301ae269a02eca3302de30b40948ab30426017467087a70f3a1cdc3d18747176630bc0958c2312de25c40ec8c1d24761b5c1048e6b235603c40f081e3182602a40bb844d0232301ca0f84d10a6612ba104c129156605bc5d98c2f00ba084c0958c23041211344cf8c06841304a4559897112de05bc6168bb3185e01740ec8c1d042633843d3821f2a0e304c06b898701d605ec0a8922717850766109820919c105be9c7812b184659645598deb185e05bc1218c12825708c461786911c7209b46038a331e0208c46178bb3163602dc0958ab30f7e3074616950703b24ac2118c12b1e021efc60e8a3304624e3c12f423182562acc1368c0714662c6c05b8230825709b46038f012cb204a4095426d9e021efc60e826d185e1a4400196551c722acc0a98c2d00ba541c9178ce702f618443d1811929b2124a136ca3304da3c042268c1301ae1bec49a92b084db28cc78087bf183a2ecc094938f185e097e61686f5156608444b7897100ba5384104c7a30f520de20b7cb1b041213540cb86fb28721e9c519873701ae25d48d5816f0a19090e51982130df60db43d38b1b10124b946138591089a301a118cb1b04261bec1b687a71466164460392b10462035c609423184261bec350836d0f4e1d3c58d9151089a309c26d92f325122f8a075c11902de03aa095c12b1635068e0d1875c839f003412d41cb80723aa20cac5e923a209b49994165842e147a091c2f12bf900be026802e814300840c88230807700ec0448040807701f409180a102be0a7c01d960d2a763a3c53880b90a4900ee050803b07c2114c091804312be072c300412388b200ea08fcf891ba903860a9921a8187116402040a18082022402084530082116403e88f102be038402083e1093a072a020c243014201040b2807d0076057c0388081053e097c30b83b116de4d7435492430bde1cd40e7880705ae52bc14040a192b201062f6804102ca00ec9e189d51bd6462a020c29f0486097412f807d02be01c40208b6f26ba1aa406a92430e5e1cd43be8807273a0a1a020c16505ce0104091901880830594061804101420b9c0f940a18082097c061811f014208a208fc13f0075036e761827b1f5d01062f680db04f601048a540a1853e0ec2020c25301b609ec13a80410232097c165807d0bb614dc050914f0cc2165c20285512092210c81640a180fa23443ad881d0ebe1d043ac878722e214dc12980db04f60b2c0b2803b02da176c171811f0aa215cc33180a12159047e13d816d197a40ba06dc0c304a63b9c2f680c315e201f402081650076176c06d85510b2e047c1718f46823f05b416593fb0eb245c43c3875f0e821d6c40e85db0aa215cc33180a11e09036e2f680c31e85028602080fb023e0bcc280865d055a036c0ca879f0141048e0b282e30596030c129807d007605b40f985991daa3f5427980fb02461cec7a987870f66573c1b99013090a3ff212fc16504a600ec0ae929f243a1b5c36f825f0cce0b84171824307f60e046f98eea84bf094c01d929f0dae48740b281cf0487030c77a41cf8666469c199841c82cb0dc4061c047018617ac2f7842f17123bec31082c70a221e12061c0c3008e094c2f6803b02be00840b2815d253e487436f89091aa2152c0e7847328ba08cc14f8e27057a0a9c4a5929d077d073e0b28253007617b403e815d0d02079c2fc897882cb030c0e680470bda01f401d816d02be073c9ab8097013640a424a816500860324206835d0bd20d7c24a82e30596090c12f889d2029097e18e927d16164052121c4bf07ee09dc82a8f6f197a41e20e7c15f0076073c239804728ba0a7c153807d00e2090c1a7825e854f0874010845f21a6) (q (ReplayFast.packedGroup 6 0x3d3c9fe8f06842b500417a8f7e84070b2c87e827b1e2209dc83082f528023ce20bec5ed01ba05f413d914a82fb17b47a140dd8bda405a036ca3f16be4384a1d403f9402381451c400b8bb600fc01d9081001617b4036850f01ba58840bd40dd81ba17b495d8f4281bb17b48a5800b084217b48a240b38b3a54ea01fc5ed2296002c2f6803f1e8610848a2406d8bda452a01fc00b07b602ca014c5ed19ad002e01d829f007e0f1484080170bda002c38984552b92332473090c504f6347487e86210df215cc30487ca801700fc1e2845f0b9617b422a829f007e005c01481b90016431466482151cc2027419080dd04d643f41a78de2801711540dc83c52102005c299806d0aca0f04223865b02d2139c0be82031432002c37c8f8b1c6e05d467b42039f3234fc66b417d844603241028343211500a614f803f005203b62e585ed002e332473080dd02724a8422482772c3e0a6a06ec0c91ba100a62f68455007e0f1484080170a6601b42b283c101da00a40ae865b0eea4d540c68cc70232080a01fc17d2102005c2f6829f0bde17ac5328389007e3b647958cb121fa0b2c16682d919ae036c69f80dd1e0d0e262f585ef0bda44848108cb121fa0b2c16682d919ae036c69f90b101bb04242738305132900fe14f817d2102005c2f6803f04f63ffa01fc03f0bda55e4052845d0476176c13d83890f5a1ec413c9197104a3f2cb0f900f0b2a061c67685b50d063e6437d8d3f09ce18fc06e8a01235a2d7a0bed081053e019c06480a508a608ec021817d00fa111419381b1037105f60be8c3a888b46d465c417b87ca3abc02e40b3807617b42ed80b300ba140495d8eae816717b401d83e525761402008d38f043e04a437b85af08ae114422286c90b7a16e42dd9301042e22d447493af037225ec4bf8c3b10aa1e9c2b780b3015a0c9c3098e6b0eaa03ac008817a888b504441a87a91169106618d8a1d11322efa20bc26714424ebc08542d3ab9253fc14e42a78a4e4ba443d418f881a11b2087c10f04b2076a087c18f021e076a112c22508c1043e7ee96071e1641740238131013210548598f85036600ec0e3847305423514147810f1c12430484982d3296908960af845e841b0b7c7c2418f8c52076a0c3c4192145060e0ae8009030d056e7e08f791a2901468928417225d00264469655025200240028183088a479409f884d2cb213fc36a82a70f461e4c420805102b600141068c45179e316c9d8831517de4cdc151906a82b70c8c03e4051971a2de45c3828116da0c7436e4009acb208840c1818f02b604fc230884d025200240289165093a595427f86d906be02746c6957c801359540c1844520d2118409f812909fe1b6400484490ba61b04065873e801313fc36a8221030641a4004813f23ca063c42682252c4a144428e8f59098e120c93445d3a15651f435285ad06c10b4607c81d0830702040af846103060124110825305a20a822e8c2ad057e10d22a4c6432636078c2a445cf899e46da2e3c0b921c11716232846708523ed2046d2570119045e0ac81168b47011c9ab876d1add133693384cc8b3f31e482f4597864e1f3a088c233022115d636a8574877f0efc06443498bae0d220bec17d1485120624082ee8b1717b434a40ef842203ba266c74909990ade15b84348af7500469c45758dc217ca2b9c6cf0191158e1e285d708c9139e2f784e68aab2c6405a8a308a93595cb394527841a086c29345458b7a28b20c5c07d0ea2062a208c18d23ca04e445c438188220e02101c3d9000a438405a86ff040628f229fcd311e1d0f661ec8005016a290a0ffcc09017228d20ecc1ff03b1049e099812687db281452b9369144d0a961608204833b2824190819c8043175401041618a7e0fb443d83670f461e4c3a28a270a8a27b450a861102c218ac52d922f14a6463450f82a50e3515163a28a2707da21ec1b3879f0f2a1d8c348854914ad0fb61f680670a8a1d14513884f14ae37ac52d8e590f3e1e542a4d3690a9115161f6853f8e163a6c2a28a570d2214fa2a2c70b1d3627ec10683670c56296c3808517147e1e7c3be8067053e113c5028a4b094a381229fc6bd06ae08cc14f843687db151429f8a1514ba296c30a83ec8a8b13f429fc53f0556297229fc53f001a00ec2a2822d1c6e3ec438e825a8a7f155429f8a148aab184452e8a5b07db1bd41af836903621e8c1f68a1e8a7714ec86f4549853e28121b1c36304d50656b0f81948a8b14fc3198a148a7f01f429dc3150052287a0eac84303a914ce14f93e88a5b3d848d2452b8b7a474a293c21713f5090645382408a4b0ed47da451394d258444ec450d93c2584455145018a1e452a010c0210ba10fc601083f0825f008409744f780424772276c0210bb91396010866a895b008425642418042090226dc0211975133601092ce8993008496644c3804241d2260c0210ca5069e01081a68967008434d449d804241ca249c02113bd10d60108fce883b00848ce440580423552200c02121a50fee010907c87ef008434b43bd804226221d9c02119f50ec6010852685ef008417b438d804215ea07bc02101ed006e010801a870300844c64379804226121b9c02112e50d16010896c868300844b243258042256a189c02112a50c1e01085ce85f3008449e42f1804224a2172c0210f350b560108920858f) (ReplayFast.packedGroup 6 0x14b2005c28f286500162f6803f000a11740af80a50016005c6864029a5fe0d4474d4017800a1174052815f08b600fc01485ed0172005c5ec400b82b200160148005053e002c0548067008649f45b195052561002e77a803b0082002c5e9858c801709740208459078a00fc0148217000a0a7c00585ed0bb605ec6ef927d16c6028c1b3836d0e02420400b823b017201847988ed5064201dca4d40a396c61e9c3cf87370efa03cc05c913680c3097410b80f326021cbc39a877d100e0a14030870709f2269c265819514f24ba457a40618d46232c5b44041807e00142f680a50082117c757842f00c100fe01f800501da00fc002829f01464204343814f067e139a051c3db1de900fe1ee804080530014014845d02be03b4014845b02be1174052803f01920182014d27d000a292c14f8a05007e27ec0148a5d28721e9c3ef92f707ce02ec6ce823b210201041f084590192044c51f4029a4fa0014525829f140a00fc05d8d9d0476381412e954f144e019cabe8351014600a205dc9fb0a4e1df43cf943906da29743808deb14b500fe93e8005053e00fc3a28bb3144e292c50294052a9e0f9c3bf92d10f2e0fb201fc29f01761e9c3cf87df0efa037406a845b007e291450392fb25ee553c52c83e71c8628a206ac0dd007602ec3cf877d24fa0a7c1378a04807f037401d80bb0f4e1f7c06a879f0efa001414f85ed08ba116c05280ef007e05242d9885302b23bd412e961f1a7e381494a8a0282b3116c83b414988b6005a01fccc9218a16cc12e803e81df0014076d5c92101037693e80050bde48ec52540d5a4fa001400585db1d2a035407692c9149e292c22d80dd147103b693e829f140a281c22d8a0101bb16cc87f40bb800a49f40a4829f01de00ec2f585ef01da02ec52e812913e6084c673836701ba29840d78df51de902ee01d927d0bd617bc37d929706d2084c840823b1b3a4f343c187df017621ec09c91d7036214ec0ac8d17142a12043198a5a8177117422d8129017602941f48d2313d61efc4f44149949e292c94b81290426279a077ca05140e04a494b821313b503b62ed800b1d2a035496482fb0fc1035670f8fee80db03242f840518442060a002c00500a2114c0528455053e01b493e814901da2da459f80b901aa03bc0218c8b244a13a4574831d03622f6a077c149042e014493e845501da001405c829f16d24bc4399874703762fe4229804100da2cfc05285eb0bde03bc645823715d201ec3e3872d056237d45ed40ef8292014493e845501da001414f80ef16d103b60a4927d00da001422a829f1bd603b457b8b3d01df035444040ed8292114c052821724fa001422a829f007603b415c80b906ce1e9c39b80ef14f5052693e806d00a2114c22a8a5d13f6010407682b9117e0582076c0671d910376033804314c101b60029285089e06cc064800500da02f406e84530082113c06480a50bda331a06ec45308aa014452e844f053e3bd41b88ed51b020ccc1a88f0502c20b3450a406d889e06cc064805108aa0a7c2e3806d01ba2da2036c44f08aa06cc2e380c9053e37ac036870116ce037625286c480db113c22a81b30b8e0324002829f256a145c5b281951de90016028844f08aa0a7c00580dd000a49f4293806d147e2d7c62a8735016a37ac3d292b518a6198c1b340dd853e114c22a844f014a01440a480dd036242049f480ec829306e493e8a3f18aa37ac9128c5280a3114c052844f08aa0a7c02886fb029221ec0dc92970f4e202439b9461147e0ff45af4149889e014400b805101ba113c3508453014a17b422a829f210203b46d185330cb606c46ca80c9000a4b048708ba481bb114c020405188a6113c22a85eb033601445e990290bea4eac06481c703920522028c5b300a210fc7a28ec701b901460058453014a05f41e585b300820a7c2f68ed32906587c028419b88a60294005817d079a16cc88c417d8b66114c0208eb081bb16cc8a340a388b2032422e845306be0d5c349829f0ec618ac1198437014603742fd845308b211741af829f06ae1a4c3b1862b046610dc05180dd02fa03243b281f907c2044a06ec4d301ba066c26c84cb24ee29aa0cdce8f02c2473c0cd40dd837258341bf927703d1028e1af83570d261d8c385829f046610dc2f585fd08b2114c044863501ba571405191e71cea122c36341f981ba0d7a0bed223147e43846298e93033503762f680dd02fa0f920f4c7a70e6e01b20bec3e10e160a7c69f817d10ca3cb20cdcb6309d105f6385829f1a7e139c0fc845d08a6088c840829912320c2412840dd87ba114c14f8d3f09ce1a1c84040c3850e0f8c87a402980824202005c0dd0bda452c00585ed0a7a43f4014827702fa030c0d9803b017e03040e481c1038e420414f89191a8a03e40f4819b20c107a606080bf0e3a146c117844f06f5066e73c8f7302ea44ea061c00b018605f4005840d005209dc2f6819b20c21d0c25f90c6833717b4005840d21fa00a40be806703d2066c1ae835f053e42048d282770406415c15986730bde0942101c35d0e860ccc25f909e83d333dc3a184bf1d3d066e0be85ed0016103487e802904ee14f40f4819b2802420a0cdcf730e8612fc7ca40dba0b60ccc170819b06b100a62f6820305b60b3416c82cb21fa09ec13b80db20ae00a47b9908d04664f5206dc21501b6))))) (q (q (q (ReplayFast.packedGroup 6 0x286c37b816d2a76089c10789f5111613543d1879f142621043df8a110c8656e4887838b21fd083e1408ce702da54ec140820f03f1089e0b6953b050207e4673820f0502030c0378ce70f461fbc0018a1b13ea0d6c26a8a130f7e53cc508406f83f2030c0018a1b0b5e0e54109806e841f389450580c3025227741098003143607e42288457141e1b0c5064101a3de00340804207833e4b420f7c46f26120fca0f5c227045609f20d8c7730ec209849a1827c82f318ac47140c3a4fa01f40618a8702f22ec40d880191bd62dba00cc3c1003106c60bc8bb100fa030c54382a12b1e2dbc981944482f301f450a821703621c1447485af252e15a472487a10d9220e435586110cc219dc14040c382da030c54c807c81eb4dec38d91270aa23bb2061c07d01ea030c0b68e8f00e20f0443540f583621c1450a821102da2df4912807b050237ac5d88e19252e0a8457f87a30f4e1d1c39b80f501e2078c054820f02f22a6408c8651035b507ca2340c38362285410880c302231cd43d292808187285410880f123562e5c22580b9171502ce9c78af880df193c10b812913b900a614a82ac8033487494f82332431000e5d99655003218e431586350006115c228892f040e07b403e960d14fe54ec05980c300521acc119919b1b620c3c11d82450dce29c4145872f173500a6b2a80190c7218ac03e8a7f125e07b431a832f2606459c066400380de006415082f9000659545d9892f03d607b40f78029051a044419792ff0d1e2d2a088c6350c5618e41ab8b09008901be15080190c4618d40a783070c721c348c481eb03de00a414681ed17660324006862b2caa01bc197930325fe0904066944706c60ee41da8a7f002a38ac8b2841280df006431586392caa08cc0374029803218d431c8bb323d24dac06681110f920cba00cc70d0d6e1a344718029069606b489c801907aa0e4c26d849304920a821a5c029029e1c345d98e9b231207bc0f686b70d1a1a4c34793ed2432238c35f80c92caa4e4c251834b0736144425883c1062112c60a7841d090e12bc76884492496102403e900b1da600e220ec9bf09210e6e20e839b1f8a39ba1a5c70d17663a6c9f6921911c655a41a584928947053c0648019092a13c42ba84b1087e044c65c807c8697462427881ed23e500a63868bb300061134014802527f21812014c003092a0d2c5d984a300061c3435b80290a96136c3478b4b0926094c046434b84aa2ecc22b80030e1a0d2c2ad93ed0da600a40a38b4b124a4f3a1a5c34b2721128e22b844d2b925954251801d2016360c12d44a3889a000c3868bb3092a4cac302401f8aba007c739449d9d22553223bc3e109290fde16b82cb0b9235ea1b9c453193a0c220acc159016a060a114c457086d07de6ea82d90451067e0d58bb3033e10ac0a48095034338d495d8a7c833f0a840d583f708ee07dc0cf81a1037e069476f885f053a091c8ef837288ef497c0d582b91ba90fdeabe81ab8256480204cd2e90355025600382a080c30a8404c80bf012a0d741af83f7066e0aec1f58060864f1894033432585ce0412191c327086d08264f985af0535040e1048034816f042c4a38799238a288201ad27d185611dc55b965900690146009801d01020c9201ac03518620c8c01c8b82806b28dc02e927d185600d46f28c17089a28dc02e889f0f4e1cdc93e8c2b08ee2adc0948b1f0012302c2df9104806b28dc02e889f0f4e1cdc3d187930fde1c1493e8c2b08ee2adc0948b1f12ee12740048c0b12563e1475f80b7220a307c01a943b130e01c40f180d101a601440818bc6893b49f46158477156e04a458f8a3700ba56542268c168917034c00081d082074e1c32493370aa2588c40b81030941120e14182a088ef01f40b6927d18563a9c85e83210ca2535c5c14473815a03444c3439987321252236c7b701dd0dbe27a80ee82ff084c1b787a30e8e05fc9c64467864e054c91793851bce00b220bc56907c906262de8188800b001420b4465800a158a231c00521750236002808c88c300142e24231800a08c222fc00510090536002814c88bb001423b4185800a061222dc00509dd1166002867a88ab001434c403d800a00f2229c0050da1113e00284a2888f00143524445800a1b9221bc00518ad025600280948843001436d43fd800a14e21f6c0050a090fa6002922880ab001402a43e3800a2fa21edc0051ced0f3600292d6878300148de4389800a47aa1bfc0050a510dee0029256848f00141234369800a48fa1b3c0050a290d0e0028ba0867f00148ae410b800a042a18ec00513750c26002963285f70014ab242b3800a2f52158c00528e50ab600285d885430014150429f800a119214dc00513dd0a660028b00850f00145b84285800a2a9a137c00517f509ae0028b4884a300145cc4237800a31ca117c005159908560028aea8407001457241f9800a285a0f4c005151106ee0028b9e836300145d641af800a2b5a0cdc005153506560028a6c8307001452f417d800a2ed20bdc00518f9059e0028ade82c30014460415f800a321a0acc0051681053e00284608293001423140ef800a119a076c005171903760028aec81ab001464440bb800a3232052c005174d028e44b8a6080cf0334030c5a50559010e160830a80831a14130403f88e21bac811403b9206476c822401782ce) (ReplayFast.packedGroup 6 0x5242d8840d00a20dbc1d68fb507ce00b4ada802d1006201c3ea8735105e108c07885e3070601c420b405180b200b410c8051129e2b6c15c806f1bd62ab46ed8ad880df22cc2d8802d027a016410c8703078a081c56984cb262e13ec8b68b732ce2200440181e101a2034c00086c90b7616e43f987d5097a12ec213853503dd0146016840d06de01443f688012b69014601685b100b20f1403784d7099601cc1f3819f15c611fc03b809115de56d440188070faa0144211409188fe0ffc1c681a11e8901de1ff802d04321524577838d087e068479a4073805a08647da8349073a0ebc2a48073034a4b4494a83bd15de18bc786407395c6232c570406f8b6204f410c8703247a13ec8b68b732ce2200c0f180d101a6000436685bb0b721ddc3ea81eb084e109429a81ef07ce142c25040598b62103401680c901723d12028c2190e061cd441780f301e2178c000856f195900b614d802d00a211344f385bd0046000c10494151c9101460168003041227cc01189d90372032405e85f0804700b4028800313e6008c004829b271e27c4a9d89af1bb216b43d281b9105e115c4f1852b089a279a028c00313e60a6c02881b90b5a008c9c7953b22ad014600189f30cfa1a0c4f592e113ce0a6ca15938f08ae27a44f8882d13c5008e011802da4fa27b2011c051271e00b44f382a100460a6c4f88a21176e27a4416845713c5014614d802d13ce16f445f8209255900b62268023805a008c00189f3053606e42d881452bee440c26889ea805b008c00189f3069e278434282a105361bdc10f81b90b6205149c789f122aa00b426889eb0f7e06942c989e90c42190c1c285b70b7a279c22880e713c608142b8816b0bc6147c9b5882903ae464a016d38f13e2000c4f9868505361abc48588510b7a20bc4f38fbd08a215c44f14023837227b40118355129e27ca011c0232b1627ca011c1b9129e27b2008c5bd00461792004c0c30012004422b8072802300240618451018604a4004800300222a340288b9c8023030c0948009078a01bc10b820f05020164128891d150a339c3d08839005a2e142d6899b2b3a147c5ca86c90b7616e42b787bf10ce00445c9861301a60e9c2cb405980de01642d7889880b3030c004805908ae03b202cc6fb170201ba028c05108ae2e42028c0c3000605f40378e0d1d7e0a0418d843b16e900b6004845701850026016828101864e3c02880090e0a01bc02c807700f650d470c8afc80ef030c01682810e2213fc02c8051001201bca1a8a8480b303dc02c80738186000c1af83e302364bd202cc02d041e0a02028c02d050201bc00480c300062e0c0288b791b7202ca028c05101ee2dea028c0c300062e0c004806f11d201445408913122a030c0018b83005a002403788b501ae16f438282170f4e1e7c3d287370fbe20bc8d5843d26fa01cc2a785ab0b4e35fc2bb867f10360c648ca864707510146061802d2cb20a02016c06f0012085c061802d00a202944898b7b0b7a035c03b816d02522be4a1c8db91bae22641f487a7016202ac39b879d0fbe46ac948843d0bee1c9c8cb805909aa061a03bc06f005a02945bd80d7001216f4489891500a2197c38282171d522a0444f88b106fa264caac84e90f461e9c3cf807700e615bc2b585a70fde1f7c948809108ce4f248c2866901fe2042052c00900a201bc2b888e880a300b432f806f0012030c0018035173a489418b882d151a0d840288ba2805b030c001802d0012029401a402d801200b4052c571018601bc00482170a3e000c07b83e2805b002403780c3005a04a40528af8805b01bc00480c3005a02966dc844d16f100b601680c300060fb4061865f1d52000c1ac90b8805b030c57c821f1502197c7548913122a0024382806f29c21e8441c87770f4e085c0018329014a2d1c073883b07da052c47484731c9220fc2b7856b0b72184c3ab817f005a03ac0d840a58e0a53843d2882f0f3e1df49da92b504f24782004c06f00ba089c140800903d201ec0a8844f03d201bc03d833f018604ec14c821f07fa339c0a587a30f421d1c3e288392a8e04640528611274a12541ce8383079d0296061800302fa1efc22680a50af203b20a8c05d044e0a0400481e900de01ec19f81f8827707a419f80c3000605f4a4083fd0f4e1efc0a8879d014a0a1caa984691ecd0026113805d01860884115815d04d201440dd800901ee09441dd839f099244b4444847c801305740618009259503de22680c280a308847b3884d244e34cc02880f7010a069c09d422b818604a414c8281050e111c115806f0186000c0be86fb1c3108ae037821713421e9c3a787a30f261fbc038822b050609040dd92bd270e4afcb11948c8483030c001817d02520a64110939f0f7e046443e80a4845701bc10b89a10f4e09ac86887df018604a414c800302fa01bc1e592c90b22094422680ec844f030cb2c80c3000605f437d805d00de07a403d820f1c320a62107d38f018507e603780c3000605f4779825080df030c107821303f2000c50d8227141a16b403783d313e901be061938f00dd089e061820f0426000c0fc8a1b0dee0db43d2882f018607e40018a1b089a283c2de9410841f01bc061965913b901be0618003143601bc10789dd025208844fa84d509ba284c50684ff0daa4cd416a420f80de0a040fc80c30006)) (q (ReplayFast.packedGroup 6 0x13e22b8076808b0a341504039874a5042014c0ab009e019c006802900720f1491682a100aa0f041298293051a09241f2839d011a03240228457089602b4171809e815b351c056818d05ce1042056c2a7019210340548325015a00cc0168fd70a262b2c2e78ac8815b160c2cf827704be3254658905c811b3d840e3808d03924ba465b84e302d502363fb80c1015901161ae83570c6e0c9a01cc067001a094c231825300ce003401480391fe6011404682f6808b019c00680ab04a600e48f788cb06f6027ca1940398072019c00680ab04a60f041bd809f0822011201cc25300ce0034165804f005200e466c80c5097e02c201cc03900f9029e17484030011013e055804f00ce00a421780c9077e4eac0e381fd00aa0f048da8cf3014e0d0a056c0bf058d019e03380ab85420a34814406784a60954150824706f60a3403381c91ec202940868495031a013c6a280bf00ee160c2cf8277192a01f2033c0c9085e02ac026809704aa468c06482a1051a09241e0824700aa00a42a5806100ce033430688b90006486405640b1a232409c7fe40ad827e0762055c2a1051a092412a83c100aa00a405580a50192523c20e8491298e0cdc2d240ab814a0f048bf40a585da0b5c004409f84660f041af8065838e38fa014c029124610ac77a4029924600a40648ef4805301942cd855f088200a2032c0a5013e0a4c032844301d102960568253014a003449180ab013632dc0638621257607247b081c1038e0f0404680b10dbe1b543598f33095a1a7431d83588163003425480b10d6a0d6416584cd00ee160c2cf8277192a4174a3a88588163186c266816b094e480a056c2531246388cabe8e370136031c064804d1f1605d41d18076814b0294055c9231de9029604d95e1196e031c93291bf014a01340e381c105420f0412a925301561b54056800913520bb49e98fdf098a4472056c2cb05ae0b1491b911c81571204004864105ad029604d80c7009a01a203fc29f07ea03ba03bc051037101d637b85af171d01ce2eb80e70fa501be064842f092901b61ee856680d32ddc02cc2ef001100ce034802d00a206e4019844d045e035c3df81af0006037410b86fb252e0a843d187ef08ae269c958805d032a02a410f938f034a139410a82050296528a019c02d00a206e40b38059032a085c00180dd252e1e9c39b87a310824e3c10a845700ba087c226822f235600cc1ce82b107964e941988169033500ce02881b9000603740b38059032a4e3c10a802d042e1bd4226822f01ae4ac403682a10152139494b879f0f2a1e9c3ef821f08ae10e421e85b7006606bc25b83a1029620ec9d282852b920e5c953406d81524a5c3d088390f3e1e543418da723fe09e400492a709c20a12019c05103721134117802d02ce01640ca82170006037494b87a70fbe035c21e85c30d9a10e49c782150dea4ac4056845700ba1cdc8d5807500661e8c3f7879f05420a0c0b08753257e12644238155033612d4092800906ee0f040a28f6a80b3000c06e802d016a13540cb844d1cf608ba028c05100b201a693e820280b300b402880b9081a000c06e85b300b201b40ca4059843e014402c8215000603742d9802d01720a8410b929726e61e8c3d387a102ce1e4c39b8777034a2e6c13f822f04ba175c073900726d61efc102823b05660bec17f819a80b3014400180dd0b6600b405c82a1042e4a5c9b987a30f4e1e840b387930e9e1cdc3bb8b9b04fe08bc12e85d701ce401c9b5823b01be066c0d781570c920c041518d47050a14649c7819480a316c42068051019200b405c870529c21e843bb84a504fd014601680b90b620164028832905420a0c37e802d29c21e9441785e50bc616e42b882170f4e1e8439b877701e203cc00080d101a601fc393876f04c209fa028c0590dfa16c401680b900a201a400182b9117622f443d8aa508e6358444f95592202261c000879f0ae215bc069807f03a21e543938199190901a602c802d017201440378069154a1434474857108a22a82034c05100b201bc37e85b1005a02e43428069117622f443d849b26024a5c4749275135e4dcc724885501a21e9c2b585710ade21642dc86130fae108c40987cd07e501a62d8807300fa43fc01680b90b620a840288059081a01bc1e0807706b201a41e681450dae06b2034c40d1fca0f041e686d70db2466c1ed82e300d101de150865f200e114412e81cb04fe15c43bb882b1f7901ce0288059054201bc34285b100e6029403b86fd0b6200b405c88a3114a085c68588e924ea39246b081fb0ad615bc9a185b90c264e0a03bc0770059029632f802d14fe00ac03bc57102c901ce2d8805900ee197c039809188a2141a039c3c50b620164028806f00ee11440394077913200b2039c6850dfa00b405c88ad115e2a4c10b9301252e11cc6b0864503be0aa4245406f8b6200b457482170c7a147c568857108a200d202cc05100de01640398deb15d101ce028806f271e0162037c02d00a216c405c86f700e62b9c10b9301252e23a493a93731c92078c3d187a70a6e2b8436687ef0e6e1efc0788ad9000201ba039d38f0dee00b402885b1017221ec7249301252e23a493a93730d9a1b240f187a30f4e15a429b8add10aa1fbc39b861101e2220c0008ad500df217424f405995de000c5734051805a02e415084f5081a) (q (ReplayFast.packedGroup 6 0x3bc04f920106d20e1c218409fa01607c419c833306a21bc41728205001251c40528257128202b2025c04b010b000c14f404b8542017c03380132016004412c802906be0d74199826500ea010c12785d10096524a03ac00500f9017e033801308f2004412c82a1004600a48038cd71baa0a7c001835f06ba01d44aa83c71dde51c402f8667000b001451080d70a0d004e00882a1004600a404280130cea020636c84ff08c9004e77a808105420a3c05080130022019c12c80230052027c0588333243a029a058c01100ce0d749008003011d029e150828f052202140b683330676098c1b284f7044203e408b80a704ae0d442b08009015b54b466f82d91f4d029e15082912af20d7c1eb82cb0c3615847fc8cdf1f4e056405191f5035244ea04fc0130022019c4e480a5000635dc047c43101dd004e0088067054200a4009835d06ae000c230829f0bf2401c31c8185014a07542484013810a0a840148013200e0a7c0a7800308520d7c18980ce8027130c147833304c6218405284f7090a045a008c011010a0a84009808d82520a7c07785d701ce1f4c2008926802721b4008c06704b20a84011802908f20044024804b011a0d3c0048013011e401c199815b067a337a047c1a3053d004e033801100260124025808d069e00241a98479201607c4150808f287a507403a8f5907ee047a047c34f00120d4c01490070666097c3db8436811b11e48058259007201f41508029057201d4803843f04e2146c76894890f6e044c65c4075873a412c085849d144201d42834039854200a41b4829f029e164c2188ead03ba102a008c06708f2402c12c8071004600a404580632286004405280430c223bd49a7808d06aa0d3c1b49201252a023c085849d0a0e16f401c408f821e0e0c22f408d801229fc0878383046a0cf467540118116019c23c8011011a0d3c1999250811b018c0338479201607c4011802905920da429182711baa042c51094350a0d0046151808b00be019c15081f101c6018c011802929120c4431f86d70dbe1b9c14e825d085a0ccc6bb86b706d24a54222829f043e1bc40c98011042611543cf8795011a0cac5fe408d8f2a2fdc18c832d04de16f45fa4011888a116c56c803300222b3a03cc1cd014e01a4301804700524d5c9fc91a50cea402c37386e1253e245a033c371008301041d18415205101061b8931900c609641218022807f04b401dcfef1e2a09ec8774023807600fc0118041089a000c3f18fb100ce04a49c781ca80cf040c2358f1e808300fc1128023007e096415082830076000c081840d00523fd487e9039025a14dc03c90ee804700fc12c82a1050600ec00180350206017403380df013e36ec01180412cb211e2020c6f70052335c6ea837512aa15446c581890ece45c42f28771103620ac2f089110aee20e476d8fcd0d56140c04780408047027c01d8067007e096412e808d0ca201c40018035020602b401180b5271e0e22011c05d145a16f495792ad13ee10640948022815b017413f877b0eee1cdc41580f10a8a504204fc03b00ce00fc12c82a10506000c08180290bae039c803844d0fc60234325864d2c7a112490a938f0a5e0d7c23582cb1e9a3b6c7ce8ee8811b1c4433c4067854200ec001810300ba00a451a821708aa22643d08c150eee019c803403f8076000c01a805d015615a4058803f11d228d201fc00d0006040c059800906be13f401f80ad013e0232059c0b3001a0a840018029271e537c24a85a122ee401c0e9845c816716142be8711001a0a840018029271e049c0a383b11f0e0d72058c03b0006040c87f40ab8052096a033c25d04fe11340ff403ba0c6019c6f582a10506040c0d980290076003412c80ab007e02940348009069e02c405981db20663e14872805704ea26e486b875902464f4a059d0631bd6040c01d800d229e019c0d990631bd6040c01d800d04b202ac01f80b10a8202cc72b93fb0ebe1d0464a81208167150415082830052103c3ac917101663db40ba82730b5102ce02b8201063608f2058c03f0052399c7dc8fe71ed2015c0ba873c815737ac09c80ab028a02b60818fe70afa16140148a8f1fea327418e835922f607f42c585d0815700346f5803502060514004808d013e0aac16d9106813f00240e4917b1baa0b6c0b7408d8d96079a01dd06300ce00a412d808d028a418c033802904b602347fb906300ce37ac014825b011a0b2c15082830206027c01d821d029a55e40558f9d21c63ebcb1d9120815700a48198f6d2c7640fa01dc09f00ce418c6f5802904b602341a782cb0542040c23c859901562ebca4d88312aba1534888875f06ea410c0c087b5070e00eca1b903e815707c41658cd705224804055804b070e00f2055d121083632c204fc06720c637ac014825b011a0b2c0818fb920423da42a8809f204206cc0b6821d029a55e43de8576813f3f9c0148fb905420a0c04f8633229d027e488881b104245c43da8d8b120a40241c39000811b0a846f5810300520024046825f013e45ec022409f9fea1c6485c408d805206440e681390d021ca45478fb080cf418c033862b006a040c308805d0a4e162442a406780ce096433b9062807f00fc7f3820d21c9019e831802904b601742b4800d03ca040c293851e808b401c14f403997ee00e2014c04500523bd202ac4050011) (ReplayFast.packedGroup 6 0x6c02e80290206000c14f80ef200e097400f800125c604ac0108a31145e289410d80228043040c095800300ba085c0108c2117c2008e7b8952a8043040c0958011042e0174a958d6124ee1e7c038879525d22abc9538aa08003040c00180110cbe006c000945116310006008865f0036040c01080030a4e007c14f843301de017437e82830052008c93e896b12ce116460d8d6109d211cc3d187a703c2078c06980010fde1d3c0db802b073a26440398ee68057190c2cb84a101fa0742011c103000603bc008865f00360084293801f053e008c214842b00fe10fc1fc816328a20174008865f0052308422c8d61032e1e9c038874f01ca06dc6a2811900a5008e08180030022197c00d80210a4e007c14f805d0dfa0a0c0148fb50a4a0edc949802b12d6259c61084591ac213a42398023032e1e8c3d380d3000203e408a87930e9e07445e080f5036d00ae08180110cbe006c010801f00ba1bf48e284cf12c2258c6b084e908e6008c93b80d300020b42011c103000603bc008865f00360084293801f00520a7c803825d00ba54ac27487a70f3e07843a78795036e0464a288c21254e2f8413182651a8a0fec1cc4021800605da00fc103000603bc14f801f24fa155200fc27b015200a480384330506004432f81ab10da3ed421883c9070e3edc6ef900d008a405a00dd27d00560fc2008c01100820a8400f80030e22008c1af835d0036170401c401b8052006c008801f00060104011835f04b60d7438882a10b82008427686791dea168c1a24023803e4e3c008401b803e00449c7801f0022037c2c28259001a1c4400182a10082008c1af835d096600e404a8cc5029e017c76e805b0856029415d83eb0b4a006a02fd1771de900e629882650689007e00f8011008200e46f584fc8073007c00884b929bd00ce88c8f271ff900b6856827b1e09007e15080410022007c019800d04b215f401c805b083e00248bb802d0302398c74e87c1097d016e01491a31aca148201cc03304b2007c6ef40338082004401480330126096c23c81f12016028c02f805b085a0ccc4e482710a36148c16494890ca2506476894710071017e008804105ce19da02dc01111e600ca025cf0513863b9a019c04100520024019825b08f2028c025807d03e60b3c4ab8fd4809701040088deb22f500ce00f8041020a1ca46ef401f805201c412d80111bd6007c0048041005a45ec025401f80e200a412d801f005b025414f401f802237ac014807104b6073c00f804100fa0b842b4802d22ee1252016c1f302ea00b401988e909bd007e01480710022073c12d8041014a500400f86df0daa12cc9e09201011d007e0148071039e029402d805f028a0044020835d04461c240bc8d75003d017e150802920a60a7a02dc0110052096c1508041039e0294a00828f0b0a15f4011826506723bfc00d8345040a183c24395af08e9012e006818a808b359c8cc83ee80830dc4020804520522f4c1b840458022008c0149519026a00342ac8d6500d20a841b88013200e0b4a009c28f00d6484a008c02300520a84008801300b6000c022809f051e073c034805f0dda012c09a409f8006027a051c09f0541011602d8003054200a402280110026063405082a100b6000c011805f25d241a401486ed20b60a7c0259053215651641a886cb0011012e00882a100b6000c02f804a814300a40e7409f80520112042c2eb2136002202dc0110052096c00680110026063402d813f00120d7c7dd405f8052096c1e4846080b7004c00891d702520bc407740138026008c02d8421010a017c87f408580fa000c009958b051101ae0e1847b00d6209a02dc01300223a52009c013010a004c04f801100463ac402d80a10306160405d40a18b5e50d4530405b846e16bc63a4013813e004c00882a1050600a421985d701ce401c82984490666028424b932300b6028c22683f5014e0d3c1a8889d016e3a22053ca7f03b5028e0778003086d016e0148ea51cda016c2a983aa81430a8401490070026414c12e85d701ce112404f8011015a0fd403f80a700ee000c52a821301460282056c029200e414c13285d701ce112404e84090fa6377a053c2a10052401c009905304ba027c10b80a7006605ec0a980e111f249f4004810b02be0bf41a880a0814f085c04f801125021e9c39b80f10152377a051c34f01c2002204fc0230842027c051807b00ee113493e8ae68147008c0098421002200b4109927d14b6000c02f8d4f0a3d027e04f802d149a084c94085bd0f4e3924404805f1cca000c52d409f80f650d4567405f8b5e116c03d8a6080270044150802904b6004c02f8067805250048d190071b8d017e008802904b60f240e7849480270a84008802904b6156c00e83c90ad2008c009807c809711b414f401d805252246629207003a35c41254013873a042c510801300f608443fa8507087e2eac65c844d07a2251a009ca21021629fc150802900ee085c28f943508b6141c1a88b4b200d00460088013282a017c12e804b013e019c050c44d07b210dc13f927308a9019e033805f0022027c1ae833906be012c150828f0026505423c900b03e20964011822307ae1bc417282051d8a51c42d090711282184466f8ff900fe028c8fa827b113a1ac204fc04b0542017c147829100ce004c23c801104b2008c01480030446)))) (q (q (ReplayFast.packedGroup 6 0xd7c15f8003004e0fac8d1908f0dae004a024d3cf0023004400a82e10016096c126804907ca48b4028823322b608b41228303060a4acc24484af0aae45bc1eb4051802a0b840298f9e80930054028800b0092096a028c01505c201440088053019601f2029c00b0782096a028c00900163acc16d807c8023004400a800b04b619dc024c3c122b5005624a800d009212541718009002a07da024c00b039e08cc171835f06f60f04032400f8156002e007800900fa002c38c8049026240a2024c00b06e1006e08e82a0801700741f0801d0112003c00d85430092002c03e8253020e0024150915f00a21b2c1858043061a093c0f680310dce0fec8a688aa80a3036c77a401b803a022400e808304a601f4007800908e2002c16c82cd22be006c7be803fa9120a8417a84ab0466401c28882bd07860de406c848e803700240fb84070035002e007801d0b1e00fcabd88cb0202094c041804905420d7c1ac914d1dbe2c940058848807f0074044801d0b1e55ec465800f00e201f41298087007e012e05482a106be14849c784eb10f60674184811101e100fe00e858f1196003c004807d05b20b340fb917b0035003e025813f001e0f8400e400f80b6094c00782a1007e03244438052807f007415084b900fa020c1e2825304b2012c1658405028a525442c803100a200fa02ed0471de9016e150805b0106094c007804b080a0f740a485cd013a401a02dc0ef001f007422b801d071e1034165801d078a32c402582a100fa020c1298259080a04cc0a2948f0062088c1ee800f02e2148444482b707d65304a73400f806205149e183c51dfa0144ac583d7001e00c4a6688dd056e1a7c161405185c20b9c3c7843504cd012e00e83e1003a022400e805100ee096423b861100fa0f14165825307ba216402540538a4246ca025d1172af201c4a948f912212446481e804b047233fc0b985df063e21c2028c01d07ba094c1e282cb081a32c412c957905420a0ca948d21227d012ea94904d1e250116014804104b606cc0228033003a00342c3804700de032402691a3012e026c030404780d2484c8144045816a0104019801d03660a841e2802904b6073c1a3858f0b0e0dc477a835f13920d7482d82cb04ca10d47658819001d010603880b50416010438392d4808301c401980b501e21cd43d29287116a035201ec033088a3862019c01d016a082c019803d00e23a8c07887350f4a1de422c403d80720a84019801d016a06cc01e93ed0082008477a828f008a0d4490091a108620522022c0091c5a263a020c4631de900f601993ed006600740d980c9054200f401486750722125201ec0290a424caa01cc6bf006700cc35982330d6a18ac006801d016a00a412d807100fa0a84044808701e21cd43d28779128e3a3ca6680430c6e0b0a01ac089015500ce1b881b3114e00a405080470cea0a82016d4f7001100969e1800880473eec004402187be007200fc0270541004632f858f0021007600082a080330c8c03b40138c0a0522007c7991442042c24e92c3128d00161278043299a009a000c0130022197c0008283005200140078ef51bde15c403e8661003a006400f8373243a111a00fc0110cbe3bd46f7857100fa00a4330801d0032005c16582e703e6166407d801f20322704827401f802e07cc07d8599002200a412d8def00fa198400e856d0ae23bd432f801f1f6e13cc76a823f0ed61da43e8878b055e41047bb8329090a480466f900d2076018c1f7810b086608c200fc02904f6012a00cc2e300310076955914f04f614fa00cc453088e00648bd4017805a3f5200ac2330281003e0028ef5002e003c0a2813f0002001412c828f0026004432f83670ab6005400f807d1bbe00cc23a801d1442099c03d8ed51e0a01443ee401f8022197c2ad80290a8e04fc21a81450022197c2a380af06fe01d200bc0130022197c1b3855b001e0054006818b00110056170801e801f004c008865f0ab636b4148800d06ce096400280a5066609c400a80250592007424a80110cbe0d9c00680a50592156c01485471d6e07b445580030079001600980110cbe008c2ad800d000a5004a068333014900160119177004600340098029000a14848d18494800b008c01a8007001a09640098001052e001400780211b06005c66240218db242ac14f923b27da0082002c6e704b2004c008865f000200a4082806703924a3400290aa806b003412c8013005206348f29069053a1b6437086b70af5008e0098001005202ac284847901021482009c02306e2011c01a808b0c4210bc009802306e2011c01a808b00c625e4000403580460dc403c80470119008e009800100465462017c10b057200ae2d7849c8047008c96c83708047004c666801080270dc4008825920520a3c0068069010a197c1b39213005e004c4a2944f22ee3fea010c0110cbe35e4002400f801a004432f855b06ce09640048001014a01a419a801f000e0a7c001835f043e003c16e826d1f0a0b7ca2b401f852200a4199811d04e1006e7c08f5704f63af2000c05d00221bf432f801b003e227c3d2882f00021794366821719ca0174008865f0036007c44f87a5105e000401085e2803f0004008865f0036017400f8a31000600d472c87a5105e1e8441c85e3107e00862b486110f55007e008865f00365142000c0110cbe) (ReplayFast.packedGroup 5 0x40108587001a15fc00982b900ba003c01b8017003e241c00a8052802f008c01b824b003e0152009c00b0afe161c00b80370026007c02c8371008e070c0de804d007a0a92009c57f0b0e008401b84c1003e125402f80230dbe092c185805703ea009c1a640018052000412d400980120072000c071003a01f40128001000600ac510810b002e127437b804f04223ca40484001804a007403e83c504a601c4241887b0056251c510810b005e1c0c0008f2913220f74009402b803a09641298037007e3b7c018802b0086007c1d9806c804b0964012406186420c5454f400986d6002202fd28d001101767ed800880b70b2c3564057825e0022029c79100110146165871e80970b2c2294049859604da00dc2cb0035010e1f582a0806300c4150404185960c2201fc2b5001100f60048341054100ee165935c806f0a84a66800880575254004402784ca0a82011c2e1001100560a38008800300047dc401380024022008c0011fe90016055807100fa0a840448253010e001400888cb2af6012c009917b1de9004e46583590cee004c13283dd0701004600280ab04a60224150807d00e229fca9d80150046150c008803d026e0ae41ac82bd1dbe098c77a4023802a02ac044807d000a54ec53f808304a60a840388477004600f409b82b906b20af476f914d04c61b9c3708ef5007e534a011c25300060d7c1ac821f151600fc8cd400586d602ac043825301120a8403e83c5002a009c01182e105ce152c0158005005d008e013808700fa11dc171800b004600be5108041005e1e62013c00100fa0f14001802705c20b9c955822900570004810914f1fb233047dc40278006021c03e847705c6002c00b8023a99a093c021863b004d005e015810a802b0f84055401188ae3d04b06400f944201143cc400b80024062003cfef0003002c007802100023a7400e83c500210006000800d001d00060038001010a005c00a840d1fca3d02008c1b50021005e003801700220b2c25f9118802f00ec2068007006e0044165956b0eb245c400a8001001600a4050827b04b602147f2818f00ba005c7738283004500ee003800f04aa0a841418011059612fc01b8011059655ac3ac9171000201f481e909d0047015c179823c802b002c00080a101490046004800b01420042009c8cb23de50ca008c75100030004003c021001d00060008007001e00340114001801e003400382a100020f1417782cb028a2164023803a800f0044006801505c23e7c00a8011001a004c12a801d000e0122009c2e112661232003c5870afe0054084800b000e004c0df81c9038a02640a188ab1f0e1742009c2e106ae)) (q (ReplayFast.packedGroup 2 0x1400e858f00fa54f4025800b0b5e014400182b900660122002c00100120074002807d2a7a012c006805100060ae401c80488013000433b88cb2af60074002800900fa0104030800d8b5e0042004c3c1193a1a040e786030036021c160400180fa007400080030012002c22b8018800301f4004801d0052) (q (ReplayFast.packedGroup 1 0x14000800904b20954974818d20d200742c3858f00fa002c0ae8eb700b6009c2c5400b807601145864009803a00d40004005800200b400e40018002) (ReplayFast.packedGroup 0 0x1400080090252000c83780068013)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32140 : (runProg 6 (evenMask 217) (s32140,get4 s32140 0) p32140).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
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
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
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
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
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
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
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
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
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
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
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
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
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
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4089 := (m.poolC true [11, 38] [16] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4097 := (m.poolC true [11, 42] [16] 0 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4109 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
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
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4381 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4383 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4389 := (m.poolC true [25, 38] [16] 0 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [35, 44] [16] 0 0 (by decide))
  have Z4571 := (m.poolC true [35, 44] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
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
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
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
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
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
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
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
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 20] [46] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6235 := (m.poolC false [18, 20] [46] 0 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6299 := (m.poolC false [20, 24] [46] 0 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6303 := (m.poolC false [20, 27] [46] 0 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [18, 40, 43] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  intro h22 h30 h32 h44 h72 h82 h84 h86 h88 h92 h96 h104 h106 h108 h110 h118
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have good : Claims4 f s32140 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3758,(R (R Z7255 u82 82) u118 118),(R u1 Z3 1)⟩,⟨(R u79 Z753 79),(R Z4804 u72 72),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1912,Z5755,Z1912,Z1912⟩,⟨(R u113 Z2946 113),(R Z6659 u110 110),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u84 Z175 84),(R Z4016 u72 72),(R Z7459 u118 118),(R u84 Z175 84)⟩,⟨(R (R (R u22 Z1102 22) u24 24) u30 30),Z4969,(R (R (R u22 Z1102 22) u24 24) u30 30),(R (R (R u22 Z1102 22) u24 24) u30 30)⟩,⟨Z2121,Z5864,Z2121,Z2121⟩,⟨(R u63 Z3126 63),(R (R Z6818 u30 30) u92 92),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u1 Z421 1),Z4334,(R (R (R Z7726 u30 30) u44 44) u108 108),(R u1 Z421 1)⟩,⟨(R Z1367 u31 31),Z5112,(R Z1367 u31 31),(R Z1367 u31 31)⟩,⟨(R u49 Z2509 49),(R (R Z6151 u44 44) u108 108),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 (R u32 Z3271 32) 63),Z6961,(R u63 (R u32 Z3271 32) 63),(R u63 (R u32 Z3271 32) 63)⟩⟩,⟨⟨(R Z591 u44 44),Z4592,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5549,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2684,Z6428,Z2684,Z2684⟩,⟨Z3540,(R Z7105 u118 118),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3799,(R (R Z7290 u82 82) u118 118),(R u65 Z26 65)⟩,⟨(R u79 Z791 79),(R Z4836 u72 72),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1944,Z5779,Z1944,Z1944⟩,⟨Z2995,(R (R Z6687 u44 44) u108 108),Z2995,Z2995⟩⟩,⟨⟨(R u65 Z237 65),Z4072,(R Z7595 u118 118),(R u65 Z237 65)⟩,⟨(R (R u88 (R (R Z1232 u72 72) u86 86) 88) u96 96),Z4992,(R (R u88 (R (R Z1232 u72 72) u86 86) 88) u96 96),(R (R u88 (R (R Z1232 u72 72) u86 86) 88) u96 96)⟩,⟨Z2215,Z5994,Z2215,Z2215⟩,⟨Z3177,(R Z6846 u118 118),Z3177,Z3177⟩⟩,⟨⟨(R Z482 u42 42),Z4400,(R Z7766 u118 118),(R Z482 u42 42)⟩,⟨(R u32 Z1406 32),Z5157,(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨(R u113 Z2533 113),(R Z6198 u82 82),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3325,(R Z6991 u30 30),Z3325,Z3325⟩⟩,⟨⟨(R u79 Z646 79),Z4638,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1782,Z5575,Z1782,Z1782⟩,⟨(R u113 Z2744 113),(R Z6483 u92 92),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3615,(R Z7150 u118 118),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3860,(R (R Z7365 u44 44) u108 108),(R u1 Z43 1)⟩,⟨(R Z940 u20 20),(R Z4873 u72 72),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u104 Z2006 104),Z5803,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u63 Z3019 63),Z6723,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z291,Z4109,(R Z7646 u92 92),Z291⟩,⟨Z1282,Z5026,Z1282,Z1282⟩,⟨(R Z2342 u110 110),(R Z6036 u82 82),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R (R Z3229 u110 110) u118 118),(R (R Z6896 u44 44) u108 108),(R (R Z3229 u110 110) u118 118),(R (R Z3229 u110 110) u118 118)⟩⟩,⟨⟨Z502,Z4454,(R (R (R Z7835 u44 44) u108 108) u118 118),Z502⟩,⟨Z1492,Z5190,Z1492,Z1492⟩,⟨(R u49 Z2550 49),(R Z6230 u82 82),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3418,(R (R (R Z7027 u44 44) u108 108) u110 110),Z3418,Z3418⟩⟩,⟨⟨Z705,Z4708,Z705,Z705⟩,⟨Z1815,Z5613,Z1815,Z1815⟩,⟨(R u63 Z2820 63),Z6540,(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3649,(R Z7192 u82 82),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z3895 u72 72),(R Z7431 u92 92),(R u65 Z117 65)⟩,⟨Z1049,(R Z4903 u72 72),Z1049,Z1049⟩,⟨(R u104 (R Z2079 u72 72) 104),Z5825,(R u104 (R Z2079 u72 72) 104),(R u104 (R Z2079 u72 72) 104)⟩,⟨Z3086,(R Z6755 u82 82),Z3086,Z3086⟩⟩,⟨⟨(R u79 Z341 79),Z4160,(R (R (R Z7683 u92 92) u110 110) u118 118),(R u79 Z341 79)⟩,⟨Z1320,Z5049,Z1320,Z1320⟩,⟨(R Z2370 u42 42),(R Z6086 u110 110),(R Z2370 u42 42),(R Z2370 u42 42)⟩,⟨(R u127 Z3254 127),(R Z6921 u30 30),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4569,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5479,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2634 113),(R (R Z6330 u44 44) u108 108),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3496,(R Z7045 u82 82),Z3496,Z3496⟩⟩,⟨⟨(R u15 Z732 15),(R Z4739 u72 72),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u104 Z1857 104),Z5668,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R Z2880 u40 40),(R Z6587 u110 110),(R Z2880 u40 40),(R Z2880 u40 40)⟩,⟨Z3688,(R (R (R (R Z7233 u44 44) u82 82) u92 92) u108 108),Z3688,Z3688⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3762,(R (R Z7263 u82 82) u118 118),(R u1 Z7 1)⟩,⟨(R u15 Z759 15),(R Z4813 u72 72),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1922,Z5759,Z1922,Z1922⟩,⟨(R u113 Z2955 113),(R Z6668 u118 118),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u84 Z187 84),(R Z4030 u72 72),(R (R Z7484 u110 110) u118 118),(R u84 Z187 84)⟩,⟨(R (R Z1154 u24 24) u31 31),Z4976,(R (R Z1154 u24 24) u31 31),(R (R Z1154 u24 24) u31 31)⟩,⟨(R u106 Z2172 106),Z5870,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u63 Z3137 63),(R (R Z6825 u92 92) u110 110),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u65 Z440 65),Z4356,(R (R Z7736 u44 44) u108 108),(R u65 Z440 65)⟩,⟨Z1387,Z5122,Z1387,Z1387⟩,⟨(R u49 Z2515 49),(R Z6163 u118 118),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3291 127),(R (R Z6971 u30 30) u92 92),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R Z613 u108 108),Z4604,(R Z613 u108 108),(R Z613 u108 108)⟩,⟨Z1735,Z5554,Z1735,Z1735⟩,⟨Z2690,Z6438,Z2690,Z2690⟩,⟨Z3555,(R (R Z7116 u92 92) u118 118),Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3826,(R Z7296 u30 30),(R u65 Z30 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4848 u72 72),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u104 Z1951 104),Z5784,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨Z3002,(R (R Z6695 u110 110) u118 118),Z3002,Z3002⟩⟩,⟨⟨Z247,Z4086,(R (R (R Z7623 u44 44) u108 108) u110 110),Z247⟩,⟨Z1247,Z5012,Z1247,Z1247⟩,⟨Z2235,(R (R Z6010 u44 44) u108 108),Z2235,Z2235⟩,⟨Z3194,(R Z6861 u118 118),Z3194,Z3194⟩⟩,⟨⟨Z486,Z4408,(R (R (R Z7787 u44 44) u108 108) u110 110),Z486⟩,⟨Z1447,Z5162,Z1447,Z1447⟩,⟨(R u113 Z2537 113),(R Z6210 u82 82),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3352,(R Z6997 u110 110),Z3352,Z3352⟩⟩,⟨⟨(R u79 Z657 79),Z4676,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1789,Z5579,Z1789,Z1789⟩,⟨Z2761,(R Z6495 u30 30),Z2761,Z2761⟩,⟨Z3619,(R (R (R Z7165 u44 44) u108 108) u118 118),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3866,(R Z7386 u118 118),(R u65 Z63 65)⟩,⟨(R u84 Z950 84),(R Z4878 u72 72),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z2029,Z5807,Z2029,Z2029⟩,⟨(R u63 Z3037 63),Z6728,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R (R Z297 u72 72) u86 86),Z4120,(R (R Z7650 u92 92) u118 118),(R (R Z297 u72 72) u86 86)⟩,⟨Z1287,Z5031,Z1287,Z1287⟩,⟨Z2347,Z6044,Z2347,Z2347⟩,⟨(R u63 Z3238 63),(R Z6902 u82 82),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z506,Z4466,(R (R (R Z7845 u44 44) u108 108) u110 110),Z506⟩,⟨Z1496,Z5428,Z1496,Z1496⟩,⟨(R u113 Z2575 113),(R (R Z6275 u44 44) u108 108),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3437,(R Z7031 u110 110),Z3437,Z3437⟩⟩,⟨⟨Z714,Z4716,Z714,Z714⟩,⟨Z1822,Z5620,Z1822,Z1822⟩,⟨(R u127 Z2837 127),(R Z6555 u110 110),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3661,(R (R Z7198 u82 82) u110 110),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z3978 u72 72),(R Z7435 u30 30),(R u65 Z128 65)⟩,⟨Z1069,Z4913,Z1069,Z1069⟩,⟨Z2083,Z5830,Z2083,Z2083⟩,⟨(R Z3094 u44 44),(R Z6763 u82 82),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R Z349 u72 72),Z4174,(R Z7689 u30 30),(R Z349 u72 72)⟩,⟨(R (R Z1335 u82 82) u92 92),Z5053,(R (R Z1335 u82 82) u92 92),(R (R Z1335 u82 82) u92 92)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6095 u118 118),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3258 127),(R Z6930 u118 118),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z557 79),Z4574,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u32 (R (R (R Z1628 u24 24) u30 30) u31 31) 32),Z5505,(R u32 (R (R (R Z1628 u24 24) u30 30) u31 31) 32),(R u32 (R (R (R Z1628 u24 24) u30 30) u31 31) 32)⟩,⟨Z2647,(R Z6335 u110 110),Z2647,Z2647⟩,⟨Z3503,(R (R Z7051 u82 82) u118 118),Z3503,Z3503⟩⟩,⟨⟨(R (R u15 Z741 15) u31 31),(R Z4745 u72 72),(R (R u15 Z741 15) u31 31),(R (R u15 Z741 15) u31 31)⟩,⟨Z1873,Z5675,Z1873,Z1873⟩,⟨(R (R Z2885 u24 24) u40 40),Z6607,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,⟨Z3703,(R (R Z7237 u82 82) u92 92),Z3703,Z3703⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3767,(R (R Z7270 u82 82) u118 118),(R u1 Z18 1)⟩,⟨(R u15 Z763 15),(R Z4820 u72 72),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1930,Z5764,Z1930,Z1930⟩,⟨Z2965,(R (R (R Z6676 u44 44) u108 108) u110 110),Z2965,Z2965⟩⟩,⟨⟨(R u1 Z201 1),(R Z4038 u72 72),(R (R Z7567 u30 30) u92 92),(R u1 Z201 1)⟩,⟨(R u88 Z1159 88),Z4982,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R (R (R u106 Z2185 106) u108 108) u110 110),Z5954,(R (R (R u106 Z2185 106) u108 108) u110 110),(R (R (R u106 Z2185 106) u108 108) u110 110)⟩,⟨(R u127 Z3153 127),(R Z6829 u30 30),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u65 Z449 65),Z4374,(R Z7746 u118 118),(R u65 Z449 65)⟩,⟨(R Z1392 u92 92),Z5148,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u113 Z2525 113),(R Z6174 u82 82),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3296 127),(R Z6979 u92 92),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R (R Z617 u92 92) u108 108),Z4612,(R (R Z617 u92 92) u108 108),(R (R Z617 u92 92) u108 108)⟩,⟨Z1751,Z5558,Z1751,Z1751⟩,⟨Z2694,(R Z6456 u92 92),Z2694,Z2694⟩,⟨Z3572,(R (R Z7132 u44 44) u108 108),Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z35,Z3830,(R (R (R Z7338 u44 44) u92 92) u108 108),Z35⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4864 u72 72),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R (R Z1975 u110 110) u118 118),Z5788,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨Z3006,Z6713,Z3006,Z3006⟩⟩,⟨⟨Z258,Z4092,(R Z7630 u118 118),Z258⟩,⟨Z1260,Z5017,Z1260,Z1260⟩,⟨(R Z2240 u108 108),Z6018,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R Z3203 u30 30),(R (R (R Z6876 u44 44) u108 108) u118 118),(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨(R u106 Z492 106),Z4415,(R Z7794 u118 118),(R u106 Z492 106)⟩,⟨(R (R Z1471 u30 30) u31 31),Z5167,(R (R Z1471 u30 30) u31 31),(R (R Z1471 u30 30) u31 31)⟩,⟨(R u49 Z2542 49),(R (R (R Z6216 u44 44) u82 82) u108 108),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3393,(R (R Z7004 u44 44) u108 108),Z3393,Z3393⟩⟩,⟨⟨Z669,Z4688,Z669,Z669⟩,⟨Z1799,Z5583,Z1799,Z1799⟩,⟨(R u22 Z2769 22),(R Z6512 u30 30),(R u22 Z2769 22),(R u22 Z2769 22)⟩,⟨Z3635,(R Z7173 u82 82),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3877,(R Z7411 u92 92),(R u65 Z70 65)⟩,⟨Z969,(R Z4889 u72 72),Z969,Z969⟩,⟨(R u104 Z2061 104),Z5811,(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u127 Z3051 127),(R Z6736 u92 92),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u15 Z302 15),Z4136,(R (R Z7663 u92 92) u110 110),(R u15 Z302 15)⟩,⟨Z1292,Z5035,Z1292,Z1292⟩,⟨Z2356,Z6066,Z2356,Z2356⟩,⟨(R u63 Z3244 63),(R Z6909 u82 82),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u15 Z518 15),Z4498,(R (R Z7849 u110 110) u118 118),(R u15 Z518 15)⟩,⟨Z1533,Z5464,Z1533,Z1533⟩,⟨(R u49 Z2598 49),Z6299,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3458,(R Z7036 u118 118),Z3458,Z3458⟩⟩,⟨⟨(R Z721 u110 110),Z4726,(R Z721 u110 110),(R Z721 u110 110)⟩,⟨(R (R Z1843 u40 40) u44 44),Z5628,(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨(R u127 Z2847 127),(R Z6564 u118 118),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3668,(R (R Z7215 u82 82) u92 92),Z3668,Z3668⟩⟩⟩,⟨⟨⟨Z141,(R Z3994 u72 72),(R (R Z7442 u30 30) u118 118),Z141⟩,⟨(R Z1074 u86 86),Z4952,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R Z2104 u42 42),Z5834,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R Z3118 u108 108),(R Z6782 u30 30),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z4182,(R (R (R Z7700 u30 30) u44 44) u108 108),(R (R Z376 u24 24) u40 40)⟩,⟨Z1341,Z5092,Z1341,Z1341⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6104 u82 82),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3263 127),Z6937,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z568,Z4579,Z568,Z568⟩,⟨Z1659,Z5518,Z1659,Z1659⟩,⟨Z2664,Z6346,Z2664,Z2664⟩,⟨Z3521,(R (R Z7077 u44 44) u108 108),Z3521,Z3521⟩⟩,⟨⟨(R u79 Z745 79),(R Z4749 u72 72),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1896,Z5679,Z1896,Z1896⟩,⟨Z2912,(R Z6615 u110 110),Z2912,Z2912⟩,⟨Z3722,(R (R (R Z7244 u30 30) u82 82) u110 110),Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3774,(R (R (R (R Z7285 u44 44) u82 82) u108 108) u118 118),(R u65 Z22 65)⟩,⟨(R u15 Z767 15),(R Z4824 u72 72),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1934,Z5774,Z1934,Z1934⟩,⟨(R Z2989 u42 42),(R (R (R Z6682 u44 44) u108 108) u118 118),(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4048 u72 72),(R (R Z7576 u92 92) u118 118),(R u65 Z226 65)⟩,⟨Z1167,Z4987,Z1167,Z1167⟩,⟨(R Z2210 u44 44),Z5971,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u127 Z3164 127),(R (R Z6837 u30 30) u118 118),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z459,Z4386,(R (R (R Z7761 u44 44) u108 108) u118 118),Z459⟩,⟨Z1398,Z5153,Z1398,Z1398⟩,⟨(R u113 Z2529 113),(R Z6184 u82 82),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3318,(R (R (R Z6987 u30 30) u44 44) u108 108),Z3318,Z3318⟩⟩,⟨⟨(R u15 Z630 15),Z4630,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u106 Z1756 106),Z5563,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u49 Z2719 49),(R (R (R Z6474 u44 44) u92 92) u108 108),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3594,(R (R Z7140 u44 44) u108 108),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3847,(R (R Z7351 u30 30) u118 118),(R u1 Z39 1)⟩,⟨(R Z888 u20 20),(R Z4868 u72 72),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R Z1999 u40 40),Z5793,(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R u106 Z3010 106),(R Z6719 u92 92),(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨(R u22 Z263 22),Z4104,(R (R (R Z7641 u30 30) u92 92) u118 118),(R u22 Z263 22)⟩,⟨Z1267,Z5021,Z1267,Z1267⟩,⟨Z2315,Z6030,Z2315,Z2315⟩,⟨(R Z3225 u118 118),(R Z6884 u82 82),(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨(R u106 Z498 106),Z4434,(R (R Z7811 u44 44) u108 108),(R u106 Z498 106)⟩,⟨Z1481,Z5185,Z1481,Z1481⟩,⟨(R u49 Z2546 49),(R Z6222 u82 82),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3399,(R Z7012 u110 110),Z3399,Z3399⟩⟩,⟨⟨(R Z694 u30 30),Z4698,(R Z694 u30 30),(R Z694 u30 30)⟩,⟨Z1810,Z5588,Z1810,Z1810⟩,⟨(R u63 Z2808 63),(R Z6522 u30 30),(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3642,(R (R Z7186 u82 82) u118 118),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3881,(R Z7421 u118 118),(R u1 Z92 1)⟩,⟨(R u88 (R u84 Z1015 84) 88),(R Z4897 u72 72),(R u88 (R u84 Z1015 84) 88),(R u88 (R u84 Z1015 84) 88)⟩,⟨(R u104 Z2068 104),Z5815,(R u104 Z2068 104),(R u104 Z2068 104)⟩,⟨(R u127 Z3062 127),(R Z6749 u82 82),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z314 15),Z4154,(R (R (R (R Z7678 u44 44) u92 92) u108 108) u110 110),(R u15 Z314 15)⟩,⟨Z1302,Z5045,Z1302,Z1302⟩,⟨Z2363,Z6080,Z2363,Z2363⟩,⟨(R u127 Z3250 127),(R Z6914 u82 82),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z539 79),Z4554,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R (R Z1548 u86 86) u96 96),Z5470,(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨(R u113 Z2623 113),Z6314,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3488,(R (R Z7041 u82 82) u92 92),Z3488,Z3488⟩⟩,⟨⟨(R u15 Z727 15),(R Z4733 u72 72),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1848,Z5648,Z1848,Z1848⟩,⟨Z2855,Z6578,Z2855,Z2855⟩,⟨Z3680,(R (R Z7225 u82 82) u118 118),Z3680,Z3680⟩⟩⟩,⟨⟨⟨Z154,(R Z4002 u72 72),Z7450,Z154⟩,⟨(R u22 Z1086 22),Z4961,(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨(R u106 Z2110 106),Z5856,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R (R Z3122 u92 92) u108 108),Z6790,(R (R Z3122 u92 92) u108 108),(R (R Z3122 u92 92) u108 108)⟩⟩,⟨⟨Z406,Z4316,(R (R (R Z7718 u30 30) u44 44) u108 108),Z406⟩,⟨Z1355,Z5105,Z1355,Z1355⟩,⟨(R Z2477 u44 44),Z6139,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u63 Z3267 63),Z6943,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R Z587 u44 44),Z4588,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5542,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2678,Z6412,Z2678,Z2678⟩,⟨Z3531,Z7097,Z3531,Z3531⟩⟩,⟨⟨(R u79 Z749 79),(R Z4759 u72 72),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1901,Z5704,Z1901,Z1901⟩,⟨(R u49 Z2930 49),(R Z6624 u118 118),(R u49 Z2930 49),(R u49 Z2930 49)⟩,⟨Z3742,(R Z7248 u82 82),Z3742,Z3742⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3759,(R Z7256 u82 82),(R u1 Z4 1)⟩,⟨(R u79 Z755 79),(R Z4808 u72 72),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1918,Z5756,Z1918,Z1918⟩,⟨(R u113 Z2947 113),Z6663,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u84 Z177 84),(R Z4018 u72 72),(R (R Z7480 u44 44) u108 108),(R u84 Z177 84)⟩,⟨Z1129,Z4970,Z1129,Z1129⟩,⟨Z2135,Z5865,Z2135,Z2135⟩,⟨(R u63 Z3127 63),(R Z6819 u92 92),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u1 Z426 1),Z4336,(R (R (R Z7728 u30 30) u110 110) u118 118),(R u1 Z426 1)⟩,⟨Z1381,Z5113,Z1381,Z1381⟩,⟨(R u49 Z2510 49),(R (R Z6152 u44 44) u108 108),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3272 63),Z6962,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z593,Z4598,Z593,Z593⟩,⟨Z1712,Z5550,Z1712,Z1712⟩,⟨Z2687,(R (R Z6430 u44 44) u108 108),Z2687,Z2687⟩,⟨Z3542,(R (R Z7107 u30 30) u92 92),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3800,(R (R Z7292 u82 82) u118 118),(R u65 Z27 65)⟩,⟨(R (R Z810 u72 72) u96 96),(R Z4837 u72 72),(R (R Z810 u72 72) u96 96),(R (R Z810 u72 72) u96 96)⟩,⟨(R Z1947 u40 40),Z5780,(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R u106 Z2997 106),(R (R Z6688 u44 44) u108 108),(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R u65 Z238 65),Z4081,(R (R Z7600 u44 44) u108 108),(R u65 Z238 65)⟩,⟨Z1235,Z4994,Z1235,Z1235⟩,⟨Z2229,Z5995,Z2229,Z2229⟩,⟨Z3182,(R (R Z6851 u44 44) u108 108),Z3182,Z3182⟩⟩,⟨⟨(R Z483 u42 42),Z4402,(R (R Z7771 u44 44) u108 108),(R Z483 u42 42)⟩,⟨(R u32 Z1407 32),Z5159,(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨(R u113 Z2534 113),(R Z6202 u82 82),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3326,Z6992,Z3326,Z3326⟩⟩,⟨⟨(R u79 Z647 79),Z4644,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1786,Z5576,Z1786,Z1786⟩,⟨(R u113 Z2745 113),(R (R Z6486 u92 92) u118 118),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3616,(R (R Z7158 u44 44) u108 108),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3861,(R Z7368 u118 118),(R u1 Z44 1)⟩,⟨(R Z941 u20 20),(R Z4874 u72 72),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u104 Z2007 104),Z5804,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u63 Z3024 63),Z6725,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R (R Z294 u72 72) u86 86),Z4112,(R (R (R Z7647 u44 44) u92 92) u108 108),(R (R Z294 u72 72) u86 86)⟩,⟨Z1283,Z5027,Z1283,Z1283⟩,⟨(R Z2343 u110 110),Z6038,(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨(R u63 Z3232 63),Z6898,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u106 Z503 106),Z4456,(R (R Z7836 u44 44) u108 108),(R u106 Z503 106)⟩,⟨Z1493,Z5192,Z1493,Z1493⟩,⟨(R u49 Z2551 49),(R Z6232 u82 82),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3420,(R (R Z7028 u44 44) u108 108),Z3420,Z3420⟩⟩,⟨⟨Z708,Z4710,Z708,Z708⟩,⟨Z1817,Z5614,Z1817,Z1817⟩,⟨(R u63 Z2823 63),(R (R Z6550 u44 44) u108 108),(R u63 Z2823 63),(R u63 Z2823 63)⟩,⟨Z3651,(R Z7193 u82 82),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3959,(R (R Z7432 u92 92) u118 118),(R u65 Z118 65)⟩,⟨Z1063,Z4907,Z1063,Z1063⟩,⟨(R u104 (R Z2080 u72 72) 104),Z5826,(R u104 (R Z2080 u72 72) 104),(R u104 (R Z2080 u72 72) 104)⟩,⟨Z3089,(R (R (R Z6759 u44 44) u82 82) u108 108),Z3089,Z3089⟩⟩,⟨⟨(R u79 Z343 79),Z4168,(R (R Z7685 u92 92) u118 118),(R u79 Z343 79)⟩,⟨Z1321,Z5050,Z1321,Z1321⟩,⟨Z2401,(R Z6087 u110 110),Z2401,Z2401⟩,⟨(R u127 Z3255 127),Z6922,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4571,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5484,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2635 113),(R (R Z6331 u44 44) u108 108),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3498,(R (R (R Z7048 u44 44) u82 82) u108 108),Z3498,Z3498⟩⟩,⟨⟨(R u15 Z735 15),(R Z4741 u72 72),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u104 Z1863 104),Z5669,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R (R Z2882 u24 24) u40 40),Z6590,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,⟨Z3697,(R (R (R Z7234 u82 82) u92 92) u110 110),Z3697,Z3697⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3763,(R Z7264 u82 82),(R u1 Z9 1)⟩,⟨(R u15 Z760 15),(R Z4816 u72 72),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1923,Z5760,Z1923,Z1923⟩,⟨(R u113 Z2956 113),Z6672,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R Z189 u72 72),(R Z4032 u72 72),(R Z7486 u118 118),(R Z189 u72 72)⟩,⟨(R Z1155 u31 31),Z4977,(R Z1155 u31 31),(R Z1155 u31 31)⟩,⟨(R u106 Z2182 106),Z5871,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u63 Z3140 63),(R Z6826 u92 92),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u65 Z441 65),Z4364,(R Z7739 u118 118),(R u65 Z441 65)⟩,⟨(R Z1388 u92 92),Z5123,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u49 Z2518 49),(R Z6164 u118 118),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3292 127),(R Z6972 u92 92),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R (R Z614 u92 92) u108 108),Z4606,(R (R Z614 u92 92) u108 108),(R (R Z614 u92 92) u108 108)⟩,⟨(R Z1736 u42 42),Z5555,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u84 Z2691 84),(R Z6442 u118 118),(R u84 Z2691 84),(R u84 Z2691 84)⟩,⟨Z3559,(R (R (R Z7123 u30 30) u44 44) u108 108),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3827,(R (R Z7302 u44 44) u108 108),(R u65 Z31 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4859 u72 72),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u104 Z1954 104),Z5785,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u106 Z3003 106),(R Z6702 u118 118),(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨Z249,Z4088,(R (R Z7624 u44 44) u108 108),Z249⟩,⟨Z1254,Z5013,Z1254,Z1254⟩,⟨(R Z2236 u108 108),(R (R Z6011 u44 44) u108 108),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R Z3199 u30 30),(R (R Z6869 u44 44) u108 108),(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨Z488,Z4410,(R (R Z7788 u44 44) u108 108),Z488⟩,⟨(R (R Z1468 u30 30) u31 31),Z5163,(R (R Z1468 u30 30) u31 31),(R (R Z1468 u30 30) u31 31)⟩,⟨(R u113 Z2538 113),(R Z6212 u82 82),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3357,Z6998,Z3357,Z3357⟩⟩,⟨⟨(R u79 Z658 79),Z4678,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1791,Z5580,Z1791,Z1791⟩,⟨Z2764,(R Z6498 u30 30),Z2764,Z2764⟩,⟨Z3620,(R (R Z7166 u44 44) u108 108),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3868,(R (R (R Z7388 u44 44) u108 108) u110 110),(R u65 Z65 65)⟩,⟨(R u84 Z951 84),(R Z4879 u72 72),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨(R u104 Z2057 104),Z5808,(R u104 Z2057 104),(R u104 Z2057 104)⟩,⟨(R u127 Z3045 127),(R Z6729 u118 118),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R Z298 u86 86),Z4130,(R (R (R Z7655 u44 44) u92 92) u108 108),(R Z298 u86 86)⟩,⟨Z1288,Z5032,Z1288,Z1288⟩,⟨Z2350,Z6050,Z2350,Z2350⟩,⟨(R u63 Z3239 63),(R (R Z6905 u82 82) u92 92),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z512,Z4468,(R (R (R Z7846 u44 44) u108 108) u118 118),Z512⟩,⟨Z1497,Z5429,Z1497,Z1497⟩,⟨(R (R Z2593 u82 82) u118 118),(R (R Z6276 u44 44) u108 108),(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,⟨Z3452,(R (R Z7032 u110 110) u118 118),Z3452,Z3452⟩⟩,⟨⟨Z718,Z4718,Z718,Z718⟩,⟨Z1828,Z5621,Z1828,Z1828⟩,⟨(R u127 Z2840 127),Z6558,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3663,(R Z7199 u82 82),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z3980 u72 72),(R (R (R Z7439 u30 30) u44 44) u108 108),(R u65 Z129 65)⟩,⟨(R Z1070 u86 86),Z4916,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2095,Z5831,Z2095,Z2095⟩,⟨(R Z3096 u44 44),(R (R Z6774 u44 44) u108 108),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨Z354,Z4176,(R (R (R Z7692 u30 30) u44 44) u108 108),Z354⟩,⟨(R (R Z1336 u82 82) u92 92),Z5054,(R (R Z1336 u82 82) u92 92),(R (R Z1336 u82 82) u92 92)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6096 u118 118),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3259 127),Z6933,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z562,Z4575,Z562,Z562⟩,⟨(R u32 (R (R Z1629 u30 30) u31 31) 32),Z5511,(R u32 (R (R Z1629 u30 30) u31 31) 32),(R u32 (R (R Z1629 u30 30) u31 31) 32)⟩,⟨Z2652,Z6338,Z2652,Z2652⟩,⟨Z3505,(R Z7064 u110 110),Z3505,Z3505⟩⟩,⟨⟨(R u79 Z742 79),(R Z4746 u72 72),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1892,Z5676,Z1892,Z1892⟩,⟨(R u104 (R u88 Z2895 88) 104),(R (R Z6610 u44 44) u108 108),(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩,⟨Z3706,(R (R Z7238 u30 30) u82 82),Z3706,Z3706⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3769,(R (R (R Z7278 u44 44) u82 82) u108 108),(R u65 Z19 65)⟩,⟨(R u32 (R u15 Z764 15) 32),(R Z4821 u72 72),(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨Z1931,Z5765,Z1931,Z1931⟩,⟨Z2966,(R (R Z6678 u44 44) u108 108),Z2966,Z2966⟩⟩,⟨⟨(R u1 Z213 1),(R Z4042 u72 72),(R Z7568 u92 92),(R u1 Z213 1)⟩,⟨(R u88 Z1161 88),Z4983,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R (R u106 Z2187 106) u110 110),Z5959,(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,⟨(R u127 Z3154 127),(R Z6830 u30 30),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u65 Z450 65),Z4381,(R (R Z7754 u44 44) u108 108),(R u65 Z450 65)⟩,⟨Z1393,Z5149,Z1393,Z1393⟩,⟨(R u113 Z2526 113),(R Z6175 u82 82),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3298 127),(R (R Z6980 u92 92) u118 118),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨Z618,Z4614,Z618,Z618⟩,⟨(R u106 Z1752 106),Z5560,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2700,(R Z6463 u92 92),Z2700,Z2700⟩,⟨Z3575,(R Z7133 u110 110),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3831,(R (R Z7341 u92 92) u118 118),(R u1 Z36 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4865 u72 72),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1977,Z5790,Z1977,Z1977⟩,⟨(R u106 Z3007 106),(R Z6714 u82 82),(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨(R u22 Z259 22),Z4097,(R (R Z7633 u30 30) u92 92),(R u22 Z259 22)⟩,⟨Z1262,Z5018,Z1262,Z1262⟩,⟨Z2241,Z6019,Z2241,Z2241⟩,⟨Z3210,(R (R Z6877 u44 44) u108 108),Z3210,Z3210⟩⟩,⟨⟨(R u106 Z495 106),Z4418,(R (R (R Z7808 u44 44) u108 108) u110 110),(R u106 Z495 106)⟩,⟨Z1478,Z5168,Z1478,Z1478⟩,⟨(R u49 Z2543 49),(R (R Z6218 u82 82) u110 110),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3394,Z7006,Z3394,Z3394⟩⟩,⟨⟨Z671,Z4692,Z671,Z671⟩,⟨Z1800,Z5584,Z1800,Z1800⟩,⟨(R u22 Z2773 22),(R (R (R Z6515 u30 30) u44 44) u108 108),(R u22 Z2773 22),(R u22 Z2773 22)⟩,⟨Z3637,(R (R Z7177 u30 30) u82 82),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3878,(R Z7412 u30 30),(R Z87 u82 82)⟩,⟨(R u88 (R u84 Z1002 84) 88),(R Z4890 u72 72),(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨(R u104 Z2062 104),Z5812,(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R u127 Z3056 127),Z6738,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z305 15),Z4142,(R (R Z7665 u92 92) u118 118),(R u15 Z305 15)⟩,⟨Z1296,Z5042,Z1296,Z1296⟩,⟨Z2357,Z6070,Z2357,Z2357⟩,⟨(R u63 (R Z3247 u31 31) 63),(R Z6911 u82 82),(R u63 (R Z3247 u31 31) 63),(R u63 (R Z3247 u31 31) 63)⟩⟩,⟨⟨(R u15 Z519 15),Z4500,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1536,Z5465,Z1536,Z1536⟩,⟨(R u49 Z2610 49),(R Z6302 u92 92),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3460,(R Z7037 u82 82),Z3460,Z3460⟩⟩,⟨⟨(R Z722 u110 110),Z4728,(R Z722 u110 110),(R Z722 u110 110)⟩,⟨(R (R Z1844 u40 40) u44 44),Z5630,(R (R Z1844 u40 40) u44 44),(R (R Z1844 u40 40) u44 44)⟩,⟨(R u127 Z2849 127),Z6566,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3670,(R (R Z7216 u30 30) u82 82),Z3670,Z3670⟩⟩⟩,⟨⟨⟨Z146,(R Z3996 u72 72),(R Z7443 u30 30),Z146⟩,⟨Z1075,Z4953,Z1075,Z1075⟩,⟨(R Z2105 u42 42),Z5835,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R Z3119 u92 92),Z6783,(R Z3119 u92 92),(R Z3119 u92 92)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4184,(R Z7702 u30 30),(R (R Z377 u24 24) u40 40)⟩,⟨Z1343,Z5093,Z1343,Z1343⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6110,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3264,Z6938,Z3264,Z3264⟩⟩,⟨⟨Z577,Z4580,Z577,Z577⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5519,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2669 u20 20),(R Z6402 u92 92),(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3525,Z7079,Z3525,Z3525⟩⟩,⟨⟨(R u79 Z746 79),(R Z4750 u72 72),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1897,Z5683,Z1897,Z1897⟩,⟨(R u49 Z2920 49),Z6618,(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3733,(R (R Z7245 u30 30) u82 82),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3793,(R (R (R Z7286 u44 44) u82 82) u108 108),(R u65 Z23 65)⟩,⟨(R u32 (R u15 Z768 15) 32),(R Z4825 u72 72),(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨Z1941,Z5775,Z1941,Z1941⟩,⟨(R Z2990 u42 42),(R (R (R Z6683 u44 44) u108 108) u118 118),(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R u65 Z227 65),Z4052,(R Z7587 u30 30),(R u65 Z227 65)⟩,⟨Z1168,Z4988,Z1168,Z1168⟩,⟨(R Z2211 u44 44),Z5978,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u127 Z3165 127),Z6840,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z460,Z4388,(R (R Z7762 u44 44) u108 108),Z460⟩,⟨(R u32 Z1400 32),Z5154,(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨(R u113 Z2530 113),(R (R Z6186 u82 82) u92 92),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3319,(R (R Z6988 u30 30) u110 110),Z3319,Z3319⟩⟩,⟨⟨(R u15 Z631 15),Z4632,(R u15 Z631 15),(R u15 Z631 15)⟩,⟨Z1761,Z5564,Z1761,Z1761⟩,⟨(R u113 Z2738 113),(R (R (R Z6475 u44 44) u92 92) u108 108),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3595,(R Z7143 u118 118),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3848,Z7354,(R u1 Z40 1)⟩,⟨Z917,(R Z4870 u72 72),Z917,Z917⟩,⟨(R Z2001 u40 40),Z5794,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u106 Z3011 106),(R Z6720 u30 30),(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨(R u22 Z264 22),Z4105,(R (R Z7642 u30 30) u92 92),(R u22 Z264 22)⟩,⟨Z1268,Z5023,Z1268,Z1268⟩,⟨Z2318,Z6032,Z2318,Z2318⟩,⟨(R Z3226 u110 110),Z6886,(R Z3226 u110 110),(R Z3226 u110 110)⟩⟩,⟨⟨Z499,Z4440,(R (R Z7813 u110 110) u118 118),Z499⟩,⟨Z1482,Z5186,Z1482,Z1482⟩,⟨(R u49 Z2547 49),(R Z6223 u82 82),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3412,Z7013,Z3412,Z3412⟩⟩,⟨⟨(R Z695 u30 30),Z4700,(R Z695 u30 30),(R Z695 u30 30)⟩,⟨Z1812,Z5589,Z1812,Z1812⟩,⟨(R u63 Z2811 63),(R (R Z6526 u30 30) u118 118),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3644,(R Z7189 u82 82),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3882,(R (R Z7423 u30 30) u92 92),(R u1 Z104 1)⟩,⟨(R (R u84 (R Z1020 u82 82) 84) u92 92),(R Z4899 u72 72),(R (R u84 (R Z1020 u82 82) 84) u92 92),(R (R u84 (R Z1020 u82 82) 84) u92 92)⟩,⟨(R u104 Z2070 104),Z5816,(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨(R u127 Z3063 127),(R (R Z6752 u82 82) u92 92),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z317 15),Z4155,(R (R (R Z7679 u44 44) u92 92) u108 108),(R u15 Z317 15)⟩,⟨Z1303,Z5046,Z1303,Z1303⟩,⟨Z2364,(R (R Z6082 u44 44) u108 108),Z2364,Z2364⟩,⟨(R u127 Z3251 127),(R (R Z6915 u82 82) u118 118),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z543 79),Z4558,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R Z1549 u96 96),Z5471,(R Z1549 u96 96),(R Z1549 u96 96)⟩,⟨(R u113 Z2624 113),Z6318,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3489,(R (R Z7042 u30 30) u82 82),Z3489,Z3489⟩⟩,⟨⟨(R u15 Z728 15),(R Z4736 u72 72),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u104 Z1850 104),Z5649,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨Z2859,(R (R Z6582 u44 44) u108 108),Z2859,Z2859⟩,⟨Z3683,(R (R (R Z7227 u30 30) u82 82) u92 92),Z3683,Z3683⟩⟩⟩,⟨⟨⟨Z159,(R Z4010 u72 72),(R Z7451 u118 118),Z159⟩,⟨(R u22 Z1095 22),Z4962,(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨(R u106 Z2112 106),Z5857,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R (R Z3123 u92 92) u108 108),(R Z6791 u118 118),(R (R Z3123 u92 92) u108 108),(R (R Z3123 u92 92) u108 108)⟩⟩,⟨⟨(R u1 Z414 1),Z4320,(R (R (R (R Z7723 u30 30) u44 44) u108 108) u110 110),(R u1 Z414 1)⟩,⟨Z1361,Z5106,Z1361,Z1361⟩,⟨(R Z2478 u40 40),Z6140,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u63 (R u32 Z3268 32) 63),(R Z6944 u118 118),(R u63 (R u32 Z3268 32) 63),(R u63 (R u32 Z3268 32) 63)⟩⟩,⟨⟨(R Z588 u44 44),Z4589,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5543,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2681,Z6414,Z2681,Z2681⟩,⟨Z3533,Z7098,Z3533,Z3533⟩⟩,⟨⟨(R u79 Z750 79),(R Z4764 u72 72),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1905,Z5705,Z1905,Z1905⟩,⟨(R u49 Z2932 49),(R (R Z6654 u44 44) u108 108),(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3745,(R Z7249 u82 82),Z3745,Z3745⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3760,(R (R (R Z7260 u44 44) u82 82) u108 108),(R u1 Z5 1)⟩,⟨(R u79 Z757 79),(R Z4809 u72 72),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1919,Z5757,Z1919,Z1919⟩,⟨(R u113 Z2952 113),(R Z6666 u118 118),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u84 Z181 84),(R Z4026 u72 72),(R (R (R Z7481 u44 44) u108 108) u118 118),(R u84 Z181 84)⟩,⟨(R (R Z1150 u24 24) u31 31),Z4971,(R (R Z1150 u24 24) u31 31),(R (R Z1150 u24 24) u31 31)⟩,⟨(R u106 Z2170 106),Z5868,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u63 Z3128 63),(R Z6820 u92 92),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u65 Z434 65),Z4340,(R (R Z7730 u30 30) u118 118),(R u65 Z434 65)⟩,⟨Z1382,Z5117,Z1382,Z1382⟩,⟨(R u49 Z2511 49),(R Z6155 u110 110),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 (R u32 Z3273 32) 63),(R (R Z6966 u44 44) u108 108),(R u63 (R u32 Z3273 32) 63),(R u63 (R u32 Z3273 32) 63)⟩⟩,⟨⟨Z602,Z4600,Z602,Z602⟩,⟨(R Z1733 u42 42),Z5551,(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u84 Z2688 84),(R (R Z6431 u44 44) u108 108),(R u84 Z2688 84),(R u84 Z2688 84)⟩,⟨Z3543,(R (R (R Z7113 u44 44) u92 92) u108 108),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3813,Z7294,(R u65 Z28 65)⟩,⟨Z811,(R Z4839 u72 72),Z811,Z811⟩,⟨(R Z1948 u40 40),Z5782,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2998,(R Z6690 u110 110),Z2998,Z2998⟩⟩,⟨⟨(R u65 Z239 65),Z4083,(R (R Z7607 u44 44) u108 108),(R u65 Z239 65)⟩,⟨Z1236,Z4998,Z1236,Z1236⟩,⟨Z2230,Z5998,Z2230,Z2230⟩,⟨Z3183,(R Z6854 u118 118),Z3183,Z3183⟩⟩,⟨⟨(R Z484 u42 42),Z4404,(R Z7774 u118 118),(R Z484 u42 42)⟩,⟨Z1410,Z5160,Z1410,Z1410⟩,⟨(R u113 Z2535 113),(R Z6203 u82 82),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3328,Z6993,Z3328,Z3328⟩⟩,⟨⟨(R u79 Z648 79),Z4646,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1787,Z5577,Z1787,Z1787⟩,⟨(R Z2750 u118 118),(R Z6492 u92 92),(R Z2750 u118 118),(R Z2750 u118 118)⟩,⟨Z3617,(R (R (R Z7163 u44 44) u108 108) u110 110),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3863,(R Z7375 u118 118),(R u1 Z45 1)⟩,⟨(R u84 Z948 84),(R Z4875 u72 72),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u104 Z2009 104),Z5805,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u63 Z3025 63),(R (R Z6726 u44 44) u108 108),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R Z295 u72 72),Z4116,(R (R Z7648 u92 92) u110 110),(R Z295 u72 72)⟩,⟨Z1285,Z5028,Z1285,Z1285⟩,⟨(R Z2344 u110 110),Z6042,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R u63 Z3234 63),(R Z6899 u118 118),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u106 Z504 106),Z4460,(R (R (R Z7843 u44 44) u108 108) u110 110),(R u106 Z504 106)⟩,⟨Z1494,Z5418,Z1494,Z1494⟩,⟨(R u113 Z2569 113),Z6234,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3432,(R (R (R Z7029 u44 44) u108 108) u118 118),Z3432,Z3432⟩⟩,⟨⟨Z709,Z4712,Z709,Z709⟩,⟨Z1818,Z5615,Z1818,Z1818⟩,⟨(R u63 Z2826 63),(R (R Z6551 u44 44) u108 108),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3654,(R Z7194 u82 82),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z3974 u72 72),(R Z7433 u92 92),(R u65 Z126 65)⟩,⟨Z1064,Z4908,Z1064,Z1064⟩,⟨(R u104 (R Z2081 u72 72) 104),Z5828,(R u104 (R Z2081 u72 72) 104),(R u104 (R Z2081 u72 72) 104)⟩,⟨(R Z3092 u44 44),(R Z6761 u82 82),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u79 Z344 79),Z4170,(R (R Z7687 u92 92) u118 118),(R u79 Z344 79)⟩,⟨Z1324,Z5051,Z1324,Z1324⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6090,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3256 127),Z6923,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4572,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5499,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2636 113),(R (R Z6332 u44 44) u108 108),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3500,(R (R Z7049 u82 82) u110 110),Z3500,Z3500⟩⟩,⟨⟨(R u15 Z737 15),(R Z4742 u72 72),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R Z1868 u108 108),Z5670,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z6594 u118 118),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,⟨Z3699,(R (R Z7235 u82 82) u92 92),Z3699,Z3699⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3764,(R (R (R Z7267 u44 44) u82 82) u108 108),(R u1 Z12 1)⟩,⟨(R u32 (R u15 Z761 15) 32),(R Z4817 u72 72),(R u32 (R u15 Z761 15) 32),(R u32 (R u15 Z761 15) 32)⟩,⟨Z1924,Z5762,Z1924,Z1924⟩,⟨(R u113 Z2958 113),(R (R (R Z6674 u44 44) u108 108) u110 110),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z194,(R Z4034 u72 72),Z7487,Z194⟩,⟨(R u88 Z1156 88),Z4978,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R (R (R u106 Z2183 106) u108 108) u110 110),Z5872,(R (R (R u106 Z2183 106) u108 108) u110 110),(R (R (R u106 Z2183 106) u108 108) u110 110)⟩,⟨(R u127 Z3151 127),(R (R Z6827 u92 92) u118 118),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u65 Z446 65),Z4368,(R (R Z7743 u44 44) u108 108),(R u65 Z446 65)⟩,⟨(R Z1389 u92 92),Z5125,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u49 Z2522 49),Z6168,(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨(R u127 Z3293 127),(R Z6973 u92 92),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R (R Z615 u92 92) u108 108),Z4608,(R (R Z615 u92 92) u108 108),(R (R Z615 u92 92) u108 108)⟩,⟨(R Z1737 u42 42),Z5556,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u84 Z2692 84),Z6448,(R u84 Z2692 84),(R u84 Z2692 84)⟩,⟨Z3560,(R Z7127 u30 30),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3828,(R Z7305 u118 118),(R u65 Z32 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4860 u72 72),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1957,Z5786,Z1957,Z1957⟩,⟨Z3004,Z6706,Z3004,Z3004⟩⟩,⟨⟨(R u22 Z250 22),Z4089,(R (R (R Z7625 u44 44) u108 108) u118 118),(R u22 Z250 22)⟩,⟨Z1256,Z5015,Z1256,Z1256⟩,⟨(R Z2237 u108 108),(R (R Z6012 u44 44) u108 108),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R Z3200 u30 30),(R (R (R Z6874 u44 44) u108 108) u110 110),(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨(R u106 Z489 106),Z4412,(R (R (R Z7789 u44 44) u108 108) u118 118),(R u106 Z489 106)⟩,⟨(R (R Z1469 u30 30) u31 31),Z5164,(R (R Z1469 u30 30) u31 31),(R (R Z1469 u30 30) u31 31)⟩,⟨(R u113 Z2540 113),(R (R (R Z6214 u44 44) u82 82) u108 108),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3359,(R Z6999 u118 118),Z3359,Z3359⟩⟩,⟨⟨(R u79 Z659 79),Z4680,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1796,Z5581,Z1796,Z1796⟩,⟨Z2767,(R Z6504 u30 30),Z2767,Z2767⟩,⟨Z3632,(R (R Z7168 u110 110) u118 118),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3874,(R (R Z7389 u44 44) u108 108),(R u65 Z66 65)⟩,⟨(R u84 Z952 84),(R Z4881 u72 72),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u104 Z2058 104),Z5809,(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨(R u127 Z3049 127),Z6730,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R (R Z299 u72 72) u86 86),Z4132,(R Z7657 u92 92),(R (R Z299 u72 72) u86 86)⟩,⟨Z1290,Z5033,Z1290,Z1290⟩,⟨Z2351,Z6052,Z2351,Z2351⟩,⟨(R u63 Z3241 63),(R Z6907 u82 82),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z513 15),Z4476,(R (R Z7847 u44 44) u108 108),(R u15 Z513 15)⟩,⟨Z1499,Z5433,Z1499,Z1499⟩,⟨Z2594,(R Z6286 u118 118),Z2594,Z2594⟩,⟨Z3455,(R Z7034 u118 118),Z3455,Z3455⟩⟩,⟨⟨(R Z719 u110 110),Z4720,(R Z719 u110 110),(R Z719 u110 110)⟩,⟨Z1834,Z5622,Z1834,Z1834⟩,⟨(R u127 Z2841 127),(R Z6562 u118 118),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3665,(R (R Z7200 u82 82) u118 118),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z3990 u72 72),(R (R Z7440 u30 30) u110 110),(R u65 Z130 65)⟩,⟨(R Z1071 u86 86),Z4918,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2099,Z5832,Z2099,Z2099⟩,⟨Z3099,(R Z6777 u118 118),Z3099,Z3099⟩⟩,⟨⟨(R Z374 u24 24),Z4178,(R Z7694 u30 30),(R Z374 u24 24)⟩,⟨(R (R Z1338 u82 82) u92 92),Z5055,(R (R Z1338 u82 82) u92 92),(R (R Z1338 u82 82) u92 92)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6102 u82 82),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3260 127),(R Z6934 u92 92),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z565,Z4576,Z565,Z565⟩,⟨(R u32 (R (R (R Z1630 u24 24) u30 30) u31 31) 32),Z5512,(R u32 (R (R (R Z1630 u24 24) u30 30) u31 31) 32),(R u32 (R (R (R Z1630 u24 24) u30 30) u31 31) 32)⟩,⟨Z2655,(R Z6342 u118 118),Z2655,Z2655⟩,⟨Z3506,(R Z7066 u118 118),Z3506,Z3506⟩⟩,⟨⟨(R u79 Z743 79),(R Z4747 u72 72),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1893,Z5677,Z1893,Z1893⟩,⟨(R u104 (R u88 Z2904 88) 104),(R (R Z6611 u44 44) u108 108),(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩,⟨Z3716,(R (R Z7240 u30 30) u82 82),Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3771,(R (R (R (R Z7283 u44 44) u82 82) u108 108) u110 110),(R u65 Z20 65)⟩,⟨(R u15 Z765 15),(R Z4822 u72 72),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1932,Z5766,Z1932,Z1932⟩,⟨Z2978,(R (R Z6679 u44 44) u108 108),Z2978,Z2978⟩⟩,⟨⟨(R u65 Z221 65),(R Z4044 u72 72),(R (R (R Z7573 u44 44) u92 92) u108 108),(R u65 Z221 65)⟩,⟨(R u88 Z1162 88),Z4985,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R (R (R u106 Z2188 106) u108 108) u110 110),(R Z5962 u82 82),(R (R (R u106 Z2188 106) u108 108) u110 110),(R (R (R u106 Z2188 106) u108 108) u110 110)⟩,⟨(R u127 Z3162 127),(R (R (R Z6834 u30 30) u44 44) u108 108),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u65 Z452 65),Z4383,(R (R (R Z7759 u44 44) u108 108) u110 110),(R u65 Z452 65)⟩,⟨(R u32 Z1395 32),Z5151,(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R u113 Z2527 113),(R Z6176 u82 82),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R Z3316 u96 96),(R Z6982 u30 30),(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩,⟨⟨(R u15 Z621 15),Z4618,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u106 Z1753 106),Z5561,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u49 Z2706 49),(R Z6464 u92 92),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3589,Z7134,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3832,(R Z7344 u30 30),(R u1 Z37 1)⟩,⟨(R u22 Z881 22),(R Z4866 u72 72),(R u22 Z881 22),(R u22 Z881 22)⟩,⟨Z1989,Z5791,Z1989,Z1989⟩,⟨(R u106 Z3008 106),Z6715,(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u22 Z261 22),Z4098,(R (R (R (R Z7638 u30 30) u44 44) u92 92) u108 108),(R u22 Z261 22)⟩,⟨Z1264,Z5019,Z1264,Z1264⟩,⟨Z2300,(R Z6022 u118 118),Z2300,Z2300⟩,⟨Z3216,(R (R Z6879 u110 110) u118 118),Z3216,Z3216⟩⟩,⟨⟨Z496,Z4420,(R (R Z7809 u44 44) u108 108),Z496⟩,⟨Z1479,Z5178,Z1479,Z1479⟩,⟨(R u49 Z2544 49),(R (R Z6219 u82 82) u110 110),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3395,(R Z7007 u118 118),Z3395,Z3395⟩⟩,⟨⟨Z689,Z4694,Z689,Z689⟩,⟨Z1808,Z5585,Z1808,Z1808⟩,⟨Z2774,(R (R (R Z6516 u30 30) u44 44) u108 108),Z2774,Z2774⟩,⟨Z3639,(R Z7178 u82 82),Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z88,Z3879,Z7413,Z88⟩,⟨(R u88 (R u84 Z1003 84) 88),(R Z4892 u72 72),(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨(R u104 Z2064 104),Z5813,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u127 Z3057 127),(R (R Z6743 u44 44) u108 108),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z308 15),Z4152,(R (R (R Z7673 u44 44) u92 92) u108 108),(R u15 Z308 15)⟩,⟨Z1297,Z5043,Z1297,Z1297⟩,⟨Z2358,Z6072,Z2358,Z2358⟩,⟨(R u127 Z3248 127),(R (R (R Z6912 u44 44) u82 82) u108 108),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z525 15),Z4502,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1545,Z5468,Z1545,Z1545⟩,⟨(R u113 Z2621 113),(R Z6303 u92 92),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3464,(R Z7038 u82 82),Z3464,Z3464⟩⟩,⟨⟨(R Z723 u110 110),Z4730,(R Z723 u110 110),(R Z723 u110 110)⟩,⟨(R u104 Z1845 104),Z5640,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u127 Z2850 127),Z6568,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3672,(R (R (R Z7222 u44 44) u82 82) u108 108),Z3672,Z3672⟩⟩⟩,⟨⟨⟨Z148,(R Z3998 u72 72),Z7444,Z148⟩,⟨(R u22 Z1082 22),Z4956,(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨(R Z2107 u42 42),Z5837,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R (R Z3120 u92 92) u108 108),Z6784,(R (R Z3120 u92 92) u108 108),(R (R Z3120 u92 92) u108 108)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4186,(R (R (R Z7707 u30 30) u44 44) u108 108),(R (R Z378 u24 24) u40 40)⟩,⟨Z1344,Z5097,Z1344,Z1344⟩,⟨Z2454,Z6120,Z2454,Z2454⟩,⟨(R u63 Z3265 63),(R (R Z6941 u44 44) u108 108),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z579,Z4584,Z579,Z579⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5520,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2670 u20 20),(R Z6404 u92 92),(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3527,(R Z7080 u118 118),Z3527,Z3527⟩⟩,⟨⟨(R u79 Z747 79),(R Z4754 u72 72),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1899,Z5685,Z1899,Z1899⟩,⟨(R u49 Z2921 49),(R Z6622 u118 118),(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3735,(R (R (R Z7246 u30 30) u82 82) u118 118),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3794,(R (R Z7287 u82 82) u110 110),(R u65 Z24 65)⟩,⟨(R u79 Z785 79),(R Z4828 u72 72),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1942,Z5776,Z1942,Z1942⟩,⟨Z2992,(R (R (R Z6684 u44 44) u108 108) u118 118),Z2992,Z2992⟩⟩,⟨⟨(R u65 Z232 65),Z4062,(R (R Z7592 u44 44) u108 108),(R u65 Z232 65)⟩,⟨Z1181,Z4989,Z1181,Z1181⟩,⟨(R Z2212 u44 44),Z5990,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3166 127),(R (R Z6843 u44 44) u108 108),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z471,Z4389,(R Z7763 u110 110),Z471⟩,⟨(R u32 Z1401 32),Z5155,(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨(R u113 Z2531 113),(R Z6194 u82 82),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3320,(R Z6989 u30 30),Z3320,Z3320⟩⟩,⟨⟨(R u15 Z634 15),Z4634,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1765,Z5565,Z1765,Z1765⟩,⟨(R u113 Z2739 113),(R (R (R Z6476 u44 44) u92 92) u108 108),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3613,(R (R Z7147 u44 44) u108 108),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3854,(R (R Z7357 u44 44) u108 108),(R u1 Z41 1)⟩,⟨(R Z938 u20 20),(R Z4871 u72 72),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z2002 u40 40),Z5795,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z3013,Z6721,Z3013,Z3013⟩⟩,⟨⟨(R u22 Z267 22),Z4107,(R Z7643 u92 92),(R u22 Z267 22)⟩,⟨Z1273,Z5024,Z1273,Z1273⟩,⟨Z2319,(R Z6034 u82 82),Z2319,Z2319⟩,⟨(R (R Z3227 u110 110) u118 118),Z6888,(R (R Z3227 u110 110) u118 118),(R (R Z3227 u110 110) u118 118)⟩⟩,⟨⟨(R u106 Z500 106),Z4448,(R Z7815 u118 118),(R u106 Z500 106)⟩,⟨Z1483,Z5188,Z1483,Z1483⟩,⟨(R u49 Z2548 49),(R (R Z6226 u82 82) u118 118),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3413,(R Z7014 u118 118),Z3413,Z3413⟩⟩,⟨⟨Z702,Z4704,Z702,Z702⟩,⟨Z1813,Z5608,Z1813,Z1813⟩,⟨(R u63 Z2814 63),Z6534,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3645,(R (R Z7190 u82 82) u92 92),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3885,(R Z7424 u92 92),(R u65 Z115 65)⟩,⟨Z1023,(R Z4900 u72 72),Z1023,Z1023⟩,⟨(R u104 Z2073 104),Z5823,(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨Z3068,(R (R Z6753 u30 30) u82 82),Z3068,Z3068⟩⟩,⟨⟨(R u15 Z320 15),Z4156,(R (R (R (R Z7680 u44 44) u92 92) u108 108) u118 118),(R u15 Z320 15)⟩,⟨Z1304,Z5047,Z1304,Z1304⟩,⟨Z2368,(R (R Z6083 u44 44) u108 108),Z2368,Z2368⟩,⟨(R u127 Z3252 127),(R Z6916 u82 82),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z544 79),Z4560,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R (R Z1550 u86 86) u96 96),Z5472,(R (R Z1550 u86 86) u96 96),(R (R Z1550 u86 86) u96 96)⟩,⟨(R u113 Z2632 113),Z6320,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3493,(R Z7043 u82 82),Z3493,Z3493⟩⟩,⟨⟨(R u15 Z730 15),(R Z4737 u72 72),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u104 Z1851 104),Z5650,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨Z2860,(R (R Z6583 u44 44) u108 108),Z2860,Z2860⟩,⟨Z3684,(R (R Z7228 u82 82) u92 92),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4012 u72 72),(R (R Z7456 u44 44) u108 108),(R Z164 u20 20)⟩,⟨(R (R u22 Z1099 22) u24 24),Z4964,(R (R u22 Z1099 22) u24 24),(R (R u22 Z1099 22) u24 24)⟩,⟨(R u106 Z2113 106),Z5860,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨Z3124,(R Z6806 u92 92),Z3124,Z3124⟩⟩,⟨⟨(R u1 Z415 1),Z4330,(R (R (R Z7724 u30 30) u44 44) u108 108),(R u1 Z415 1)⟩,⟨(R Z1364 u31 31),Z5107,(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨(R (R Z2479 u40 40) u44 44),Z6148,(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨(R u63 Z3269 63),Z6945,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R Z589 u44 44),Z4590,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5547,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u84 Z2682 84),Z6420,(R u84 Z2682 84),(R u84 Z2682 84)⟩,⟨Z3536,(R (R Z7102 u44 44) u108 108),Z3536,Z3536⟩⟩,⟨⟨(R u79 Z751 79),(R Z4766 u72 72),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1906,Z5707,Z1906,Z1906⟩,⟨(R u113 Z2940 113),(R (R Z6655 u44 44) u108 108),(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3746,(R (R (R Z7252 u44 44) u82 82) u108 108),Z3746,Z3746⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3761,(R Z7262 u82 82),(R u1 Z6 1)⟩,⟨Z758,(R Z4812 u72 72),Z758,Z758⟩,⟨Z1920,Z5758,Z1920,Z1920⟩,⟨(R u113 Z2953 113),(R Z6667 u118 118),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u84 Z183 84),(R Z4028 u72 72),(R Z7483 u110 110),(R u84 Z183 84)⟩,⟨(R (R Z1153 u24 24) u31 31),Z4975,(R (R Z1153 u24 24) u31 31),(R (R Z1153 u24 24) u31 31)⟩,⟨(R u106 Z2171 106),Z5869,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u63 Z3136 63),(R (R (R Z6824 u44 44) u92 92) u108 108),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u65 Z437 65),Z4354,(R (R Z7732 u30 30) u118 118),(R u65 Z437 65)⟩,⟨Z1383,Z5118,Z1383,Z1383⟩,⟨(R u49 Z2514 49),(R Z6162 u118 118),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 (R u32 Z3274 32) 63),Z6968,(R u63 (R u32 Z3274 32) 63),(R u63 (R u32 Z3274 32) 63)⟩⟩,⟨⟨(R Z612 u92 92),Z4602,(R Z612 u92 92),(R Z612 u92 92)⟩,⟨(R Z1734 u42 42),Z5553,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u84 Z2689 84),(R (R Z6432 u44 44) u108 108),(R u84 Z2689 84),(R u84 Z2689 84)⟩,⟨Z3553,(R Z7115 u92 92),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3823,(R Z7295 u92 92),(R u65 Z29 65)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4845 u72 72),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1950 u40 40),Z5783,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u106 Z3001 106),(R (R Z6694 u110 110) u118 118),(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨Z244,Z4084,(R (R Z7618 u44 44) u108 108),Z244⟩,⟨Z1241,Z4999,Z1241,Z1241⟩,⟨Z2231,Z6007,Z2231,Z2231⟩,⟨Z3191,(R (R Z6858 u44 44) u108 108),Z3191,Z3191⟩⟩,⟨⟨(R Z485 u42 42),Z4406,(R (R Z7782 u44 44) u108 108),(R Z485 u42 42)⟩,⟨(R u32 Z1413 32),Z5161,(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨(R u113 Z2536 113),(R Z6204 u82 82),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3351,(R (R Z6996 u44 44) u108 108),Z3351,Z3351⟩⟩,⟨⟨(R u79 Z656 79),Z4648,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1788,Z5578,Z1788,Z1788⟩,⟨Z2755,(R Z6494 u30 30),Z2755,Z2755⟩,⟨Z3618,(R (R Z7164 u44 44) u108 108),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3864,(R (R Z7383 u44 44) u108 108),(R u65 Z62 65)⟩,⟨(R u84 Z949 84),(R Z4877 u72 72),(R u84 Z949 84),(R u84 Z949 84)⟩,⟨(R u104 Z2010 104),Z5806,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u63 Z3030 63),(R Z6727 u110 110),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R (R Z296 u72 72) u86 86),Z4118,(R Z7649 u92 92),(R (R Z296 u72 72) u86 86)⟩,⟨Z1286,Z5030,Z1286,Z1286⟩,⟨(R Z2345 u110 110),Z6043,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R u63 Z3235 63),(R Z6901 u82 82),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u106 Z505 106),Z4464,(R (R (R (R Z7844 u44 44) u108 108) u110 110) u118 118),(R u106 Z505 106)⟩,⟨Z1495,Z5421,Z1495,Z1495⟩,⟨(R u113 Z2570 113),Z6235,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3434,(R (R Z7030 u44 44) u108 108),Z3434,Z3434⟩⟩,⟨⟨Z711,Z4714,Z711,Z711⟩,⟨Z1821,Z5616,Z1821,Z1821⟩,⟨(R u127 Z2834 127),(R (R Z6552 u44 44) u108 108),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3660,(R (R (R Z7197 u44 44) u82 82) u108 108),Z3660,Z3660⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z3976 u72 72),(R Z7434 u30 30),(R u65 Z127 65)⟩,⟨Z1065,Z4912,Z1065,Z1065⟩,⟨(R u104 (R Z2082 u72 72) 104),Z5829,(R u104 (R Z2082 u72 72) 104),(R u104 (R Z2082 u72 72) 104)⟩,⟨Z3093,(R (R Z6762 u82 82) u118 118),Z3093,Z3093⟩⟩,⟨⟨(R u79 Z346 79),Z4172,(R Z7688 u30 30),(R u79 Z346 79)⟩,⟨Z1333,Z5052,Z1333,Z1333⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6094 u118 118),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3257 127),(R (R Z6927 u44 44) u108 108),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z556 79),Z4573,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u32 (R (R (R Z1627 u24 24) u30 30) u31 31) 32),Z5504,(R u32 (R (R (R Z1627 u24 24) u30 30) u31 31) 32),(R u32 (R (R (R Z1627 u24 24) u30 30) u31 31) 32)⟩,⟨Z2645,(R Z6334 u110 110),Z2645,Z2645⟩,⟨Z3501,(R Z7050 u82 82),Z3501,Z3501⟩⟩,⟨⟨(R u15 Z739 15),(R Z4743 u72 72),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1871,Z5672,Z1871,Z1871⟩,⟨(R (R Z2884 u24 24) u40 40),Z6598,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,⟨Z3701,(R (R (R Z7236 u82 82) u92 92) u118 118),Z3701,Z3701⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3765,(R Z7269 u82 82),(R u1 Z15 1)⟩,⟨(R u15 Z762 15),(R Z4818 u72 72),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1929,Z5763,Z1929,Z1929⟩,⟨Z2961,(R (R (R Z6675 u44 44) u108 108) u110 110),Z2961,Z2961⟩⟩,⟨⟨(R u1 Z200 1),(R Z4036 u72 72),(R Z7488 u118 118),(R u1 Z200 1)⟩,⟨(R u88 Z1158 88),Z4981,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R (R (R u106 Z2184 106) u108 108) u110 110),(R Z5887 u82 82),(R (R (R u106 Z2184 106) u108 108) u110 110),(R (R (R u106 Z2184 106) u108 108) u110 110)⟩,⟨(R u127 Z3152 127),(R Z6828 u92 92),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u65 Z447 65),Z4372,(R Z7744 u110 110),(R u65 Z447 65)⟩,⟨(R Z1390 u92 92),Z5129,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u49 Z2524 49),(R Z6170 u82 82),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3295 127),(R (R (R Z6977 u44 44) u92 92) u108 108),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R (R Z616 u92 92) u108 108),Z4610,(R (R Z616 u92 92) u108 108),(R (R Z616 u92 92) u108 108)⟩,⟨(R u106 Z1749 106),Z5557,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u84 Z2693 84),(R Z6454 u92 92),(R u84 Z2693 84),(R u84 Z2693 84)⟩,⟨Z3561,Z7129,Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3829,(R Z7330 u118 118),(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4863 u72 72),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u104 Z1963 104),Z5787,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u106 Z3005 106),(R Z6710 u118 118),(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨Z256,Z4091,(R (R Z7626 u44 44) u108 108),Z256⟩,⟨Z1259,Z5016,Z1259,Z1259⟩,⟨(R Z2238 u108 108),(R Z6015 u110 110),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R Z3201 u30 30),(R (R Z6875 u44 44) u108 108),(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨Z491,Z4413,(R (R Z7792 u110 110) u118 118),Z491⟩,⟨(R (R Z1470 u30 30) u31 31),Z5166,(R (R Z1470 u30 30) u31 31),(R (R Z1470 u30 30) u31 31)⟩,⟨Z2541,(R (R (R Z6215 u44 44) u82 82) u108 108),Z2541,Z2541⟩,⟨Z3392,Z7000,Z3392,Z3392⟩⟩,⟨⟨(R u79 Z660 79),Z4684,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1797,Z5582,Z1797,Z1797⟩,⟨(R u22 Z2768 22),(R Z6511 u30 30),(R u22 Z2768 22),(R u22 Z2768 22)⟩,⟨Z3633,(R Z7170 u118 118),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3875,(R (R (R Z7390 u44 44) u108 108) u118 118),(R u65 Z68 65)⟩,⟨Z961,(R Z4882 u72 72),Z961,Z961⟩,⟨(R u104 Z2059 104),Z5810,(R u104 Z2059 104),(R u104 Z2059 104)⟩,⟨(R u127 Z3050 127),(R Z6731 u82 82),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z300,Z4134,(R (R (R Z7662 u44 44) u92 92) u108 108),Z300⟩,⟨Z1291,Z5034,Z1291,Z1291⟩,⟨Z2352,Z6063,Z2352,Z2352⟩,⟨(R u63 Z3242 63),(R Z6908 u82 82),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u15 Z517 15),Z4478,(R (R (R Z7848 u44 44) u108 108) u118 118),(R u15 Z517 15)⟩,⟨Z1532,Z5441,Z1532,Z1532⟩,⟨(R u49 Z2597 49),Z6298,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3456,Z7035,Z3456,Z3456⟩⟩,⟨⟨(R Z720 u110 110),Z4724,(R Z720 u110 110),(R Z720 u110 110)⟩,⟨(R (R Z1840 u40 40) u44 44),Z5623,(R (R Z1840 u40 40) u44 44),(R (R Z1840 u40 40) u44 44)⟩,⟨(R u127 Z2846 127),(R Z6563 u118 118),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3666,(R Z7201 u82 82),Z3666,Z3666⟩⟩⟩,⟨⟨⟨Z139,(R Z3992 u72 72),(R Z7441 u30 30),Z139⟩,⟨(R Z1072 u86 86),Z4919,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2102,Z5833,Z2102,Z2102⟩,⟨Z3108,(R Z6781 u92 92),Z3108,Z3108⟩⟩,⟨⟨(R Z375 u40 40),Z4180,(R (R Z7695 u30 30) u118 118),(R Z375 u40 40)⟩,⟨(R (R Z1340 u82 82) u92 92),Z5056,(R (R Z1340 u82 82) u92 92),(R (R Z1340 u82 82) u92 92)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6103 u82 82),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3261 127),Z6936,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z567,Z4577,Z567,Z567⟩,⟨(R u32 (R (R Z1631 u24 24) u31 31) 32),Z5517,(R u32 (R (R Z1631 u24 24) u31 31) 32),(R u32 (R (R Z1631 u24 24) u31 31) 32)⟩,⟨Z2658,(R Z6344 u118 118),Z2658,Z2658⟩,⟨Z3517,Z7072,Z3517,Z3517⟩⟩,⟨⟨(R u79 Z744 79),(R Z4748 u72 72),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1894,Z5678,Z1894,Z1894⟩,⟨(R u104 (R u88 Z2905 88) 104),(R (R Z6612 u44 44) u108 108),(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩,⟨Z3719,(R (R (R (R Z7243 u30 30) u44 44) u82 82) u108 108),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3773,(R (R (R Z7284 u44 44) u82 82) u108 108),(R u65 Z21 65)⟩,⟨(R u32 (R u15 Z766 15) 32),(R Z4823 u72 72),(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨Z1933,Z5767,Z1933,Z1933⟩,⟨(R Z2986 u42 42),(R (R Z6680 u44 44) u108 108),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u65 Z225 65),(R Z4046 u72 72),(R Z7575 u92 92),(R u65 Z225 65)⟩,⟨(R u88 Z1165 88),Z4986,(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2189,Z5970,Z2189,Z2189⟩,⟨(R u127 Z3163 127),(R Z6836 u30 30),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z455,Z4384,(R (R Z7760 u44 44) u108 108),Z455⟩,⟨Z1397,Z5152,Z1397,Z1397⟩,⟨(R u113 Z2528 113),(R Z6182 u82 82),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3317,(R Z6984 u30 30),Z3317,Z3317⟩⟩,⟨⟨(R u15 Z622 15),Z4620,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u106 Z1755 106),Z5562,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u49 Z2707 49),(R Z6472 u92 92),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3591,(R Z7135 u118 118),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3842,(R (R (R Z7348 u30 30) u44 44) u108 108),(R u1 Z38 1)⟩,⟨(R u22 Z882 22),(R Z4867 u72 72),(R u22 Z882 22),(R u22 Z882 22)⟩,⟨Z1990,Z5792,Z1990,Z1990⟩,⟨Z3009,Z6716,Z3009,Z3009⟩⟩,⟨⟨Z262,Z4100,(R (R (R Z7639 u30 30) u92 92) u110 110),Z262⟩,⟨Z1265,Z5020,Z1265,Z1265⟩,⟨Z2304,Z6026,Z2304,Z2304⟩,⟨(R (R Z3224 u110 110) u118 118),(R Z6881 u118 118),(R (R Z3224 u110 110) u118 118),(R (R Z3224 u110 110) u118 118)⟩⟩,⟨⟨Z497,Z4432,(R (R (R Z7810 u44 44) u108 108) u118 118),Z497⟩,⟨Z1480,Z5183,Z1480,Z1480⟩,⟨(R u49 Z2545 49),(R (R Z6220 u82 82) u110 110),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3397,Z7008,Z3397,Z3397⟩⟩,⟨⟨(R Z692 u30 30),Z4696,(R Z692 u30 30),(R Z692 u30 30)⟩,⟨Z1809,Z5586,Z1809,Z1809⟩,⟨Z2806,(R (R Z6519 u30 30) u110 110),Z2806,Z2806⟩,⟨Z3641,(R (R (R Z7183 u44 44) u82 82) u108 108),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3880,Z7420,(R u1 Z91 1)⟩,⟨(R u84 Z1006 84),(R Z4894 u72 72),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R u104 Z2067 104),Z5814,(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨(R u127 Z3061 127),(R Z6746 u118 118),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z309 15),Z4153,(R (R Z7676 u92 92) u118 118),(R u15 Z309 15)⟩,⟨Z1298,Z5044,Z1298,Z1298⟩,⟨Z2362,Z6078,Z2362,Z2362⟩,⟨(R u127 Z3249 127),(R (R Z6913 u82 82) u110 110),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4510,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R (R Z1547 u86 86) u96 96),Z5469,(R (R Z1547 u86 86) u96 96),(R (R Z1547 u86 86) u96 96)⟩,⟨(R u113 Z2622 113),Z6310,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3465,(R Z7040 u82 82),Z3465,Z3465⟩⟩,⟨⟨(R u15 Z726 15),Z4732,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1847,Z5643,Z1847,Z1847⟩,⟨(R u127 Z2852 127),Z6570,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3677,(R Z7224 u82 82),Z3677,Z3677⟩⟩⟩,⟨⟨⟨Z152,(R Z4000 u72 72),(R (R Z7448 u44 44) u108 108),Z152⟩,⟨(R u22 Z1083 22),Z4957,(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨(R Z2108 u42 42),Z5853,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R (R Z3121 u92 92) u108 108),(R (R Z6788 u44 44) u108 108),(R (R Z3121 u92 92) u108 108),(R (R Z3121 u92 92) u108 108)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4188,(R (R Z7710 u30 30) u118 118),(R (R Z379 u24 24) u40 40)⟩,⟨Z1349,Z5098,Z1349,Z1349⟩,⟨(R (R Z2475 u40 40) u44 44),Z6134,(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨(R u63 Z3266 63),(R Z6942 u110 110),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z586,Z4587,Z586,Z586⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5530,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2671 u20 20),Z6410,(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3528,(R Z7095 u92 92),Z3528,Z3528⟩⟩,⟨⟨(R u79 Z748 79),(R Z4758 u72 72),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1900,Z5700,Z1900,Z1900⟩,⟨(R u49 Z2927 49),(R Z6623 u118 118),(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3739,(R (R Z7247 u30 30) u82 82),Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3797,(R (R (R Z7288 u82 82) u110 110) u118 118),(R u65 Z25 65)⟩,⟨(R u79 Z788 79),(R Z4834 u72 72),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1943,Z5778,Z1943,Z1943⟩,⟨(R u106 Z2994 106),(R (R Z6686 u44 44) u108 108),(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R u65 Z233 65),Z4068,Z7594,(R u65 Z233 65)⟩,⟨(R u88 (R u84 Z1215 84) 88),Z4990,(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨(R Z2214 u44 44),Z5991,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3175,Z6845,Z3175,Z3175⟩⟩,⟨⟨Z480,Z4392,(R (R Z7764 u110 110) u118 118),Z480⟩,⟨Z1404,Z5156,Z1404,Z1404⟩,⟨(R u113 Z2532 113),(R Z6195 u82 82),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3324,(R (R Z6990 u30 30) u118 118),Z3324,Z3324⟩⟩,⟨⟨(R u79 Z645 79),Z4636,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1770,Z5574,Z1770,Z1770⟩,⟨(R u113 Z2743 113),(R Z6482 u92 92),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3614,(R Z7148 u110 110),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3858,(R Z7360 u118 118),(R u1 Z42 1)⟩,⟨(R Z939 u20 20),(R Z4872 u72 72),(R Z939 u20 20),(R Z939 u20 20)⟩,⟨(R u104 Z2004 104),Z5802,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨Z3018,Z6722,Z3018,Z3018⟩⟩,⟨⟨Z282,Z4108,(R Z7644 u92 92),Z282⟩,⟨Z1274,Z5025,Z1274,Z1274⟩,⟨Z2321,(R Z6035 u82 82),Z2321,Z2321⟩,⟨(R (R Z3228 u110 110) u118 118),Z6891,(R (R Z3228 u110 110) u118 118),(R (R Z3228 u110 110) u118 118)⟩⟩,⟨⟨(R u106 Z501 106),Z4452,(R (R (R Z7833 u44 44) u108 108) u110 110),(R u106 Z501 106)⟩,⟨Z1491,Z5189,Z1491,Z1491⟩,⟨(R u49 Z2549 49),(R (R Z6228 u82 82) u118 118),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3417,(R (R Z7022 u44 44) u108 108),Z3417,Z3417⟩⟩,⟨⟨Z703,Z4706,Z703,Z703⟩,⟨Z1814,Z5609,Z1814,Z1814⟩,⟨(R u63 Z2815 63),Z6539,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3647,(R (R Z7191 u30 30) u82 82),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3886,(R (R (R Z7429 u44 44) u92 92) u108 108),(R u65 Z116 65)⟩,⟨(R u22 Z1025 22),(R Z4901 u72 72),(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨(R u104 (R Z2078 u72 72) 104),Z5824,(R u104 (R Z2078 u72 72) 104),(R u104 (R Z2078 u72 72) 104)⟩,⟨Z3071,(R Z6754 u82 82),Z3071,Z3071⟩⟩,⟨⟨(R u79 Z340 79),Z4158,(R (R (R Z7681 u44 44) u92 92) u108 108),(R u79 Z340 79)⟩,⟨Z1308,Z5048,Z1308,Z1308⟩,⟨(R Z2369 u42 42),(R (R Z6084 u44 44) u108 108),(R Z2369 u42 42),(R Z2369 u42 42)⟩,⟨(R u127 Z3253 127),Z6917,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z545 79),Z4568,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R (R Z1552 u86 86) u96 96),Z5477,(R (R Z1552 u86 86) u96 96),(R (R Z1552 u86 86) u96 96)⟩,⟨(R u113 Z2633 113),Z6328,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3495,(R Z7044 u82 82),Z3495,Z3495⟩⟩,⟨⟨(R u15 Z731 15),(R Z4738 u72 72),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u104 Z1856 104),Z5652,(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨Z2870,(R (R Z6584 u44 44) u108 108),Z2870,Z2870⟩,⟨Z3686,(R (R Z7229 u82 82) u92 92),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z4014 u72 72),Z7458,(R Z165 u20 20)⟩,⟨(R (R (R u22 Z1100 22) u24 24) u30 30),Z4966,(R (R (R u22 Z1100 22) u24 24) u30 30),(R (R (R u22 Z1100 22) u24 24) u30 30)⟩,⟨(R u106 Z2115 106),Z5863,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u63 Z3125 63),(R (R Z6813 u44 44) u108 108),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u1 Z420 1),Z4332,(R (R (R (R Z7725 u30 30) u44 44) u108 108) u118 118),(R u1 Z420 1)⟩,⟨(R Z1366 u31 31),Z5111,(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨(R (R Z2503 u108 108) u110 110),(R (R Z6150 u44 44) u108 108),(R (R Z2503 u108 108) u110 110),(R (R Z2503 u108 108) u110 110)⟩,⟨(R u63 Z3270 63),(R Z6960 u30 30),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R Z590 u44 44),Z4591,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5548,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u84 Z2683 84),Z6426,(R u84 Z2683 84),(R u84 Z2683 84)⟩,⟨Z3538,Z7104,Z3538,Z3538⟩⟩,⟨⟨(R u79 Z752 79),(R Z4803 u72 72),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1911,Z5753,Z1911,Z1911⟩,⟨(R u113 Z2943 113),(R (R Z6656 u44 44) u108 108),(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3756,(R Z7254 u82 82),Z3756,Z3756⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32140 ok32140)
