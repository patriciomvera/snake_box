import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1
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
private def s36086 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3522833) (lf 7674674273965792755724) (lf 57349)) (node (lf 6936696433977169445004) (lf 138551552344160) (lf 8560226102284798001212) (lf 6936696433977169445004)) (node (lf 1459221260487196676) (lf 9298239972726016966702) (lf 1459221260487196676) (lf 1459221260487196676)) (node (lf 827429) (lf 1098983323848310826) (lf 827429) (lf 827429))) (node (node (lf 84122371432583) (lf 3260741) (lf 9002839851673342902292) (lf 84122371432583)) (node (lf 127005875364007) (lf 113259898847256) (lf 127005875364007) (lf 127005875364007)) (node (lf 131405532717255) (lf 1135024762163822678) (lf 131405532717255) (lf 131405532717255)) (node (lf 7449927727) (lf 945864779774967878) (lf 7449927727) (lf 7449927727))) (node (node (lf 79724190736521) (lf 3391869) (lf 8560235096289913225252) (lf 79724190736521)) (node (lf 62126769446929) (lf 954848888547278876) (lf 62126769446929) (lf 62126769446929)) (node (lf 7852499029) (lf 860288693293219852) (lf 7852499029) (lf 7852499029)) (node (lf 16980549875) (lf 6936606350433440595976) (lf 16980549875) (lf 16980549875))) (node (node (lf 7896026202252887867526) (lf 12483584058) (lf 1098979471933243440) (lf 7896026202252887867526)) (node (lf 35737953443865) (lf 116559910174766) (lf 35737953443865) (lf 35737953443865)) (node (lf 68725987057749) (lf 105014366699556) (lf 68725987057749) (lf 68725987057749)) (node (lf 141304224719069) (lf 8707664918298619166728) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 1597575) (lf 3490079) (lf 8707800028486463782924) (lf 1597575)) (node (lf 1826977) (lf 95667175669776) (lf 9003056054142271029322) (lf 1826977)) (node (lf 860241) (lf 1135009369001033786) (lf 860241) (lf 860241)) (node (lf 16040911047) (lf 127556167467056) (lf 16040911047) (lf 16040911047))) (node (node (lf 11476770955) (lf 3227987) (lf 9003001981259928535060) (lf 11476770955)) (node (lf 57727112241161) (lf 963853888912982040) (lf 57727112241161) (lf 57727112241161)) (node (lf 5436465169) (lf 1004379691844468744) (lf 5436465169) (lf 5436465169)) (node (lf 70926084186161) (lf 1044946177043005514) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 5570256915) (lf 927848735286345744) (lf 1062940778772693030) (lf 5570256915)) (node (lf 133603213631667) (lf 9298239962830412316700) (lf 133603213631667) (lf 133603213631667)) (node (lf 12618104422856248672326) (lf 1044912086343999500) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 2023639) (lf 7453151213295266594824) (lf 2023639) (lf 2023639))) (node (node (lf 10805780629) (lf 16107724912) (lf 945870276460675120) (lf 10805780629)) (node (lf 103916399648939) (lf 116560715481146) (lf 103916399648939) (lf 103916399648939)) (node (lf 138553297944732) (lf 1004418176631062564) (lf 138553297944732) (lf 138553297944732)) (node (lf 1056879) (lf 9002857859474782650376) (lf 1056879) (lf 1056879)))) (node (node (node (lf 172037) (lf 3359023) (lf 8707601874500905631764) (lf 172037)) (node (lf 2214797329) (lf 79171280273424) (lf 2214797329) (lf 2214797329)) (node (lf 120410416439435) (lf 981897974504865868) (lf 120410416439435) (lf 120410416439435)) (node (lf 7315742763) (lf 1044940128856637490) (lf 7315742763) (lf 7315742763))) (node (node (lf 9887797112474236461060) (lf 3408225) (lf 828752495148138532) (lf 9887797112474236461060)) (node (lf 10994736881380117200906) (lf 1134990677303361560) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 14027440272) (lf 891817738707189768) (lf 14027440272) (lf 14027440272)) (node (lf 9445818464107210014928) (lf 990907373118521426) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 10182981046451145187346) (lf 107212585041944) (lf 9002956955159259398182) (lf 10182981046451145187346)) (node (lf 16443187365) (lf 954858784151683112) (lf 16443187365) (lf 16443187365)) (node (lf 1745049) (lf 122605479002132) (lf 1745049) (lf 1745049)) (node (lf 2105577) (lf 9002749773083725561864) (lf 2105577) (lf 2105577))) (node (node (lf 10537361547) (lf 131952334995520) (lf 8560181060790966075442) (lf 10537361547)) (node (lf 68723570860061) (lf 786508) (lf 68723570860061) (lf 68723570860061)) (node (lf 876645) (lf 860290894061338662) (lf 876645) (lf 876645)) (node (lf 2023615) (lf 8707908112678497615880) (lf 2023615) (lf 2023615)))) (node (node (node (lf 11208351879) (lf 3326265) (lf 846758097833033748) (lf 11208351879)) (node (lf 1466531) (lf 702645111196188696) (lf 1466531) (lf 1466531)) (node (lf 5436448781) (lf 954876377143345230) (lf 5436448781) (lf 5436448781)) (node (lf 13429734148749317144652) (lf 1044940129259290680) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 13892722831) (lf 3342701) (lf 8707691955289546227748) (lf 13892722831)) (node (lf 131403384971407) (lf 116558702215196) (lf 131403384971407) (lf 131403384971407)) (node (lf 133605361361107) (lf 1062972116733624328) (lf 133605361361107) (lf 133605361361107)) (node (lf 16577880275) (lf 1098999268176199772) (lf 16577880275) (lf 16577880275))) (node (node (lf 7822122132367603810436) (lf 13086752808) (lf 8560226092389193351210) (lf 7822122132367603810436)) (node (lf 101717107957927) (lf 119852807847976) (lf 101717107957927) (lf 101717107957927)) (node (lf 8191345281055680184474) (lf 1004418175557320724) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16846250171) (lf 801715503818473480) (lf 16846250171) (lf 16846250171))) (node (node (lf 85837127663781805736280084) (lf 1080977171206242382) (lf 8707755016679445807160) (lf 85837127663781805736280084)) (node (lf 35738222010417) (lf 138554572243056) (lf 35738222010417) (lf 35738222010417)) (node (lf 1925315) (lf 1099000915765919782) (lf 1925315) (lf 1925315)) (node (lf 3260675) (lf 8560027917512914272268) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 90119) (lf 3293461) (lf 7674692288364302270476) (lf 90119)) (node (lf 8117414155484147122316) (lf 85771570872336) (lf 8560199086184591867974) (lf 8117414155484147122316)) (node (lf 47834057990151) (lf 1135007169977516086) (lf 47834057990151) (lf 47834057990151)) (node (lf 16443613413) (lf 105015977410608) (lf 16443613413) (lf 16443613413))) (node (node (lf 79174032212100) (lf 3424585) (lf 8117477200926966628372) (lf 79174032212100)) (node (lf 1035923583015338118) (lf 131951596797976) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8781650092566125297862) (lf 105014367084580) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16175194319) (lf 1044943978019749958) (lf 16175194319) (lf 16175194319))) (node (node (lf 114908697043081) (lf 3383707) (lf 8707908128071660404772) (lf 114908697043081)) (node (lf 32439284424723) (lf 1134992876326453276) (lf 32439284424723) (lf 32439284424723)) (node (lf 14832804051) (lf 891789698409218060) (lf 14832804051) (lf 14832804051)) (node (lf 2072821) (lf 7748263089678137262088) (lf 2072821) (lf 2072821))) (node (node (lf 31338296188949) (lf 622627) (lf 945859281344233520) (lf 31338296188949)) (node (lf 1515703) (lf 131953073193006) (lf 1515703) (lf 1515703)) (node (lf 68725987057693) (lf 860288694903832612) (lf 68725987057693) (lf 68725987057693)) (node (lf 139104664527069) (lf 7674674271766769500168) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 1335443) (lf 3227941) (lf 8707908114877520871436) (lf 1335443)) (node (lf 1826971) (lf 9664462864) (lf 9003002015344788996178) (lf 1826971)) (node (lf 1663051) (lf 119852807848000) (lf 1663051) (lf 1663051)) (node (lf 15503777959) (lf 134153237332016) (lf 15503777959) (lf 15503777959))) (node (node (lf 11476885643) (lf 3359063) (lf 747687701318516772) (lf 11476885643)) (node (lf 31338833158153) (lf 7822347312344609701912) (lf 31338833158153) (lf 31338833158153)) (node (lf 6510223437) (lf 860277697908342792) (lf 6510223437) (lf 6510223437)) (node (lf 111225898279995991999184976) (lf 1062972121162809418) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 12013707411) (lf 1080953530431176720) (lf 7305739406784581795878) (lf 12013707411)) (node (lf 12416606357) (lf 524328) (lf 12416606357) (lf 12416606357)) (node (lf 14430134471) (lf 1062972117002059788) (lf 14430134471) (lf 14430134471)) (node (lf 16577781975) (lf 8559955857719852957704) (lf 16577781975) (lf 16577781975))) (node (node (lf 101715631349897) (lf 107214061174830) (lf 1098992666072973360) (lf 101715631349897)) (node (lf 138001394393259) (lf 622656) (lf 138001394393259) (lf 138001394393259)) (node (lf 794719) (lf 1044957720103157796) (lf 794719) (lf 794719)) (node (lf 115457138689183988937637950) (lf 9002902895471056437256) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 11074084997) (lf 3244337) (lf 9002758786880050085908) (lf 11074084997)) (node (lf 6509830161) (lf 927820694518611984) (lf 6509830161) (lf 6509830161)) (node (lf 1053962173196812426) (lf 981901273039798348) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 15906726091) (lf 1062972119552196658) (lf 15906726091) (lf 15906726091))) (node (node (lf 702640716170477700) (lf 3514795) (lf 990882084149395492) (lf 702640716170477700)) (node (lf 1053944579064422562) (lf 837755296490520604) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 16107839632) (lf 936853734980976648) (lf 16107839632) (lf 16107839632)) (node (lf 1153054011731804368) (lf 1044957723190165586) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 86321931657363) (lf 89620667170844) (lf 828755793683021866) (lf 86321931657363)) (node (lf 16443220117) (lf 954863182198259752) (lf 16443220117) (lf 16443220117)) (node (lf 104575551798932480008470554) (lf 1004403881905946644) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 1153056760913526968) (lf 7674593206973476683784) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 14698111123) (lf 113262784528460) (lf 8560226096787239862322) (lf 14698111123)) (node (lf 16980091067) (lf 13825212494) (lf 16980091067) (lf 16980091067)) (node (lf 942187) (lf 936853736994242598) (lf 942187) (lf 942187)) (node (lf 8658067569) (lf 6272559594774731063308) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 13356032135) (lf 3178813) (lf 990873288056373268) (lf 13356032135)) (node (lf 10773348921001831055364) (lf 819738698689347608) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 7315496973) (lf 8855401038958056620110) (lf 7315496973) (lf 7315496973)) (node (lf 139104396091627) (lf 1098983324787834936) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 13892706439) (lf 3482023) (lf 8560136017098110894116) (lf 13892706439)) (node (lf 1071961176664260750) (lf 131951865233436) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 8929206034056162730178) (lf 860268902083624972) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16309182643) (lf 1062977070374420584) (lf 16309182643) (lf 16309182643))) (node (node (lf 3691192343) (lf 116561319460904) (lf 936846584397054000) (lf 3691192343)) (node (lf 100617327796375) (lf 113256140750888) (lf 100617327796375) (lf 100617327796375)) (node (lf 1810525) (lf 1044940126843371540) (lf 1810525) (lf 1810525)) (node (lf 68727329366109) (lf 909801896485978120) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 121506572230805) (lf 1080980471888609364) (lf 8560226100085774745656) (lf 121506572230805)) (node (lf 96716463925156082222497824) (lf 819750796135940142) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 1597603) (lf 860288695306485802) (lf 1597603) (lf 1597603)) (node (lf 3326211) (lf 8707610877302113878028) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 1106053) (lf 3490073) (lf 8560181039900245147660) (lf 1106053)) (node (lf 221207) (lf 9297861653864642740240) (lf 9003056051943247773766) (lf 221207)) (node (lf 963883583311200390) (lf 963870382258569270) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1892455) (lf 122608834625584) (lf 1892455) (lf 1892455))) (node (node (lf 1138699) (lf 3293515) (lf 7748569341049868779540) (lf 1138699)) (node (lf 31338833174565) (lf 9297978751853001097240) (lf 31338833174565) (lf 31338833174565)) (node (lf 8781650092016033906830) (lf 105015709261880) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16040911055) (lf 1062972120894373958) (lf 16040911055) (lf 16040911055))) (node (node (lf 7674566190327676371080) (lf 734172510832263184) (lf 6936741474914936373286) (lf 7674566190327676371080)) (node (lf 11289920813158002606098) (lf 8855392004271011168284) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 121510330785941) (lf 936853735249412108) (lf 121510330785941) (lf 121510330785941)) (node (lf 16980549861) (lf 9002641686692668473352) (lf 16980549861) (lf 16980549861))) (node (node (lf 10330428900450345598984) (lf 14228676692) (lf 936857579513495600) (lf 10330428900450345598984)) (node (lf 33539064487979) (lf 12214435894) (lf 33539064487979) (lf 33539064487979)) (node (lf 68725718491165) (lf 1004411579561197604) (lf 68725718491165) (lf 68725718491165)) (node (lf 9445872513900345131228) (lf 9002839845076273135624) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 872488965) (lf 3162407) (lf 6272631656766815633428) (lf 872488965)) (node (lf 1564815) (lf 9297942718657935556624) (lf 1564815) (lf 1564815)) (node (lf 58829979623499) (lf 116554675683392) (lf 58829979623499) (lf 58829979623499)) (node (lf 7047258153) (lf 891817741525762098) (lf 7047258153) (lf 7047258153))) (node (node (lf 15944059559947) (lf 3359067) (lf 7674593222366639472676) (lf 15944059559947)) (node (lf 57728186064937) (lf 954846690329395224) (lf 57728186064937) (lf 57728186064937)) (node (lf 53331750395921) (lf 860280996443275272) (lf 53331750395921) (lf 53331750395921)) (node (lf 111225898279994892218925104) (lf 945870283775557712) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 12013756563) (lf 13087473688) (lf 7453331373773036159014) (lf 12013756563)) (node (lf 16443220147) (lf 14362001448) (lf 16443220147) (lf 16443220147)) (node (lf 14430036119) (lf 860277698713649172) (lf 14430036119) (lf 14430036119)) (node (lf 2023669) (lf 738665108900970504) (lf 2023669) (lf 2023669))) (node (node (lf 1269787) (lf 1080971124630487086) (lf 1044956066809086000) (lf 1269787)) (node (lf 7010609527555859234970) (lf 14630469696) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1827035) (lf 1098983323445657636) (lf 1827035) (lf 1827035)) (node (lf 2105567) (lf 8560226073697495678984) (lf 2105567) (lf 2105567)))) (node (node (node (lf 1105927) (lf 3277107) (lf 7453250299084138692628) (lf 1105927)) (node (lf 10805780625) (lf 963849491537641488) (lf 10805780625) (lf 10805780625)) (node (lf 6241755211) (lf 117654187327564) (lf 6241755211) (lf 6241755211)) (node (lf 16846250187) (lf 891817741928415288) (lf 16846250187) (lf 16846250187))) (node (node (lf 85771571798148) (lf 3260771) (lf 8707664933691781955620) (lf 85771571798148)) (node (lf 1433647) (lf 1080949679992406044) (lf 1433647) (lf 1433647)) (node (lf 63228026216531) (lf 1004418174752014344) (lf 63228026216531) (lf 63228026216531)) (node (lf 7852679219) (lf 1098993770618060882) (lf 7852679219) (lf 7852679219))) (node (node (lf 86321931657349) (lf 1134996726765027356) (lf 990885382684278826) (lf 86321931657349)) (node (lf 1098981675520901268) (lf 954865381221548072) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 138003542139091) (lf 891794096455729172) (lf 138003542139091) (lf 138003542139091)) (node (lf 8255135803) (lf 765686706665242632) (lf 8255135803) (lf 8255135803))) (node (node (lf 8043618171440365453450) (lf 131952334995532) (lf 8707908135768241799218) (lf 8043618171440365453450)) (node (lf 1564735) (lf 131955623329876) (lf 1564735) (lf 1564735)) (node (lf 1990885) (lf 990883183862710310) (lf 1990885) (lf 1990885)) (node (lf 8657969217) (lf 7748299120674179547148) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 1677795335) (lf 3408193) (lf 7305712375291212873748) (lf 1677795335)) (node (lf 1368103) (lf 963853888912687128) (lf 1368103) (lf 1368103)) (node (lf 100949364644900102929465414) (lf 981901273442500692) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 131957302051044) (lf 1044957721713770556) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 26939175837705) (lf 3228021) (lf 8707755005684329529380) (lf 26939175837705)) (node (lf 26941189333009) (lf 9297942725255005323292) (lf 26941189333009) (lf 26941189333009)) (node (lf 8929206034056095482002) (lf 1004392886252634124) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1675407238955417700) (lf 1099008064269221996) (lf 1675407238955417700) (lf 1675407238955417700))) (node (node (lf 10268893319) (lf 131952334995496) (lf 846777889042399280) (lf 10268893319)) (node (lf 9076653869361651925158) (lf 1135023662652096552) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332555816989) (lf 1062930883168428052) (lf 53332555816989) (lf 53332555816989)) (node (lf 114852675792889672658288700) (lf 1062924286098276360) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 88521223348365) (lf 1080981571400237142) (lf 9002956965054864048184) (lf 88521223348365)) (node (lf 96718788228421268019740704) (lf 9297996778346138517550) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 7852597349) (lf 945860936517435434) (lf 7852597349) (lf 7852597349)) (node (lf 3178765) (lf 891789696731316236) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1597573) (lf 3490077) (lf 8707773006888699510796) (lf 1597573)) (node (lf 1319067) (lf 79169937801232) (lf 8560235117180634153034) (lf 1319067)) (node (lf 663623) (lf 1135009369000869946) (lf 663623) (lf 663623)) (node (lf 16040927463) (lf 115461539381296) (lf 16040927463) (lf 16040927463))) (node (node (lf 2885902347) (lf 3440975) (lf 8117513229723985657876) (lf 2885902347)) (node (lf 26940786663433) (lf 83569326686232) (lf 26940786663433) (lf 26940786663433)) (node (lf 62127843434573) (lf 127556167467103) (lf 62127843434573) (lf 62127843434573)) (node (lf 1974385) (lf 1004418179181199434) (lf 1974385) (lf 1974385))) (node (node (lf 936836693155217544) (lf 89619861864464) (lf 846767993437683750) (lf 936836693155217544)) (node (lf 16308953267) (lf 9298122869240100470812) (lf 16308953267) (lf 16308953267)) (node (lf 16443416725) (lf 990896930777956364) (lf 16443416725) (lf 16443416725)) (node (lf 7986798647) (lf 666607514862911496) (lf 7986798647) (lf 7986798647))) (node (node (lf 10268893333) (lf 14631329882) (lf 936859778536783920) (lf 10268893333)) (node (lf 94902964506261946789871642) (lf 12214599734) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 139103053717661) (lf 936853736860024868) (lf 139103053717661) (lf 139103053717661)) (node (lf 9335178535360133824700) (lf 7748479262460251439112) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 1409392645) (lf 3162411) (lf 7674584206371291693076) (lf 1409392645)) (node (lf 2214830105) (lf 1134986279256588304) (lf 2214830105) (lf 2214830105)) (node (lf 12175328513094859710474) (lf 138546787385408) (lf 12175328513094859710474) (lf 12175328513094859710474)) (node (lf 16175145189) (lf 1004417078058942514) (lf 16175145189) (lf 16175145189))) (node (node (lf 9887580933094851559428) (lf 3539291) (lf 765702099828031524) (lf 9887580933094851559428)) (node (lf 1400875) (lf 8855401009271242670104) (lf 1400875) (lf 1400875)) (node (lf 7583965201) (lf 860288693024784392) (lf 7583965201) (lf 7583965201)) (node (lf 141303419347177) (lf 1062972121565462608) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1220629) (lf 107212584878104) (lf 8707773021182350671910) (lf 1220629)) (node (lf 12685090981) (lf 16912449576) (lf 12685090981) (lf 12685090981)) (node (lf 9076798001593970114710) (lf 1004393986301149204) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17248985321) (lf 7674584199774221926408) (lf 17248985321) (lf 17248985321))) (node (node (lf 6107144219) (lf 1135007172595253302) (lf 1099005860212703280) (lf 6107144219)) (node (lf 9224227823600260169882) (lf 13825065036) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 12986944728738600452128) (lf 105014500917286) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 2056415) (lf 8707809033486695284744) (lf 2056415) (lf 2056415)))) (node (node (node (lf 9597689991) (lf 3424567) (lf 8560054943508725055508) (lf 9597689991)) (node (lf 417827) (lf 85772107743256) (lf 417827) (lf 417827)) (node (lf 51132458688525) (lf 1135026961187029068) (lf 51132458688525) (lf 51132458688525)) (node (lf 62129722712141) (lf 1004417078461595704) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 5301985295) (lf 3178861) (lf 7453313358275015016484) (lf 5301985295)) (node (lf 91277957943850287122137102) (lf 102265050841116) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 12470512451469814947858) (lf 1044909887320743944) (lf 12470512451469814947858) (lf 12470512451469814947858)) (node (lf 16577896691) (lf 1044957723861254236) (lf 16577896691) (lf 16577896691))) (node (node (lf 14295441557) (lf 107214061027368) (lf 7674674290458467172394) (lf 14295441557)) (node (lf 1499191) (lf 6442975272) (lf 1499191) (lf 1499191)) (node (lf 138003407855819) (lf 936853735786283028) (lf 138003407855819) (lf 138003407855819)) (node (lf 16980598971) (lf 7674611221371986198536) (lf 16980598971) (lf 16980598971))) (node (node (lf 33537050976269) (lf 954876383787122766) (lf 7453376419664914595896) (lf 33537050976269)) (node (lf 516143) (lf 14630518874) (lf 516143) (lf 516143)) (node (lf 1990887) (lf 1044957720237375526) (lf 1990887) (lf 1990887)) (node (lf 2105585) (lf 9002677717688710758412) (lf 2105585) (lf 2105585)))) (node (node (node (lf 1677860873) (lf 3522881) (lf 8117369114535909539860) (lf 1677860873)) (node (lf 88859811120685952419553314) (lf 100065759117336) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 131405666967755) (lf 9298239993616737894484) (lf 131405666967755) (lf 131405666967755)) (node (lf 1957999) (lf 909835982755938374) (lf 1957999) (lf 1957999))) (node (node (lf 82208726765350394861289480) (lf 3252619) (lf 8560226089090658467876) (lf 82208726765350394861289480)) (node (lf 62125695688721) (lf 85768349941788) (lf 62125695688721) (lf 62125695688721)) (node (lf 51132995624981) (lf 1004396184787566604) (lf 51132995624981) (lf 51132995624981)) (node (lf 1675407238955302996) (lf 6051162634893771505672) (lf 1675407238955302996) (lf 1675407238955302996))) (node (node (lf 14429642899) (lf 11678277678) (lf 945857082320945200) (lf 14429642899)) (node (lf 1515577) (lf 102266258800686) (lf 1515577) (lf 1515577)) (node (lf 68725718605901) (lf 1099000914557960212) (lf 68725718605901) (lf 68725718605901)) (node (lf 139105067180253) (lf 7453286321284087955464) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 103914386137229) (lf 1135026963804553306) (lf 8707755018878469062716) (lf 103914386137229)) (node (lf 696397) (lf 1135002771931004974) (lf 696397) (lf 696397)) (node (lf 893029) (lf 1044940128319766570) (lf 893029) (lf 893029)) (node (lf 3326221) (lf 1044912086343614476) (lf 3326221) (lf 3326221)))))) (node (node (node (node (node (lf 90117) (lf 3178773) (lf 8707691942095406694412) (lf 90117)) (node (lf 8117288054694580748428) (lf 1135039060579942512) (lf 8707800054874742849596) (lf 8117288054694580748428)) (node (lf 1630279) (lf 7822257256844736544822) (lf 1630279) (lf 1630279)) (node (lf 15906709733) (lf 1099000916034355242) (lf 15906709733) (lf 15906709733))) (node (node (lf 84122371432581) (lf 3293509) (lf 8560136008302017871892) (lf 84122371432581)) (node (lf 127005875298439) (lf 116558433779736) (lf 127005875298439) (lf 127005875298439)) (node (lf 113813078204559) (lf 1080983764853325914) (lf 113813078204559) (lf 113813078204559)) (node (lf 7449731119) (lf 1004418178912763974) (lf 7449731119) (lf 7449731119))) (node (node (lf 114908697059469) (lf 3416479) (lf 9002956954059747770404) (lf 114908697059469)) (node (lf 11215908654132681310224) (lf 963856087936237596) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 6241820693) (lf 860290892316508172) (lf 6241820693) (lf 6241820693)) (node (lf 16443662549) (lf 7305541231908302716936) (lf 16443662549) (lf 16443662549))) (node (node (lf 1253401) (lf 13087752250) (lf 891816085010481200) (lf 1253401)) (node (lf 1405154423445192728) (lf 117659421818926) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 53332555767837) (lf 122606552743972) (lf 53332555767837) (lf 53332555767837)) (node (lf 141304224653533) (lf 9002812823478508863496) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 1204363) (lf 3522847) (lf 9002956940865608237068) (lf 1204363)) (node (lf 1269911) (lf 9664200720) (lf 9003074068540780544074) (lf 1269911)) (node (lf 663561) (lf 9298239979323086733370) (lf 663561) (lf 663561)) (node (lf 16040911015) (lf 127558314950704) (lf 16040911015) (lf 16040911015))) (node (node (lf 13624254603) (lf 3277139) (lf 8707908119275567382548) (lf 13624254603)) (node (lf 31339370061861) (lf 981868287690899480) (lf 31339370061861) (lf 31339370061861)) (node (lf 62128917192783) (lf 860268901815189512) (lf 62128917192783) (lf 62128917192783)) (node (lf 62129722499121) (lf 1044946171204460618) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 5570453523) (lf 963877532305375248) (lf 1098969576328527910) (lf 5570453523)) (node (lf 8929061901273685835922) (lf 11677319208) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 12617996332616565440534) (lf 1044957718492545036) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 2023607) (lf 7674512142180183867400) (lf 2023607) (lf 2023607))) (node (node (lf 101715094446217) (lf 16912769148) (lf 990906273405468720) (lf 101715094446217)) (node (lf 103916399648923) (lf 12483035194) (lf 103916399648923) (lf 103916399648923)) (node (lf 1135028616763703452) (lf 990896932388569124) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 1007735) (lf 7674737322161552801800) (lf 1007735) (lf 1007735)))) (node (node (node (lf 303109) (lf 3440943) (lf 9002749779680795328532) (lf 303109)) (node (lf 4362346521) (lf 1080943082922934288) (lf 4362346521) (lf 4362346521)) (node (lf 1053962173398212802) (lf 113256140750924) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 7181262891) (lf 1044932977064927282) (lf 7181262891) (lf 7181262891))) (node (node (lf 86321394720907) (lf 3440993) (lf 846766893926055972) (lf 86321394720907)) (node (lf 102816082649227) (lf 10469310492) (lf 102816082649227) (lf 102816082649227)) (node (lf 131955422773392) (lf 891787499385962504) (lf 131955422773392) (lf 131955422773392)) (node (lf 1153054011731837160) (lf 1004423677276291154) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 10182981044251920580612) (lf 1080971123154092056) (lf 8707908129171172032550) (lf 10182981044251920580612)) (node (lf 16443187349) (lf 95663954444328) (lf 16443187349) (lf 16443187349)) (node (lf 14363033752) (lf 860285395295158292) (lf 14363033752) (lf 14363033752)) (node (lf 17248886969) (lf 747672308155727880) (lf 17248886969) (lf 17248886969))) (node (node (lf 12550643867) (lf 131954482479168) (lf 9002902918560800620594) (lf 12550643867)) (node (lf 68723839311901) (lf 16107044940) (lf 68723839311901) (lf 68723839311901)) (node (lf 942181) (lf 891817740720455718) (lf 942181) (lf 942181)) (node (lf 1958111) (lf 9003056017858387312648) (lf 1958111) (lf 1958111)))) (node (node (node (lf 13355835527) (lf 3359035) (lf 909808493555744788) (lf 13355835527)) (node (lf 1351717) (lf 9297861658262689251352) (lf 1351717) (lf 1351717)) (node (lf 59928820162573) (lf 8855392031758801862734) (lf 59928820162573) (lf 59928820162573)) (node (lf 13429788193594314408012) (lf 1044936275599810616) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 11745222795) (lf 3285391) (lf 9002839860469435924516) (lf 11745222795)) (node (lf 131403384938639) (lf 117658213859356) (lf 131403384938639) (lf 131403384938639)) (node (lf 133605361377491) (lf 1098983321566609416) (lf 133605361377491) (lf 133605361377491)) (node (lf 16577880243) (lf 1098999263142862940) (lf 16577880243) (lf 16577880243))) (node (node (lf 1237015) (lf 13086851112) (lf 8707908131370195288106) (lf 1237015)) (node (lf 101717107957911) (lf 6443073576) (lf 101717107957911) (lf 101717107957911)) (node (lf 9224371956933029675162) (lf 990896931314827284) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16846119099) (lf 828737101985349640) (lf 16846119099) (lf 16846119099))) (node (node (lf 85837127663781805736280076) (lf 1080977173353726030) (lf 9002902921859335503928) (lf 85837127663781805736280076)) (node (lf 70922862567473) (lf 819750793988456494) (lf 70922862567473) (lf 70922862567473)) (node (lf 1925283) (lf 105014769352746) (lf 1925283) (lf 1925283)) (node (lf 3285391) (lf 9002749775282748817420) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 155655) (lf 3326229) (lf 8560136003903971360780) (lf 155655)) (node (lf 8117414157133615890572) (lf 6862891436130552741904) (lf 8560226107782356140102) (lf 8117414157133615890572)) (node (lf 127008023109831) (lf 1080963973643862070) (lf 127008023109831) (lf 127008023109831)) (node (lf 15906676901) (lf 103360468844592) (lf 15906676901) (lf 15906676901))) (node (node (lf 83572078723204) (lf 3457353) (lf 8560199058696801173524) (lf 83572078723204)) (node (lf 1035927981061849222) (lf 138548666662936) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8191291231262545068174) (lf 105014501302310) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16175194287) (lf 1044943972181205062) (lf 16175194287) (lf 16175194287))) (node (node (lf 114909770817677) (lf 3441023) (lf 9003056033251550101540) (lf 114909770817677)) (node (lf 63225878470707) (lf 8043708243428550230044) (lf 63225878470707) (lf 63225878470707)) (node (lf 16443416787) (lf 1004411577950584844) (lf 16443416787) (lf 16443416787)) (node (lf 2007269) (lf 8117197971152999383048) (lf 2007269) (lf 2007269))) (node (node (lf 31337759285257) (lf 1335372) (lf 990895278289027120) (lf 31337759285257)) (node (lf 12416639129) (lf 138550143057966) (lf 12416639129) (lf 12416639129)) (node (lf 68725718556749) (lf 860290893927120932) (lf 68725718556749) (lf 68725718556749)) (node (lf 139104664527037) (lf 7748461248061741924360) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 1597587) (lf 3260709) (lf 9003056020057410568204) (lf 1597587)) (node (lf 1237135) (lf 131951059927056) (lf 9003056058540317540434) (lf 1237135)) (node (lf 50033081294923) (lf 6443073600) (lf 50033081294923) (lf 50033081294923)) (node (lf 9076870068535266164902) (lf 134155384815664) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 13624369291) (lf 3408215) (lf 6789149506826970382372) (lf 13624369291)) (node (lf 57728185999397) (lf 7896134288639582126104) (lf 57728185999397) (lf 57728185999397)) (node (lf 7583965261) (lf 738665112055087112) (lf 7583965261) (lf 7583965261)) (node (lf 111225344864161882050265136) (lf 1098989372571549770) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 14161191059) (lf 1080971122617221136) (lf 7674674288259443916838) (lf 14161191059)) (node (lf 16443187379) (lf 622632) (lf 16443187379) (lf 16443187379)) (node (lf 16577650899) (lf 1098983321835044876) (lf 16577650899) (lf 16577650899)) (node (lf 16577781943) (lf 8707529810309797806088) (lf 16577781943) (lf 16577781943))) (node (node (lf 10805780617) (lf 927848737299611694) (lf 990907372917112880) (lf 10805780617)) (node (lf 102816351084699) (lf 13825065024) (lf 102816351084699) (lf 102816351084699)) (node (lf 778331) (lf 1062954526426628132) (lf 778331) (lf 778331)) (node (lf 2105595) (lf 8560199052099731406856) (lf 2105595) (lf 2105595)))) (node (node (node (lf 10000375941) (lf 3326257) (lf 765693303735009300) (lf 10000375941)) (node (lf 6510092321) (lf 954842292282884112) (lf 6510092321) (lf 6510092321)) (node (lf 8634058124478159274122) (lf 116554675683404) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 15906726059) (lf 1098983324385181746) (lf 15906726059) (lf 15906726059))) (node (node (lf 79174300680324) (lf 3539297) (lf 1044925280483147812) (lf 79174300680324)) (node (lf 1053937981793255562) (lf 85766202261532) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1728595) (lf 1004417075240370184) (lf 1728595) (lf 1728595)) (node (lf 1153054011597586640) (lf 1062964973599031378) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 10268876947) (lf 954870333855924252) (lf 846770192460939306) (lf 10268876947)) (node (lf 16443023509) (lf 100062001020968) (lf 16443023509) (lf 16443023509)) (node (lf 104576584825608357357961242) (lf 860290892853379092) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2056315) (lf 8560036922513145774088) (lf 2056315) (lf 2056315))) (node (node (lf 12550627467) (lf 116553870311459) (lf 9002947954557074407474) (lf 12550627467)) (node (lf 139100906021021) (lf 131955220676686) (lf 139100906021021) (lf 139100906021021)) (node (lf 13060808272824844976162) (lf 1004417077253636134) (lf 13060808272824844976162) (lf 13060808272824844976162)) (node (lf 8658067553) (lf 666609713886167052) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 7305658333200028598407) (lf 3277117) (lf 1044916484390125588) (lf 7305658333200028598407)) (node (lf 10773348921001831055364) (lf 837753097467265048) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 59929625468941) (lf 981897974907617358) (lf 59929625468941) (lf 59929625468941)) (node (lf 139104396091621) (lf 1099000916973879352) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 13892968591) (lf 3506545) (lf 8707709969688055742500) (lf 13892968591)) (node (lf 1071961176664227982) (lf 138548935098396) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 8043744303020015894674) (lf 1004384090159480844) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 9224480056519836713138) (lf 1099005865245966440) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 5838675991) (lf 117660831105064) (lf 990889780730806320) (lf 5838675991)) (node (lf 135801968418983) (lf 1080977167783411752) (lf 135801968418983) (lf 135801968418983)) (node (lf 53332555817045) (lf 1044916484390510612) (lf 53332555817045) (lf 53332555817045)) (node (lf 68727329366077) (lf 936823494652854280) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 103914386186381) (lf 981902372551442467) (lf 8707800052675719594040) (lf 103914386186381)) (node (lf 96718788228421268288241712) (lf 9297978763947629002798) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 8929278100447367282850) (lf 860290894329774122) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3350935) (lf 9002758782482003574796) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1138821) (lf 3375389) (lf 7674755338759085572108) (lf 1138821)) (node (lf 221199) (lf 9664004112) (lf 8117504252211544850506) (lf 221199)) (node (lf 1035941177349128326) (lf 1080963973644025910) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7047274567) (lf 111063492804656) (lf 7047274567) (lf 7047274567))) (node (node (lf 2885787659) (lf 3391821) (lf 8560226080294565445652) (lf 2885787659)) (node (lf 22542605918217) (lf 8043618169236979400728) (lf 22542605918217) (lf 22542605918217)) (node (lf 1712209) (lf 105015977697340) (lf 1712209) (lf 1712209)) (node (lf 16040911023) (lf 1098987168514957382) (lf 16040911023) (lf 16040911023))) (node (node (lf 936828446616682632) (lf 107212047712272) (lf 8707628905994274553894) (lf 936828446616682632)) (node (lf 11289920815357025861650) (lf 9298113862040845713436) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 134704470319253) (lf 945860934504169484) (lf 134704470319253) (lf 134704470319253)) (node (lf 16980549845) (lf 6051198663690790535176) (lf 16980549845) (lf 16980549845))) (node (node (lf 10330428900450345582600) (lf 14362632278) (lf 990900775847247920) (lf 10330428900450345582600)) (node (lf 33539064487963) (lf 116560447045686) (lf 33539064487963) (lf 33539064487963)) (node (lf 105181121531399715726983244) (lf 909832139095752740) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 9445872513900345131196) (lf 7305757404690416893960) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 1409359877) (lf 3211559) (lf 738671705970737172) (lf 1409359877)) (node (lf 1826959) (lf 837748699823554576) (lf 1826959) (lf 1826959)) (node (lf 50032947060747) (lf 1080980466318344256) (lf 50032947060747) (lf 50032947060747)) (node (lf 7584161833) (lf 1004411580500721714) (lf 7584161833) (lf 7584161833))) (node (node (lf 42333143932939) (lf 3391835) (lf 8560036937906308562980) (lf 42333143932939)) (node (lf 57727649128457) (lf 8855392002071987912728) (lf 57727649128457) (lf 57727649128457)) (node (lf 62127843418129) (lf 105012487651336) (lf 62127843418129) (lf 62127843418129)) (node (lf 132507192107241) (lf 1004418179583852624) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 14161240211) (lf 878297595049787416) (lf 7674692302657953431590) (lf 14161240211)) (node (lf 12013838485) (lf 14630469672) (lf 12013838485) (lf 12013838485)) (node (lf 16577650839) (lf 738671709124853780) (lf 16577650839) (lf 16577650839)) (node (lf 2023657) (lf 6789140484234552836104) (lf 2023657) (lf 2023657))) (node (node (lf 1946378259) (lf 927848737836482614) (lf 1062970465587003440) (lf 1946378259)) (node (lf 9224227824150620029098) (lf 786496) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1827031) (lf 1098968476817285156) (lf 1827031) (lf 1827031)) (node (lf 2105535) (lf 8707800026287440527368) (lf 2105535) (lf 2105535)))) (node (node (node (lf 2617319431) (lf 3309875) (lf 7674611227969055965204) (lf 2617319431)) (node (lf 303139) (lf 981863890047156240) (lf 303139) (lf 303139)) (node (lf 7315497035) (lf 1080981565829988428) (lf 7315497035) (lf 7315497035)) (node (lf 16846250155) (lf 1004411580903374904) (lf 16846250155) (lf 16846250155))) (node (node (lf 1171471) (lf 3309923) (lf 9002812838871671652388) (lf 1171471)) (node (lf 26941189349415) (lf 1134992876326158364) (lf 26941189349415) (lf 26941189349415)) (node (lf 50033618214931) (lf 990866691188293640) (lf 50033618214931) (lf 50033618214931)) (node (lf 7986896947) (lf 1098993765584724050) (lf 7986896947) (lf 7986896947))) (node (node (lf 10537345173) (lf 1335336) (lf 1044928579018031146) (lf 10537345173)) (node (lf 1098979476094877844) (lf 1135009369000722472) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 121510733439131) (lf 1004411578487455764) (lf 121510733439131) (lf 121510733439131)) (node (lf 16980599027) (lf 6936741458422261956616) (lf 16980599027) (lf 16980599027))) (node (node (lf 1286173) (lf 138546787221539) (lf 9003056040948131495986) (lf 1286173)) (node (lf 532543) (lf 138552693194836) (lf 532543) (lf 532543)) (node (lf 1876163) (lf 1004423674323501094) (lf 1876163) (lf 1876163)) (node (lf 8657838145) (lf 8117234002149041668108) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 1140924421) (lf 3440961) (lf 7453286327881157722132) (lf 1140924421)) (node (lf 30239724216359) (lf 83569326489624) (lf 30239724216359) (lf 30239724216359)) (node (lf 100949364644900102929465358) (lf 9298140914424935563348) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 138554573168874) (lf 1062954528037240892) (lf 138554573168874) (lf 138554573168874))) (node (node (lf 44531361882121) (lf 3277173) (lf 9002902910864219226148) (lf 44531361882121)) (node (lf 62125695688745) (lf 9297978754052024352796) (lf 62125695688745) (lf 62125695688745)) (node (lf 1744981) (lf 860278797688422412) (lf 1744981) (lf 1744981)) (node (lf 1675407238955417684) (lf 1099008059235991647) (lf 1675407238955417684) (lf 1675407238955417684))) (node (node (lf 12282175639) (lf 131954482479144) (lf 891813885987192880) (lf 12282175639)) (node (lf 9076653869361651925142) (lf 131948912312360) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 51133398294605) (lf 1062972117538930708) (lf 51133398294605) (lf 51133398294605)) (node (lf 114852675792889672121417788) (lf 1098953083654111240) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 121506840682645) (lf 119857706958938) (lf 9003002001051137835064) (lf 121506840682645)) (node (lf 1630403) (lf 95662612414510) (lf 1630403) (lf 1630403)) (node (lf 860261) (lf 1004418177033715754) (lf 860261) (lf 860261)) (node (lf 3244301) (lf 909804095509233676) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1138823) (lf 3522845) (lf 9002920912068589207564) (lf 1138823)) (node (lf 1319063) (lf 954842291477217296) (lf 8560280153176907939914) (lf 1319063)) (node (lf 860231) (lf 954865382027067450) (lf 860231) (lf 860231)) (node (lf 16577798375) (lf 122609640030256) (lf 16577798375) (lf 16577798375))) (node (node (lf 5033517067) (lf 3457359) (lf 9002956945263654748180) (lf 5033517067)) (node (lf 57727649128487) (lf 1080947480969347096) (lf 57727649128487) (lf 57727649128487)) (node (lf 44535523155985) (lf 129755190755423) (lf 44535523155985) (lf 44535523155985)) (node (lf 70926084186217) (lf 990902981514461258) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 1204243) (lf 89619861962768) (lf 909818389160394790) (lf 1204243)) (node (lf 12550824083) (lf 981870487116922908) (lf 12550824083) (lf 12550824083)) (node (lf 134705007206549) (lf 990868890211549196) (lf 134705007206549) (lf 134705007206549)) (node (lf 7986667575) (lf 6567707497755597504520) (lf 7986667575) (lf 7986667575))) (node (node (lf 101715094462601) (lf 1335392) (lf 990902974870536240) (lf 101715094462601)) (node (lf 94905178124558541550665754) (lf 131953610063926) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 138553297944788) (lf 1004417077119418404) (lf 138553297944788) (lf 138553297944788)) (node (lf 9445872510601273245884) (lf 8117414143935113560072) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 2483134469) (lf 3244331) (lf 7748371182666264117268) (lf 2483134469)) (node (lf 2214830097) (lf 927820693310636048) (lf 2214830097) (lf 2214830097)) (node (lf 12175328519691929477130) (lf 1135039055815114816) (lf 12175328519691929477130) (lf 12175328519691929477130)) (node (lf 131957033582820) (lf 945860937054306354) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 9887797105876965343236) (lf 3277149) (lf 8707628904894762926116) (lf 9887797105876965343236)) (node (lf 32438747488267) (lf 981868288093667352) (lf 32438747488267) (lf 32438747488267)) (node (lf 62128917192721) (lf 1004403881100640264) (lf 62128917192721) (lf 62128917192721)) (node (lf 132507057856721) (lf 1098992671106433104) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 46731190542357) (lf 927848735823216664) (lf 8560226090190170095654) (lf 46731190542357)) (node (lf 12685090965) (lf 819750793317302312) (lf 12685090965) (lf 12685090965)) (node (lf 1761493) (lf 860280997248581652) (lf 1761493) (lf 1761493)) (node (lf 2105589) (lf 8117306057544056471560) (lf 2105589) (lf 2105589))) (node (node (lf 3959644171) (lf 954870335869190202) (lf 9002839868166017318962) (lf 3959644171)) (node (lf 1548349) (lf 14227767372) (lf 1548349) (lf 1548349)) (node (lf 12987084341976450695200) (lf 860285396503117862) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2056383) (lf 9002956938666584981512) (lf 2056383) (lf 2056383)))) (node (node (node (lf 10134560903) (lf 3522871) (lf 9002776801278559600660) (lf 10134560903)) (node (lf 1351843) (lf 702645109048705048) (lf 1351843) (lf 1351843)) (node (lf 59928551710733) (lf 131948912312396) (lf 59928551710733) (lf 59928551710733)) (node (lf 68727060930637) (lf 945860937456959544) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 9731956875) (lf 3244397) (lf 7674674287159932289060) (lf 9731956875)) (node (lf 91277957943849737030778894) (lf 10469507100) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 12470512453668838203410) (lf 1044957718224109576) (lf 12470512453668838203410) (lf 12470512453668838203410)) (node (lf 16846332147) (lf 1062970471157170268) (lf 16846332147) (lf 16846332147))) (node (node (lf 10537312389) (lf 107214597963816) (lf 7453331375972059414570) (lf 10537312389)) (node (lf 31339772796967) (lf 131948912050216) (lf 31339772796967) (lf 31339772796967)) (node (lf 120410684874907) (lf 1004417076045676564) (lf 120410684874907) (lf 120410684874907)) (node (lf 16846315739) (lf 8560054936911655288840) (lf 16846315739) (lf 16846315739))) (node (node (lf 51129237020685) (lf 963883575726948387) (lf 7674737348549831868472) (lf 51129237020685)) (node (lf 1564859) (lf 131956025983066) (lf 1564859) (lf 1564859)) (node (lf 1892547) (lf 1062954526560845862) (lf 1892547) (lf 1892547)) (node (lf 3162371) (lf 738667307924226060) (lf 3162371) (lf 3162371)))) (node (node (node (lf 2751602697) (lf 3547567) (lf 8560090972305744085012) (lf 2751602697)) (node (lf 88859811084653856798556166) (lf 102264782405656) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 114912858300559) (lf 981902372954128470) (lf 114912858300559) (lf 114912858300559)) (node (lf 7584211023) (lf 1004413780866187334) (lf 7584211023) (lf 7584211023))) (node (node (lf 82209907356971112272592904) (lf 3449251) (lf 8707800041680603316260) (lf 82209907356971112272592904)) (node (lf 35737416572945) (lf 1080949679992602652) (lf 35737416572945) (lf 35737416572945)) (node (lf 7852433491) (lf 105012756086796) (lf 7852433491) (lf 7852433491)) (node (lf 16980549875) (lf 6272523563778688778248) (lf 16980549875) (lf 16980549875))) (node (node (lf 12282159239) (lf 13087653934) (lf 990893079265738800) (lf 12282159239)) (node (lf 35737953558569) (lf 11677466670) (lf 35737953558569) (lf 35737953558569)) (node (lf 51133398229021) (lf 860278799299035172) (lf 51133398229021) (lf 51133398229021)) (node (lf 139105067180221) (lf 7674647250169005228040) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 121506572181645) (lf 131952334995552) (lf 7674755365147364638780) (lf 121506572181645)) (node (lf 827469) (lf 1080959575597350958) (lf 827469) (lf 827469)) (node (lf 7315693605) (lf 1044957720505810986) (lf 7315693605) (lf 7315693605)) (node (lf 3375377) (lf 1062926485121531916) (lf 3375377) (lf 3375377)))))) (node (node (node (node (node (lf 155653) (lf 3195157) (lf 7305757406889440149516) (lf 155653)) (node (lf 8117414157133615939732) (lf 684626310882066448) (lf 8707908141265799938108) (lf 8117414157133615939732)) (node (lf 5839118407) (lf 9297996782744185028662) (lf 5839118407) (lf 5839118407)) (node (lf 16443580645) (lf 105015306240048) (lf 16443580645) (lf 16443580645))) (node (node (lf 684626317392527492) (lf 3342661) (lf 8560181044298291658772) (lf 684626317392527492)) (node (lf 819750800901554310) (lf 117657945423896) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 131405532717199) (lf 105012488036360) (lf 131405532717199) (lf 131405532717199)) (node (lf 16175194347) (lf 990900776048754758) (lf 16175194347) (lf 16175194347))) (node (node (lf 114908697059465) (lf 3539325) (lf 8707854084876131860516) (lf 114908697059465)) (node (lf 11216124826914795094032) (lf 981870486714155036) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 64327672045589) (lf 1004406080392364044) (lf 64327672045589) (lf 64327672045589)) (node (lf 16980549861) (lf 7453115184498247565320) (lf 16980549861) (lf 16980549861))) (node (node (lf 13745439023113) (lf 1335360) (lf 909830483788398640) (lf 13745439023113)) (node (lf 1405158271937216536) (lf 119858445107246) (lf 1405158271937216536) (lf 1405158271937216536)) (node (lf 68725987057741) (lf 860285396368900132) (lf 68725987057741) (lf 68725987057741)) (node (lf 141304224653501) (lf 6936804508817045258248) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 1335435) (lf 3178789) (lf 8560280119092047478796) (lf 1335435)) (node (lf 1269903) (lf 9664299024) (lf 8707908152260916215888) (lf 1269903)) (node (lf 860169) (lf 116553870311488) (lf 860169) (lf 860169)) (node (lf 16577781959) (lf 129755190755376) (lf 16577781959) (lf 16577781959))) (node (node (lf 11476787339) (lf 3293523) (lf 9003056024455457079316) (lf 11476787339)) (node (lf 26940786647049) (lf 83569326784536) (lf 26940786647049) (lf 26940786647049)) (node (lf 53331750412305) (lf 666607518017028104) (lf 53331750412305) (lf 53331750412305)) (node (lf 70926084153393) (lf 1044957722653294666) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 10134659219) (lf 89619862126608) (lf 6936777503711955402790) (lf 10134659219)) (node (lf 12685090995) (lf 12214255656) (lf 12685090995) (lf 12685090995)) (node (lf 12618104422856248672278) (lf 1062954524816015372) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16577880279) (lf 7748299118475156291592) (lf 16577880279) (lf 16577880279))) (node (node (lf 10268876937) (lf 16913031292) (lf 1044949469739221040) (lf 10268876937)) (node (lf 138001394393267) (lf 131953878499386) (lf 138001394393267) (lf 138001394393267)) (node (lf 138553297895580) (lf 1004423674189283364) (lf 138553297895580) (lf 138553297895580)) (node (lf 1007727) (lf 8560181037701221892104) (lf 1007727) (lf 1007727)))) (node (node (node (lf 9463472261) (lf 3506479) (lf 747678905225494548) (lf 9463472261)) (node (lf 6509830169) (lf 7822347307946563190800) (lf 6509830169) (lf 6509830169)) (node (lf 981897982089117834) (lf 1135020364117164108) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16040960235) (lf 1044957721042681906) (lf 16040960235) (lf 16040960235))) (node (node (lf 86321394720901) (lf 3473761) (lf 909817289648767012) (lf 86321394720901)) (node (lf 129205167055019) (lf 783712100156768284) (lf 129205167055019) (lf 129205167055019)) (node (lf 131955422773392) (lf 1004411577682149384) (lf 131955422773392) (lf 131955422773392)) (node (lf 1085498367919587536) (lf 1044950575089516626) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 10182981046450943836164) (lf 10940022812) (lf 9003056034351061729318) (lf 10182981046450943836164)) (node (lf 12684927125) (lf 837769590141796392) (lf 12684927125) (lf 12684927125)) (node (lf 1794139) (lf 1004400583371014164) (lf 1794139) (lf 1794139)) (node (lf 2105529) (lf 6567788562548890320904) (lf 2105529) (lf 2105529))) (node (node (lf 14698127515) (lf 138549404860480) (lf 8560199075189475590194) (lf 14698127515)) (node (lf 1423205656064114716) (lf 16912449612) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 876647) (lf 909832139229970470) (lf 876647) (lf 876647)) (node (lf 1958079) (lf 9003074032256896827400) (lf 1958079) (lf 1958079)))) (node (node (node (lf 11208417415) (lf 3506491) (lf 936830091722620948) (lf 11208417415)) (node (lf 1315073083908046852) (lf 10200875032) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 7315628109) (lf 8043744299713359953998) (lf 7315628109) (lf 7315628109)) (node (lf 13429788191944845590604) (lf 1044957721445335096) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 13892706443) (lf 3441009) (lf 7453331372673524531236) (lf 13892706443)) (node (lf 855780147877691534) (lf 119857237147676) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 120410953375891) (lf 1098953083654496264) (lf 120410953375891) (lf 120410953375891)) (node (lf 16846315731) (lf 1099000919389798492) (lf 16846315731) (lf 16846315731))) (node (node (lf 1677910035) (lf 113262784528424) (lf 9003056036550084984874) (lf 1677910035)) (node (lf 101717107859607) (lf 131948912148520) (lf 101717107859607) (lf 101717107859607)) (node (lf 9224371956933029609626) (lf 990873288258060308) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 9298289549712696230074) (lf 846751500763267080) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 85837127663781805736230924) (lf 116559172075604) (lf 8560199078488010473528) (lf 85837127663781805736230924)) (node (lf 35737953509409) (lf 819750794793762862) (lf 35737953509409) (lf 35737953509409)) (node (lf 1990851) (lf 122606955397162) (lf 1990851) (lf 1990851)) (node (lf 3293443) (lf 747674507178983436) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 155659) (lf 3375385) (lf 8707709956493916209164) (lf 155659)) (node (lf 270359) (lf 702640711002193936) (lf 8707854103567829532742) (lf 270359)) (node (lf 118211393151111) (lf 954863183003811894) (lf 118211393151111) (lf 118211393151111)) (node (lf 16443547813) (lf 122608163455024) (lf 16443547813) (lf 16443547813))) (node (node (lf 83572548509830) (lf 3162443) (lf 8707773011286746021908) (lf 83572548509830)) (node (lf 8486322024707295297670) (lf 783709903146827800) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8781650092566125297806) (lf 105014769737770) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16040943823) (lf 1044957722384859206) (lf 16040943823) (lf 16040943823))) (node (node (lf 114909770817673) (lf 13086556195) (lf 9003074047650059616292) (lf 114909770817673)) (node (lf 11289668611578869858322) (lf 8043735265026314502172) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 14295916693) (lf 909832137485139980) (lf 14295916693) (lf 14295916693)) (node (lf 2007253) (lf 8559919828922833928200) (lf 2007253) (lf 2007253))) (node (node (lf 10330428900450345598996) (lf 13825761358) (lf 1044938474622779440) (lf 10330428900450345598996)) (node (lf 1515673) (lf 102266795671606) (lf 1515673) (lf 1515673)) (node (lf 51132995575837) (lf 891817740586237988) (lf 51132995575837) (lf 51132995575837)) (node (lf 139104664395965) (lf 8560117987306438590472) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 7158066364012550996100) (lf 3309861) (lf 9003074034455920082956) (lf 7158066364012550996100)) (node (lf 1564823) (lf 138548129792016) (lf 9003074085033454960744) (lf 1564823)) (node (lf 58829174317131) (lf 131948912148544) (lf 58829174317131) (lf 58829174317131)) (node (lf 1908841) (lf 860288695843356722) (lf 1908841) (lf 1908841))) (node (node (lf 13624500363) (lf 3424599) (lf 6936723459416915230756) (lf 13624500363)) (node (lf 57727112224777) (lf 9298086838244058185752) (lf 57727112224777) (lf 57727112224777)) (node (lf 5436448785) (lf 1004392885984198664) (lf 5436448785) (lf 5436448785)) (node (lf 111225898279995991998988336) (lf 1098989367538212938) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 12013723795) (lf 107212584583192) (lf 8560118003799113007142) (lf 12013723795)) (node (lf 12685041829) (lf 13825065000) (lf 12685041829) (lf 12685041829)) (node (lf 14430134423) (lf 1098955282677751820) (lf 14430134423) (lf 14430134423)) (node (lf 16577650871) (lf 9002677715489687502856) (lf 16577650871) (lf 16577650871))) (node (node (lf 12416393353) (lf 963877534318641198) (lf 1044950569250865200) (lf 12416393353)) (node (lf 138001260109995) (lf 14227767360) (lf 138001260109995) (lf 138001260109995)) (node (lf 778327) (lf 1062939679261450276) (lf 778327) (lf 778327)) (node (lf 2105591) (lf 8707773004689676255240) (lf 2105591) (lf 2105591)))) (node (node (node (lf 11074117765) (lf 3162419) (lf 6567806583544469602324) (lf 11074117765)) (node (lf 10805813401) (lf 8855391997673941401616) (lf 10805813401) (lf 10805813401)) (node (lf 5436448843) (lf 1135023662652096588) (lf 5436448843) (lf 5436448843)) (node (lf 16040943819) (lf 1099000916571226162) (lf 16040943819) (lf 16040943819))) (node (node (lf 85771571798154) (lf 3162467) (lf 1062939679261065252) (lf 85771571798154)) (node (lf 1053944578863022218) (lf 85767007567900) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 50033618231379) (lf 945860934235734024) (lf 50033618231379) (lf 50033618231379)) (node (lf 1990771) (lf 1062964968028889170) (lf 1990771) (lf 1990771))) (node (node (lf 10537312403) (lf 981870486713819164) (lf 909820588183650346) (lf 10537312403)) (node (lf 846777896962130068) (lf 1135007169977434152) (lf 846777896962130068) (lf 846777896962130068)) (node (lf 104576584825608357357895706) (lf 1004406080929234964) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8389615707) (lf 8707610875103090622472) (lf 8389615707) (lf 8389615707))) (node (node (lf 14698111115) (lf 117660831105100) (lf 9002956961756329164850) (lf 14698111115)) (node (lf 16980091037) (lf 117661971955796) (lf 16980091037) (lf 16980091037)) (node (lf 1892581) (lf 945860936248999974) (lf 1892581) (lf 1892581)) (node (lf 8658067521) (lf 6567707499954620760076) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 1122313) (lf 3350935) (lf 1062930883168043028) (lf 1122313)) (node (lf 1315106069256880132) (lf 83567179005976) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 100344827939109294114947084) (lf 8043744303011894837332) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1135039063399416036) (lf 945860937725395004) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 7600842263877932630150) (lf 3539313) (lf 7748524313849688014884) (lf 7600842263877932630150)) (node (lf 8781505959233624260750) (lf 783712101364776988) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8929188018558074372242) (lf 860277698176778252) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 2007157) (lf 1099005860212703327) (lf 2007157) (lf 2007157))) (node (node (lf 5838921751) (lf 119859854393384) (lf 1044932977064558640) (lf 5838921751)) (node (lf 135801968418967) (lf 116554675683368) (lf 135801968418967) (lf 135801968418967)) (node (lf 53332555817037) (lf 1044957719029415956) (lf 53332555817037) (lf 53332555817037)) (node (lf 68727329235005) (lf 990866690986606600) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 121506572230797) (lf 117658683703382) (lf 8117513249515194957880) (lf 121506572230797)) (node (lf 96718788228421268288241696) (lf 837765192497971246) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1876069) (lf 1004411579963850794) (lf 1876069) (lf 1876069)) (node (lf 3211529) (lf 828739301008605196) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1204357) (lf 3391773) (lf 8117477196528920117260) (lf 1204357)) (node (lf 188431) (lf 819734300642836496) (lf 8560226109981379395658) (lf 188431)) (node (lf 1035945575395639430) (lf 102261024358458) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7047274535) (lf 122609103093808) (lf 7047274535) (lf 7047274535))) (node (node (lf 5033271307) (lf 3359055) (lf 8707800032884510294036) (lf 5033271307)) (node (lf 57727112241189) (lf 963853888912883736) (lf 57727112241189) (lf 57727112241189)) (node (lf 5436465229) (lf 115461539487826) (lf 5436465229) (lf 5436465229)) (node (lf 16040714415) (lf 1099000917913403462) (lf 16040714415) (lf 16040714415))) (node (node (lf 936836693155233932) (lf 10939924496) (lf 801731996492890150) (lf 936836693155233932)) (node (lf 12550856883) (lf 8043744272225569259548) (lf 12550856883) (lf 12550856883)) (node (lf 16443482325) (lf 945832893937762316) (lf 16443482325) (lf 16443482325)) (node (lf 16443547861) (lf 6124985639985762959368) (lf 16443547861) (lf 16443547861))) (node (node (lf 84122774184073) (lf 14362894422) (lf 1044943972181000240) (lf 84122774184073)) (node (lf 32439015923739) (lf 117659958689846) (lf 32439015923739) (lf 32439015923739)) (node (lf 139103053766869) (lf 909817291058266148) (lf 139103053766869) (lf 139103053766869)) (node (lf 9445872513900345000124) (lf 7453331357280361742344) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 2483101701) (lf 3309863) (lf 6789140490831622602772) (lf 2483101701)) (node (lf 8191210140627507527822) (lf 9297996761853464100880) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 58829979639883) (lf 1135023662652096576) (lf 58829979639883) (lf 58829979639883)) (node (lf 13282160193960349040680) (lf 1004413779524010034) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 15944059559941) (lf 3440987) (lf 8707610890496253411364) (lf 15944059559941)) (node (lf 57728185999369) (lf 9298113859841822457880) (lf 57728185999369) (lf 57728185999369)) (node (lf 7584096337) (lf 122604673695752) (lf 7584096337) (lf 7584096337)) (node (lf 132507192107217) (lf 1004423677142073424) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 14161436819) (lf 878301993096364056) (lf 8560181054193896308774) (lf 14161436819)) (node (lf 16443138213) (lf 786472) (lf 16443138213) (lf 16443138213)) (node (lf 135804116164807) (lf 1004392886789505044) (lf 135804116164807) (lf 135804116164807)) (node (lf 16577798329) (lf 6936714436824497684488) (lf 16577798329) (lf 16577798329))) (node (node (lf 1946378251) (lf 107214598307894) (lf 1098999263142838320) (lf 1946378251)) (node (lf 9224227824150620029082) (lf 16107044928) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1827023) (lf 1099000915631702052) (lf 1827023) (lf 1827023)) (node (lf 2056439) (lf 9002947931467330224136) (lf 2056439) (lf 2056439)))) (node (node (node (lf 2617368583) (lf 3326259) (lf 7748398204264028389396) (lf 2617368583)) (node (lf 319523) (lf 1080943082923098128) (lf 319523) (lf 319523)) (node (lf 5167996941) (lf 1135024762163740748) (lf 5167996941) (lf 5167996941)) (node (lf 15772246187) (lf 909832140437930040) (lf 15772246187) (lf 15772246187))) (node (node (lf 3154255887) (lf 3342691) (lf 6936804524210208047140) (lf 3154255887)) (node (lf 25841409253391) (lf 95667980976156) (lf 25841409253391) (lf 25841409253391)) (node (lf 12470512453668972429395) (lf 1004423672310235144) (lf 12470512453668972429395) (lf 12470512453668972429395)) (node (lf 8255332403) (lf 1099000918718709842) (lf 8255332403) (lf 8255332403))) (node (node (lf 117108525703317) (lf 1597480) (lf 6936777505910978658346) (lf 117108525703317)) (node (lf 1098981675118133396) (lf 5100797992) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 138003542139083) (lf 909832138022010900) (lf 138003542139083) (lf 138003542139083)) (node (lf 16980599019) (lf 7305676339897124077576) (lf 16980599019) (lf 16980599019))) (node (node (lf 33537051025429) (lf 138549404860492) (lf 9003074055346641010738) (lf 33537051025429)) (node (lf 516155) (lf 14362083414) (lf 516155) (lf 516155)) (node (lf 1876131) (lf 1044940128051331110) (lf 1876131) (lf 1876131)) (node (lf 2105597) (lf 8559955859918876213260) (lf 2105597) (lf 2105597)))) (node (node (node (lf 2751537157) (lf 3473729) (lf 7674647256766074994708) (lf 2751537157)) (node (lf 30239724199943) (lf 1134990677302902808) (lf 30239724199943) (lf 30239724199943)) (node (lf 100949364644900102929432590) (lf 1080980466318442580) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 138554371817700) (lf 1098983325056270396) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 44533509398541) (lf 3309941) (lf 8117477209723059650596) (lf 44533509398541)) (node (lf 35737416622097) (lf 837755299040804892) (lf 35737416622097) (lf 35737416622097)) (node (lf 6241820755) (lf 1004393985764278284) (lf 6241820755) (lf 6241820755)) (node (lf 1675403390463279188) (lf 1099008066416705644) (lf 1675403390463279188) (lf 1675403390463279188))) (node (node (lf 14429659287) (lf 138549404860456) (lf 909828284765110320) (lf 14429659287)) (node (lf 9076653869361651826838) (lf 138546787385384) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 68725718605909) (lf 1098983322371915796) (lf 68725718605909) (lf 68725718605909)) (node (lf 139105067245805) (lf 6936777487219280986120) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 103914654638221) (lf 119859854442586) (lf 8707908139066776682552) (lf 103914654638221)) (node (lf 1663171) (lf 954858784151830574) (lf 1663171) (lf 1663171)) (node (lf 7047258149) (lf 990896932791222314) (lf 7047258149) (lf 7047258149)) (node (lf 3260685) (lf 936825693676109836) (lf 3260685) (lf 3260685))))) (node (node (node (node (lf 1204359) (lf 3359007) (lf 8117504218126684389388) (lf 1204359)) (node (lf 1319055) (lf 79171279978512) (lf 8707854105766852788298) (lf 1319055)) (node (lf 581641) (lf 963872581281824826) (lf 581641) (lf 581641)) (node (lf 15638257863) (lf 120959097602096) (lf 15638257863) (lf 15638257863))) (node (node (lf 9597722763) (lf 3490127) (lf 8560280123490093989908) (lf 9597722763)) (node (lf 31338833174537) (lf 1134990677303099416) (lf 31338833174537) (lf 31338833174537)) (node (lf 6510223439) (lf 134153237332063) (lf 6510223439) (lf 6510223439)) (node (lf 62129722695761) (lf 1004423676739420234) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 3422724115) (lf 107212048007184) (lf 936839987327270950) (lf 3422724115)) (node (lf 16308986035) (lf 9298140883638609985564) (lf 16308986035) (lf 16308986035)) (node (lf 1098999269653364884) (lf 1004423672578670604) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 2023667) (lf 6936642379230459625480) (lf 2023667) (lf 2023667))) (node (node (lf 10268893321) (lf 1597536) (lf 1044946171204288560) (lf 10268893321)) (node (lf 94905178124558541550600218) (lf 12482773050) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 121510666338460) (lf 945860936114782244) (lf 121510666338460) (lf 121510666338460)) (node (lf 1056891) (lf 8560136001704948105224) (lf 1056891) (lf 1056891)))) (node (node (node (lf 106501) (lf 3260715) (lf 8117306064141126238228) (lf 106501)) (node (lf 4362346525) (lf 963849490866470928) (lf 4362346525) (lf 4362346525)) (node (lf 12175328519692063694858) (lf 954876376337989708) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 1925227) (lf 1004418177570586674) (lf 1925227) (lf 1925227))) (node (node (lf 9887797112474236461066) (lf 3318163) (lf 9002776810074652622884) (lf 9887797112474236461066)) (node (lf 10994520702000933650442) (lf 9298140881439586730008) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 132505178595473) (lf 860290892048072712) (lf 132505178595473) (lf 132505178595473)) (node (lf 141303419347153) (lf 1099000918584492112) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 10182728842672787832836) (lf 963859940656201752) (lf 8707800042780114944038) (lf 10182728842672787832836)) (node (lf 16443220153) (lf 95661806960680) (lf 16443220153) (lf 16443220153)) (node (lf 14430150809) (lf 1004396185324437524) (lf 14430150809) (lf 14430150809)) (node (lf 2007273) (lf 8560027915313891016712) (lf 2007273) (lf 2007273))) (node (node (lf 6107389979) (lf 1080971125435793466) (lf 8560136024794692288562) (lf 6107389979)) (node (lf 35738222026781) (lf 14362001484) (lf 35738222026781) (lf 35738222026781)) (node (lf 106390194929471084095471648) (lf 860288695038050342) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 2023663) (lf 8707854069482969071624) (lf 2023663) (lf 2023663)))) (node (node (node (lf 11208302727) (lf 3211577) (lf 801722100888240148) (lf 11208302727)) (node (lf 1368227) (lf 702645109854011416) (lf 1368227) (lf 1368227)) (node (lf 6241787981) (lf 138546787385420) (lf 6241787981) (lf 6241787981)) (node (lf 110016824881924623630630988) (lf 990896933730746424) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 9731956871) (lf 3260781) (lf 7748461263454904713252) (lf 9731956871)) (node (lf 96218744414351) (lf 10469605404) (lf 96218744414351) (lf 96218744414351)) (node (lf 12470512453668972421138) (lf 1062954524547579912) (lf 12470512453668972421138) (lf 12470512453668972421138)) (node (lf 16443662547) (lf 1062970465587028060) (lf 16443662547) (lf 16443662547))) (node (node (lf 14295474325) (lf 107214866432040) (lf 8560181056392919564330) (lf 14295474325)) (node (lf 93696104730989123407855638) (lf 138546787123240) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 138003407855771) (lf 945860935041040404) (lf 138003407855771) (lf 138003407855771)) (node (lf 16846315707) (lf 8707628889501600137224) (lf 16846315707) (lf 16846315707))) (node (node (lf 51131384569877) (lf 113260637192270) (lf 7748524324844804292664) (lf 51131384569877)) (node (lf 1564855) (lf 16107044960) (lf 1564855) (lf 1564855)) (node (lf 1892515) (lf 1062972118746890278) (lf 1892515) (lf 1892515)) (node (lf 3195139) (lf 6789140486433576091660) (lf 3195139) (lf 3195139)))) (node (node (node (lf 2751668233) (lf 3178821) (lf 9002812830075578630164) (lf 2751668233)) (node (lf 88859811120682653817520134) (lf 10201071640) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 131405666967751) (lf 9298140915524447191126) (lf 131405666967751) (lf 131405666967751)) (node (lf 7584210991) (lf 1004417079401119814) (lf 7584210991) (lf 7584210991))) (node (node (lf 82209907429036952849072140) (lf 3187075) (lf 9002947946860493013028) (lf 82209907429036952849072140)) (node (lf 62126769446953) (lf 1134992876326354972) (lf 62126769446953) (lf 62126769446953)) (node (lf 5704933397) (lf 860285394758287372) (lf 5704933397) (lf 5704933397)) (node (lf 16443662549) (lf 630578717843881992) (lf 16443662549) (lf 16443662549))) (node (node (lf 14429642887) (lf 12215148598) (lf 1044936275599491120) (lf 14429642887)) (node (lf 35737953558553) (lf 11677564974) (lf 35737953558553) (lf 35737953558553)) (node (lf 68725718605853) (lf 860280998322323492) (lf 68725718605853) (lf 68725718605853)) (node (lf 139105067049149) (lf 7748434226463977652232) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 121508719730837) (lf 131954482479200) (lf 8560199080687033729084) (lf 121508719730837)) (node (lf 630789) (lf 9298113871936450363438) (lf 630789) (lf 630789)) (node (lf 958565) (lf 1062954526829281322) (lf 958565) (lf 958565)) (node (lf 3457297) (lf 9002812825677532119052) (lf 3457297) (lf 3457297)))))) (node (node (node (node (node (lf 286725) (lf 3277077) (lf 7453331359479384997900) (lf 286725)) (node (lf 8117414157133615939724) (lf 83572547584016) (lf 9003056046445689634876) (lf 8117414157133615939724)) (node (lf 6912925767) (lf 954863182198341686) (lf 6912925767) (lf 6912925767)) (node (lf 15638241445) (lf 105015708942384) (lf 15638241445) (lf 15638241445))) (node (node (lf 684626317392527492) (lf 3375433) (lf 9002902902068126203924) (lf 684626317392527492)) (node (lf 1035927981531652258) (lf 10201333784) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 131405532684431) (lf 105012756471820) (lf 131405532684431) (lf 131405532684431)) (node (lf 16175194343) (lf 1004423676470984774) (lf 16175194343) (lf 16175194343))) (node (node (lf 88520417976457) (lf 3359103) (lf 9003001990056021557284) (lf 88520417976457)) (node (lf 1466419) (lf 85768350040092) (lf 1466419) (lf 1466419)) (node (lf 7852433429) (lf 891817738975625228) (lf 7852433429) (lf 7852433429)) (node (lf 16980549845) (lf 7674476113383164837896) (lf 16980549845) (lf 16980549845))) (node (node (lf 18143619751945) (lf 1597504) (lf 936852081955274800) (lf 18143619751945)) (node (lf 12416639129) (lf 11677728814) (lf 12416639129) (lf 12416639129)) (node (lf 53332555702301) (lf 1004400584444756004) (lf 53332555702301) (lf 53332555702301)) (node (lf 141304224522429) (lf 7305739390291907379208) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 1597579) (lf 3195173) (lf 8707854071681992327180) (lf 1597579)) (node (lf 1564827) (lf 116557896908816) (lf 9003056057440805912656) (lf 1564827)) (node (lf 1477237857751449608) (lf 117653516156992) (lf 1477237857751449608) (lf 1477237857751449608)) (node (lf 16577781927) (lf 129757338239024) (lf 16577781927) (lf 16577781927))) (node (node (lf 13624270987) (lf 3342675) (lf 9003074038853966594068) (lf 13624270987)) (node (lf 57727649128485) (lf 1134990677303197720) (lf 57727649128485) (lf 57727649128485)) (node (lf 62127843434513) (lf 1004384089891045384) (lf 62127843434513) (lf 62127843434513)) (node (lf 62129454063665) (lf 1062960569982378058) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10403094675) (lf 107212048171024) (lf 9002812839971183280166) (lf 10403094675)) (node (lf 12416606373) (lf 12482723880) (lf 12416606373) (lf 12416606373)) (node (lf 12618104422856248573974) (lf 1062926485121916940) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16577880247) (lf 8117233999950018412552) (lf 16577880247) (lf 16577880247))) (node (node (lf 12416393365) (lf 878301994572759086) (lf 1062963868517138480) (lf 12416393365)) (node (lf 103916399583387) (lf 138550948364346) (lf 103916399583387) (lf 103916399583387)) (node (lf 1826911) (lf 1044940127917113380) (lf 1826911) (lf 1826911)) (node (lf 974959) (lf 8707754990291166740488) (lf 974959) (lf 974959)))) (node (node (node (lf 10000343173) (lf 3211569) (lf 7748380189865518874644) (lf 10000343173)) (node (lf 4362346513) (lf 7896134284241535614992) (lf 4362346513) (lf 4362346513)) (node (lf 1053955576127045770) (lf 963886874261880908) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16846266603) (lf 1062954527366152242) (lf 16846266603) (lf 16846266603))) (node (node (lf 702640716170477700) (lf 3490145) (lf 936838887815643172) (lf 702640716170477700)) (node (lf 837765199679471754) (lf 819740897712603164) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 131955422773392) (lf 1004413776705437704) (lf 131955422773392) (lf 131955422773392)) (node (lf 1153054011731837136) (lf 1044950569250971730) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 10182981046451145187332) (lf 13087506460) (lf 801734195516145706) (lf 10182981046451145187332)) (node (lf 16443220133) (lf 100059853537320) (lf 16443220133) (lf 16443220133)) (node (lf 51133398278219) (lf 860288693830090772) (lf 51133398278219) (lf 51133398278219)) (node (lf 1908921) (lf 6789149491433807593480) (lf 1908921) (lf 1908921))) (node (node (lf 12550627475) (lf 113260637044812) (lf 9002920932959310135346) (lf 12550627475)) (node (lf 12685107357) (lf 116562057658446) (lf 12685107357) (lf 12685107357)) (node (lf 942183) (lf 1004413778718703654) (lf 942183) (lf 942183)) (node (lf 9445859000902036996286) (lf 6051198665889813790732) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 13355901063) (lf 3522875) (lf 945837291111579668) (lf 13355901063)) (node (lf 1315106069458231330) (lf 783709901133512728) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 6241755149) (lf 963883576398102606) (lf 6241755149) (lf 6241755149)) (node (lf 13429788193594314358860) (lf 1062954527768805432) (lf 13429788193594314358860) (lf 13429788193594314358860))) (node (node (lf 11745222791) (lf 3457393) (lf 7674692301558441803812) (lf 11745222791)) (node (lf 1071961176664260774) (lf 10469769244) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 133605092909203) (lf 1099000913752653832) (lf 133605092909203) (lf 133605092909203)) (node (lf 16846315699) (lf 1062977062656868447) (lf 16846315699) (lf 16846315699))) (node (node (lf 1677910023) (lf 116559171977256) (lf 846774590507466800) (lf 1677910023)) (node (lf 135802102669479) (lf 138546787221544) (lf 135802102669479) (lf 135802102669479)) (node (lf 9224371956382669815962) (lf 1004423673115541524) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2072701) (lf 891787497708060680) (lf 2072701) (lf 2072701))) (node (node (lf 86322065875085) (lf 116561319559252) (lf 8707773031077955321912) (lf 86322065875085)) (node (lf 70922862534705) (lf 7822239238048180518958) (lf 70922862534705) (lf 70922862534705)) (node (lf 1990819) (lf 860285396771553322) (lf 1990819) (lf 1990819)) (node (lf 3318163) (lf 6936723446222775697420) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 9518673074317735018500) (lf 3424537) (lf 7674737324360576057356) (lf 9518673074317735018500)) (node (lf 778273) (lf 702640711807500304) (lf 8707908146763358076998) (lf 778273)) (node (lf 1035945575865442498) (lf 9298113876334496874550) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 1099008067021611172) (lf 108864469516336) (lf 1099008067021611172) (lf 1099008067021611172))) (node (node (lf 83572548509828) (lf 3244363) (lf 9002920916466635718676) (lf 83572548509828)) (node (lf 26940786663461) (lf 6863008534118911098904) (lf 26940786663461) (lf 26940786663461)) (node (lf 8781650092566125265038) (lf 105015306608690) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16040943791) (lf 1062958370959122502) (lf 16040943791) (lf 16040943791))) (node (node (lf 720655664502898824) (lf 878285499884830736) (lf 765703199339659302) (lf 720655664502898824)) (node (lf 11289920815357227327522) (lf 954848889352650780) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 134705007206611) (lf 1004413776973873164) (lf 134705007206611) (lf 134705007206611)) (node (lf 139104664461525) (lf 8707493781512778776584) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 10330428896601853558792) (lf 14228414548) (lf 1098981670956531760) (lf 10330428896601853558792)) (node (lf 1531963) (lf 12214337590) (lf 1531963) (lf 1531963)) (node (lf 68725718556701) (lf 891802892548751396) (lf 68725718556701) (lf 68725718556701)) (node (lf 139104127525053) (lf 8707691939896383438856) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 1089541) (lf 3326245) (lf 6125057704176870785044) (lf 1089541)) (node (lf 1826967) (lf 783705506442493968) (lf 1826967) (lf 1826967)) (node (lf 43435877294091) (lf 138546787221568) (lf 43435877294091) (lf 43435877294091)) (node (lf 62129454243881) (lf 860290894866645042) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 1155085) (lf 3473751) (lf 7453232293481722200100) (lf 1155085)) (node (lf 31339370061833) (lf 8043735262827291246616) (lf 31339370061833) (lf 31339370061833)) (node (lf 62128917192781) (lf 860278797419986952) (lf 62128917192781) (lf 62128917192781)) (node (lf 111225898279995991730552880) (lf 1099000918181838922) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 14161207443) (lf 10939990040) (lf 8707691956389057855526) (lf 14161207443)) (node (lf 12685041813) (lf 14227767336) (lf 12685041813) (lf 12685041813)) (node (lf 16577650887) (lf 1099000914021089292) (lf 16577650887) (lf 16577650887)) (node (lf 16577896681) (lf 6125057697579801018376) (lf 16577896681) (lf 16577896681))) (node (node (lf 6789122479188201341064) (lf 107214061436974) (lf 1098993765584617520) (lf 6789122479188201341064)) (node (lf 138001260044443) (lf 14362001472) (lf 138001260044443) (lf 138001260044443)) (node (lf 778319) (lf 1062972118612672548) (lf 778319) (lf 778319)) (node (lf 2105583) (lf 9002920909869565952008) (lf 2105583) (lf 2105583)))) (node (node (node (lf 11074183301) (lf 3227955) (lf 7305676346494193844244) (lf 11074183301)) (node (lf 10805813393) (lf 9298113855443775946768) (lf 10805813393) (lf 10805813393)) (node (lf 59928820162635) (lf 981902372551442508) (lf 59928820162635) (lf 59928820162635)) (node (lf 16040943787) (lf 860290895269298232) (lf 16040943787) (lf 16040943787))) (node (node (lf 85771370446980) (lf 3228003) (lf 1098968476816900132) (lf 85771370446980)) (node (lf 8633913991695749628042) (lf 85768349745180) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 63227757764691) (lf 945830694914506760) (lf 63227757764691) (lf 63227757764691)) (node (lf 7852679251) (lf 1062972121699680338) (lf 7852679251) (lf 7852679251))) (node (node (lf 14295408787) (lf 1080971123422527516) (lf 936842186350526506) (lf 14295408787)) (node (lf 1098981675520901284) (lf 102258876825640) (lf 1098981675520901284) (lf 1098981675520901284)) (node (lf 121510733439179) (lf 891817739512496148) (lf 121510733439179) (lf 121510733439179)) (node (lf 8389615675) (lf 9002758780282980319240) (lf 8389615675) (lf 8389615675))) (node (node (lf 14698373275) (lf 10939531340) (lf 9003001997752602951730) (lf 14698373275)) (node (lf 138551150198940) (lf 14227865684) (lf 138551150198940) (lf 138551150198940)) (node (lf 1925349) (lf 990896932522786854) (lf 1925349) (lf 1925349)) (node (lf 8657969249) (lf 7453151215494289850380) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 1140924423) (lf 3375425) (lf 1098959680723877908) (lf 1140924423)) (node (lf 125355399856260) (lf 927825091356852248) (lf 125355399856260) (lf 125355399856260)) (node (lf 1695823) (lf 963886874932985940) (lf 1695823) (lf 1695823)) (node (lf 1135039063399416036) (lf 990896933999181884) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 1187857) (lf 3178869) (lf 8560181053094384680996) (lf 1187857)) (node (lf 35737416622121) (lf 8855220867485170778140) (lf 35737416622121) (lf 35737416622121)) (node (lf 8929206032956583854226) (lf 738667311078342668) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 13724936101522781798484) (lf 1099005867393450088) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 10268893331) (lf 13087014952) (lf 1098976173398310960) (lf 10268893331)) (node (lf 7010591510958326464662) (lf 1080980466318344232) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 68725987057755) (lf 1062954525352886292) (lf 68725987057755) (lf 68725987057755)) (node (lf 68726792364093) (lf 1044909887320358920) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 121508719730843) (lf 117660831187030) (lf 8560235107285029503032) (lf 121508719730843)) (node (lf 96718788228421268288176160) (lf 7822257252446690033710) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 7315726437) (lf 936853737262678058) (lf 7315726437) (lf 7315726437)) (node (lf 3293449) (lf 846753699786522636) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1335429) (lf 3473693) (lf 8560199054298754662412) (lf 1335429)) (node (lf 86441664369572614215221262) (lf 79169132494864) (lf 8707800062571324244042) (lf 86441664369572614215221262)) (node (lf 8486466157489704943750) (lf 1080966172667117626) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 6912794663) (lf 114362027737136) (lf 6912794663) (lf 6912794663))) (node (node (lf 2885804043) (lf 3408207) (lf 9002947938064399990804) (lf 2885804043)) (node (lf 31339370061863) (lf 981868287690801176) (lf 31339370061863) (lf 31339370061863)) (node (lf 53331750412365) (lf 120959097626716) (lf 53331750412365) (lf 53331750412365)) (node (lf 8855513644349823500462) (lf 1004417079669555274) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 936836693155233928) (lf 13087408144) (lf 828753594659766310) (lf 936836693155233928)) (node (lf 12282388627) (lf 963856088607408156) (lf 12282388627) (lf 12282388627)) (node (lf 14832803989) (lf 1004418175020449804) (lf 14832803989) (lf 14832803989)) (node (lf 2023543) (lf 6272559592575707807752) (lf 2023543) (lf 2023543))) (node (node (lf 101715094462613) (lf 14631067738) (lf 1062958370958917680) (lf 101715094462613)) (node (lf 67623924949035) (lf 119858981978166) (lf 67623924949035) (lf 67623924949035)) (node (lf 139103053766813) (lf 1004413778584485924) (lf 139103053766813) (lf 139103053766813)) (node (lf 9445872513899808129212) (lf 7674692286165279014920) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 73733) (lf 3424553) (lf 7305649324896429572116) (lf 73733)) (node (lf 1318945) (lf 79171280175120) (lf 1318945) (lf 1318945)) (node (lf 12175328519692063703115) (lf 131948912312384) (lf 12175328519692063703115) (lf 12175328519692063703115)) (node (lf 16175145191) (lf 936853737799548978) (lf 16175145191) (lf 16175145191))) (node (node (lf 42333143965709) (lf 3490139) (lf 9002758795676143108132) (lf 42333143965709)) (node (lf 89464347826477860678582280) (lf 8043744270026546003992) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 6510223377) (lf 860285394489851912) (lf 6510223377) (lf 6510223377)) (node (lf 132507192074449) (lf 1044957723055947856) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 7748434236364146507923) (lf 89620398833688) (lf 8560199068592405823526) (lf 7748434236364146507923)) (node (lf 16443138197) (lf 16107044904) (lf 16443138197) (lf 16443138197)) (node (lf 118211661586583) (lf 860278798225293332) (lf 118211661586583) (lf 118211661586583)) (node (lf 2023609) (lf 7305649318299359805448) (lf 2023609) (lf 2023609))) (node (node (lf 3959660571) (lf 1080971125167358006) (lf 1062977062656868400) (lf 3959660571)) (node (lf 9224227824150619963546) (lf 16912449600) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 12987084341976450695248) (lf 860280998456541222) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 2056431) (lf 8117513223126915891208) (lf 2056431) (lf 2056431)))) (node (node (node (lf 4765048839) (lf 3359031) (lf 8117333085738890510356) (lf 4765048839)) (node (lf 352291) (lf 9298239956233342550032) (lf 352291) (lf 352291)) (node (lf 59929625469003) (lf 119853210615884) (lf 59929625469003) (lf 59929625469003)) (node (lf 1941613) (lf 936853738202202168) (lf 1941613) (lf 1941613))) (node (node (lf 5301739535) (lf 3211625) (lf 7305739405685070168100) (lf 5301739535)) (node (lf 61026049810471) (lf 100066027552796) (lf 61026049810471) (lf 61026049810471)) (node (lf 12470404365078758055954) (lf 1044940126038065160) (lf 12470404365078758055954) (lf 12470404365078758055954)) (node (lf 7718199347) (lf 1044956066809110620) (lf 7718199347) (lf 7718199347))) (node (node (lf 10268876933) (lf 95668450738216) (lf 9002812842170206535722) (lf 10268876933)) (node (lf 1098981675520786580) (lf 116553870213160) (lf 1098981675520786580) (lf 1098981675520786580)) (node (lf 121510733373595) (lf 1004413777510744084) (lf 121510733373595) (lf 121510733373595)) (node (lf 16980599003) (lf 7453250292487068925960) (lf 16980599003) (lf 16980599003))) (node (node (lf 33537051025421) (lf 138551552344140) (lf 7305757431078695960632) (lf 33537051025421)) (node (lf 516151) (lf 131955757547606) (lf 516151) (lf 516151)) (node (lf 1925351) (lf 1044926379995160614) (lf 1925351) (lf 1925351)) (node (lf 17249050865) (lf 8707529812508821061644) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 22541666230281) (lf 3506497) (lf 7748434233061047418900) (lf 22541666230281)) (node (lf 56628540203047) (lf 95667712540696) (lf 56628540203047) (lf 56628540203047)) (node (lf 114912858300615) (lf 1135023662652194900) (lf 114912858300615) (lf 114912858300615)) (node (lf 138554573168868) (lf 1099000917242314812) (lf 138554573168868) (lf 138554573168868))) (node (node (lf 44533509398537) (lf 3342709) (lf 8560199067492894195748) (lf 44533509398537)) (node (lf 62126769446959) (lf 85767007764508) (lf 62126769446959) (lf 62126769446959)) (node (lf 64327672045651) (lf 860280996711710732) (lf 64327672045651) (lf 64327672045651)) (node (lf 13724936101522781798484) (lf 5460866824533992112136) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 12282159251) (lf 138551552344104) (lf 936849882931986480) (lf 12282159251)) (node (lf 9076653868811560468630) (lf 100067235512366) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 51133398294557) (lf 1098959680724262932) (lf 51133398294557) (lf 51133398294557)) (node (lf 139105067245789) (lf 7305712368694143107080) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 121506840682637) (lf 1080983770423492698) (lf 8560181066288524214332) (lf 121506840682637)) (node (lf 1728707) (lf 95663954591790) (lf 1728707) (lf 1728707)) (node (lf 7852630117) (lf 1004423674591936554) (lf 7852630117) (lf 7852630117)) (node (lf 3293453) (lf 990868890009862156) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 1335431) (lf 3408159) (lf 8560226075896518934540) (lf 1335431)) (node (lf 1564833) (lf 1080943082922639376) (lf 8707908148962381332554) (lf 1564833)) (node (lf 7047012361) (lf 1080966172667281466) (lf 7047012361) (lf 7047012361)) (node (lf 15638257831) (lf 122610311200816) (lf 15638257831) (lf 15638257831))) (node (node (lf 10403029131) (lf 3162451) (lf 8707854076080038838292) (lf 10403029131)) (node (lf 57728185999399) (lf 954846689524023320) (lf 57728185999399) (lf 57728185999399)) (node (lf 7583965263) (lf 860264503768612872) (lf 7583965263) (lf 7583965263)) (node (lf 62129722695729) (lf 1044946171204288575) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 5570207763) (lf 927831143100301328) (lf 1044926379994775590) (lf 5570207763)) (node (lf 102816619585683) (lf 1134992876326617116) (lf 102816619585683) (lf 102816619585683)) (node (lf 1761367) (lf 1044940126306500620) (lf 1761367) (lf 1761367)) (node (lf 2023655) (lf 7305577260705321746440) (lf 2023655) (lf 2023655))) (node (node (lf 88520954912905) (lf 16107462768) (lf 1062960569982206000) (lf 88520954912905)) (node (lf 94905178124557991190806554) (lf 12482871354) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1135028616763703452) (lf 945846088077295652) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 1056887) (lf 8707709954294892953608) (lf 1056887) (lf 1056887)))) (node (node (node (lf 2483200005) (lf 3309867) (lf 8560027921910960783380) (lf 2483200005)) (node (lf 6509830173) (lf 981863889644388368) (lf 6509830173) (lf 6509830173)) (node (lf 129207314800843) (lf 963883575726948428) (lf 129207314800843) (lf 129207314800843)) (node (lf 7315742795) (lf 990896933328093234) (lf 7315742795) (lf 7315742795))) (node (node (lf 9887797112474035109892) (lf 3375457) (lf 801730896981262372) (lf 9887797112474035109892)) (node (lf 10994736874783047434250) (lf 1080947480969609240) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 16107839694) (lf 1004406080123928584) (lf 16107839694) (lf 16107839694)) (node (lf 141303419314385) (lf 990907379560972370) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 83418980732527781374738436) (lf 963877532842246168) (lf 9002947947960004640806) (lf 83418980732527781374738436)) (node (lf 12416491669) (lf 95662612267048) (lf 12416491669) (lf 12416491669)) (node (lf 1761433) (lf 105013292957716) (lf 1761433) (lf 1761433)) (node (lf 2007225) (lf 8707601867903835865096) (lf 2007225) (lf 2007225))) (node (node (lf 10537361555) (lf 10939531328) (lf 9002857882564526833714) (lf 10537361555)) (node (lf 68723839311931) (lf 14630469708) (lf 68723839311931) (lf 68723839311931)) (node (lf 12987084341976450596896) (lf 1004403883113906214) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 2023647) (lf 9003001974662858768392) (lf 2023647) (lf 2023647)))) (node (node (node (lf 13355786375) (lf 3277113) (lf 828743699055116308) (lf 13355786375)) (node (lf 1400995) (lf 8043483061248158040088) (lf 1400995) (lf 1400995)) (node (lf 7315529805) (lf 7896161339924160348238) (lf 7315529805) (lf 7315529805)) (node (lf 13429788193594314408036) (lf 990893079467360312) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 11745239183) (lf 3309933) (lf 8560118002699601379364) (lf 11745239183)) (node (lf 131403384971431) (lf 113260167282716) (lf 131403384971431) (lf 131403384971431)) (node (lf 120410953392339) (lf 1062924286098661384) (lf 120410953392339) (lf 120410953392339)) (node (lf 16443662515) (lf 1062972122370768988) (lf 16443662515) (lf 16443662515))) (node (node (lf 14295408773) (lf 10939269160) (lf 8707755008982864412714) (lf 14295408773)) (node (lf 93696104730989123407757334) (lf 116553870311464) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9224371956933029675210) (lf 945837291984273428) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16846250203) (lf 9002776794681489833992) (lf 16846250203) (lf 16846250203))) (node (node (lf 51131384569869) (lf 113262784675918) (lf 8560181064089500958776) (lf 51131384569869)) (node (lf 1564847) (lf 16912449632) (lf 1564847) (lf 1564847)) (node (lf 1990891) (lf 1098983323579875366) (lf 1990891) (lf 1990891)) (node (lf 3219847) (lf 6936714439023520940044) (lf 3219847) (lf 3219847)))) (node (node (node (lf 79790579942186610048679940) (lf 3227973) (lf 7748461254658811691028) (lf 79790579942186610048679940)) (node (lf 100617059360903) (lf 10201169944) (lf 100617059360903) (lf 100617059360903)) (node (lf 114912858267791) (lf 1080981565830070358) (lf 114912858267791) (lf 114912858267791)) (node (lf 7449960495) (lf 945864786217418822) (lf 7449960495) (lf 7449960495))) (node (node (lf 82209907429036952849072136) (lf 3219847) (lf 8117513238520078680100) (lf 82209907429036952849072136)) (node (lf 62125695639569) (lf 927827290380402716) (lf 62125695639569) (lf 62125695639569)) (node (lf 64327135158293) (lf 1004400582834143244) (lf 64327135158293) (lf 64327135158293)) (node (lf 2007283) (lf 6789032397843495747592) (lf 2007283) (lf 2007283))) (node (node (lf 14429905047) (lf 13087719478) (lf 1062950674377408560) (lf 14429905047)) (node (lf 31339772715033) (lf 113261375242286) (lf 31339772715033) (lf 31339772715033)) (node (lf 53332555767885) (lf 1004396186398179364) (lf 53332555767885) (lf 53332555767885)) (node (lf 141304224719085) (lf 8560090965708674318344) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 121508719730829) (lf 138549404860512) (lf 8707773033276978577468) (lf 121508719730829)) (node (lf 696325) (lf 1080959575597514798) (lf 696325) (lf 696325)) (node (lf 7852564517) (lf 1062972119015325738) (lf 7852564517) (lf 7852564517)) (node (lf 3490065) (lf 7453313345080875483148) (lf 3490065) (lf 3490065)))))))
set_option maxRecDepth 524288 in
private def p36086 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x17a4999527987ba49e2331c25d0cc54dee34586c8a6f30c449728144a6ef045c9bac06105114dce0c693719186203e47d880e85d30a14145862305d1207e40f8216906f23ec41b485991f621629b7c68b0d854db61288116a283220c47a5047a08e45029b5c80911e94da6030936105114d9e313861f0e914d96334866b0bd50b8e3e382e30469105e0348629082d4d8e13087590ea60c8a9b0c0e701c600b29afc0190ba603429aec5db00420a229adc3dd0e4605cc1b953598b521f4c2dd5357a0d2462c0ec8ff6a6ab1f4c2c1813b1e164b3c9a35353877a4d3a9a8c7570b2e1e52276c3f709d9411e27d8507208d4d3e2c19334a69b0f7c06f808ea697096c02493230b9a03429a4c25b0c3e4b6c008828aa68f08f41de9345836e07829a1c1cd01b608d240dc87b10354cd61259334a68306f43a884cd0a954cfe12881aea67b1d641d945bf8b5216fa99dc6870d0a17aa793c3dd02e60dba785c5a9047e160c2dd4ef7a6763c2c0ee81df1ded3c2e79381d91e154cee78e8f0103b63e6a80dc45308d2406a914d0a109fa48a2276c6e909d9450682484fd22814ce66bc84fd1da94cde83784fd235d13b609a84eca66b16a43e985bb256a0fba2a4c1b9099a1522999c5db00420a2a1dac3db07694cc610c8223035d4cbe024805d01094cb6110822f035d4cae09584eea65300640108084a64f4c7c9915325864600b416181cb076d4c8e02e828aa64316c42d984e8a63f189c31187c686230964188531d849a06ba98dc3f7025613b298cc759076940ee98c903b09ea40f298cc50309fa43fa955c7d725554c5e1fb84ec8fdf22f43f75315808e0694045531386ea05cc0bd808aa6230fcc30e8412a61f097430f8286876f0f6c1db530d87b61d641db530b8386081a984c655015a0b32175c3df05d50af612b809305794c1e17393058d261a3c2f5530384ae024c1605027a6064c142299026a60b1144981d01908ca405277fc8d70fe103ce77f8f6301e63fb277fc0f501ee3bfa980cf4d1ee20a6c7e047e78c861f9c97e52ff807a4bea97ec25701360b0297dc5f90801220e45e8882901322f440452f988ce076c93992a925ef2214405c86d10153ede7db84fb1f7d4bd62eb85d90ec948fe314923ea5e7180c30f92cca5e31f341f652ef8b521f3c25d85bca5db11840798a40a5d717dc3b58664a5d317ec3208257012609b415f92e791ae2092972c84d10054b8e96687d50f8d4b861f985b50b66105a3a1c7350e861f1a96fc09b057d213647e884c82332f0432d8bde8227046410e8112a5bb04d4278435d87ae0d7296dc60701a14ac61e992b0a5b30d8491f52d78c0e4b5602680d0a5a7028c22252d18b6619dc01681bf046921064848840a59f230440ac90310294b363aa87530bd54b2e56e92c98ae22efa963c0df022d09be863911d05263daa068c25b04dd0336066801301a10a2612e8288a58b028c223523f84ba48fa961d1a708a6466290bd217204311542299020a42f485c2349012a58319442238443004a1d6c2f552bf8372153295ec67d05e61aba246c5b501d6123295dc0a3089113863ad84e10ac54ae630186490ce14ade2d4824b256216f495ac877118f232446352b387ae0dec958c24b07e14abe025925900594ab61ed876125571a143e3420b8b620f6c3b187c68413082410c820aa523172c9488664a553141c08e814484d717d413552a7904e1fb647f87eca54b1a2c36352a382120322950c1d30b454a7e129882504d54a763ac87c6a537236c41452998ed211ac33252978f1e19ca94ac2a704d14a4e2e985cd08254a4646c88fd11994a3e3b485050ded09b6129803b04d94a360fe85a2a51718fc330528983a60512943c25304d94a163208660a507031c0f381f104694a06332927f90fe236e47c88daa4fb07d408380c6a4f71dac37b47e38fc623cc37b52798e5a05fc1b9488d911a23f443e5277911a23f44125275833e065411a52738bfa01042838400a4e31ae435987c6a4df13fc08f8144a4db17fc136526b847e085c2dd881d121222fa934c11f09b5499e0a292659056201e4718806a4c7223447e87f08e5f1cbc39c87c6a4c31a24363525f843a086c17587bd06e9023e34582ea811b023c008808c8d971ccc3a087c68ccf0fd492f46638c3e0d94032828a8b83199c2e086628d8b1b143d786caa4bf19540568446a4bb0d1c196907ca4b71d841d95259824e049411a5257909a23f4477448d8d2a123292ac3df05d11e6e2da869509211e663cc87ab0f3522462da848c9073224441c525391fa2232003c007000a494a46bc8fd107121860ba82348fd71fac43048a38fc6228a3efc7df11ad494e1c886d1062521463f188508fcf10e43f3883ea4a31994927c88d112323f446c483391fe20ca172c3df05c91f9e3f38890906323f4418483b909e23e441d524d918a1ff647487fca497093c06282028cef05e40be802c8ce719dc2e78672a49305ec0bb802ca48f05c40b7802ca48b1d5c0e28562a487035417a80fea4831b1c30186c8a47f01a414543ef87a60fba91ec25d05ba0b1a8fac6a70d4647d291dc21b0446081a91cc1c1038a11228f3c45508d2479a91bc50109ea47c2134c25304d148ce9199235895612d424f8c42a467292462d84b71485292625484ad092a2922918c06100ca08d2917c24b07d9) (ReplayFast.packedGroup 6 0x1e9c29348979166225a986c1c326194dc69b88192a84702fca10c665283f1fe44704ff79fee11447f9541d8e4a1f1aa0dc42b28331a0c23954178dc61f1a3efc7df104d505601e80bea827119c22a919aa64f035433e9326a82306dc1de81e2a81f0f0c3e683ee8d030f04340540d8ffa23142dc40fd81aa0bd407e540b8b121f2c2de54098e9e0e72a03c64b0591501612587d30b7d21862d98860a8071f34a00c3ef0ee64ffe46a88709117222c462414982a2052401653fd915a149a9fdc07901fd4fe646385b6a7ef16fc9b88190920b1f4448253f585ca0bac34782cca7e749342df53f1845606ba9f7c751085615329f6c3ed27d720440c853e9a4920dd29f3c0d908e94f963b18566a7c709c41af53e189be16929efc4050e331c6c0b685268d031d3c0db83d50b121f2c11f85a9117e2304431881511aa0e741cd81e103c61dcc3b892bf01261904368811d016e198446c88d7109a233415f83110e321a0446853dd84a2043a9edc17306e54f6602580c8920b4efc47686ac903f205440f481b8ee6206c48240f9852603e29ebc1bd0a994f560b98374a7a7017414453d18c3e0a229e7c1ad01194f360e28564a79718a420a53c9837215f43a6854ca78f4df49e2d29b0cc94f0e126815504054f069cd86ac8d63073c3b185648d571ac43d086aaa77f08f49dc53bda7664eee43b88c70b7d4ee63e883eea76f16cc26f9244a76b037c92a53b38fa60fba9d8c70f0f214ebe06f9392a75b1f4c1f793aba56a16f29d4c8e30d5d4e9e2308ff6a74b01149d1c0a3019d4e863ab8564a73f19ec202847491db21e4476539d87020bec1f4539ba72a16fa408c81110ed4e662028426a72f4d0c0445395918e23aa9c9c68b24a94e4634a9254a71f1a0c16c538d81be02229c5c61f2645200607f88010d5d4e264518880a70f1d342a55385918622b4292538391aa23029c0c2a121954dfe43b88c726b14da64418820a687016402d8234a6831f94410532781fa1ab4400c80111d94c96344848ea627006c04253078d121b0297fc0d701fd4be62fe90cea5e71f2c2c485baa5e31a2c173486790ce232a96fc86307354b064078190a57f1dc42fb8772a56f098499242e387be0b8a941c04b250549ae2d4926a85d3097417452b387ba4c4a955c3df260d4aa612e9326a53309749b445498b561522947c5f7251d4a562ff927aa4fb17dc94c526d87a64ada92fc5b1268549762d59340a48711a497f522f8eaa4aaa3f3c09b0fcd242e12e92f292130f4c978490780824be2481c64325bd24062d592be91ff087c92f48fd807e49b247dc5ff250d09ae129826a91f31f4c95948f3808a49f2474c3f52581239e02092a8919317d494a48bd868a4972186c25906190996129826487e30f4c1f842c184ae0b0215fc257057d22de12392428b7b16a42de435f87ae0d7a13ec25504f909e612a827884f7095413d42d987b20b6216dc3d905b5099e129826686270964189430f84b20c3a43dc3d3245d0fb61e983ec87d70f4c1f543e987a60fa22a6c5ab0a9911ce2d78472903b21ec40e487990f621e2433c87b10cd216e43d885a900321ec40042179192085a40cc8c910312276464889c90db232445b47ff91921ffa408c8c91021003e436800e909721b4425482f90da20ba3fcc86d0ff1215643688548fcb22f43f247f7917a1fda452c8bd1149238e47488e6913723a444d488b91d2222a456c8fb1159222647d888891ab240c48048b3920622ca449c9031125234648488d08fd324243f448b1921222c2454c90911512256484889490c7242443148579212215a469c8e311e522ee47188ba90d7238c435485f91c6217a447c8f9111d212647c88488fe723e43f9485d91fe2172423c8ff108d233647e88cc8fb723f43ed489f91fa227a3d4c90b0f51234648387a88b9723442e548cf919e172a466c8cd0b95208e46a85ca9043234c2e542179042085a40ec823042d1fa640e8216801f1fa400747e58fca003a3f0c7e1001d1f763ee800e8fb71f6c007439f87aa0e7a1ccc3d507310e6e1ea839a873b0f541ce454b8b56152a290c5ad0a4114962d685248a4716b429145278b5a149a238c5af08e111d62d784748b7716a42dd45b78b5216da2dcc5a90b714d661259358a67b0f6c99e532384ba4c8a98cc3db26314cae1fb932aa5b318a496c52ef84924bba958c7d325614bf632192fca5a70fd496952dd8dd24b7295dc3f525754df62fd826ca527017c94952c587ea4b12270c5b109c1023e1ef808ea4b70f6c92d52458b2e4912173c3df05cd0bb61ef82ec892316d424842c784be0b1a165c25f05950b2612f82c88abf16c42af444b87ea112a222c3f50889110e1fa8442891716d424544898b6a1222247c5b5091d0dc61ee837086eb0f741ba437787ba0dda274c3f709d10ee61ed83b887670f6c1d943b187b60ec2145c25d05150a1e12e8286851b097414642cd84be0b3291ec0a5247913c61fb84f089d70fdc275428584ba0a1220ac3f3082914e62d9853886df0f741b7437387ba0dca191c26106450b3e12f82ce88270fcc209440f87e6103a208c3f30821111e1fa844688930fd422444ef87ee13ba2b3c5b10acd158e2d885628ac316c42b045658b62159291cc3f52471105e1f98416a6b70e2c9ad53338c164b52990c3f726414c2612f93088bd3)) (q (ReplayFast.packedGroup 6 0x1bd2a95d50d1b9e1e24a94d50529ca35ec01f950d1b9e548c4168809028a074ca93c5150b495496a7286011af5548ea728d7b007e180494355218f1e547e0ff83ceaa1b53946bd82532a1a377c47e950d1bbe53e4a728d7b0bfe541401f882d10562024469951eaa1b53946bd803f0c0254344169286aa1b53946bd86012a0a00fc4048883028a10040ee84651b82376c3c5950caa3f051437b87672a1954760ff83db2a371e341e755198de2545e3b385a4aa2b074ca7d54b387822e72a57cb2929663754a7294af1af5544e415951191a61bc2a87c18b14f952cea728d7b0c0252caa86c1d307b607741e78dc0aa170f3456d54b3a966542639e8ddea9f31b44a7c8dbaaa0b047c08e8dcd2a0236eaa59d4e51af652cc01f92871056234ca828dbb2a0f1b4428386f4aa0b53946bd94b3007e4a1c41588d329f254046e6950389fe1bd2a80c3db07ba53fe09a86e9064553f6324866ca9f71d9c1e754f987b60f7436686cf064604d46e654b3a96634daa79c043250d52cea7994b3065e36ec1a48ddf0da253946bd85ff250e20ac46986f50de21d9ca5983491bbe0f6c1e781fd0a02373aa59d4e51af60f6c1ee94b31b760cdc0948ddf064617fc36694cd29e652e2a7ac8d30de953cea7280431af553361ed83dd02520c8c3748dcd066e13ec6ef54cb8c8253346db54b3a966376c6e087bb0f66532c1a18ddf0f261dac5db54e991b6197aa65cdb929ca35eca598ddb0bf637046de82a304ce209446b94e91b7252cc6ed8dc129ca35ec1ed83df19e600eca658b7b173a36dca7a94cd05f253caa59d4b31b810996a728d7b250e09942ff82a31bbe0d0c6de54f7a99202eaa59c3db173a539ca5954f5a9ca35ec2fd937d299a20b441487f711b611a406083c10cc953cea728d7b26fa20a446d85fb08d21982a78c4bd022d53a61ed8b9d29da52caa72d4e9009a4b6ca7254eba9d63702a72d4e9009a5394068860d29a553b61ed83df298953a667994e9068a34dc01c832d1b760d1c6ef94e51b7a53b4a7894df29b22ca2a78c3470bfa377aa77c18b140d53b61a38ddf068a141c69b54e999e60f6c10f82271b8253a41a58d370402076456c8adb077e1c2457554e999e63704a728dbd043e089ca748d370402076456d94eb87c236e2a74d4e50f661f0402792db0e91539619c8341064e0cfc6e08ddf1b7634dca728cf303b21b4408e850711ce200c403884d11020c4c92183911bb6539c6db54e5a9ca36e2a73c3db07be501aa72c04d0682377c19c8dc10f761f143d992db266637543618ddb0f26538e34f94e18ed62f82a6fc6d1023a536ca6ec37d29ad5366368811d29b2536e188884d11de1bd2a6cc37f29af050ca6ad36b0de9534e3d987c10e91534634f8660a99f024c05f54cd87b60f7c31e863f059e02b46e254cb87224c0e3209302a9931fcc41454c7a96e09a2a62c0a1058d530e01f814324ca09a2a60c529263552fe29494bd8c3a1052a5dc6d702461362a5cd287296f1bd4a5ac8d3105552ce1c88db6a9631b4437a54af854e36e29c2c50309fa4e149ac54ad87ba0f7ca2ec05d05094c9633e945c8e9f12f499243d587aa1d3c46854ab84be097417344e789ce14e2a0bc6e7282d1dce3a78772a93f19f425c82f90d5d5066325866c915f0364a0c489b8f5a1ef436147a181ae22bc454889b117e11d43d0949ea953073c3b18562a94f036c06e802c838307040df94a58106020401640b3816606d40f1439b836e1d3c1cd54a38ada10ac24b9212a9431f4ca4fc249096e16faa4ec71b02da0d7aa4dc58903c5526620e9194a92f46dc7e082a52211525615490ca903716241e0881aa927524c15882a32211524e86682ab236d5246a48949321be0a948be549385660ab486054919ec63e341538f3290b7216c465548fa49200b418b8372902f238c40b52af8142097c957548d8142033a08cc11917b9522e0bf853894c715bc5315489848a06425cac16902d62e5290ed02708aa11a490e5487826604bc11a54858c66109a965d2cb0b0a161c2b68b1ca9072a2c32d8a88a90352042c2858914b95206553858714c551fe24884bea8fb081c98581c1059951ee2c285870afe2c4aa3cc013011551de009801b01154fde12293f6a8eb004400d80cea8e7070c1e38200a8e30f6c0e18234a8df070c1db546d8f561d743b092410bd551ae34a80eb091d51a605094678c960b2a986c3cb26194ece12593b2a7af1d449eb546581ce09fc17553f384924fcc07f5463808a031aa30c4c328a31a54a28545f8ca60b32a2ec2f90d59219643281e0a8b7011c043545991362312a2bc16b042d5156278851ca84b2254454942508e9514e9b082eaa8a303ac175544f838608129fec48d26124e4244cd3fd113151360e48234a897089444848659032219240dc1b70e9e206c0f1544987aa218c3f4839b02c60c1c1b95447844a15929c8c0eb2721511605d94438ff2221241fc7e5107d4fae3e693eb07e151060239343005950fe9a18084a87b089408b543b901e21cc1f8543980ce14c43128414a6e308fc09d93711e154eb612593aca86f22b4461543591662302a19c3ef03c650c640c8876a85f4f7c45488bf0b7d50b613f831f0059059e06292d082cb059c0b28311285721443f05409836e5022a14c1bf038200b2a13c1c7046950261e09408a84b) (q (ReplayFast.packedGroup 6 0x3b4427a8ddb1dc1217e279804b09f614046ed8ebe870b012c021832f06524a7c2e886cd0bb204a419b95012a8a09a4415885f194633042798ebb09f614047368ebf03f605840c1838507c2386275dccc109e6010caa282691056217c0258ed11cea13d477081fb02c2060c1c283e11c513306021954504d220b444184010dea3bac73a8ce308463aec31d86bb1de238a423283e11dc2145c5ab4ca386524a7c36683071982328c37a554584ca0a441498cb899470ca4a808307198213ec72d4b3d967a0cdc194862d29a52cf6a8083db07ba2cf46ae8ce92a9213ec6ba86df0646005400e84252a8a328aaa4d549084a328aaa4c3db07ba0114aa48d750dbe0c8c00e9545884255146ac5549aa0235743678e7f8086099414a94b704d534460d68086967b010c1328615052a54041ed83dd04d62094416882b1012220c4698b3d0a0e49cc2128421083634446f78ccd1d6239fc022810900be021c0c1814302360c8ca98c6cd0de937be36786f49a23227c13282551a26327c6888d07023e1b3c02f88cd09b2136c28f8431082211dc6864b3d8086099414a826b105a2024a8083db07ba2cf46898d2b023e13f436f842502860c8c64f81831963005400e808a967b010c132829504d620b44048b3d29da54041ed83dd1be2380408f84fd0dbe0514212832303a632c42108015004603240848dee967b010c132829504d6540459e9531002a0074aa48425199955262108eb12a8b04240444b3d905a2024132861507b60f7408f84fd02860514212818303a61084aa28323002a008c064954706620cac59e554799c6042475d4b3d803a005413283df011632e465e8cb307c20b4c59e55458d9a1b7c1328255104a227c46684db0c82190c2a28ef117de3aaaaa1c3db07be192c6e7527d8c8249f2aa0c547087554fe94d8660aa7b33dc6e08d0caa770be433055398dba4c5aa9bc11f0285330673483371c59099613283dd07be4c3c66055358bbe0b3aa99c11f2a630f6c1ee950106461b7c768552f8e7a0d4aa96c11d023e3614a808d9caa571924a94c6030d7619c2a92c50b262d32be1ed83dd07be0b2465782c6aa330f7ca84cb2305ea2ca2a75c5d70cd953961ab929f069d33066608264a95f17342eb8670a53f0f6c1ee8e8982520c8a6efc047034a021a6edc1a503f6058269bc5d70ce91f7e2a784e88c6b1f7c31a4cc1998252b469b8cd69b9f02841674d379a6e10747444dc9812602ea6e2c109099133062128cc09b87106c7074cc19a6e52b420d8cc09b830f6c1ef8dbd8caa02b41674dbb8c8610e26dcc7db253d36de2eb84469af717fc1344d3787ba0f7c679c62900d20a32657c5d700360a325f7c649257521ae04386d380360322132cbef1b9e1b4c69b94af29ca35ec3dd83db044e0f7c02194eb08ca119c2288ddb19e63714324804b01464aec16785631b6e54046dd8db904ca20ac4358caf0192074c0fc8dc107c20e446de83c506861db46ef4caf97de373ca7584511b8a119c67984651bb6192422e8dc9258a11dc6e18109083a32baa75cbef1b9e1b4c69b94af2a121404a755509a9ca35eca82c0430c021004442882f250d2fbe3698d3717de372420c84231b8653e465754cd809607ec9d14dd5904a20b441492530fee236c21c80bb094e19826e6d43103c12fbe3698d3729ca35ec11687c12a0a37543008043250e20b444195191b86145c6e68401083a32bc0d285430a725404a928bee9b9b54146ea86d31a6e5394a8c85171b8653346e6812b0e7a10746578047034a05843a381fd069d37366e684fb2a112fbe3698d370a2e04ac9958bef0a9e3712a92c6d31a6e53946bd80430c024a1c28b882b11a61eec3e086cd0e7a377c375812b17de37142a7859b0ece1bc2a8cc6d31a6e549428894e51af6010c30092871056234ca6085290d9a1b742a18ddf02a65462a75cddf06860d24a758dbcaa4b54146ea87bb044e54a498884771b8a159ca9255298da634dc3dd8231043e089c008801b00be54a42b384770982043c0fd80ceaa5354946e28477088954963698d3729ca35ec28b859d03a607ec300804319e64a1c22a9523812a20b43fb80beaa1b11dc33355058da634dc2128caf0836370ca7cc05f26292fbe3698d3729ca114c22a8ddb19e6012c0fd81610b4a069c3c78789069d1b4e3698bef0a0e377aa65c54f25752fbe3698bef0a06373a951c5291917017c20a4befaa46209492986d309e60f6c1ef84fd1b9a1b7439e8dd50836370c29484e9262e15142a78023003a371420a85d7059e36dc1fc809b0c8610ea3d4c69f0cbd1b5629485428da754346e795231056234ca9294f91bbe1b4c6e0878d2a511b4e95195052a1a373ca918825109a20ac46994e51af600fc4168809028a050ca9294f91bbe54ac6ed94cb1052236ca578c8b07b60f441ef83bd0786197c3e8952d1b7a0cac6dd830d0dae1b5436981691b9a0d7c287885917de19f43d4552daa0a54346e795231056234ca728d7b007e20b440481432a4a53e46ef94af07b60f741be851518054a8ea829523104a213441588d329ca35ec01f882d101205140a1952529f2377ca958ddb2996074c41488db295e0f6c1ee952d1b820ef40ec83c3062633cc3328dbb06561b7c6de832308be062c00a80231b924a8c657552da95e0cf41988dbd1b760df418854f9a9f2) (ReplayFast.packedGroup 6 0x200c6be8831109a0b4c13c85c706212cf66c08d991b0a09941ad87c50f660f7459e8dab0d8e117c3518c0a967b361409c826506b60de41ed83dd07be550c6be82d317ce0d341a988a58e260f3a3f7c041023a09941ad86d70622214c40488a5110605140a184db0802074c0c1818b0a8a32a443581091b32117c2268dab17de364a1c2d501070a2cf46768d9d0fde36c419b832b066234c46c48d8b09fa53b46be8df11b0209941ed83df05a60f845f68bf515da0f043898bf89be3362ca768d7d043e089c1028d8904ca0f7c6c082d307c214545fa4cd78306062c0438ca8998305140a181d3031603240848ca89097220c93947ef870a540459e87ef19da212c94f8d3107b60f7419180150236008c6ce84fb0d9e1bd402084fb11ea20240a28ca383a6033a425d5011b3a13ec36785df194635f466b8dab109637c437b88ef113e136c2a292bb1b26026c3218cc09be3177c2e887670ce9212e66b8dab2a020034a968d3106520cbc6c48d8b0bbe367427d86cf0dea23dc42588ef0096328c6be82650f76089c66086431b26028c5f7856303f603240778d811b9f0a5c6e74cc191ae328c6be8cc104c9335e2ef8ca31afa54046ce84fb0d9e09943208cd7001a54b4698832f1b161dac37b88ef11ae330666082be99af177c6518d7d0c8254046ce84fb0d9e37c4698832f1b161dac37b8e5111e2229446d84db19ae4baa6f8c5df2a02367427d86cf1be223d437b87671ccd37c63678df09ccf0f6c3b587691b163956a8f8da29ca323d43774df189fa229444184db24e6335e2a284532576364a660c2d31b012cf659e83330fde54041328255065a0c9c6608cd71a8e396c6808e4f0a0e1b3c08f94ed1d5637a447788f50c82227c466888309b2184430b92730a3e394422f8453081e395c23b8e5499af33041968b3d066a0ccc3f7950119ae33a46a594ed1a76217c69f4cd78f66195c3dd879319ae37c408f86cf0a0e010410f82271a06080475588ef11ea227c40484db24de15140ee85a11a3137c6a768df11bd6378c6fec76b07c22eda6f8c11f0d9e141c020826507be37c470482d31bfa53745bd4dfd87ba0f7c5bb4df18c82047c28380410ed63aac42f88f511e2202444188db028649cc32f818b08be1a646598dc51c2d335e6898e6d29da386442f8df099830c9c19683351a5639d473494ed1c02217c7144b3d967a34941938e67065a39cca768dfd10be389259ed333167a0c9c6804c9f906209ea59ec32d1a06539c67b8cfb10bf09941ef8cc08fdf17f41c285f90fde09941ef8db11de20cb419394e71cea39a47148cc11c011fbe2f983350e7a369a1c2c6012a0209941ed83dd167a0e1402187ef10be344c674811f09fa335c69586df06560c8c6808015003a0a44134882d1012050c0c1818b010e327a66bc385167a1fbc42f8ce92a02344c021954b04ca2e161478cfa90bf54041328b8510be3b1466b8ecb051e3882765c0432a95335ea808ec509fa047c021826507b60f7477586df06560c8c7308015003a0a44134882d1012050c0c1818b010e335a42fc26525123b2c147885f065638a2765d50129ca3b2c02183db07ba09a44168809028605140c181d3252a21ac19186df19c6062c3a38e68a513010ca8083db07ba141caa28269105a20ac40488d30dea1b34191811b25124a52aa2c5070086099414780cd1c32074c36794d524dd54ce021885f04d1539627e94e4aa63008c00a80caa9f7006c065486b808a21aa94ac0150046032242fc85f04c93ac6200927f0cc12e166b4954504c60de45c28ccd8e7a0d5a5c2d501066235746ba84fb1a7e09941ef94ed019a34ec0ff82d30a3a2e023f7c043070a2cf4131950104ca0f6c94a82910fde35a46ae8ce90e7a35d427d86cf04d220b44158d3f1106234c20086f70ece33341e782650f76089c1ef81ff29da158c6b18d3b0af20b4c5c24ccd86f20d5a3f7c265252a0a440778043167a098ca808269105a20ac40487ef1106234c75d9549199a3ac427e8ec529cb1cf47684eb184ca010c077829104d220b43f78ebb1052212444188091d621002765c11b2a653ac6132829100860f6c1ee8eb129ca0c8c765811b2511539607782650bbe1b7c65195471c52380425582d306093b2e02283db07ba0c8c01180ce9d63335c39e8ce2999b540428392731d6237bc6664eb18a0e0424a9886ed06f25394758850729f53ac6283950107b60f7493781451d62046c22f845d06463b2c75f85df0ba21e3c33a54fb87b6074ca7d86f8aa930994021829104d220ac46995011a3e344c27e873d1bde34aa94ac385167a4a54aa480432a0255347308e5b2a961cf4734554d8086540419587471d8a3bacaa5d27b04d155266b495458e8e351a94ac265051e34fc132828f252a38a41958e06a52b099414780432a024a1c70c927b8d9e13fca5b4ebb80a6062c03f4eab89fe1b3c93d4ddb85a62c8a1c2cb3d0709373e16983e10605330616983e116f50e16194826500860e1447b882f04d2217e14782911c0d0e16197929f0ba2177c36683372a020e146898d2b1a0613ec37b92950ece19d4692438590be0e12651c3db07be373a42fd501066e04a442f8043253e177c36682650f76089c651829104d220b444184010dea33042b18ee1257611447554cc1809607ec28b81a502c1217e02584f310be)))) (q (q (ReplayFast.packedGroup 6 0x6147008e29051e376a0c2c11d0da2362c94340b387b6548204cc6010086350c6ba86d119ae35a4943882d1056220c46984010dee2f9c3b386731aaa1aec2268d58812f180402184f3067a025c6a18b851ae9025e19e94ed0776180402184f304ca09541e88b3b023a2fd47008c9d1de24a1c412882d1012220c0a281430802074c0c1823908ca117c6be8053030a1f6c04b8099103e02ca5fac60100862e166609286967b234ca584b3b8c02010c279826504aa391c72588fd24f620b471d8883080211942848e3e8d37358c2328d6e84f317fc368826906222134412427597ea0e0c1c282650086180413a8cfd19d2047413c8cf70d3634041ad829104d22094418884d0622171c36686d704fa344c02880571a0e0f6c1ef8529082a4c5c2eb8023059d1a6e34d850716751a6e34d8b3b867a34aa34dc38519fa0474300804304ca1b446c58b8504d109e613c8d851a0210f619e8d311a550aeea0787e910dd09e608e8601008613f428185071a26346469586dd04f20cf4680427984ca0d6c1488269104a20c4426925306220c342e485c704f209f415d805100ae341c294841109d211bc2a2854f087a343213ac3db04ea1a6c6a185030a0e38fc6c68e4a8d3709d46c9869b1676140c2808d690e7a35d259dc2751b261a6c59e85071b26302c59d8eeb0e8e0d4a59dc26507ba0f7c19e8d4705a654bc730835b1675351ea978e209817099414782911c520cf47034b3d84ca358ca8e8d75167a0a3c69f4b3d89f63574300804304ca09a46cc88250b8a184430b92531a9e14a4207841508de007427585450a9e355404d843c8d37099414a861518162cf46b181ff0d36351c6cc833d1ae93666300804304ca095436884fb04d2357441288cd0c7a190ca658d548d37099430a82950c02010c1ad8269104a20c4426827d00160c44368869a967b099430a82950c02010c2808d75067a351c1ad8269104a20c459e82789817099414a86010086140c2838269104a20c434d81ff1dc20cf413286151cba0d6c60582788d37099414a8601008609a441488db07760f6c1ee83cf0ece366419e878d0f16397476d835b0c82197c5c68b8f15ae1a7c34d83951b3b08f4a194d9987b60f3c3b38ee10f1e3bc4320865f0d3e38a26c9d4ed07b634ec28185071bea38046c6c1ff2a3509d6a7682751a7653b46f3811d0c02010c1328d851bd20cf470086d11b1609a41478de29b170f6c416882b1012234c0a295150ded361613283dd06b62e4a13ac2751c0a09941ef828f05a62d0265bc4250842106c65b8e371c620114084805f010e06b41a94d7d99c6551c4354d318c02099412a88fd19831b44a5b4275998209941ed83df17422e0418482bb04e92f9e3248603257219d435d878f17ce356266bc6011cfd09d6300804304aa09cc13a8db899830f745c94c898fde09a25d3c78b174d301e0918c06981f1804a794c0b85a63872603c6d709b5300e1328269051e3822185c3912a7a33dc08e83dd07be07741e083bd1a32208c692878918122fe418582769047114c31f866484ef099412a83db07be09dc13a88230fb618f404882ce97eb0e141a6873f06a92fb6006831297cf11746b14ba78c122d263248674967b0b4c69f47ef905a220c2004383870a33b41c187ee90ab234c46e47ef8fde361241ac31310aa208a3f7cd8b04ca0f6c1ee83df29da35f41c88b8d16f209cc59347eb87862e9a1c1c385070636246c28ced0fd60f6c19d833d1a6236c408e80410da21fbc47a8809028a074c41a83ce8fdf17f402083db0dee1d9c1e781d303fe05146d18807251e22046d5840108ba11443398d991b261aec05186491b4e111c20d87ee906b36c436885fd008204741dd8ced191209943dd87b307a21d9c37b94ed11de23d447b8d7d109a20244418311062605140a1840102d20e5411c80cd00aa1fa440981e30ad2117422887911b32364c08480a30c9232a4223841d0fdf11dc6c6405584aa025c02a800e8fd70cec19e8d310a0e36c21c1cced0fde1fac1c183db106a34c42818e54906b0f6c0fc83ce8fd73614132835b1b1609941ee8d81052e0f845a3438386f20e0c384834e87071d9c41a8d9d079a1c242798d8504ca0d6c1bc8db106a617f436886f1009604ac47b81610fd6060c0d28383053a32a241ac4fb09ea36c43c68da28fdf3614132835b19da1fbc2e185f90bfa36ac41a8db094d30474020814325ca0c4241ad5431afa0f6c41a83911b161e2c1e7834903a634c408e804126f120d61ed83dd0e1a300a3f7cd8504ca0d6c67683db07ba1fbc6988835030629a46038c03167a0d243848d8b077e303a59ecd8504ca0d6c02583791b620d3c36886f503f223bc0b0884d02360c42534cd850fde34c428c8db114d214346ce4a698da209941ad812329b520d6698826506b609941ee8d81052e29a40ac8b488fdf36146768b3d19da1fbc6ce826506b62f9c41a8d99084210646d38d8d10bb1874951483599da09941ad8be7008a360414b8041023a20d466b8143100a21741c1483597ce01141328d81052e0104028801b00be363430b827d106a20246604be784ca360414b813906f208b410f83dd195206bc5f34b3d82723614132835b06f208b410f83dd167a04246c08ca9035e0a5c5f3c18b14d12cf66c28041023a09941ad8d81052e2cf40e9814529da) (ReplayFast.packedGroup 6 0x16c41e6815515762af42c0870d155d05560aa8ac10aea1c3455841558ade15ac3868ab4822316d42d98111155616c455b8aa1085628f4752411193b613cc216811102aa35b402085090a2a3b2477786cf023e229426c411187f6276c21684f30b6216d42d08111148e1e243c78eef1ce217f428b85091ada4cb426084bf1d92010408f8083021219ac0688d231a0636a2523c7c30f62291c3618c52948f16d4674449b8b6216d496984431be2348c31e8ee90bf228f4940924282233adc3e187b10b6a0444360923518a5044675b849b0f121e3c28b8111085f4ccc1ab41119d6e08cc2d982210b6a0444040841108323a32216c5b30b623b642168c7b085e396c58b442f885a276c11493c30b6616c463d85b518ce31449698e6c885b276c11081591db216cc11485b1085a08141e6842f0ada161463e442f8b6616c4627856f18a910b64ed83fb02b24cb46b68ed90f861ee43d885b3085a1c4c3c88a471be23a942178d2302123adc36484b518a510be22c81db160510b621685b30b6210ba4edc5b30b622a544ed8ed9163231ec2b98c5096333b642d985b10afe15ac62749db952a0fec4ed85b10b3a166c73285b303f6391c0fe8d231d9239c427d8eef0f123ba42348c2707c2388a54aca951d4a16cc51e8c46952b16c42d98c6d0b6a317c2158c4693d72ae42de49db98d235b2217cc7d0ae22c62216c5b30b6215bc2c48b1487fb4bdc09f43fb952a291c1fd85b317790fee51e8ea507fa16d42d98c670b6231942b68ed9086610c44ed8455089a348c75b810919b6107401b83fb07f23a3461f8c5e87fb28f475285b30b6216d4215842f085a31ec4f584971d6e115422883fb07f20ff46918ed918da042466d841d1d1a30fe0d385150a1210442078d6d1dde3b240288611023e1b3c9a04a478b6a126c2608eb6947b16c42da92d31be2348c2348ee8893716cc2da849b14a228f424b8a46893716cc2da849b094a12c461f449b8b6616d4633849b18a131a628384fd1dde38ec7644c538b6616d463f8c6918a6125c25f8eb69cff39d41f84e738f9e12ec9778ab9a72a1aba54ac5b30f861ec454a8e7315712a562d98a711c460bf454a4e75a75221d2739c6c30b6a16cc55585b1156e37c45508e6d88563a92733d3ff0ee1396e2bd8c5084f70b4c13d4e558b6616c408d811f023a345c67f86e909e139463c4859a9c8f16cc2d88e369b6336c46914e3b8dba4c8271bc12b09d538c61fb92dc9be316c42da8ddb8c92110a6eac5b10f1e166a6dcc05f082136c62d985b50836342c212841100be32826d5cbc5178215bc5df4da38ec6073c1db4d998f9a1d34a004d938c7e17e47584d8da8263fda6c5c069279536161e4931894c7297c5318a609afb1f5c94e4d6f823a1b440a18d69a5ca0c4a6b1d4872a49356602b827a9aab187c4194d4b812a1164aa04d478b92136a698c0950c7e375268fc4cb0ad2347a692c1d924dd347e2af854708b2312268cc5471891344e32586749a1b192c3384d078e5217aa681c1d924ce4a1a680c649088d1a7632a844888c7118c34e866099ef0acc8674ce98d3212fa66bc6990991330604a845b017532de5cb8c0b8fb21f1a601c69f20c52fd62cd81c50b492f9e0e28566974f03bc2604b978e42150a21cc0950c7e10e25c2c767254120ce1b0828a8fbb09f441987dc9677060c2a1407180e2050a21cc45b08712296453881f9016050a34dc7110f25171605580ad076d10f6396948a87a3173c2e6847708260c3e00d8446861b025431f845b24a210e2185c03f07220474160883d11ae214441283130b864a1a0c2c18519f909d61478268830b06141a48d02830b0d0c0218601250e209446b884d105a220c0c2827519ee54f4929883104ca34041ad829106160c442e386cd0dae09f468980572982341a185c25f04ca0034005812304fa344c2e286110c2a0fdc36e932b1a3e1514302843b0bd6114c3258d2484eb09941c8827506b60d0c68042778a9e4caa13ac30f061a172400682c0830b13cc289851b0802344c68c86d70246114418983912a79025e1c1838504ea13cc0218601012e0d540c28cfd19d2340c08e9287104a20b4414882f109a202446d814503ba0c2c68c83130a1e1b5c6894185830a180402184f304ee352c601811d104a20b444f88091106051420084f30a16145473683d11cdd09de021860109e64a1c41688830802202441288d7105e061413b94ed1a760e4497e8d550f76089c28585150ac62fbc34d42778e26213427983df023a05140ee85150a163afc36b831306220e441e083bd1bea09dc5fc41858c02010c6a18e2f250e20b4404881f03ba2cea04cc31311ce0f0437b409784ea0e0c1c2809706a6180402180990c02010c279843d105a220c20081852a3a358c34d8451174e35520c2c043087a20b440483db030a207c0e988a49677145471f481f89e6051408f850b1c7510f63009532830b0474300804309e60994412882d109a227c4048883028a100421e835b030a0c4221ec4f30a16145472d8e5d07a315ec60341858dae1eec11383dd0a1614542b18ebf0af62e5a04cc26519fa33a4680811d06b60a441348825109a0c4436b850b1a25025e1c1827509e60e1404b8cfd087a33a204bc38304ea13cc1c28097067a02640c28cb70e8e39020c2c33d29da1804021826507be)) (q (ReplayFast.packedGroup 6 0x3b242a384f5111e228477786cf09b60034002843b111a4bea450c9db1d92044476c83fd1d4a151c27a8155111e301c722894d066e35b2447c4530c7e2284451888f110210ec00192fa929b044476c89db1d9213d41fe8ea502aa114c020811f1299276e0888ed902aa0ff475284530b6616c41fb92dd1c8a22946b680410a0604744a6c49b25f522962868e4682232294442880b129a35b4020811109e62ad2007c5b30b6a105c2088dd900a20954007494d8a2e0442452c11109e605541fe8ea508a64bec02085171ad904fe28384fb154235b2088c15507fa3a94229865702221ee43d885b10b3616740e988a51a4607ec0ff8d6d0f2601046348e3b25f63124764888509a6202c09f48a58b6216742cd81550bf20ff4752863f0cae025401e8aae8feb069c3a445058b6616d46dc415582aa141427983fd1d4a142c28c85151d9235b476c811f008211442a387f50802170c45284da8feb14140aa850b1d9214646b68041023e13cc24d41558a0a055476c85170fe91f8e3f188808feb055476c85050a123ba43fa8d231dde35b40aa8ed90a0a0ff475285b30b6a3b2408f894d089a3adc260810919b6276c20e87671d1a103c555c5cd1a6d25360208eef0a0a13cc24d927282ab15a428283fd1d4a055422881591dde13cc2d985b11ada1474020927307ee4b744428e45101604740a145058b6616c44a68ec907ee4b7472384eb264238ec7228d6d003a17643668eef25c23a3454f8ed90a0a0ff475281110b6a11442028c3c953f16c4283859b0b3a1d9c0e985fd0dee4dac473494d8fea348c2d88a9f1dde1b3c4a68ed90b3616743b381d303f617f427d8d6d008210b40a3494d953e3bbc1fe8ea50a8e13dc4a64a9f9dd22aac54f8ed8955716c47284a9f87fa3a942a384f5129b0ff475285b108a231223facee907fa3a942d887f5153e3b6422c894d1c763b242a384f5189125364a6850b1d91253654f85191db20ff4752854702aa02bc11493c309e600f404a81110b6616c42da8d6d03b6047c4a68b0b027e200c20287db1d1a01442084a9f8f12145455b481f8f1216c428d859a8feb3ba477787f51db2207c54f8aaa957b11542004aab9c8e3b2436783fd1d4a05542d88455007a17f427d84011102234c37b876702a6167a54fc517103f2af46b68aab103e2a7a55ec0af1577088411485b10b3a37541004ab58a1254dc7644aab87fa1154752481f8b62074c0ec85a10f1e39c23faceef07fa3a9404a8459007a2aac6b681db017e1fd4403881e955700f41fe8ea508b23bbc04a85fd0a02297c44287f9105e02fc0ef8e71068a4a1c6d4481f8072076c282814687fb0ff476484f18b6616c42da84450886008c2ef84f08937207c44243fd8b6216d41fe92d31a450ff60aa83fd1ada054c24d476f986a31e417b8bfc893705541fe8d6d1be23ba4555849b1db22ad40ac81110b621dbc1a28e708edf1dbc0ef8b13099a2c7255ac3fd1ada37c424d8aab0f721ec41a2879689370ff46b68df1155616c455a81fd157616743b384f309352aee2d885a0956b3ba45568dfb0c8239c455a8ab709e611a428d8eef248649fc9754ab58f721ec41a5879295572ab46fd809302aa0ff46b68df11dd219042d88da90bf600ec5558159156a2aec2ce8aaf8ece3ba40e98aaf28452aee55a8159156f16c42cd4ab59ce23ba405787b90f6208841148ed90f2e081c3b781df15d52aae6f88ee908d205541fe8d6d02a600ec6f88ee90bf62ab46fd80930c822aac3f887f90fee235c470882d057e198413482f31c452ab62d885b5015a19542254aab807637c47748dc90b622aac27984f509f63b64777878d0b3d2aae0498641007617ec921887d110a235c41782bf04d20bc471143fd87fa37c477443fd955600e408f84fd07fa490a555c5b103a6076c0ec8ed91ce22aac777878d0b412aae0ed8ed903a613fc24d85b115531d9c2d04aa19c8e3b2254fc4f30a2e142428a8d6d1d923bbc0209273023e0ff20aac5b102aa2a7c3b385a103a6166c27985170a1214546b68ec91dde01042fe811f0d9e2a8254fcaa91dd22ab454f8aa902aa1ee43d88aa7155614543c94aab82aa2a7c553878d0a2e2aac6b64a9f9552055408887b90f6216c42ce859b155e2a8c54f84cd1d924c8436e8ab1879a1e4a557cee9155b28f42298ea495532ab40aa85b115522af43c48eef0a2e391c55784fb1d912aa66f88ea5155a055428b81110b6a391c55484cd1d912ab62d885b51be23a945588abd155a10ac5534ab19ada37c475281550b6216d43c48eef1562141c5578aa9953e10ac5544ab19dde05544edc4f30a123b2402085fd023e1b3c4ed4aab89e63bbc2d985b1008217f493988851102202c46981430dee046c08f86cd09e23b22550d4d502792a5e2d985b11c612a562d985b10b6a103c20885d70036112a549c5711545298e0218c8894bf119c2004a478e121e524edc143085b4dac37b43fb8f2e0cf43c841559db21ec40aa83fb0f721e541e6842d0b62276c52f85871545276e2b8856d14b910b62d88a61157615ec55243fb9db20fec2168ac10af22a92216c56f0ada2a9a1fdced90b622aec55e85851545055676c85b102aa1c2453183fb1576162455e43fb8ae215f456041559db21ee4110822907f639c41028337076a1c242d88155152e2a4c1df8abc87f7) (q (ReplayFast.packedGroup 6 0x145c589841b084a2a546624111801e17bc55681111bee22946f984f52486220446984d30d9e1342269caad0696380a268c7690ddd044600788a50222146c2f784d109a60d2c76a86d70666393228dc00f0c2a184c1a588a089a711a401e864104ae233c46692910fe621f4a67858f2485044632082570bde118c0888ec309f61b3c9b4924289a30d2c77244638a0249f493f924284db003c268805081eb0144007846301ea35cc269826d09e23b3a269c5b30b6a18543098c4684db09b42fa82530b6216d4269863d088509b6412826c89a7233436b86cf1c920cdc77a44d1952a106c74840f58a361904049805101ea00ec00785f504a616c42da84f1088a110c70d801b0bae4b84708861308d216cc2d885b5177e2ee45de84d3081213449a0451b80a22ab407a8de488c737c402840f580a237c400788c91052236c2fa8051155a1f0c3d885b50d8603d469e8d730c82118c25f8d5a81eb1f0c3d886c3001e03d428d8e47119220a446d882d110600ec2fa85b10b6a110c31e87a91dbe3b3c27a8a5e8f5311a4a68451b919220a446d8825007617d412985b30b6216d427884450886024400d863d0bae4b8428d869f29a22f5c5ed8bcb08d63b0c58c8e868a3713cc4168883007617d452f8ede81eb1f0c3d886c3001e145c464882911b620b43fb803b0bea16c42da84450b3a166c221809103a61d9c31e80b901de03d426287a91d71014600785b100a2223428d803b103e3154464882d0fee145c5c28ea90b3a02540e98455017d2e1600785f50076232428b8b8518a610d262ac051111a146c40f803b001e17d470a8e2726fa2e1622d863f012a2e142798c54903f145c40f8434919300ec464451b807a146a634c5171625146e028888d0a361bb428b843498bf12fc74b4c3582460c4a28dc88d00a21f0c3d8851b0d86207c7578db51c5631a422a8ba9067e0f84735451b80a2223428d8c3518be207c7574c699b6a0d1473b4c5f88aa003c40f8c3d001e17cc04a85b5086a131427980ef288a100261acdaf06963bd228dc88d00a2003c3e187b10cae1b0c62f8c3509e6146c7578e2b08b61a7c6c94c35986a31a463e8c6d0d3e38ac1a58d8298fb116c31f85ef0b6a386ca6888df0fee330407780f5098e3aca636c5b30b622f445eb84cd17b531a66cb834b1d5d317e3e187b10cae1b0c0078051111a30d462f8c691d32385434f84fb17a131a600785ef0b6218fc22d8c690ff2238433292eb29a21d9c9468e0c98d3116c04a85b1017e31960e9859c98bf014428b888c98ab20b44418abc970b16c441688290fee236c05f8b850cc918be31788cc98a7146c00784251626331a623ce91082e377261fc64b059930f6212841b084239f42828cca986b14447234c2784961f4c9bf83f0911b22345fec41b001d197632e869f1a812236446800e80a3003c028894d883622366a98505084a329a28cc5b30b6a18543098d39082e354a028c51900a2003c45285f3007a119c4a6888d1d323abc27a86cf080221f45fe88cd04a609646cb83331c692ff62d985b50c2a184c6e384171cf5223600785f3111a10945fe488d88ce00f427a8d4b111a10025fec00f114a2ff24a6c00f114a25342128bfd99a2141420d8e8295831094663494d80a225345608eae9633134c20487da929b14640288467007a003c2f984f5080221f444f87b10f7e25345608e4d06521d22560c5c90a3213d4233803d001e17cc0aa84009553129406b93f2953f011c0d189cb80ba022a450c5b30b6a378420b8e948a3314643fac8a51d85146674e80510a32003c772803d08aa17c427988a08a33003c589842519a910d63d887bf0fea2aa2088c5b30b6a18543098dd3082e3a1a028c00f0a322a7c5608b1908aa00f400785f31c763b0c04a85b30b6216d45fe8c47189230f44e5840109a2134c21a887d0fb62334028840902212ff622a8e3b1d8616cc2d88bbf099a2ef258ccac10f722c645fe47ef8b6215dc3f74bfd9c762c4c58ec42519a12c6627a8d1e962716cc0d2854296174e543564ac19c763a6474e84f508ce2eea54fce3b015e088411485b11ace355c1018d610a8e2a7c27a8b0c953f355c6b38e3b1ac2151c22c87b91a3e16c43f7c58318ad146600785191ace355c22c84f3153e34d42fa803b0fde09b254fca9f113e13cc19a8d45129a142c6b04a9f812a11643f8882504da34d41a38d4d03be5052136c5f504d928f6155826a929b151c60341118c224b84743400f801e1c34088413f8b6216d4969400f8b6616c4777894d147a17f4752845108aa3b64691800f027e16742cd81d303f61d9c6b6804108663b241fb92dd264239143668a9e88671b3c216926e801f253451e8ea508a23b6477785fd09e6142476486cf0dea2c2c6b6894d147a3a942288ed91582336c2848ec9023e3bbc367803709e623bc47b889f09b610cc20e800e9617253451e8ea508a2145c76c4ac1929a28f4752844d1d6e16d422a8d23156b04242604aaf821e1302088c11103062aa62d98542929b3bbc4a684f3027d25364a68041008635b46d48aa9067e3992554c7b10f7e0de43a4400f801e3a32550c1d31551253677785fd0802220446985b30b62253476483f725ba52c472249db8da21bda4a6ceef0bfa228620083fd8d9e0556a7a888082230ff475281550c7e114c0888ed913b6) (ReplayFast.packedGroup 6 0x3f0419391d116f6288c34a80df17560b9442590291752199c22a921e909704743688c8902120e3c91283130932212c4294d318c0e3a3477591631a622e741c891d0a013481430390ea8b8b1714804869f205a18343d7906321aa18b43db87c3166e0a6ca4890ab1c92173c3888e99062a39da831c2b1166d40b63d7862d0f7a1d22804c5c5201243ac87082b107c22ca2804c62d0f7a1ebc3068748a00f2ca459c83bf164d401622990069fd7037c7f3c24f022d3f7e234845308be3f7c8728fe921cd3ba622a900c9d9702840654ec5978a2e7c1df8ba89ac70864112810e98b7488c22a902c8b8b316c762869f166e0a6c1598bc30b9e3b2c6b1845f0b9e1c447748e992162114c2e290ae9ac71edc3e187af0f262f8474c876b216e3d046b18e769d97173c2e690ad1e6a4f4c34a846908a63f7c96290e49d8b316c76590eb0f6e1ebc7624fa383860cac1da4ecb8f6e1ebc34d8eca9db3042402280ca8b8b1edc23c85c5088d3b2e62d90eb0f6e2ce47d28fa3164e0ed41958c5b0c5a183a75cc0f114253a96127820098b710843db87af0c1a1e4c62d869f1d4a3fdc5e18be11d320a6c3b58eeb227e11a475c8fea9d4b316c34f85cf17862cdc14d82b31d4a44cc229846922623fa47f34ea59786173c22984691db23a947808ecb08364012752cea51fd23e52752c7b70f861ebc7524fe988f24b1276cc5cf0b9a3e5c80491fb27a61a549624ec983863b2262dc7b70f5e18343c985cf1db23fdc14d906317863a64775913d1d723fa422a832718b644e2831c7b70f5e18343c98ed90c663fde3db8b391f462c9c7648fa596723e8c59381c31d6d3e8e1df8b289db3480c212841b1db23e7a778c05f08253b1614d82b3216a1a6c7624eef8da204741894eeb8b9e0c9c73b4ee99d320cac73b4ed9a3f23b2e23e92929d1b173c2e68e8c9d930c9c1da4ec58b9e173479f805d27a620cc16f8e7721a242ec74c839105fa2e7275fc24f021d3aee08e8bbc9d7318b43db860d009a0c9c1d983b50142070c06381091d6e0a6c159930129c63d3a75bcb3915860f0c5944eb185f62ed2752ce4902120e1c9974e9997c22e941df8bb498b71edc2e283b3076a0b2c0e7869518b53a3616f828900360b2a73bc7b707660ed416f80a90595358e1b08e489a6317442e6836110660074191443389fe10ca07ac0f51ac5113e2278d309ce31edca364e6d84c250b2732c2f9264d17c62f886f4830b0e140c248a58082229272dc29d1d75364e2298d928f4312843d04e51847e526a724d4ad255137ce6f9891498ab15c462a4e47807609a2722c03f04d12af601e8abc9afb0f6c6be4d258072349252fc03d14bd208e2fc88229c6b0364a0d4e27837a4fba07ec24701f9388e24f939e848309049ce45498aee15223f7c58d0fdd139e39284e687370f041cd4e158a1a5302708c23d281d240e11f940a84af095c48148fd84a623f243dc7d310f5383602492da8e9f03843a74e038b6249126fdc219044a04526f9c2f112a537b64c282ef12a5379600b80192675376634f8b369bab106c7c64c4789fe311a6e3d49105460ac479e4dbf8126190415f4db58a9e11226d7c6190c361f1a6d5c0a1013a49526d4c5bd28b211d26d0c023002a042c0fb80c89b2f01f41bf94889b0f1ef43db86eb2675360e033841098b719342254a498c42104a520c063046928ee5248a3b148212846214a3b896e127451d4a4398b612dc25a84a91485316e62d8a550956290262dc4b9095a316a6bfc06d0e921834a488d6d855e0ad4a4a4d4d849e037411a4d478a02141c84e4d459a8e35126a5c389050d351e2118425083a482a6a2cd451f62106c7d14d45884210647d24d41884a107489a4d3d84ca0a541488e609a6f0994149828f196534d62da80e10469348e121818c927f09741f98629259924f649e893f0bd5347e34685ea9a331f4c9364d0381ae129c33d847499b702ac2ab844880ff09a4953807e991302841664c7d8f5e1edc3c84c6d84a2497ca528c638b62513262ac1b918a708fc0f14c4f847a5042623c03f08652efe7578aad1c052ef63688310962b16cc2d885870ae2313a581c5b30b622c0c58a856d162d2a9e2b78aa6970b00fc9338268963316d455a4b138a2a167254acc6318ea129452649d78c1a4b522a3c5471a8e352a464c60d1191274e10087930b3d25366e48dec919f16d426048c980920342452c4fd1579228631e82cc903f52d413447f3807e050a3d4c5b30f2f1c342a1465d8b6616d420746138b6616d472984171b7d17d62ef85d10ce917be05082ca8a3713d42288d1888c7118c44645199ac238c46a2446b83f616c428b859c88c7118c23581fb0b62167428b846289a71e4c2d044d18d8612fa235c0511b61118e136846300a2003c3dc87b10b6616c42da8ceb0a3235cc6b385ef08d635e43c8876925a6355c31f845713a6275c62c85471ac24b746a286d1119e236c32e446b88c601446758d671ae616d42d892d31aae115c3dc87b1068e1e5c6d5446380a209b49998cea84db1ec43df834b067e1d2207ac50b1c7501460288df1001e03d44a641118a1e38ea07ac26d01ea0144088800f155a35fc2688da508d6190404985ef007a118c6da88a51b4213d4921887d110a21fc44f87f911b60cdc05f86651b0e15f46034111801e09b4028811109a3))))) (q (q (q (ReplayFast.packedGroup 6 0x44b2886c2af052e3cba884c24327d940f604f903ca1fb028c06550fb9fc64d0a879c1cf077143b60348288a16f3cbc14d8f3ca0630194818509581c647e2831c22524be0b927d4c8a9227d3a367d4841b1f8535fe033853108292d6e5b98fdd16b5212e6bf884a9a8f351c8524d7f8d4e1a8c851484ba12a1a7c849418781be1a5483140c18182212c0c390b7166e35fc5da82ef17121a545da83bb0ba243b43028bcb227243cc544853f0a823a345eb50f38702438c5ee50ed8f5e1ef438587489aff2ed459b82ef17121a546bf8605179617442e690ed151214fc2a08bd7081e3a365e884051d1a43ca6bfc7af0f7a35fc6e350ed870201f479950e98cc608d2871c243093a3f7285ec2450b7d1b4e00886d2a16f1d1c060833d1096183a81ec1eb018d40e65928b35206f05a49fb5035a886490a818c365051540be39f860e9fbf40bc3518fdea05f442435390faa05b4ec4597500b88fa01a42094fe3813e07ac0674fdf8d3e43e27e3c01326253c4e2028baa9dff2ea40c4c2f716f9061e4258187018244cc34a85d10b9a1c2c0c492030a8214fc20786a121e63a3459782fd17593a3628384fb206e4c6c87646a1882e0bf45d58405175d105e9058b2c83131ebc385913321e20eec2e787c50f6e1f0c0c18189065e105c8fd925121c21a8c86d90d905fa45147998e49021a4c549228eea882f1edc3d787bd06e20dcc746827f0446086c0bb83b9262a3b2402581f9079e43a40b041898f7a1ebc385874922661a5416890f120160eec2e6835324ce47ec18b84170d461a848168fdf05fa45145d59035052e062481c8f13205e04247468fc7206200f477f41898d2a2eac8a2862d0e160b440c48fe3207a141c5d6503d8a762ebc8208bb29fc743f47a090b7008204247468fe3217a3bfe2348dbf1dfe372281ad0e3206a435c2838405175a14ec5d74fdf8f7a173489986950f5e1d241dd926723f640b420b86a10d4618b487880df0ba21f143e18b29165a090c86c8fdf208640e481b841d080a3c4c8868b31021a2cbc0bf843d0a0208d42778553207940b6988840f0a6209fc1ba4fdf9652090c3de87af0e9244cc34a8b2d0d421a8c31685cd031640b47ef910d0a0e2cba936c52d0469443629d8b31166a41069cc888b911616fa7efc6a321e243f40848fdf1fc540b65968f410a0e2cbc29d8b31081e101479b4417a1c24434820850703163cfc93682fd052e2eac5d690b50a76105c8168baea4db2cbc596853b1b7240b4598526782d2494487086a30d42436417e914527ee2eca86ccb2904864362928c37d06fe2ca20c3c0c110961d1c1dd833b030e4424899869524a1497e1d380a927e9494635184bf21f1491600d934324470e9c166520b880a2cc28a2c07d1651061e34f90410d3e1a9c35283790f6e1f0c3d78389071a480c0c38f3f228a3924594829b2169061e159818721b22ca2901ca6505fa29f28fdcb8f05fa2c928a2c24307da3f744399145258147e605082e4a28b05a45cc5143a6e616fa89fc4050a4d44ce89982f705fa2c8a899cb2905e62dea87ac24b1fb943a628b8790a1b33f7459a4ec99d924356115810e9fc34d6495a887a9fbb1f4c9dd887a9097181c30687af0f7a1d2419c80c08b8b171417c82f7144517165bd830114410b8e0ff80cc81831ebc2e282e301821edc7f0884b176a3f741f090df0c0a1e4ca7090e29fbb43a43028b3721aa2ed415783811e6a2a247d1c1a506ad212e3d780c10b9e1edc87a884b0c0a1e4c7d18bb705ee0f845c58695178a11a42298fdd258a43627d1c6050cb61dac7d190e2909743d43d780c10f6e437c1f0884b0d362eda425d0df07c2212a87ac7af0f6e43a4302879322653f863d787bd0c1a181c3a44fa387c22ea2060c0c11fc22ed4306860521d23e8c3888be09f471edc3b383c31d323e8c5744fe18182441487a8fe09fef1fdc6604fe18c1a18143888ff71fc143d606091050c0a183435190f90b9e3fa487b84530e222f127efc46921d53b262e785cd0f8a358c08783639a6a037c34b40c18f6e1ebc3c98ec906c63f7a05ec45308ca43d2001c0c1000602f21b1d13317c23a643b58bb5166e174c2e887c50f6e1f0c1e182fb05de2ba45158b8928de070c12780df1d1a08d41da90b706c604b4194829904023d040629343256d44ce8829132a27b0ca41004fdf9d921edc3d787931fbd44e602f9310a26b1a5425f4fdf9fbe2f84899cb3905fa2eda7efd1050b9e3f7c5e151058cb643aa878d00b14460bf450950eb97520bf4595500b85fe0c045944ec98f6e1ebc3c98ec89fef11a45e24ec9867e181c2e787b72012402c7fb82fd17c23a641e18ec915d1402e90390830082141c8758b371b260bbc8fe8b890d2a4b148058469178543ae17e90e79672196c59550d1a28a0a647e15009976a2edc425c65b17510b8e2e2900921a2212c87390e1221a0f843d787b70f261f0c3de8bb5176e2ca43b68357069e0abc1798297220a3cfc5bd90b51c920c541b48b9d07822b6c0f981e905c5439e30390e58f7a1ebc3a450d18c0a183488450bb88fa12fa831c24f097e045a816c40521e13bae06f82e490971714804884b0e8e4422698c8c511c61aa2425c7b70f5e1e4c303922d10962f8474c8327076a070c57483c31769212e303833f21463fdc2e782fd05e60bfc69891430532) (ReplayFast.packedGroup 6 0x124c34487af0f7a3adc03e92e10f9609142df88c3101e1c2c3a48379071206440b48b8f05de2dda75bc7670b9e1edc3d787bd165a2cd459487cb0e161d241bc838921c640e41dd8eb7200e01b47d2824f076e17bc16580a5021d4b865c382ef17654b760b492c0a59f0a9c1478f4aa5831f2c9fb4bb997722f2424a8bc0977312a45dc52b7a3d2106c8ed52a787862b9a94ed29d254d4a7e94f8b7ca56b29941778a76977312745dc52a9893a2cb2953d0f9051e44ea950d3d326ed4a7e5bf8497170d4a76153829b21614a4e1598299054a42ca948c3bb03254a3e2cb93cca51b2ea417a8b7ca5131a2426040fba81a03ea940d3730b7149fe060868b144349fc9408a2305de2882940ca1324ff542417d82f116f549f618a9278a2c310948b0527782fe0dda8acc6030c161ad47ff502d8ace14242d24c7d82da1492475cf07084a407a0c3c4b518f905d60b488ea818345642e6818704a61a5477892771d62037c816806d0182182c2ea8b3717962f74544824b0fa61274128817517ae10142df88c3111222b421393df05620a9c5cd838b21ad49de129902d030e0304301860922b21a540368b371796483e1c087af0f7a2f7424e8c5502d22e6c8f3c3890e9145668168bb49133226423a513382d2315284ac58907863f82820c5990f2940b681682530d2a0bf459687d1030e01b406086030c121ebc3de849f0e9206b49018379071240e2816c2530d2a061c81680c0a05f06b43a4502d97562ca430186090cae1ebc33c87bd0c66127c3a481ad24062ecc63ec24518f923fe47f8b870d2a127c5e45021862a36127ffcfff05660a9c79c4b8984460dda0c3c2530d2a2e2475880c10c0617340c391350226351484a80cf0022104a801c5290acd3ffe87c82a51f612e262e6925f04a61a545c480c09dff1f4c9d5887a9713180c5c44e998f9e16fa5c4c4bf1a89094e1299133176a0bbc5c44e51893a43d26acc043080134c692c8180993f0eac11a4c7d8f9e34c42df4bd397a616145dd48ff895e128c47f8efe818317540604c558fa64fda629c131046923fe34a8bb891d71f3c25a93f691cb1f3c9fb48a9a3ce400c2298ffe908f0b4c8ac4827860a211c4138266910f114c97d46a9839e071c27746a182fe0dd224ccc9f104911c67e0841d241d102630b8d58841b365c9fb812f901a1e7c42b835e818304bc75880c1041a2ed459b82ef05460a9c1528b890d2a037c34d840917b908368998695041a0bf45d580c1054a0a9c1518eb101be43ac09786790d361aa49018251010229240ba86a1175e1264213888708e22254454879f1c46085429346a9a2661a5406f869b175643ac33c86a9022a44d489946a9893208dc127810d15b62ecc2c387cf27ee16f410a88bf112a4084239469b897e044a106ceb1025e083459a44718932221c444889511ca11c422986a8841b44cc06f8695041a1a6c12884bf02291a6e1bc90eb22661a54596849901be173c532925123f612fc0898115242e23fc223805d28f108368998695165a2ca406f84bf022a09441278a6521c60eec10644098fa6092c5e5849d08122a241288081149205d48208bd6881312743e985cf0f7a4fdc871816302d20eec5cd81931d320c5473b837682eb174c2e887c50f861ef40ba8c6d0a7214f4a4384ee84a744cc59b420d83263ada0dac03b1b92532413441b38e8e40ba097c0c1025e0a8c75881b5176a2f74177824b0fa62e2434a8bcb041a064c1dd81b3081108365da828f0546094a0dac2a7015e0bf48998bb30d2a1f3c5d584a311d60eec0da869b0367037c2e985cd0f8a1f0c12780c3018a07ac1e58235041a06ca475c2fd054e064c0da440987da2ba443b88c708121edc3d785690b061e443878bd08d372b6c11f90eb0b0e16f4460881518a606dc1e48b9c84a70bbc5c4869517961f4c1258be10ba6094c57483c30b120fb443b88c7081316f424b8bc284a70bbc5c486951796037c3e9824b17c21f0c12780c3018a08345e18b9b092e16142de88c31196216443c949d10f62f5c74c867728e106d60da8bb6842749dc21d41b5a2661a545d584a30f9e19e4875865b0b0a1aa49fc88ea825f3ac40608b3722661a545968b290fa202bc59a824b025e06d45618c7d0d36230440a8c4f164e0f240c941b5a266037c2e985cd0f8a1f0c12780c3018a08340c981eb079608d40d9d20b27e904be8998695165a2cd42518b2904961f44057826304a617b43db8679167204bc5618eb70b12240c0f288bf118200fc44a881504d2315472888251666084c0d881b3036a36a423987db085210242b3856527c22cc2097d1330d2a2cb42518b290496037c3e880af0ba617442e787c50f6e1f0c33c824f0186031487592c50cb616142de88c1118a224c471846d0d5210ac3168b330c1e07142b382350aca04bc2878677262d31f63db87af0ad2160c816469b894616f434d85830e1e2cba34dc4a30b7a240c2b48c7d167108363e287c3249251c411a93f5037e09fc01641938f6e1ebc34d418f832608340c741e18422078293dc0b7165507962c48903259e0792878c5072a0917162e28b3714560bc45c44eb1a1e22cdc7588a2aa4cf104c07382e4a4bf43b403492458d2a29221d0c3a106a547d61588297216547ae8fa91eb0d3e47a2905c065051547e68fc8f8d05363d1a8fcc2b30532)) (q (ReplayFast.packedGroup 6 0x491c9fc802c933b055c0a980ce925f138c29c490983ce033a10cc2192879219e18a8d8504460dca40cc02302c11bf628a85091b0d105e10d937886ef058c1bb43998036039c9fa420d8d16483a0c3c23f036e3a644338398825f061c09793c30d12288438786850d0e2674970929f0cf2083440c86fd0cf22ca45918b2d082e092c3e992a89033094434387af0f7a05cc9ad83750dbe4a8435b8748841b04bc0c393c307161a2433c929f041a1bf629f8b8327ce4fcc177824b0fa61c6c5bf85bf286e480a106c187025e4f0c344838b0cf22c94a06853f170504be097818725c104be0c3812f20724f0c34386890d0a061c38787af0cf21ef41228819253e267437e853b0e922e0c20786b7041a01f4484838128224f9a484c16b23b631547894819a7861a2412281870cf20de494f853b170605ac106807d27ee522462a879f101a3ea45d5420d96522c8c59687d3281d04be0c3903927861a1c34281870e1e1ef4097820d103249449f98b8e9033061c9e18687050e1c3c342899d0d124a7c48487af0f7a1bfc3a488190d6e01f48958f0b04e60bbc5c7420da75624bc2a1939d0d4104be9e186870d121a140c3870f06f20e24097929f133a206403e8f0b05de2e3c0b4827304193c2e5bd913316ed206612286890cf22ca45918b25281a2cc43e98fdd02d216fc1dd8f0b117e206444a900727c24b92097cb2f17022f1c5c9827300fa12740b493f7025e5222785cb2915861f4c785499da7622672a08c31927553d267a482a52161402e310900aa81f127420292a9a55216faa00c6190c754f9e5d5849d28014aa6a2c93e6a53f4a7c9544b83975e2cc41778b829133036424e8898a81b2cd45918b2d25524562a05c157019d4a369468a24a8032dec5d58baf22b22e3a9ffc7890ce94fe60a581aea7e72ddc1778b24a7634fcc9d885eaa7e725ec1778954a6e70e1c9b953ef877a39429f6c2d316f94dae17a897a97632eac5d4842b176124269b48b2e90331a143db831d26d5063609d82430786163c484887310ee203c40c818ca0831c4c82053e189c6380a71ac4971c694f2e96a80d10092044a9e1c18704a54ec66f68978a7570dcc1b8817b05114da69b48baca6d74dac1d993a983960b2a9cfc22b022d4e76876843ca72b1a245dc5379845604529b5c6850f6e0ed41db8261063a0b2c013933aa1b343645c04ab18c8a19ba0f0c25d04c20dc20c6c1e1031921963db87af15610e6e2c7839b078206dc432520f8c8a19c268fc6911a3d47fe57483c317c13ba677491fea40705b489f51fb838636124d0c3410f2526764c289870bd524be13083f70dd217aa347c92f126217aa10ac99b133a17aa0c3c68b0e1e3ac40c38215176a2f749bb868b13424c1434a8bcb0d2618ec3d787bd093a1f4c125853f17ae16fc46188ad27be1a3c5cd51e78022006c73bc1ed019d085610a81870d161c3c349863b0f5e1ef41c68e7691ff0c641b94751870e4f6a347c38b26b61b7c3a442158d163ac49bb868f0d261c3c9b585eb05fa261a0c3c68b0e1e1a4c31d8eb126ee061c4d08a89176a08549824321808a022a10ac68b166e0e0403e869517961ef45ee849d0fa64fdc0b1816902d62e6c5eb83210a721b749074187a4061a2c38786930c763ac49bb869505a219e447f875105fa18cc03e898717662eac98282450f9e3a640c388bf112a479c9fb821508e6114c87551e78f5e1ef41bc8e778dfe1d223a8c68b0e1e1a4c31d87af0f7a4dac3a886fd23ce4de23a8c68b24060b4447f8b351652090c74c88bf11621c3c9b58eb1165e39dc8fd85430d1e05fc190843d0ea21ba41dd927906f23f72190c68f0d261a543de925f08263bac1bb801b06420b329b9c31927b53c2e122813b26e63c2a73bc68b166e1a5459684a31652090c3e8870f26d63ac406f868f0f6e1ebc92881691fba4fdc8a183bb00da04e409d8ac30dfe093c08780c50ce203443c98355063a401a3a8c7bd02fe10f426586e909c60ddc5998e770ad62c9c3a881bd0a9543be20e90eea6ff12545e153798d2a299459a8b2d164a4aa41228e99118614ec45693df16614dde12f825d1dd54dae4a989552609371e6e382af29214da61778b80a5c34b8459a470f8e1e030431c932f8f5e1ef4385838d0e91105e29f84168b6f1f2c2db5327838a080a989d2890d894a7e94f849d05de2eaa980c0ed046916de2c285b6a5cb2cb459592b59c6a2cca948c57f0b022f1286cca2705e22cba387c70f01821a2c81c4eb7814a0b2a387c0c10c724a440608eb70cd61a2434587b70f5e1ef43628493256a1c3c3c98791077615a42ca874906f2436497082ef048a16e45d58ba925ca2ec2977c8951c694b96a2c8e34a56b030475b866b0d8a124c94887b70f5e1ef438287930f221d241dd856906f24ad41778fe116694ad65d98bad228a09142dc88c3101e063c09d950aa523030475b866b0d121a2c5918b7b07022dfc5c3929121c53ade060868b1d6e2e2e5c58b3905de2eda622c4a9093a311244bce27112e38d2940c567044614e26cbc1691b2d49fe12281692501456606c889982da22627d2c0110036093c0674da9892e36a244cc4050e36226275bcfa524fe0304344868b0c722ee48ac8eb714c94566362860b0d16173494e93d322b13e96060868b1f4a40e695a8a7c9f4b030434586b724fe) (q (ReplayFast.packedGroup 6 0xaa414e90b4a92f30dca5a949693431edc3d78339134152de85c8fdb08d24dfaa5acf71055a4332a58cb291a322cd29d4d3a917654ee635693b8a94b45f42128f629e1b01f40c84b5b965243d459a4905920a2d6a781cf0308363c32908c425083a4842356c8ed0d5936ee04d8dbaa93742645da4ba1975a2b841de8ba0a067140427a8fba920b24149e08ace920b4f044828b58920f3f6c85f9033219e241c86454998d2e044a9a0c05726814b3e5e88bcf09462f1a949d247267d42de94992cf216d52562fe910aa0ff420427d907ea8670aa47a150b386ae4fcc1a7436186ae0d841aa4f2fa16650cc79e8f2f053e3ccaa19d43305560a447a55433a8663e32859d495056a0a7415490b2a92b525485582a121bd525615682932259522e9a98b26a8f3188c1445433852a3d1a9c0c50d1f654be630092f8a3e3141c27e91f09efb1b3c3688f7c9e4b4e0479284fb1e594e0628384fd1f75144602585111f6545869c08f6f22c23cc29c0d433270242a2a19c2ad0526447a922cf6f05563cc28c8c507266d458615682951e853d9e36786f68d2f04bc34b4bf7a322108c20c8f668d2f1a5c92294790d6e50cc3448bb923211e3688b8f630526430234bd479248a1c2443286190c7651d42e78193079232243d787b70f2215a41dd80c10c0e1e3434a8eeb0d2e0a2c1c4923524da12fc7b590c7055250823c6d479248a1c2443286190c76064c1e483bb0f5e1edc3c880c122660384a45810b248a186431d913301c251e40c983c907761ebc3db87090f22219406086070ba218b43a381e317ee45843c6548b8c5a4db43a381e2a48b04bca3c9245287a50ce344943314920f34a3a5245a916491489ad13504a54916a4587c51a8a1884a22824f04a651d4922548ba89a42eca1e54798f8a30dc34386890d661ad46a294451f4a292261bcb43241e030461b84bf289930de5a1920f018230dc23e943c986f0304a264bf7a2c20e1c0b9933e968718644e1c6030c7526c661b82f317ed26a65b982f7168525864b089b113860bcc4d449b185fa0bbc4d8496192e6256417b89608f3b4f841c6879ca89b5134a36cf6b084a4692a26c42108463dba34bc62124be1a5a801c481200551169018219022e34d478551ada33a46c428d91aca87b50f47b7841b1ecd50f621294988d2f3bac34b54338d120fcc524801f285b1edc3d7879303261c0499d49d1a85a12a425a89d0a85b273c25589faa8472ed468c8bdca8432cd499a8b28a77f1e743848864a73b3e2421291e8a2c3069c0cc815327393d668b08f5b08423d628b0c42322c148069008f9d08423e5a900c42508464802972c26125c91e36445878ca29345249bf8fec9f231ba47c8478d869a1e341a9537f8c82024ca1080baa40b3e7c2129204a3233dac20e9190a4db45cc20e8f62a32f465c20c91a6925f150c497859c9ceb2ee49df4abf8e22183a3cec7c50f861ef42a1859d0f3a49b494045bb8cf21ef42a186a1025e15a42dd933515ce2afc73a8bdc957f45dc60f8abea46b48d49bf8bcaa77f46a486392c3234213eca825195a32a409e8c8841b2349078e2b486790b764cd457393bf04724cd45738ba3036e1ef40899203015e078c6278d9d060e20543e8837310e22afc1f44239a04e08e21fdc7b70f5e0feaa0dc7cf157116ee2b482390b754efe24992df983e2f7273ac4ab178116ee5d98bb50f9e16ec46288e3096a1aba0f1d027266a2b9c5d181b703c5307e3e88e75277d204e2b88c488f3b088c2a1859d0aa614e20f1cd9d03c61e743e8881325be307aa09c3c9076d296e21092b68473296c11c53b1877a2e7a84cd3b115d12a6e27d909882772a6c09d8afaa81b3fd486391a3235241948d085ff03b6311aa05c7d107e11ab63e886aca7f31c4c3ca851706ad41061e687b70f5e41028cac4212329419e27d9066a32b10648ca4c138c0619c255fcc1306fa2afa9ddd3bb25614fce0948160a023107480853c18f9e4f02585cb0b0b714f9e12593bd8fa64ef29d4d3a915cd4f863d787bd27871c243a453b1877a2e929d4c3bd17454e7e99e93a926314e760d78fa928154de61de8a7aa43b1f143e1888b24b20d52813ca5b048608f45304af5a04e0efc1e18af4a04f30841de8b1e9117222c1914c018b7a11b444988c09473282c51c4a5798020c0452b5001a04e119c90e491d9242125c48e4a33a00203c47c44a0d80ae09f2505ca0b141a0f045194a0b877e0f0c5054c0194ae0bd46004a31946228e2972c88b00593e4609a84ee987710747c84bf982a64c7252bcc3b05f22fe252ac3bb02720d5a51bc045010d1036206806a946328c417b8a56945f28bc9728301146d28be5178a54a5cb30dc17a8bfe946f0be45fb4a2f945e0bdc51b4c358da230d2940c7b70f7a4a0216dc0d905b54b862288467202d44f60e1913d07693056304866c91171f143e1812d18a5109e445842695f32be460a83c118714aa62b88c289f6704ac0b04fb18f6e1ebc2ca87130f291a9e7d886a70d3e3eca7d8cfb10d463f0294fc0e10915296e125823f048a296a928c621081d435610d90d4a2671734899413b827630ca901c21b273d08e654c823915f1079611f81e4a267173c34b50398c9a111a803c0e1097d3ea63e287c31e27027c04e82349e17018c2094e77813e39da6c3c0a904692e0e2c18fe096ff) (ReplayFast.packedGroup 6 0x530a002c147000a05025a7c61d0c752b46152883493d71f3c11f89ea958b2b1456882f715952b261df8ac895f3076c0ef906095eb2b2c5ae83c1169d26c657a8af88d5b26c43564bc78c661aaa52dd2b714b610648ef49a1852e0ac489d492f8bfe311a47fc0331cb523962fb8eaa8a2307ec28848a18eb2504a445c72711fd20d62fd8e468d431c9c9b9468d8eae4a3a30cc72d0d4116ee31490ec89cf19347f4417982f2139a1fdc259106905960b4816486c70e045d441e391ca45f2060c9a10e12078c1fd85bb01821a24345812f0d19030630c863b01820d8a346ce0d0f7a1b549ea81a50cf20d4c29f854109da419c5e38b8117262f3c44c8bcc86c7418c0f18e0d033a069434682510c3218b41fd86790c761c2429f85410b9e064c432835309da0eec833836309262f445d68c1f15c10d8e3e28dfb06c60452346c1e30102020c12883fb0f6e1ebc3de81011f521a3434586d527aa1c243c983530792222c2f292e48d1b186431d87090ba61a322ddc12f01de1d9c1fd906303c6268470694770e121edc3d787930792352c45087910ad2219411c83bb0c5a19e42dd84930d6e24bc5d98bb5186f506c74c492fa75a4b7c61b45bb8b761c246a581e328ee2684706906307f603bc3e287c3082e37ec69a934301164c5489e8353280237943748e748b7703bc1fd906303c6268470694770e121edc3d787930792352c3c888651d9218643de821b021a16ec34286890c720b3438891972292022c01085eb1cea14244974e758e1240e473a51498d121c2497c8767005e011c6f294b706a61b34374928720ce20ac46986f5177246a22ddc7af0f6e1c243c8879307920eec4328cb11c1a186431687bd0c76174489e808b00ba4acc19185bb0a2e0d4a89ece0d28ee1edc3d787090f260f242e782cd0ba24be465886190ece1ef4017804706a60c8c1ba93d30d2a40e45dc86931fea469c9bf914e914304bc97c917f21823fb40218469278e22848a45135a23e0a4486546238c46497a85dc045082d418e55f89a09f6311f45244abf8d662d0a4d0c3fb27c1239620d91728f3b0a5488b46fda2fe11a47f64693a42e117c7d8468da5ca0d4a1fdc70903c60e343db87af0d261e4c192886513420fec34687470dfa0e343ce85428dfb3b243db87bd0a122afc37586fd1bca0084045479d83c60e34a3b868d0d1240e43a38ec90d2626841fd86871de214ec2ce928107ee138c55f933a8d271a3435a81e30d661a1c3448ef1025e4652346c1e3035a1c2434983fb20c61edc3d787930d2a078c3a3838904a60c94a3b86910d1a15a44d0837900da1ef40d990bb0b2a142429d84490dd61e7424988e4a1771a5412980e103c6150c85d9195021a11e49df50bb8f6e1ef41f9805f0a52022c37580171a3d418e38490632266094ca0081e30e2244d2831c0df0f6e1ebc349879303c61f143e190bb04a2066c1c382351c92418a85dc1e30f6e1ebc34987930792037c3e1947727ea0e247245041972609cc5c05019a29e3fd497490c693ef27c44fb84cd13d1400e5d493b115b93ec6230844d20312396347821528462e544724f8fa53a3e3a764c017003e022a388c05f14911a4e3498711241d1a4e0f1869317f70124870479d8d22322c94f469785de2fea349c1e30f6e1ebc34b87950d2615a40d694770c8a195c1bc86790ce2173406091330f3a41047d884491d92124c11c9423158e0c345d94ec983c64a7c29d8c8a8f3b078c3db87af0d2e1e5434986450ce244cc07080c10baa174c2e881ad28ee2d0c76487c50f86150c1c49003021a42ec23c879d227a222c90e835503d25102801c0e10f6e37ec08a824f0b3a400c8ca5161832220441f449078c42120477846d580ba51e234bcec906760c943c7869304a6241c32281e3035a2d0c33891330d2e1b5423c8d8d2a091b560f181ad0d263b2432286710b9a094c5a18dfb082e1b5429d8c8b23291b565a1878f0676094c322867122661d9c2a186d50a52465236ac7b70f7a503429c8563090210848d6469789e6419c36a86968d27191433880c103c61a4c34a8ef1168644d625f9194a0271144809512f8af6161c6384697a16e1a5a87dd22b09fa4292833d19120ce4cda870c60b01a142de281850120dd3e3e86391a5052a4472764c1e3035a1c246a5c1e3020e1f143e1804501164d0c3db87af1a96479c3ca4d4b83c6011404581070f8a1f0c87d4697a362106c8c941e39a961a5c0f18ec927c1352e34b81e31a963b2635b81129a970de40f1949909261ad41fd89a10ad2352c4d490e09a971a2c3438d4a986f4cd4567838114c12ffe11e830c968b188c14349b193620bbc17e8bfe961726f41de894e958f1f3c58549a9a16e4582482cb45077a2b1a356c9a916b10c36356940a85433d8c8be82a1222d078e0f1830d0c32181c31d430d986e078c4d093e083c730dc18693e10c3218ec06087b70f5e1c243c983c9077618b43c888650d2e3b2412881e2861b1a5c61b89051f1e04bca4c874707f60de418650e1825e52c2186c767092615a4a11863321963fe425f85fb08de11e4186919c9f1f5264249812f186e0fec2b483792961241609789050e8e525a482c7b70f5e30dc3848793077621941c6949906f208e489a84930cf224127a6cf4d21c252d479f4f4d9f1e52d41488f4c9f1f3e3c149912ea96b)))) (q (q (ReplayFast.packedGroup 6 0x14bc205853b18e2141c27d8d5f03e64b8c2cf45578f7a120429c44b3816616bc2d585a918d6087424985290a12123c3448c8318ae1674259824f188d09de0598cdf088609dc29484930aae08c43e2848e8aaf09dc2968cdf0b4e08d40538db484ef32740598cdf0b5616a495d8449014e09dc68a846118ad09de2fe84fb04ee228c440855708c200f420045578b4e321c11a8531083234220bcc423190902ce29d8ce508823274043842119be155c2aa854f0166141c27d8d5f1d8e05e476685a908be2f020bccc9507ea169c2d494cd1a2a11844e7861b24e219b43c18daf0f8e17ac24081790a72086ca2080c125da333a059cce5010e108466f83f50b4e16a462589e508be118405986ef18c63b9a059c5a907b6321c64d9543070a32346478c1b01660e4464946ef810e0fd466f85a913ca312c22f8ce50a9e169c3778c631d991bbe1fa8cdf0b523274625846108be155413b88a71016341c69386ef0b4a074c0fd8d71008249ba377c277113e23bc36785fd0ece1bba683c0870b52279430d8c4b0b4e49c4677c4ab18e9339664e80870842337c2aa854f07ea16bc2d385a9088e4b14672802508be11846938d21190e345430d84fb24e219b42ca8c609033004c40c461b8c361c942f54cdf99be10fc2d785a9179133962d785a91885337e2d585a917b1336629485090a9e36d42ef84e89987347c244848f014603a40164cab8c9217aa652c5ad0b522f52631c6710cea1a243eb87570f8e1c9468348bb835a223e024808a8b2700740b04087810e327226ac04b2819113e283800484ef16ac2d686cf09a9021e2ea85d30b9e17b42e685ab0b4e16b413b84230842106466c8c991d163bc46bf805f191614a476384fb0d9e13544518881111e021c0708593080249cc017803d1ad634842278d2c8b273264230845d089a348476b8ea30b26155c95d488f8b5a1b3c2d584fb09aa229c4058183034a35ac0209536810f28dc0438d21005e11842004593820e34d2288ccb102c1113e04f8f1324ea041c51b42778c06108c20c8c6319be181c2e885cd0b5616a413b8cab1986010c2278ccf1c2a14a465284150a0e49cc00e8881262e22ec284859319a5113e2d585ad089d09de30385ab0b5a223c6c7804304ee3a04227c4fb0d9e339497d4277808617442e785ed0a2234246079505089e13cc28085071cf23a1413b8d508a2316ac2d4851125f621f44409253117636cc73c94cb1d0a164e3b485928a2314042838e851aa20694288488f8c0e173489c8c8b0a52223c6cf8cef0a0e53e46af4cef80861734645852900be4bec442882f11fa4c546af488f80be17542e985ed0b56169c2d684fb0d9e1354451888f110210049399243005e010c6998cef070636540d280a30906021c696c02d020e496266fc6070c0617b42e685ab0b5a3a3c6d68cdf1916010c2948ecd09f61b3c2008ce5a7121352631c5d50ba6173c2e6846108be11346938c9b1d1e337c75392c50906011402f8d7f2576028c0168c630356041c0434c9d9aee3274210845f1dda180c7794c9d9aee32742d3842308421064230845d08be11346728eed1d2634b47718ef31d5a187489c8481191619245f7852f0aaa1f1c93887830cd93b4e04e80a3112136ce2d785ab0c7e10da6bbd3f51aee01042118421083233947768e930c3a017c64585291da613f4a0d88a3110210043008db3009214fc045541b8b5616b408f84d6a8270574067540d83f24e8a9fac42319ca1064a7c8e9286231b5c18842758c0209d24f5c67b0b06128c4f553e18f9e16f29eac76b0bee197a16cc0d905b13bfe1258efea78f012402e8088a77f1bec3828d1ea7770f7439187c68d3b02b434e53b1897a037c04792e780d24b9a9d6c3cd0f314e6e31c86370bd548c63908748a1df48c41464f379e6e109487752e78c52104a79ed2e7250d3cde79e841b1e6d4be6345808f25f20b9a9c7c5ff297143a6874808ea13f427c228908c81c7006c071828b011d1b8637286e10f8d4dfe39287c70dca14e287fc4fb21fd4dce07193378752517a97cc0e305994ba630f828aa5cb1b6c36c87c6a5bf4aec3b08655076d4af60a6815b26c14ade3ec92a4a56703649c7529d8fa2092c25a93baa51f1c7c38e85eaa4c71f543849350a4bf1f649b2871d0df61d22915c4c927f9200612380d70fa219ec2538800a43b0e2c9ea4cc19982498c21c5217a7364af2408c8112815465e3e79196a3cf110424851e38faa1e428d6c0af0401465e12484bb0b7d3f9e12784bd01c23f9c08a5191849e3a943c782029fcf3f9c25e80e10e9e1a2444887d70d8e1b245f7861d2546380a7f3c4bd01c23f9a29bc53700ce10528bec5fd11ce1b442165135878e51ba3cec79d226a0aac14f90a8a293103c928913d8c4a1f1a61dcc3b23c544ee6c582eb0d2a494287dd4ab005a4d8402e82ea9a8f43ec2838d46a25b0a3c151912ca1db09741764845848e0fba16cc683115e211416c50b782e606ba09ed265027941a62ec8f0aa0c742dc8da850720d141862e694ea9fd3022402c805f091d1e768be879d2181018e20a806311213aae02f80889ceb10947b64dc39b86388272dd1ab09fa41a26f2c6510885352e2cc8798988f294c2578a3e983f092c9dd4bcd8f6e1eac363489d8c7218dc9664845913a21120a3c7d90d91050630084fd023e) (q (ReplayFast.packedGroup 6 0x13962d48277010e083c28a84930c1218149838c6289bf0fdc1fa83f309c912ce1078277090b021c2d585a909071454638420f994a09dc04385ab0b52124c2428c7113e6120c107840b0e06138c3ad420f8b5609dc2d4848518e2021c38184850b5616a425989f313ea124c68f820f091d12ce4538086890712142d582770b5231c40438703090a120c2d485ab13e627d468f84b2890716ac2d4848318ad12ce2d484850b56124c2594485994a124c242855f0a52325a242cca509be089424284810f6a14ac2b144df887e329413b80870b52124c45184df0f6a1edc36d87570aae17544e786750ddd155e1fa80870b5217ac27186ef0e2a312a26fc2770b52155c26f89d11895155e2d38087194a155c24988a304ee16a427184df13c9155e36e85630446089c2ab92e489bf32942d3849309be158c11182270aae1f1c297848e8a6b324419e8c92890f1694a54439b839e1d8c1da4277994a0e6c13b85ab0b52083a1cdc39b092609dc2408487091210fc1fa87290462169c04392e501c2021c2d48c7b114e17aa243c7b50a6a05e2240c0e1046208ac2d384930f8e12041f9840b010e16a42498c7b09c2182430286c11485120629c855909110e6e13b8087090e1d7a13bc2770926021c4f685290a5e0e6c448873d0b4e10847638c9909ea1f1c2aa8ed6873713cc13b89ed0a52124c3db868909022f9c1cd855e93db021c3afc73d0ebd274622e89d08ddf169c22e86ef0f8e15544e8c45f1db91bbe22f8c9a84ef124c13b86ef1121229e302875e91471a44205848e8ebf108445142778ebe021c2d585a909261cf44f988a7091e102c27186c104ed229e4f983f50e16347a3afc6ff010d1d6e62b84ab24c2320a271c3f50c1232aa241c0870c12117c2268ea687db13843e388910e4a10fc2f541c9839200b20bcc2250906159a059d43107d9021e24980b30b5e16ac2d4808718d605e4259c891041f038452984ad18ad05e62d480870b5616bc2598c6a810f321c0598179041e1a241fb808709c6229c4e88c4689c702cc6438179041e1a2434887c50eb613cc2d685a9092614a4951854318fe12e452882512889083e2d685a90926224424480e10a521d7a0bcc179190e02cc04385a90926083c27283f309c622442ad822513fe1bae3ab856689c702cc3db8be70926321c2af86890eb613cc1cdc5a50182290a107c4930b5a16a464087570ace314411284ab11221a2463f4179990e1d6c27980b3010e083c2d685a90926138c64a817913de27b42a18c1d071a30443de87b70d221a2468f8be70ace31fc3758b170446089425c8307091629441cd8c8b02724cfa608c891091208940748567082a1ed43d5861d0e9105e605984e30926021c64385a909ca0fcc0bc88910ab6038463d4179810e1d6c6438c9d09261084059817909c61edc5f3853789e6545a271c493193a021c21080b30eb6321c0bc876709e616a41fb85370a52138c244929f0d12347c49284b913f514de2d685a9092614dc244929f0d12294425c8c7e8a6f16a42d6854309da4d6c608838d1b1614dc30e8e431cc60d6c6eb45378a860e34951853717f216920bcc4f3041e16b42d486b102f2157c1fb8c970a52362c30e89ed0a863074951853709c21ccc1c6921d17f215949988c11162e04e42c7839b1cbe0d6c6e84c978912122c3db94468abf157c2b087b7289532560e793e4990f1d6c642c5af0b520fe46214c6f892627944f3855b0d12318a3adc5ab0b521d6c637853b18e131be3ad85af0b5231bc29d8c6098df124c04380b30eb616a46378891091203841f9855b18f7249425689ce98df1d6c29d86890b52318e63a84ab1895311e2718d1e8eb716b42d48493016616bc633875b112203843afca51095a31423adc5ad0b5216bc633868918fe12ac628455b89122244294840b044a13842b344e5a5021222270c75b0ebe17aa059c4e10166108464e85a909ca3b5c22e85010ab5139604383f509c216a462380b3193a124c63784e518c5156e29d8c4a89cb16bc2d48c430b56315c22089cf09c202cc1fa8087193a169c249852909ca156c26f84e31896347c2838501091e359464b8d1b043a0384976944119a531be2d785a9188616ac62b89cf18de14a427284df09c6312c66185070a02012c6b24c6f8b52318e29d8c4b09f614047604c4788ba311a27bc5ff09ee1db47b34c47816613841fa8087193a117c2308edd1a3619240518bef258a318c2658c470a3a012ca094c6397de19240598c9709c2021c2d38ec10a5615649388670988f325c2d385a909f6279463144e18b5216b42708c6f07f23142270cc470b5616a42d68c7b087e27b462880b307ea10840438493114e12b452884e10bd6187422e8ed689c317642708c8b0431311e2d685a90b5e319a605c0e1091d05e62808ed6816702cc0bc88a78b5e16b42d48c5118ce12ac2568c7f0e9e2942451c4191d1505e605985ad0b52314405983f50b5e16b42d488a30aaa229c633848102f2302c2558c7e981716b42d489ed010e169c9478c0a82f310843d98c47191605e2623c5a70c3a189464c87c6914f175c21f840e914702cc2d585ad0b5231ea377c5ab0b5212ce344827798ae12ac64140b38166337c25982770c3702ac22444b381660fd40438c9d0b5e16ac2d385a90926086c10e821f13e631ac2598557091e) (ReplayFast.packedGroup 6 0x22cc524d45114920baa459c3df00be01240458eab01be44ec128886104b60fcc973923f2722361c1c380a9291d15663e385591b1d1c163c187790f8d04ee6ce8d9f02760bf46c5852925ce023402f808b008e48fc6c386230c52120412e83ed07be1414036840307e614ec4598ab3021a093c448870518f20e2464885a48e0b1cfc39d92e509c61c12559cd8b0a524b9c91f817f1b0e0fb49c886230c52120412e83df0a0a0fcc11a8ab318f21cfc5884ab38a762fd43ea92e319221f1c3bc81b291672a0c6188245191904ee6ce923f071236749738d9f011a017c1908481116604542498d8b247e05fc1f683df0a0a08d41f986290c46361c04580470a5214ec017939104ba32445fa8b11027631e41048ab318ea30cc1dd824507023f72588c73b0f8e1c2c3298ca891670fcc28283ed1b3a120497386290c4648fc6c38d8b02fe367c046805f0116011c294853b005e4e4412e83df021a093c44886551b4a324409d870b195104ee58882b1054622cc81f910b220204ec283838118212c4649c8b1118e932463ea8c91246136966ce8d47871248fa63cd03b054e351a588c93918f230cc84a8b109b3f367429f8d8a9b3b0fb402f945114920bac06f8d710119365623b8d0087db0fb45104d8f8dc213ba68dc3791a35361e312872d191535de3bd8aaa9ae306b466a4773877e1dca586c56d0b0e15fc5864d6b81c212f408a4d6795aa42545c34ced8c4a1c8464543ed87da094a66accd523ea33b21f6c3ed097a36e429d8d6526d20fe45d482ef16f9359659583f9165d0fb6282805f07e6094c3ec895f0d924904363861d2272322c0708c9d0a7e192419094771d92045410f83ed089125c62ac851c92bf1a24388495792e2255c17b895e9abf191432387c69aa303643418da89a673c4c9804d31826200b2696c12f194933963458ce49a4f0b74a138c3e9a434c142f5864b24a9327e1b48c9e9a3b191432593b49a372cd45948ac3212a2ce2307c70b0c1d3456a2890390cce0b9a382cfdf054647aa37dc6fb0e0a17aa684d4510ccd27ce4f9902913e6117c80f4cab8c9632aa683c095017533be07080db088d32a61f9825d0c5232a491f4ced99aa42ac14d90de99cb1f5c3644cdf96562ea417d8a2499ab0a9c8964cd3853644aa667cdab019d330e3d687bd0d912fb61c88bed058132ae61f82c9014a0baa654c88b0bd5329606f82ea993b038434484bd1121326e06b8e2328b2465a64cc23f0ae216f2649c64b1911323625a8c8d1d3132469df870525c5323646188891919323e31987cf096a485a646c4b52909321e0b9920a990b04bc3614a07990a284c03e8a06990b01ec03c8a6498c71cb493b450f8a1e318a306c60d01a1320e11a8373021a06a40464c818ca215542244c7f88ee4b9a63dc639251d31be34e9391088931ae053847b0889319e23b841298c71b74629c54f09dd3146391921c988f160c68c483986fa0bdc18641df8cca20e497e40bf812a077c22c80be94bf140452f4c2d8b66507260ed4170645306e2e8866c98231b3c08f94d687470e8c1914bf389ea2fca606c24f04092fce3008a5e949b0bf494e420f841e12dc25a8a4c97cf099465482991b012d963e681b90afa367258bc56d085616f4a1a854c95f32d1498786c8956b0b1c0528d8694a70a441498f6294a350cc88b49f58aa213a249cd1f120fd24de49c89370059063e0c7824328750c46091831093e71184234922493db1ef436a837493cb192422445a785de169a0c2c18519d9274669882348d2f178c2ea8674831306245aa8bf305e630b20c4c1890d2e2d924e7cbc5077e2e7a467c5f90be617f491648b38be65252455c03b250e532405c48a784be43b20bbc3dd02ee314c451c72306e5207e3db83b48feb50a4100475fa6761b0a3adc03903b202fa38ac5fb2a7e20d2381cff710591bbe1ef8b7c8db70ca48d683848db31a0c8ac45a786f609cc88b45638c8219922abcaf91f9607747f74535960231342c48c4a89cb013c96d44db89b6003c29a84e519a9136e26d8da51c1a155a2afc2552681156e2d985b50399136e26d85578a6a3352272c41b0a0a3a1a26dc4db0b6a2ad427244db9a3a156c01d855709b6158c2d3855f0c76180c76f84692a09157e2ab855f09b5169e0778d1d0466088434c85a71dbe1aec08a45a788d2490c6c988851d3a1fe45568dc91bed158e46784e48abf187c70f828f1ba5155e68e803b0c0209a441688830ab62af42ab8e9c8ab713cc2ad8ee51c763b0c27e873d00a1156e28384fb0fea359a2abd2431be23b7a29ac5b30b6a109420e800f039a3a1a272c5b51d6a30f420c8423001e3a1c89c8cd489bf17fc40f8f6689b7003c1538e1e897312bc9f044b3823e13fc24cc6cf09b51216242907d09f641da242c50709fa4732241c49904d112062dd80eb25cd10fe2ba925c84ef22cc45541cd8c3a103a0e4c1cd0391021e2d685a90b5e021c633853b010e16a42d78c8518c1083e63a84b91495021e043873b010e16a413b8ca5041e10fc2e88481090a14546374481810e083c13b85ab0b52120c043820f0a2a021c21f82770b52312c240868919dd120636c86df0b4e16a4972820b07ba09946e08c8d191e306c606839106b614d221fc20f194a09dc04385a9092612cc26f851513ca139468f855b087e17ac39484811145))) (q (ReplayFast.packedGroup 6 0x9e4c3842707e60fdc21e8021004e178400c808b123a3a3c451935d275e150c01583ab059900ae1f9874f0fb21c8c1fb843d042a00ac010802700320fd430981130e1a1d2435d88a912c6272449b807d1f0d184e10a8e8f26ba037c9d7868b04e2228c3ec872307ba24c43e38613083a32ea498c7b9075a08d4649810b0d8d247600c802101160fcc3a787d90e460fdc21e83dd042a174c013822f21aa2474345934d275e1f1c1b492d512aa524439e9337069d249e22991e0923b2474496896b12ca25644b782430fa6397a48ec0190042022c10a83f312f60bbc93645e980fa17a23d3c21507e6108c8ed47a180f23e1a2f4c4051f0d17966ea8f868b5f08541f98475883a10948ef4427930e109c628935d071605cc01080270bc2006423a808913e24eba23ac47518a24d742a0838b02e6261c99f931d1b0e08541f983f70a0a16bc49c873d1d0916be10a85e488eb31449ae8d870a820e2c9ad8173130e0fcc10a81a50b5e141419b8c3b08ea17964f389d912964fbc4dd447589f611d22d7c38b034a05cc5fc4427884e0e2c1f983f7087a16bc10a83f307ee15040d289e913ee24e48ee873d083647ba2d7c3f507ee32544de89fd0b5e0eec1df83bd1406498c4a745af842a0fcc1fa90f51fc2124c7318569192d109e0b9838b042a15044fe89e917f2109c5c1894e88eb08541f983f723ba10747c5442782e60e2c2828bf916150f9638d8b1687a71aeca1e4215992208549af898707ca0f4c1bc85e50ba617842ed842708ea0eec4aa868f126226441bd897f0e121c8c1ab886702a6260c9a9894688eb261c12583e5277a124c24e84a91b65109e4c383e507a60de42f285d30bc2176c4aa868f126226444d2837b0b0225fc99a81730a0a0efc4c14215930e0f4c1bc85e50ba617842ed863b08ea2554347821506f6109c4bf872302e6141475a8983077e269223ac5d30bb618ec1f2802100320fcc044943c884f261c1f283f307ea092c9de83e789264a7c73143e5930e109c1e9893d1b0e16bc1f383e506f2375c1fa83f705f624b44b2853f0a82128406b8dd312d625bc4b487a11b3a16fc4ad88bf0e46225423a87a70f4a149c2908211099a51246d444278bd224f46c383e707ca0f4c4878913124214fc15882af1246249c202891d084d24c62a08930927b29242f4c3e707ca0f4c71d85e9127614fc49e896b12ca25bc72f8958927b17a49ae83d3127631441778e14927724b417789328bd338ec1f383e507a617942e985e10bb60fcc1fb85e9125a24ec4a082b1055e0dec24e8427126a101449e45e98bd204bc9da45e986f217a429f8541132a009c2f082cc932b0fd41fb8c9513324d7c4aa8991132a133458845e98ba6176c31d934d0bd2321c9d78379004e17844f8c505059926de4db89fd285e27c2760d43727bd1dce2c28772927b10f449e4eb58faa4f0a756ca5314a13a9e30b811f0abd3a763db87949d2710948ae48b7a49a22da1e9c9870702255215dc3d303720aea3cbc7970e913a3e391837498b71ed43ca47738ee64e0c9ac443fa036316a13bcb1704ee10fa58bc4cd18f906f60de8b169d1713ec84b4e8781821b0a742c4c114b5367e0978d9e9d03227ca5d4e79848a450a731c49d096a278a72fc683281d390e17793349c770fcc6c3874f12c1388e1e3944e87830f049a24a018fa61f345004e1f897e132407084909b9b32542ce4abd9b9a21123b8c293051e3d823a6c74d0f9a1dc241dc6011579099e300826686e31c8c1b8431387220c4c41d92fc9c2b0dec4d349cd83860ec24e4c9cd080a27226fbc60114c503ee258824901f5375e1f089869ba725ac20289649ba318fc2298660941b185c5064dc18f6a1e4a6d9cdad13911e7666a879c912f15b444b46eb87ea0fdc3754daf8e261e626d6c3f307ea2b1a1b3c367051516be2d485af13bd36a64ae8c9512d936960e985a0923b361c48e467b8cf64f026cfc4c10d91361e34a8d869b3b10143d093de9b0f0fcc1fa80eb092134c6111821b040932a61f983f50d121242648c5e50ba617842ed8214958f1a242444a49a6d6245a3cdc0eb0f35257e12681530409141618a88a287db17342ec86370ebd06fe0df814d04090ebe37284e883df12bc32d8ac6827714141f683df0276257c5248c910fb21f1c1d7934d03dd32463128d871de2320e91f945091670e841ab43afa47e361c4af88b30ca6257c4598a4929560f7c28283f3075d22ce978848124a90ebe2408629247e05fc45982cd1ce20eb41d78c82991b2b6c17d8a0898f3192c93e82cc96232c4488082b121b92c4615382a323dd2ace12693269493362ca288db8827704ec30e8c8b07da44e4a28938b19da03ac9c88b4f0baa22cc2e782cd071249f2459c05f07e6004ca3b8ab31d5507be29f808c8277017c1f68b11011a037c524923f07120fb4588808d01be44ec02f8a49247e05fc6c392e72722188c045804728ee0c84459813b07be141493e82cd187e4ff49848653021a1f1c69a8c7906c22cac80081ef0f0e0f3a63cc3ed1622023406f913b00be292491f83df25ce49f49c886230a0a361ca3b82cd0ca630ce39d87c69623017c1f983ed1622514412e80eb1b1648fc6c3939115660e1c93e922a96230fb402f92e71492037c7584ab387be09440418861035a02a469893da9167017c0248eab01be) (q (ReplayFast.packedGroup 6 0x225c4cb4397840e48e4800437781c22242010c7cf00410b5e16b8953003e096c12e80170f3a34444d442d784c2001c12d870905ab1d1c1a74217852a0bbc17989c083630fac130825f000e4cf414a825d0a9a26044a2899b036e08fc10b837722320e5c16b82d50b5225f40d889848b531d8414a421784c2097c003933d0dd626120d8c5a9052a0f64130825d0fa64ecc43b886f042e06c4468454d9bda0a521fbc0b713150fae130825f000e4cf414a89851bda1bac8a543d58f9a2114708891086ef0a54130825d04be45548b382d32249001e00389848617098412e825f221e0e4488a4007852a254c17780070bce096c2ea85e304ba17744d1898106ee1f3488c8e0b218609cc148897d07d621dc437830b0486314434743778e9a2612185c29507b2098412e825f2232452c8b3827305ae0b541ca897d07aa085c0d8c71706ed03f692680fc800f0a54130825f06ba0ecc1d885bf0e9606c40e183f7138a25d44dc89f912a20bbc1bd8007061615342bd89d4861722e443c92b113fd001e1fb89750b7e26e41c7829504e62714177826104b6097412f85a7223242a4887911525fa190c04d830b107a235c8228851104a0d0c003912287ef098412f83b103860fdc4a24007800e23ea3d3c03d299d0fde1fb83c313091b5e27984ee87ef0a5436b83f70ec309cc4a943f784ba096c856826104be44441d881c307661d2c1ae838f052a37b44c28953132e25141bd857d047a2d941fb8d99007617fc79e93028daf25f42dfc26104ba097c1d983b10f6a2e22262c7cb0b7d0a564bc825d04be3bac14a89790dae1d842624295852a254a3d0c26104be45a41c8914e8ec3097412f92f0852b25e412e825f25e20a5217fc3cd12bd0a564bc86d726ee0a5417f8761125212944f042ff8baa177412d825d0c763e3a14ac97926ee1b5c12d825d13ba27ec49282ff0ec209bc863911d00da0a5440089be8ec325e436b87a10ec224923d0c9790dae12ec25389dc8ec3128c48f474d877e26020b6c63302d91bae4a283bd13011b661df88448daf03ac34a88a68cff17542ee863a84ef1c6c13b462b8afa1d321aec1cf06b9184e20294248bd322dca5045db9a123baa2e9c5291b1516be02085fd29b116b61da83b10ca617ba2b3c0e129e1157e3988c328aaf1ad435e92e48a4f1a2c4f6413d8c0217cc865403f91fa00fc09e45258e3e18aa267c5410b350fde3e68e6707d50fd61fa845d089a466a1fad19908a2468a1f9c0190eba1d849cd43e79efa3e0c36b8fba87af185c2af43938aae4d5a1aec26104be1d8c1dc42b7847a08ec48c42158ace15843ab85a483773fcc234919e82db1f4473f40738c0619b2015c41d08363e7200ccc91003208544c38a4d12a9009e12188111a45008612484bb1cc900660dd802700e605b415b835d125600842ed828b042a174c1f9863b130e258471d80df13c60bac3de87af003200ac52d87490a7e124c38489fd1402092c4db4019804e01cc0b681bb056e0d7401085db0516174c31d80190726022c45d8d708727009c039816d03760adc1ae80210bb60a2c4958e3b0ba618ec4d492d50d350d7648b80210bb60a2c10a83f30e9e4d344c382ef134e26ac4d7824b0fa612742df9037118624ec456853f27be26b215bc39302da01cc010802700320fcc4c382b701120d7215bc0210bb60a2c1f9874f269a0adc4da83d713650ade1f38273056d0f9e4d789ab07af127436c42b7856e0f5c4d742b7842a1b649588873106e108415b43d7842a0fcc1fb89df2566210c4078859293a27bc29f87210a7225040b1824303210e4e0dd892b130e27f41f983f507ce1b621aec35d0e8e50f21aec2151ec506ee00c802101de02240b683f306ba1d1c0dd943c86bb006401080ef011205b410a83f324da06ee17d898682db01cc01080270bb60a2c4b9895b02da244c0dd8493094236b44b241bb83761e844b741bb86ba24b40b4896f042a06ea1aec53f12d625bc4c38d9d0c2625920b6d34d12b205b4496816907e61d3c4b2821512de12740ddcc55130d05b61f9874f12ca1a0c29f896b113225ba039c021004e176c14583f30b5e14fc2a085e912e6256c4b5896912de01cc3a7934d12ca2564090c683113101ce0b6871b0b5a0f5c486821507ea0fdc4898d9d00e601bc12484b712ca361c654895901a608944b1857f0b72230c45f88c1115a21643f488d50a4e149458b835d06be048430b84cf12da32542b386eb12ba1d2c4bb839303761f2c1ea87e5257e19fc41047a1930e1b6610a84268bd316bc013838d0042176c14583f300da085436c829924d9178642d949c8b5f008401385db051608541f983f50bc217a4015934d0db21e8420e91d90f4e16bc35d892712c51b6610a83f3083a44a22f4c5e10e8e008401385db05160fcc21185e90e9e4d346a087a112ca256c4ac89630db225ac29d83f912d11e8603e893304e624d22f4c94300fa25ca013c389004d17862f085e91259184e1fa8d87193a29222f0c07d00f2244a213c7d3183d009e2138027005725cc4a182150042174c2ed801907e6022c31d807d0bc9009e4c3842707e60fdc21e80270bc23a3c9ae8d87005517a603d890e8bc308ac65483f307ee10f4015d329042a0fcc01585e1125a244c6e987a08bc308541f982fb1246243c2f4892080574ca410a83f324d9) (ReplayFast.packedGroup 6 0xbfc18485b10b12136424a856f070219722c4c4d9061215a411082290b6216d42c4815d040a15bc1dd868f21e916ae6a4874711190bfe17f85aa8adf30a42b78c2e8d1f31142b78e51188119765b3856f16c118ae02280cb0bab006c04442ff861215a411485b10a820bfc25345ab8a820bc22c4c3090b62129c62b8c5d0aea312a26cc5690f721ec41e68a46894f129c2c0856b18b1129e626856f189112565538aa287ef0c242d883f718ba315c2be8b0687ef0fdc584856f16090fde2b8858918b10bc618485b105e20fa61f4858310250fa6582856b16010f562ef85d10ce10d7618485b10b6a3104621857115fd0c26184845106b90e562da84be861337c4184435d86ba16d422e8c5e86bb0e543e187b10d9211442da85b106ba110c1ca800f08ce343c260810915810e5622885b50b620d7422184651d52117435d8e9686bb11441ae8649072a117474b439586ba19242eb84510cba0e5473d4397802253ea1cac35d0d762ff21aec30908ca114475443098b6216d4969846508ce34a2178c5b105e22c3c583857316350bc62d887ef05ae312a15dcb1516050ade2aa8970852734f43a642418e3631f20dcce27092e22c445f85b682cb06b40f140ff894a129c63a40f9a5423e9414440c78b0a3bfa05ac70b0dfe17aa043c6d10bee1dac32086f711de235c4268bec810b062c608403f823e13f426c40258bfa140423287690fc64bea00fc323064a368a00bc01712a60a5448a82f101aa009424a846f000e0eec130825f134626041ae83c70b5625144a489850dd615f40dc87cd07aa0aec05b80b1016a2af443b887110da23549e493870c561f9c27f86cf228e05946b74017804a001c1c7801703a60f3a00bc98512a6245400b829505e201b403b801f04e6175200fc00704c2096c12e911521522944347833b018e175200bc007004a0e3c1e78953052a24541788261003e096c12e8017010e44548548f43010a060c0a985d5208a169c184868f007e448a043c953052a2454178801f04b6005c13980871e6203e4042408792a60a541398915048e0bc400383bb04c2007c12f801705220fa443b80f9010a3d447b08395010d03e60c185d4818f448c8228309007d00960128007079a2512012c2b7122a09043ff802503a6005c0638953072e0a5412d825d01aa0fdc07c4087852a03543ff83d904c2097413982930baa25f407f8c63010e515c4c940f99fb603e47f2424192a60e5c43b8915000e0eec4c2824107d20dec2ea4949848e08ec4a4494f8872493c945491f82d21d8248dc4c9091d12564a78495094212b44e34495923e253c24a891a86bb26041ae8996929f0e5c4cd800707764f9c4c2494b8e1a0d4a4a3c0671481250e4938202928302b432a82ca927b0934998820092771aec25f493781d200b249ad475021d24ce1dc823505ba4dd2484c24d0446080406180c50fd11c0e07880350e062b42000c0010016050a39cc04b0e711a0e3ab879285b71a0c16d4739813e24220f7c58503dd181630f825d0c0a1ce439792e50ca617aa498c61f0c751886310913c8033006469046fb80321bea1f6c01907d924b600c94529257006463d44e1803213823afc0190ebd072600c81c88feb00643fa4929803243ea0b3c01902cd249e00c9428913b006444e49258032497a491c019251d248600c92bc923b00649f4491980324efa48bc0192735244e00c929292230064a16490f80322dfa486c0191a3d242e00c8c6c838300640e048fd8032529a47dc019291d052600c814891a3006495748b780324c12453c0191ce1226600c8e6c912f006494c486f80324d9242dc0192675210e00c92aa907b0064485483780324b8a410c01925a1204600c92cc9003006492447e98032491a33bc0190ced00b600c802c8bd700642f547e58ed217023b8c25b04ba26a43ce81ad04b6097476489a88d1f0cf400345e7a8562ef22eac5e70baa178c2ee897d0ee21a3a3d0c26104ba0e241b8477184c209741c38f268ec3090c8b0474d84ca369c14f8d888e2f1edc36446d98f9a1b62315c3c30c55085e10b89568dd70f0c5b245bf851e294a2d4c245191d09d602182748a0b0e2428245138dca27d225ccd3717cd0e8e09883a287d717f452f43979be60a52185c0a1266d0bde00c82d1052a4d820b2c25902c903d636e80f485af163489741b19d5a00a685490c1053a3cc2003c02905ee06c4003829505ae3f9c4cd898b122a0924258898505ea4ef216bc0070362178c01284470d1a0bdc14a825d04be262c4c689970856456c89882d3230900a616b81b1133e0c2c17b898513364ecc43b88c70496001c2ea85e30ce2262c25c857f0ada263c4cb93b70362001c2f380291c06165c0e293170f32144c60642f7931606c400382f713360b5c2578497133e3f9c4c6430b8b520a5217bc26104be001c99e8981052a0fac16b825b0b7e1bac1c883970212261417b830b1ea242e41498952872f001c4c585e30baa0fac34c867103620b5c12783968dd7262c2f185d507d61a64338800703620b5c12786eb072f0e5c2cc83f9131d1bae2df83eb04c2097c003933d13020b5c14a825b0212261417b90bf06161dc44a945bf84c2097c003933d13020fac14a87a10b530bdc4c243eb85ae06c4130825f000e4cf414a80250bc626044cf8fe713362634223898b0d1a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1ec43df888d001e010461e841b027e08a46858e7b0466150c0c181ad0e92044474184fd023e126c3754233801e30f409f85b50b6601446dc841b1a1608a473d84550be6118c44682bb09b613cc28a850907ee3a541fe8e82845f118c2da85b300a236e415d84db0b6208cc73e8d5b0e7a010475e85fd0a0e08bc2848eb30d9e047c136938f0dea366c47788f50092227c441865d28ee00fc24c84011b96101c12a88cd088a10c474b426d84661504117c4631ab601443a3873d1d7a141c2fe80411cb208bc2d987bf0a86060c6088eb3152e38e41b982f114d24e2c1ad8dca846701442da87c3046616c409f84630e7a09b426883ff05fe0be47548d291ae63bd4556803d0bfa37fc92a84f10886024c2358ecf0c7a37743678ea685f3118c39e826d07fe0bfc09f84d10bf20f5c01e8469248621f4442887f11ae1fe446d84d31c562efc3208093057e372417c928489a709b409f84630e7a13441ff82ff07ae490c44088d30bf2134c2e486f489a709b409f84630e7a16d426883ff05fe0f5c921887f11b611a42fc8ce90cc10f5e2fc80510f8608cc2d885b51a5e33ac72a8d0f00822ab467c925509e21114320846b1a2e024467a86cf07ad0bfe09f84d308a618fc17f8ceb1a5e5414678815524e633fc43f832d11b64bac68242ffa06a0bfa269c13f1a5235cc77a845505fe510c93943ff8b6a24ea17fc455012a00f42da8ba7017509b6028874708c61cf409f85b50b6636e41ff826d1d2a141c6a9426d89e6014411785b30f7e16c42da826d1cd64ce46978d791c560bfc54b932109d639341b985df004609649c5844b1bc23abc30b8057052e0d6c04a87dc84db13cc028822f0b661efc2d885b50a0e13ec2d58ceb1ac209b454b932109d609641b985df0236008c9c5844b1a72355c02b835b012a179a268c5b500a244e409f8d0b007a130425f80ef0d321aec74884692486364c4428e7b0ff22ab44a6446b80ba4f4216cc27305b1118e02882bb18d2136a21ad29b25150e560ec88aa86134df401d94f684531f0c3d885b51be21342110c5d90ba218ea09fcb1900a30c2411483790576136c09f85150f524cb439e813900a21d34650413f86120aec26d8233044216d409f8517086a156c662856f0e9a2aba09fc309027e339c2ff822906f20aec26d822f0b6608840d78ca70a8616242848cd10d9e1bd447b882f04ce0a8c65a4309827e08a41bc82bb09b61ec43df803505520c241ca84f30a121d242ad868f0bfe118ca6343958b660e542a144638d9e1074741439584520de415d84db045e16c45fc859c86131cf4184413f827e0e52114c13f04520e566568425001e156c23142298452134c28c8395194216242358885105e303a28cc395194208a43a3805088d720ec9218cc71be233821cac13f0576136c2d88519195a1804021846b194e16243a685150a12339c668811f0ed220b4415880911a60e540a247698a3204fc6078cac8e9b0aec26d846b194e162409f8cad0b6216740e9874d105a303a3a6c5b310122cec00245898576136c28384fd19ce044466845198452134e3a3830888d70aec23584da88c710746c8439595423d9a136c5b30b621462114ccbb072a0c2209fc26d045204fc65d87b10f7e1d241cac55b083a394a09fc4d309e609b411482bb09b61ec43df813f0a12145c2c487490ab60e541578e2b0ed20abc2fe80851c350e5613687bf04521ec43a4855b09a60e5415d84db0a2e1624284874d09e616cc2da8a7114de1a3c2028d531d0617f4608439589a60aec26d8517027e062c3dc8462827f09b411487b10f7e1d241368ce70576136c269850919a21b3c2fe855b198a145c2c484f30dea15bc47a839511061aec2008ce108a6490c663813f19411ee62ad8769883a354a2f8c6d106b63aec92b85f08e9b134c11482bb09b6145c99644d38576136c2d985b10e9a134c2a1474d845208bc2d98221035e150a269c1530b3909b6136873d001d09b6114862d04da088411781af0f5108a63a68747001e16c42da822909a64b4c2128ce108a6331a269c747001e118c3a6833906821ec43dc879309a60aec26d85090ed2047c58e4769801e17cc23180410f621ee41a083390f26134c2798401110a202c15d84db0b6236940a244d385762adc26d42298e9a134c19f834106720aec26d87b90f62088411485b113a5134e19f874d0576136c28a833909a51d363a38463001e0aec26d85b10b6a376c19c93331b621d3428a8509084a32fc6738cd1198e349497b86ea8e9b0cfc99982bb1576136a269c2bb09b616c4110822904021ec43dc84d28dd717cc452468f99ce107474a465d80ba15040454547a4a6227c2a344df806a0aa426f41558da217f40aa92728b13010401b8ca68adf106420e8cca89b300ec9c744958bfe276a1fbc5f3008210021aed2730082126a07fc0ff18c10c26212800e85ff16cc2d8811b023e13ac76a42f18d9a1b3c36893211c790aee1848bc1092a0aec2d8830905fe15bc0b583f705e20d742b487b904661ec411087130f2a0eec2c487d309b2442487a806d0926129432e8117147d197624a835d0f720fdc3d8856905e21c4c3ca83bb0b620c242c482bb05fe15bc26c90f5094a124c3e9816b221201b411982210ae2045c5074589a5522bda2b7ca9314b9136618485b107022d842b88acc892b) (ReplayFast.packedGroup 6 0x1f5c7434aad843e08c408747178f561c5a553c52b04152a8e37584148f0f1df43c34aa18216040c1144a9b9d7e0f1c91e4a978cd21f5c335877b15271cac1174a71871202d43a44a6f80c20a2a4bfc01b12fd29a678184252021297e375841094bb03144c04a53879e16942d085091929294639183891d6928563ea84d2940b28545024a4d8d160b4414a83df0fb2248c1174a1586fa2852525c37d1699292617f828a948f08bc17f872b051517ce28185f2948b17cc283922894831d742f5497f802225fa394cc2d0e5217aa51fc68b05a20a541ef866b12d906e62c281b8941f15bc28e44a3948a128c5254a03884a48b2500d0a3084a3caa4ffc04d1d9527f62a187d5246127ee27e8507204527e61ff931693ef3f6427d8fd08f0f1e1c11749f5972e08ba4f8c455211927be7eb84531f9d0e9e1d381eb079d27b6310841293d327a4794841d210927a6212841b1e3d279e3058d0c8e571cac39385ea93c71fa4114456589c207242b249e18ca208ba4efc0b506a50e8632a9309016a0e824eec5cf1911276e05a86470abd276686f841b21ad27563bd89c693a732ac1734181804606024e8c3a7045127263bd8785045d271e39b8745045d26f62e792d48c0b4b6c0278607000e4d2430f89c50c0a1f6439184d3137a0d443dc865309c21b9c3b2470f80920344387892d05d600749c649c587124d224e0c60b137f347433a49bd800e20444c149bb8b660d424dccf85083a475a4dbc21f0462045a4dac68f0ce926ce75a86728c4b0934100442d885a05121bbc6251d6a418455883771de111c6238842508363e9a4d7c9af1d263d524d7c41b083a3d6a3a9c6750ea617aa4d6c425205126ae3ec80b5134f248c3a4495789221302015c02b12ad269644892e71a89268e347865d0ce9267e6b18ea49333199c349499593061ed475a49938eb2260a4c8c0a10b5a0b1a4c7c60b28310d9e3138366930f1f5c642436b84e20994231836b0d1e17aa4c1c7090faa1e4a4b5c60b12d526061458927100208a24bfc01d125125ee3da87ab0e9125360fb81ed0451226624d820b0b351b2e06f83df018a070c8fd844311321da433b87e912990196050806527b10ed63458dab008a24a41ef800719261b2c0e38801025a4e2c1da87ab0d9125e61ab80b50ca6157a4bbc55b08c60d524b7c6030c9625ba4bac67107ef339433a406581420fdc0f88065086125ce30493fe92e318242ab867492af47dc2128f9290c3093443045578cd61f5c2ab877512ad25be33783df05be187c4b6c923057525ae68e867092d314c420841a98352066c2c4496584a2045218fc04500ba0c7a4b1cfc712c306740d58228863f17bc05085d7063e0b1a4afc6470469257605a90e492b7162406549598fb21d643358923045e0954343892492af0bfc2f5431f800e00b414681c7063e16b22a5c297055e524c85a846b1e7d148e1ee824f018a030c0848103100201ac290c9270451084646188bf115a22c429085230f4608442a548ab89c222aa4aac21f046204524a8c63f2a75253609681809293435c894828f22e5251e2ff8e4482432cd45928b2d16620484591493ba9922452499c5fb0bfe429a48ac03b1a0d084e31f821291ab436c8bb828f2255234614b82a3216122ae328844a83bf19040ef48a587c23022446c4e10ac91ee61ed83f3045d151e08f81db0072151c40181448613025418441cb8396071c016419f8d1250020cac04b032a067c2c487b90192079c1fe48858c0653f243fc4d128e91c468ca8711289921c6961845f089a467a436d44517ed20ee25e9260906f093404081c10452036c0808149040520be25a9404902708749f8480b9b463e423ffc25101be08a23f7cc0b1fd11f8e3f184b5093e28746058b688fc72dcc50f849d18162daa3eec38717f11f1e35d87c38c062d3a3dfc2630e0a0a941538fc28f73005c2c4804b029203223d8c22f0dd63ec23d4c6011ab11da60328061045100fe367803e8e9b1864276474383ce08a22f9c5f309ea140484d45f3953642820bbc10d020a05cc1c5935b0452242c0bb85f3038202a40e8472f815208a2382d0cf23720ab47b946f5821610c2312c7bd0c4a0ddc209400f801e24ca375c00f128d1b86007943e8c0b003c3024621801e18822abc00f0aad157e007855e8d97003c69346b1801e34ca347c00f1abd156600785588cc3003c6c7465d801e1c122f9c00f193d179e00789d08b6b003c55a45b3801e30720bbc00f02ed16c6007937e8b57003c8744589801e3c4a2b7c00f0dc1156e00792e48a33003c8a444f1801e43ba26dc00f272d134e00793ba89a3003c6a6449b801e35f224cc00f196d118e00794168887003ca384431801e23421ffc00f290d0ff6007934287ef003c94143d7801e48ba17fc00f263d0be60078e4885e3003c3a142bb801e20da136c00f0e5d09560079270847b003c9564235801e1b2a119c00f24b108be00787c68453003c11a413f86f235b46e39244816708f41de80b3268d044600789470825014632582c912821ac2007c463001e044402885b5111a44e420c8d52801f044402885b30b6216d420c8421027e36e4007873d1d2a17f4283927302aa220471988d31c6237bc741413f8b6a16cc0288db9022210642d8845f089a3a446ed8e7a822308bc23185b50b6601446dc82bb09b6)) (q (ReplayFast.packedGroup 6 0x2e640b4807d0ec20eec67c41918e8e006438480c1031e124c6838aaf0cd619a40c882ef0a9a248c24d82d907be4ebc06f8a3f276227546498c3f0bb2004c011947721c20c8c75f83550272206429d83e3275200aa1f1c7d321ea33845ca8e7885b3341c53b87d3170d064600c86690cd61c24060818f097a124c3eb8d071502109c121899b1732248c0b4807d09361d840c883bb27522034407935110ae21cc16c83f1269a1e7c9f1418f95f20f8c31c93cb1a0e1d1c46a934d031e0bbc5c384a910f5063e57c83e31a0e00643a387330c7218dc703818f07ae3b24060896c89e32ee48bb43e3971200620c7c11325ae1e3200cc3e31a0e1f640c78493097a13c4097891f275e4d349d88667003217d435d92e928ea22a45e08add178a0f0c87a45f5a69a1b0c55589c12646524200cd3af07be153409787d900321cd43dc8ceb05e100669a680df025e03bc3618aab0bea270400c828b264617b4a3a8f3714d20a9c15280431f564a1c22a893a923f0bbc6838b8b0f9a29da278cd0715022f24213807d123d063e57c934d07c6341c6828af91a1213c4683873d0e6618e49e588d507c61e347648b4d0776063c29d851106ad2d3670386390fb245c49ca8b1495f31f6412e8af9275e1a2c95b8d1d26f649046478b4c9a131d1c6504d0585de359c5c54ca18fb21b240978ca096ef32745a4926090f72df42d38b9089e31b143ce860b27950f8e3ec887b0776001c68384f10926341409783e305de29dc9d780df269a038c1f6936f264610ac75f40e39556038a53bcb8716ee29dc03e903681c7093c9d780df269a038c9058443187d34166838d05084e090c5cc8bdf00fa05a49f544f18fb2093c6838c611a1218e49e5874709e22ee446a44f1a71613c2684c6c90e2304bc3884c619ad61d3c630856690f721ec683c38106f629e243dcd0910f643d47f08873101e12a46838cfe9a132a1c5cc8bdf02d21f3403e91089a0f365c5c84ceb8ca62d323f5c3bd0fd5339e44e873d17f92f563ac8bfc979333c46758381084d184e6738381048601f42138b8717922f5406c861299cf339c5434a81950e2a0424e8426831f33ac1c08cf100fa063a682ca87184e33fe545858514fd33e665f89949747109c5d14cf595160efc53d4cf1a54e2f7a5d1ca8717462f7a674c14d02b600b2670d37914b1063e9588873101e309c3e9818f19c252225d1c3c30f9a0efc573818f19d22e8a675ca8b07862962674c13928e5184e0b5861299cf092c3e98a8514ee397c54046138322184c4064ce182d6077457147758eea19d20e5c3db0395334659a8b2b284216142c38b39079a2b0a288c0470a21332e5948a65198f0df45924773966a2ca45958b270f961dca662c1c112c132fe492871f1d692576342868712b932ee1388287196f099417f42d997822e1c59a8b9917920b645ec4cb58c422a8a656d14514f9247e48f8b9897a74a445e94ca98d923286344871098af106c8c145478512006c45541cb8116072c4b044f989f2151a2f3c9270bcd2b3e2c28ace97df0adc5f74185830a025a4b3c7230d1e29c23b8c77112cd3026785811103d6043a5aecb5d06fe30225a5cca1236129ce5398b5906fa2d2a119c23302c1309661293e718951d4618a8750961b0fa462b8c4b0aee2c1a1f4cb0d07d1329e09f9490959f16445674ca19eda107c8c94c9f87b60c8a64bc68b0da932460d6879c991f248c3dc4c7da18a446c148917498f7431c88e829122ed31d629f925080ff00d403f4c69a73a108c6344c6d84b602d2634c4211f19112e1e783150771072605581c908950216019808498c70ff4114819b0641318602f832098bf097c31c86370e6608d411e86530591311622386929887194c1174c4187121e8444d442b8e661f6412f94ed0f7208d43298c8885b310ac16c4c3d88d2401244dc7d907da226c36187490d0a02d2619cb6327ce2d52616c3ad138d25a63758969045114664bd92310a3116c634185a48abb05cc1ee872d087a16c41178133044614f429c855d09dd30a68db84251ee1307e8c684251ec930765fc8aba981f0cb419c8372921f0944487933e838f02a416682cb038e1a2c4944c0d996610947104bfd8fae1e4a5f3cff908363fc2278c21904e209941278feb09e10ed68c69183083e3d9218fc3b5063d2efe2108df721952ef6373834e952719a4335881115252e9e3bd86470ce92e263eb80c10d911136230844d1fe5298e53190c69707118c48b4b7f8e560dca5b9c72b27b52dae301867496d308b410f8097067238340d74b658456198c1754b618152488a5a6c2cd25f2187c0714b3b87be0bac17393730469283e99890b709e10d76283835c8ab7156c5074b1d843e08b40d74325864a0f3a58cc0a90599260612781eb018a13444c04b178202258258ac6370f720aec1e74b118a621242585c0a309212c160cc8aba89e3187c278490f82ae243a581c68f0ce12c060c5814095ff0f7c9c88695061608d2520c315079d08f61ed822f047a29024f1c75d077127460808107008a070406189e28b6b27442da47258fae1c941174325864a0ee257bc44d2029252e0bf83691296150a568d3670e921c8c14641678186059a28ed4ff0a392b063b190f2957b1f5c3614abb8b12033a0c0c01b03011c9631084150e4a21ba55bd2791b152ad62b79316955f) (q (ReplayFast.packedGroup 6 0x4254561824f18c22cb4871849d077e109c593812f03861da40a3861f0cc63554453800e85ff09c413292a127a21c5c17f45478a7e2cc224bcc9d1ad6159c7f393a4888b12a459540d9871a036221ac019166a2ce421a8b2b16ee2ee406344358032124c0638b2a87b30f743eb8a930d8d03663a380d8846f33d453e41c78fae044c10c92030e2e1b24344887f13da351206cc389046e4d340e38019164629945928ac302d22cac1ec801914ca0de45c48493097a2ca45968b350fa6394406c85871cf2075493541c7838e08dc9a68fe7049e1f5c00c8b2314ca10d459a8b2d1652124c3e98709079a2cac85e9351117e4bbc5994237a69a0de400c8237092612f4192cb2314ca2c9459c8b35165a2cac0b487cb048a1614960841d1aa108de0e3934d0032044c10c86c50e2e02bca348657088a08dc1278325076e2ce45948b3515862c9c3e6881a888b071c2b381170d8a2aac7858d44886b1f643648687025e26dc43641c7838e04341278b890032346a0e3c389038d0b6624b8426838f01b41bc801914ca2c940b481c709262cd462a8b28838f1f643648c610e2102f62df90c11e660a6485540ab99e22eca014c4530869006600c8251005202f431b80ab0d161adc95040ab8156006405e81c7275e037c21593dc838f02f431b86390052097413882650fb202ac00c8c870f421ccc11784e1057608f499f82510ace4f44950854701ba1da435d87390a9502f6014825d015600643d08ca711364ccc22240298fb202ac01487c509722ab496b82d8805302ac00c87350f1a16fc0e380bd025e00a205ec01901561cd43c681c7269a31442d386370c7209442b386130d7602f43cf41c7a5ae4b6c86a81c6817b16fc7a685410e6608d427088e9017a0aec2cd45bf9d5a16fc15282a31e8d184e00c878d0e6a18e412880ab0ace4f2c309478d8e8e1cd600c87d9015626a412d838d12ba02ac4d4801905b21b0c222d0d521c2071e027933e8157006404080ab0fae071c222825d295a325c235861f25d24ebc54981770d8d11169a6801918a21e34132873508891e360e38e0d10321a2435b878c9033071c00c8c5101561e842d3889d04691e861c68018838f02ac3eb8019038e1e8412e94ad192e1b24361866b0cd225c439a8819045e1dec7d1481984ba1ed439582f8901b248c81747a18156071c6488018838f2fec55740ab8156325ca568019010602043ec87a10c6e11ac9748c87275e1ffc2698653038d1e863ec80ab295a097400c86c90d862aac99193d302ee4eba2face07051e3622055c01901561a1434386890bea1adc706878d8e8e184e5dc86968beb06b48728c6d0f3902ae00c8c51269a02ac13281ad088b1e7c1fc8541208102ae9a6801918a2184c39a879f0b4e17d435d8105021212f4128878d045215044858bf5200202ac222479f90f62ea23c6c19d0031169e14a897d0b4e26123b0cb93175a169c5c04735835a0062309c0190fb21b1c30980af0bea383431c8b6b16ee2ee432386970346025c178469791aa234463d46138fb21b1c2fa89550fb22dac399868e8beb00643ec86c317f63242291c0110ed239dc7f1879887c71da414442d98d864ccc4d4417b8186031401640f98c0626fa017cbd3179d006601780c100321c8c1ee802f07ae0b6431b86390f4225b2017c2d90c6e18e400c87230fb20f741af883b01f21adc26988e9005e0f8c12e84e1047a05ec9d780df0ca6322448b90d51d7e118c2d088a320020de45e08ba9178a425456e417b80320b6407c86b7005e0f8c29187d906be20ec31b87230c72097411e84d309c223a41ee93d1002203740bd92db0a962a8439c873d06c1152e75f85a120022f045d48b7d2596273c72145238fb218dc391863904ba08f426983dd162a148c14493af0ca6322454d4523849e09741ee801b01ba05ec4c0810e87c700bc07c87d900320b641af883b0c7218dc35b84d311d2124c391934d0a46001c270874706ea186486a8d8325ae3d341f18b8b0e7a152c151910c8a9726e43b58c3a8a471f6435b86370c721c8c1ee87a107122c541ba824f1812148c86a402f80321f6416c80f90d6e134c31b86390e4651dc764823d005e11aca2f93ae805f006416c87231d923834a3b802f0e8e24740238ccc805f4d3400c80f905b21f641af883b0c6e1c8c31c86b71d9208f426984e102123834a3b806d11d2124c34c83cf07120dd49d5891d0c32058c111832f005e492c2cd84f307c62e2c2fa82a3052e152c6c990ae8beb22a45e092c114fd0f8e63e8613176103e63ec801905b20d7c31b92a507c6044c07c82d900320f8c90187471d1d0f8e00c82d906be1f6436392a50e4651dc76486d50e8e0dd485d891c86bf18e439187d907ba26d216cc01914a2006462080190e461f641ee868f15561a5c53842738aa2166a00cc2d90926006453e8b8f17660dfc0b48cad1b2e4fdc406879f10ae0d7c1388273269a2dea16ccca10c724f2c57c934d003229f45bd8b8f06fe09cc65682d90e8e23547a3813b0832252216cc747222d06460be8166831f51dc17c8759187d006600c8d07031e124c0c883e30d6e17d4177854d05b222741ef82348beb381c2138235133622721f1c191031e124c00c87d707c60bbc2a6898705b219ac33483df269a25c44d343e38322063c25e84930032341c54084271336) (ReplayFast.packedGroup 6 0x20669519066827b04f45df8a628feb0174991828912ce14143d78c3f27691f2e1c4808d1bf62554658947717f61f743ea80c10fea3294a3388a10b661c244aa87370f960d54a7c91948fff04bc3d083891d62094c652932320c21fd63ea94ad00ba0d9c991945d0d1e17344ba42ef958a0bbc57742f3958a0bcc576477f8c121dfc58147dd8f4219ca174d4ad00ba517406f82e88f9b177c60d47cb818227223dcd0eb17851e86007808c8f3f003c5104065995e01923c6c7d90f711d76007896a8deb040c37a408589fe0212309c2430c251d3e00387f48e6b001c48445af8a0e16ba395d4ab125910d6283917c87db1c4442143a7886a0fb213fc75d04fd0a4614883a6847f08fc979472987be1ffa38bc1730fb91c469bb80168dab19ac334800f002e17aa34dc271196d198e313822e8cbf13fc60846138cfa20e22d5c3df0b5517d6007869a83c3078447d45ed800e24422f4c2fb084d17565d68b2f05f6289a17fc2ff0b162c7a2dec0f905fe2c3a226c44d233211547fa45b7896e17a21d1c35307460d5a2d3c0130ba9164623291a28acf30e4615858b1861052600381490c49155e5bf825d06dd152e071921308aa4072071c45d01c5151e42a865e89e313c47fd845f1fe913c62308469234d12f6a8290c0893b3e2415290da89371f6413086b31705125e15391e8888b078448e4131826208a221ac265053a0a5c65943ed84ca381c14c8cb88523099414882971b010f66712846919f50e9e2fa8264870f001c47e43758fb21d221a6c3ad06990a868fc82a086cb47a46699176863f45dc2308fec86130c7c184435f96ba2a72192ca4b14e90c7e57a83c3077a2d4a184cad315922b2a17fc58d0b2231da13fc31d0765063662e8b07031a312a125c3ad06a9086622d8308838f071c78284531e1d071e23484551f5906f605482ce81f351ec07c41b9a05a1682035c6770a5201aa07cc5350b02160c58440e388c22bda00cd4771d921384224400f80322cd400c81b916721f5c0078b2912a603e412880e307ba05cc06086a1037a124c25e8b2d1656501446188bf111222541258aaf0c5a08640e3849302e60f74128806d020a4e64114855d1661092e1ee87d712a619ac334886f0e560dd411782810eae4ad459141bd803206e459c80e3018203e44a983d91712187c62840e380322ca407c8b2501c6124c25e8b2d0a7e2cc49ef9437280906e600c8b3500322ca43e681bd0371071e85b8157029623f460e93dc837b03e40b983dd001e0064594824b12a609443ec8c5126b606f425e8b2d0a7e2cc472f8b23275e037c13f87ff02ee4f742189330837b071c17f868b05024a94920836a83730064594824b0f9a03e459280e3092612f45968b2b0b0a16f446188ad27be151a071c019001e1f640718af90c724d340de81b9164506f607c8251092e2dda0dcc019165203e459a824b0fa62cb472f854681f303e400c8953037222740de8ccb018228520dcc019001e03e45328b2904861f5c18f81b9166a2c8c25e87d3165a397c5988709246106e63eb86c903721b1218fd34d26ee1f5c9bd832526dd06f607c800f003206f431c863712a62ca45958b350952109c87a812f0776339c35d86691cae25b20dec0f90fae003c0de8493063d0c9613882650fae19ac3348557134d0c7e07c800f0032254c5948b35084e32fc4c341bd8d9204bc34484f083731a1c87289250f16001a07cc1bd0d164ddc00c87d9063e0c9407c86390c6e2ca45328b3916562cd441d837d165a2c9439181b8864b0c7c0de87d9269a1a2c9bb83df001e1b243618493097a34744b8897b2462134c1928bb3176e2ea45d58baf171e3b042db43258032331c00c8a64863f06f43ec868b275e4ddc00c831f0c722ca459c8435077e2c9c1628c8e863f06f43ec868b05a2003c00c869901de1b2436193b11a3a19d42f6860b03c6209c4ec4219a5ce187430c840e837b003c00c87d9037a097410c861f261e18e459c85bb0e460d7c9d5874f165a0c7c35b8b2b166a06e6269823d09c22c9c0dc8b32863f0974363831910b50b660868105045106f63ec81bd05b220ec00c8b2d001e2ca459c87cd14ca090c5918b351cbe2cc430c8b2506fa0c9216cc21900322994591800f165206f43ec86bb0d660d7c592837d1cae45dc8958c5f108d08663ec800f0032254c5948a6516722c8c3e6824301c612f45968b351cbe2cc444d895d24621c8432b8aab0e1608f43b941bd80322cd400c844481c71f64364895312b90366394822e801f0e343a38019001e2cd45328245165612f4596849301b209c41bc8b2905b21f4c8719405025e22fc420889504322c8c07187d70d8634743358737149a126c3a58757164e06f459940e380320364138800f092612f45968b2b166a2ca4532837921c6501445f8841112a086459180df04ba2ce484a83bf15862c9c127844306ca40c407182db8fb20fb210cc3bb05b622bc71a82b908522ccc6d18b27077e0ef459c868d1585003e06c800f04a2071c10c838b25d1086606c800f04a2071c10c87d719ca0bfa10cc0d9001e1b14128827104ca08649d780df26da259418f83a718c5086606c800f04a2071c1c38284838f09c4132805d04321da2007c019166a003c59c87470fae036413882650d92339436a81c6801f00645948a6501b209c4132825d06f2)))) (q (q (ReplayFast.packedGroup 6 0x187455147a5a7264f42340cb9306f62eb211fc681047d1e8659a8b37165a2b0c4f58b2e8eff03a49e845bfa18e3dac1549176836306c405e85bf22191be600780cc83a3006c0e887688de74eac987426d8c9e194c13642ed844a0bb22e1c6f90b861bca236c42908d9152e02780d087fb1da49e8432181be3ada16bc90d0911078e11483ff03c506369b1879481c70634552401f81c6007c2a5410785ae2c3a045cbad1a322f3a00fc4672025000e046800f0116007c001832100be02340848e170832383a045c08b0005007e04680030642007c083873907f9022e0458320803f000c046810706420ff402d800f008a272c3bf822125ae1d1c39e801e8eff023400780030642022c02f810923291dce0078d2d04a507d60fa81eb045104c64259064825b04b4098473b801e19ca389c77f0ce51c3e00783630ce5183e3898356811f3ac40478a208be717cc52245db93de11a44f843ab88f211220ddc3ab037516a6326865105e1144627e8df6892f1f543a444798c9a2782223c12f276a094a21ec54f09d50e8615882a321f10da62698a48846f0aec4e480068433125c86d41b39a1a0fb20c7c3dd0e461a3a045c253025e25fa00fce8f0745006641c894080071e84001804913960064764870e800700643d08253011a000c3d0808b003e176ca2884bf0d25007e4e580470116007c0468019027632c4a3b8ec900061e8410c812f276a14441ef828112f20e843ff408b811a037c00f87a1046e347417593b5182619cc528818e803f00643d08253011a037c1c4801f003204eca3b80030f4204bc4238ca5276a4c8c2eb82cd07be12fc2488c6f0ec6271a00fc389003202343d087dd0182094c0468ca5031e4ed200cc003003206cc37e801f0092022c4e5805b1d1e0dfa00fc00328ee007c0d983ab037621bc00c86fd0f420da439e874110821ccc223844908f2082c09e846b06fe20ec30c84d3008e0adc2a143698366000c1d581bb00321bf4046801f0f42183c1b485d70c9a19549da93d306fe21b43ce8a510e464eac18a8b390cb61dca1b4d47710de02340868cb11d92111c224892308f23ad42d494ad06d21cec386820b0a86156409e843d28b916a64918ca50a4a17aca08837e86d3023402e931506d20ba4459930886d3209c4a581c51a690c7e3d2940283672fec0d942378c8a0c7a0d9c7a1003206cc046801f020a51dc33980c10faa51fc4f292b90eae3ad45288b9705f24fe43ce83bb19a106ce00c801f0f4233b43e389b280330e244398003075606ec1b48379011a007c086849328ee1e84036801900920d0419c832725b603449a587cb0b9e176c287844915821d14341823717462dec5948bb50b522eca00cc73f0e8a1cdc43981b30e8e000c1d581bb06d2007c3d084bf08f221ec54f85251b8608bc328801890f71d1439b887303661d1c1c48003075606ec1b49477011a370c117865104960064174852490e71e8400f887328ee340423c89e506d219cc95c87571b86271a439c369011a007c08287a10ce60304a3f4369803e51dc0018369075606ec437c4771b6e3bc21b4c05f0116011c447801f1f6232c4a3b80030f4236546c6838919da0da41ea8673252e197464f8354863f2afc0608c1521c90bce3ea8794803f000c00f84f10f420c7a00fc08d28ee000c22684f11a021e8400f8c0b018219ca00fd477000611342788d0107120bcc046895513ca32c43d0805f19da241c045888f008e0da41ea867328ce007c4e48354908f04bc12985112769154e1c0837b15211446a358998863f19cc226831f257229441bf450f9a2a206a25ec39b0d390eae22984551ff50da6384867285e7320ca3542ef85de0bcc17e8ac486c7030432e434d908e46e483585af22d90c96192835e843304bc129892907be4ed465280472646175c16688b30abe4cdc1a640038f421ee400141559a7e3814283815483c7154c27741db875654d41914003800605d653f8363165504f69c893090f35000e0ba813d00060124045805f00924b6c0f140039fda00f48bf85f9011a03bc65884bd218213cc9438219105a45d43fb800303a6144482f83690a0e076c8c0850f22f5078639181e086ff0dfc665486d976a215e5448381166d21561688940908f0a7c421d115208a16bc89148418bae173c31d483ba8ee272c2224839a8d6199a1bfcd07171e0dfc53e482786ae29041a9424b8ca64cdc12582cc8e1f1c3c12947e389261f8a0dec1c3037905d61c483790f4201b453f8bc3172205d45e0481b8d3a0e6c6de42ef85de2bea40cd31720cd1ffe3cd84be8feb29ac1df8a748f97315c8c646ff96a22d5c1df8b7089c71cc439d868f18290da682f84fd22f1085e3888216827b1e8409e812f011a3b241298ca5276a25bc0c7838905020da20c7d32320c21f540c7413d8f420ddc5fd813d0fba29443ea8eb50dfe33b43ce8ccb03c50da6a3b8ec9011a2feca56805d13964c8c14487f5008e34741b489de827b04f4249808d0fba0e243ea86ff0182329432b87a109c62ea237fc08d031e0ba2271cb91178629fc3098b7c827b04f43d083778c0618ec2eb8c12827b1e840468ec928ee255420b813d025e1ffc1298ca50fea1c7c75a9060827b1f2c3ee8eb50e3e023420b87cb1d9251dc4aa87f517f61e743d0919500be022c023813d1032182437f84e306ed) (ReplayFast.packedGroup 6 0x7cc0f482288bcb17fca8992868b2714a4437442b8856164a2dec67d17fd164e87f9106876f0edca05410787d2041c586458d9b463e441d983b10dca1aa2186c2430cfa0c322b9d02508aa486a0b4cb0d0ae6163458d402782d2009a2b0c1c50ac10bb6003827f076222dc17645358b7a14d228cc0110b2510ae28084f522050ede47686aa8613192430d4277901653fa0bec45508d2487a0a5c651258903f60f8895a817b07dc0f686b0816f03f40be8277121202dc05e814b079d02f605b80fd04ee24240be80bd001e005c4ae89d31442307c184814b97f208ac49440b781fa05f405e800f002e257405b83bb0dfa124c1db815702961cac2f243b781fa09dc37e800f016e0f1c066817d1212150429f80bd002e25743ec93311026023ca1e83b70c3214646c68842876f0f6c48640b782fa03f413b8909017a003c1db813902a61bf424980b6876f09dc07e87d902fa003c00b933108561d244bd83570e3e0edc305864b135510ae1ed80fd04ee24243ec860908551bf607e800f002e1a064ae81468a33534c23b85188c331f643a4871f29a6146420a8477003a20ea2d7d2111d1902f60be80fd0a7e0e9c007801712ba1f642a08f2f04ee438400a8ab50ffe02f462885af0c321a022d7c0fd074e1f6479782770c162424215c731136909de07e816f801e005c44d40fd801e05f407e86b30e66005c3c689d314421aec29f863702de1acc35d86390c6e1cbc11b416f82de19245b5416f80c62fda07ec73d0e6605f42a0853f0c7218dc05e87d918a2003c00b816f0d6e1e3407e84e525b62c7400a822f057616cc27085af04ed03f60be816f0d6e124c07e873d0a8214fc3ec8c51001e005c0d8842b113a1e4c1dd8b3b0bcb288443f442b8e66003c00b878d0c7218dc215823507be28841ec8b2a8857138413b416f82fa1f64363926118ea04bc5fb40fd801e02bc96b816f09261adc0d8842b25e22ca45098b35164603f4a50416fa5ae05f429f87d918a2003c0d892610f9502f60be80bd0a7e003ca528a2128a224720a8c3f921b102f605e86b30c6e1f640078017120e1ccc3cb40bd8bca1ccc0be86370e7a18e40a887d918a2003c00b890702de152c05e878d046a0aec0a983cf10d905be0be853f0c7205bc0688011297a204c00788a682df003c483817d0e7a05443ec8c510dfa4c740b78911017b003c35b80bc82a3179496b81508bcb05f43ec86c30d1231d423a415182a21f6464294a482a305f400789070bca093449681510332256a496c17d0bca093400789070a7e4cc440987c7114f023c93645e5801e241c0be86fd0342179237ec7d90dfa229a483c3df120d24a60078aab1afe023ca1e4925956a17ca48fc9fb13ed2476a5284751442023c073841090872d545b18b67159a2d7c1e1934e8dfb1aec0d8817d001e204c04786f90dfa2caa088c6eb04520444072802c8bdb1f5c2f686c68b5f16bc421491186ae0d4c1e385b28e5f385c2118cb2814b029439748fb895212b451445b59d6e16d2474ca25096e2f022f2c1990b124f62187c40f0822175c187447588ea17923cbc60311f5156629585588c3324e4792829d208d09de5928b39164e2cbc599827716610b163ec818f801e4c4c361417d82fa18643ec800f002e04bc64286c90926288404783df25e2274c11582c512b23a3c1bf82a1031d18660be87d911d21c8c30c8796921b18245d3855e9213003c00b8cbe91d305f41bf94a488f711ec11448738816150a41ccba906fa2e423facc2f084e3172206c40d150d1a6e1d6869a894b0e6c2cd440d97660df45cc42f5966a109c594421b95ce28242528ade831f2c945038a65166a4b7459c417d82fa3a3c11583dd0c6e086c111861915461f6439183710c72003c00b8319122e216c0c7847912ae1b1a0bec00f02fa0f7c1d3873d05ea0eec2068a731072288425b8cb327ce2432206c3a707be381c65c842310e6103217ac3a707be003c4848a73107212dc17a86bb1c2e21cc66442f58f760f6c1ef8983064a23a403c82f514da1fd4704490987be003c483ca211c0d16be15785ae9087210c14e89069073281450b417d801e242435b817d167620e20bec00f002e242435b82350e661e3439e87d910d903ce0be80f29073288441c490992121acc31c86370fb2003c00b873311f70aec47d4909801e1f6448486c6921b01e45364909825e20e22d7c2971e2a3d142d78f4e920f3dcc7b085af1e3123ee3478b6a91d332f4671876b19b921b643692db09ca00544dd486d977a21b22adc53b0ab6515246ac09d161523462548a248a1f02b4287440d942e43d450e40f381d2103205ec0bd166a284c59480f31466109a457d4ed18863222454cb35096e284a453c00f0d8e49840978a3b22ed228651184271451029e0538228911f51bc6d18de49113145c2d2487f96524f9c59a487b8a2e14541ab40c98b120322439c07905e921be2b784e890db0d3c744835685eb29b417a8a66908f0a8c1578f38839b1a2c395406380c6073241dc59d156a085241cca0706fe3d8a3ffc04f21c1074600e81d08aa7439c59b435f944a2cac03b8a7e864b0d7c2a983248d37194c3b243e38d360f8a0f2c1fb019902de59a8a1315862ca45958b39016e0f0c0f2426d8b0e2caa05ac25f04da02d23eec00f09811f2e59a8b251662284c6ce8b2c8f8f)) (q (ReplayFast.packedGroup 6 0x76c082821701ea041c6624217835a076e128821703b6513210bc693042e03d4062860d06561c5c91f89a913650cae10b80f502a61c5c252833d065650f40078985097d129634980f50186031400789751225085e1c685410d2603d406180c5001e054c5fc89130e6a085c3b881ff20c50e1e8fd84a483fb07f41c386188ec31ebc3db87928d2703d400790071d7d189e12981bb20ce3092310cbad184e2f3a14cc2991e9115ce2fd93c5106910ae3b08b2e8747188420a4365925e0aa4215435d831241941ae91a885b30d944d091a5053e44720aac1551c51072e97085728393454c8dc916d236e41ac0bbc507010d03d64ce808301ea14fc0bb8e0d01a217342e78c8b0392037c75b84472329072629f899d010605dc06885cd191617442e781ad1c1a2324a6990e517f6096c07a81a5033a02042a08251121625844fc81c915761a4c2ce85f3177505de29f80f5133a06940d6854104a2003c0bb82250462037c0708253039618b439e83fd0f421a5c967906709da0d4a0e5c00f133a05dc06f8253033a14fc1288231044a24b407a9194824331443ce812082ef094407a8115133a020c0ce81a5015e189a083c25d04b61e744a940f5933a06940d68083010215041288493020a03d412d8e0d119203440e585d10a7e534c4fc81070ee60b62083ce0d0106034499785cd04b64d2c9e98177276903d64ce8105092606940ce81ad010602042a08251001e03d439e82210a7e041c12e94ad2716072c0bb89f9088e0b6683389aa820f124c2a08c510ee6041c1ed8d3f1c52141c4d5410787460b6207ac99d020a124c0d2819d035a020c040854104a214fc083825d295a072c48582e902ee111c07a89aa888f003c2234107820a1e743b9895316522cbc5618b350396522a07ac59d020e03d24cec25112e2267408b89b724060e344dd499d92e209441c6899d04b601344eb92d525ae4cbca6985cd1372066460e49b9801e4cfc4898d7f014624324cec38d12e2040c29f8251001e26e439e822113820664a3a84bf137e26724e0c54104a22c7499f90b713f205c497481b10ee6419c59749b9871a26e24dfd4bd01463ea424849bb9026012c55d49b9994e26ce2a08d6481eb418c07a8e5a921f012c582451ba312462c28d9184821f11d4015943d0b5e37f423840db84a2043c06e80db21aa243a2c1c9b30b06160457549b597822ea48018fe0805b0974034802c93672f7c2c78ae68a6b44cca0040f9868a1e62017c02f01f214d45e049ab974226224ccc00710220bca4c4cbcf27ce2eb24c3c0e70a31211e4238f7084ff496c13f4985801e1dcc129923f0735260e7d8943c9303108c2108f7e8c4f025c55d451d8a3a0d421b9c36f06e6189c950497d9afe12424bccc3d1dd125d610b943c92e309444adc00f12b6044a177c2ef0312161c356494b97b2252c5e0495ba00e043a13fc27f0bd5076e00792c704a504b6114812d03b50ba6a2e932305d21ca42eb8b188b57462c8da91b322d6021c8a8423f978a2b745128989173e08fc5e042f794420bdc2d548479ea23d947b980871ec1198e7e284651f7d16fe23284532111162e06681f712b515e609785c507be08ba2b3ccff150d14d65e9858b17bd03f6066804b01f913e628084f5235d068e0d18002893b3fd48cc906509f2468a1d0c51f1d010aae2df88470939086615583a104310aae8d290c7055645da17fc287168a4bd433140e38a6a03e42b382ff01c515b68d584fb2369129e2538c71189615e463b44a78ada129a4b6c92306e92576a408a608adb15b42c28c7292b318e44ae488f88d62562327c667111d076e05481da8bbb003c33841e18712078216dc5dd05b50c2632783088c0b32bc302496b849e2972035c01100d520363ea880c92cf0e34666496584ba25c2365c0c30d9505de0bb8c5092bb1f646474959963a283a1b5c26106d505960b2943c8947001c67c40ff952a03fc25141c5838a174498d495785d6274c112931881ff12ec07f494b8af62b9a4a4c64b273e501a1cdc519073604f249dca7d084e2a1a0c0d531019a4c3419140a7814e06044f2430985c23ada053c309014e279249cc57f18011c9e2ec8727275524be8198fb6912328e45058a35077a2842437c89109161a4420a472f925e46822bbd23f0f361cba074c48d0b7603a227cc4f92341123e2bb8c58838b38dc0e2886e85cb0fb4172822513c50726112848f039105a627981688a4b37dc86342378a4a08da49bc1ad000524b669a8a5e83a3074414446b18d6210842118fc29253295c518486da72221b2073d13b01ce03ac208491da126109479149119cea46c2436c86d25ce1734933429985320a3c79c490d820651fa3dfc7bf221633dc7a0429b85360acc7a742a785660a9c79d48ed90da16ea2f3c15b0bcd14669c8869d0f3505265fa81490b490fa630c851882d30d5413b9066820f0fa40b48106914f13ec8c4488da72217d2074c48b091203a4a3c486fa63638dc2ec888c90db4e4497383ed20d20b92421c843274e468a421c46708ba3fd241dc225043a0802405cfff218e46941568f6a8f970bdc92a4797a19246c41568f6c8e63180c498472f8b760a145a2806109211bf607289368d63489c2128fb48d57123c07289e48d531ebc74e467d825a16ca328c7ad18b511ee66d847a8c37471c22a8ffc8c33) (q (ReplayFast.packedGroup 6 0x35457584c5119621e439180fd07e1035656d80d5280a22fc458841e81ab2b0c0f78a590102282456b8adb06f617a203cc1ef14b2020450482491d32232c43c88bf1162230c456842d15ae2b6c180854100f22bac36c8ad901aa2b8412083e50996121c572407983de29640408a0904923a6446588790f9e2b6c1808845077622fc45888c5085a2b5c34c854115c2238c46188ad00f21f54384853f15c61c641f2840315ca1a0c32b93250cf62b5456f80eb123510b6391841f03de29640408a0915b60c041f8441f83de296403c8a150a821d643ab8ae115b22b942b5925d01a90fc656d81ef14b202045048aeb0db21d4456c421b8306000a10bc6d1023a10b20f7cae703de282425a8adb15860e042f441ef95ce12c4573800f15d21f3c85e88cb10f2091456d8ac302db0bf41c083f081af05ac786407980f2035c56f868915d212ac56e40d78942127c254407995ce251403c8a5901ae15a40b68ae903de160c2a08ae083df1a1c34287b70f5e1bec8f1866b0d660e344d3416d80f229640408a09049204bc3d786790f7a25140b681ef186e18b43a4853f12322b8c64d8ade82db01e452c808114120924097867906f22b6c0b68ac283df01e452c867901022824124812f03dd035e03c8a5901022824097867901ae2ba473986331585035e06b87d315b5035e03c8a59010228243448adf0d162b541248e5f01ab14fc571407995ce01e4574821701aa282203ccae7001e1a2410d818314122b7c06b8249025e19e403c92ff0ff61ff444a88c508e616e456e80cd098211640468f068437003c344821a842f2b0c0078ae90f9e04bc33c8217217a18cc55c41ef95d607bc56e40d58f9e04bc33c84bb232e22fc46288950ffa238c35780d515aa1a5456f8aa9083e340a06ac4bb048a035225acae7096312c456e40d581aa4fea258c4af096212a6574800f141112960018112822f0204001811685831904160449997ca0df454640739562257c03944179bee0e0a1fbc08100050e960078a128737003c94440898006020404443738c3a319a143c4f50f510366a738d130ef61e14686864b04be1a2406c827728ce3adc00d8725092109de073879a846f1f7425f420b8e9a09da071c64b21c2004c61f89e70c160f7c00780e307ee1a2c003895883b7063407183df1442069e49b8c0c832f400c70440e381c6063635d837682bf005400e808881c74f3c071414f831a0d52076c05901d9038e39f84c90d6a1af40cb80e31a8e0e24260814f0a3204f439b820a81c7065c26484c10d6a1af4071860b064e438400883670d1e08bc33a893f07360dca071c0e3032e132426086b50d7a25dc1aa836125b250f4510939103b6057a0cbc49306f2065c1dd833913522d6a0cbc0e30992065c0d386b50d7a13041c690e1002a182c39b89c70d1e19d44cc8757046e156c43941a78c161ad435e87371345065e1bc89a909261304a288a2105e9057e6168322829f0a1c6bb8cba81fb323456140e381c6012c19d80fd03ca033487e822b032e05740a786b509822c442a1414f8456130c33994af0d5225f2071c4c906520cec24980e30ece13040a79391067e069c1948379140e288417a87051dfa3cc47b0803d0da217920a7c4c10cd219ac35a80171292105ca288069127e1c92071c6b5034e005c0718517098222242a1859b093205340ad85550dfa2c4430c40e38d6a069c19f832906f21294503838901c613cc0a7815f0a1a1f2c1f38a211ee63bf426c8f3081c7281c2a180e3247e14a44d4892f165d038e071814d02b60e92071c4c101c64e445108b4a894b0ca419d83890d6a0de432584930982105c91f950d08fe023c60f82511b1a1fd43b68910882f130420b839b1d6d105e26084910736206a1d2c7cb06e72884a1e435da47e15dc2ac8538865716eca1e42e981ba24d2128cf73084a46e2103cfa1084a481a0fec24f040e05340ad81fc842f12d457441eb83d612a42558bdc83d72f0425a8bc283b7008c18d8c3e83930f240608c93276907068ff8bb48243161c4a541158a5a27e2083c4630d3608ba082d4b3176d03d6007812f194a062206dc65d0b3a14ac10a40838b621672040c0f502a602041328271044e03d40418625015e53b43b98e0901b6042470b8097070a38344648bfb0842072206dc08104ca09c407a8227010618943b980af012e4b5c606408381021ecc3e080db035a0414057808316d21d22082c0db035a0eec040826504e21dcc4aa8493020a0a4443f41058f661f0470688c90e91036e040822d01ea4c744b880af0672025a041c347012d020607a8153071a03d404180c3018a020400389d11225020604180f503d62c5c07a8083071a020406180c5001e19fc489408381ea003c040867f01b607042a0808310820884128819d034a258429f873d0e6620dc3948d35107623f429a83bb046a1e1c2898137074a1d943398555246a189a06dc00f010219fc3a380da810303d40ed80810202274400381eb12c102060ed81a503b603d41289473020a105c04080830e9e045406f8217020e0cc41b982e91192038429f8120820f085c1288105082e003c0ed80f50106045406f8253020e23f4a39854106560d4c18b813505d20cf6833879d165d0cae0ed8083001e085c1288107020a045447e811b01be094c070818317f613c491a835c820b) (ReplayFast.packedGroup 6 0x248e58419238500268b7829b224e07848698009104a09d2004c051238e011c0f090d3007647542fd829b224e0a3c46b8831113e10248e1950d08ee455c02186411b7e0afc7fe8009001a4b4c2418545061e171c28f84dd0a524732028c03b23aa114c11b81e121a60a6c893828f008e514459f404783c2434c01d91d50bf60a6c893828f008e3ff42348835105a20a43fb88db00a2471c4a8891480a30a6c89382d310aa455a014c5fb005209d2023c29b224e0b4c8ab80a1008e3b647c14047808e10748e1404783c2434c14d912705a6455c01d91d5051e54348e38453165500ee14d91270076011c16882d328d2455a023c29b224e011c35d81e121a609d44128831051e10243e191c2808f0784869829b224e09d4412883100760a3c8e984251f0604240228ecb22ae04ec1698409238500ee023861b007603bc11b84c908ee1aec8e1841b23a500ee02381e121a63ff401d829b224e0a3c30082750c36119c412882d105219248e788d70fee212402891bf0a1e54a48ab91d301260b4c6e780b9072a0c1418182bd0d4a02ca028c1e121a60a6c89382751052212441288310c920a3c3c7805122ae0b4c204830523861a641e8866c80a3199c056945128cd011e0f090d31ffa00ec14d9127051e011c3008275036a20b48ab87f701760c2c0488d1528cd011e0f090d30536449c0788f8304ea20b4441828f1bee13cc0778e4b008e47342428bf3034a377c8e7805900b60fa2023c1e121a60a6c8938275105a1fdc300828f008e1e9ca0a824922ae02448e3864b13ca34546da8050808f0784869829b224e03c47c18275105a1fdc1478df709e6074c058804720fa140c3ad91cf237e0b563c785a4808f011c0d29380853745bc14d91d305aa3e0c20d813b23850b5614d842523a50a6e8b782d51ffa0a6c7c180f103c2434c1528267105a1fdc1858423239610748e1806906e50c2e7fe81e121a6471c30d891485ab112c16a8e4b083a470c20a85bb0902188c92a830b05e1105620e91c300d2187c20a92e705aa49e457f8cf288973e0c21fc05d05c7011404442d583c20b5214dd38b26b6000a13bc1a1121d09b6391849683c307841718f8304ee475414d8ffd08d209b48dd916f01e20abc50c41e181020b8c7c1827723aa0a6c7fe846904da46ec0f091d309ca41f4173c18b14fd07860f082e385c638348e942e384ee4754173826d05c646ea173ce0d04da09dc12d889a85370a6c00782e685370a6c173c26d237609dc8ea804d25b6474c171d16f0562376214dc26d05360d44026827723aa0b8c06589ff239e028c04e91c708ae4e4c946916e8537013413b91d5068a46fc06580cd03ca27fc05193ad239e27348e384571d8909de13b93331ff909de13b826d23762fec3ff8f8320fa062c14d808114ca0abc8b7429b9d6245ba13bcbfb22de04bc14d800f04ee182c13691bb04b6392c7c180f114460f848df8345117a2a5c1738b730e2e4cc4323844a85cf03c4a77429b8fb2003c13b916f144245bc097826d05ce49549b38a6e84ef09b4325860b21c21ffc009835128ce30fc99b8b611b0a293433740e38026038ca33426d926e3e0c212874723a5091e2a7869c83c310947c1419b83ee25340cd86e0835306a47e340d9808a40f42d388f309b501ee3b98a2080eb1ac412885af0f7e096c12385bb25ce18a491f8c7f1b1605fc43680750c96182c2f580d901c6222a03ac5af048e48fc0348075014201340f040758b5e091c973846f0d6231fc21f826d245a3f0c910902b00f601d4660426d856618c43198fc51f5e253c7884247853643420c3c7d71d6103ae3b9808100062c9c07583791652111c3258c89247a3afc06a8b35077a044c2498b2904da3bfa075c08100062c9c59484470572192c644923d21aa044c75f849301aa2cd41de818721ea0c1c451837e80cb04bc361800f144236ac0328c3f272211ca032c00f025e284ca8c8a210d86003c36480cd038636ac065804b1db2284c5948247165602bc32b8493166a08dc3e9939101d65144325806512ca281c2438861165e09dc214893888e7003c6cf40658d921b0c325800f01d65144595896508e63224a988065090e2cbc792856f262e2a9c33044878d86003c1cb94510a7609dc5f7836888e729a41fc80e70a762cba22cc0951046507ca0a442d8fae1b0220fc76115790fc63d68dc087db0f741a18cbb016d0eb604680b687270694001431d802e005400e953112850c062df909e85db114c83942e5808a042426d429989f215b2092c125154109be4bd87908323001c0c8923a849300eca918e468483000c653420d872603520f7c081099106ce14c826e809f06cc305854b009e07bc9a4861f157e18ec39e86b906d60d420f7c04f0366182c068801303de2fec6a241ef90da039c63c923e8367013c0ed80e317f64e4497389c51a89013e305804f041a274a027c60b21c201240278339065a0f2405b898f05c9013e870804f0092182c38881ef016e06cc176835128321c0445b89568367438402481ef016e013c30581b3066a0c741f69419075a0bca0d9c241063a06ca120c2ed06a21e24a0c41ef8c160c9c07182ec81fb2aac3af40d595ce12d456d824115ae07bc52c80811412092406a8aeb098a232c43c80fd11f22b0a07ec1ef14b2020407e424183de29640408a090492))))) (q (q (q (ReplayFast.packedGroup 6 0xa6014805787ee07bc046402987ee1a6435f86bb0d6e41bc85382ef005211ac21f938b278e057c0468fd920860c642348d75054637dc38a84f30c7a190431f905b211e0b744b08cdb0aba2492014c6bb214e17e4177908720de1a641fb80171aea412402b861702be02342d38151211e00a46e8904311b201244188c5101121fa40e68059279e06ac8408297141a09ec1ad905b025a00220a8c3f70d76429c17790872092057c2fc8263208601240e6815084c70fdc2d3861700ae41bc131828f0086120c16882d320b61954167830f06334f3c840430f86f222ca177c13b20dd054683783f7011a4a342a0815085c3011487e428d946e21ac02c805b12990836104820c850f1c1c2ad412181aa252c09092c88463180c06441fd8dba04520e2cfbd083a48320bdc0cd09ca012c065802106960d1419f833303f6079c0f8815d04620a1c1708589014602742d689910b8a0714999854b275a174408a85610532146c37f817b108e0ad415041c5846200841a58345067e0ccc0fd81e703e2057414382e10b8a1624051809d132207142ec94af022a4eb42b081fc838b08c400d82ef06960d1419f833303f6079c0ae828705c217140518991002e012c2b2828d24f207144cc867303f90bbe2e6828885c3006c05b82938fb22b42143c1e702a607c4010804b0dc109d613a923723e509d691b84fb23d908c600b81f10042079c490814d06660cfc1a2834b009608c421890e50f9508c63b48399103e1caa0fec299094e16aa0cac1fb0f3105ee8b691b722a6021c8dc416180420652095ce2909f63862010c02103f6012c06780cd00460204035c51702c10086057838503fa0b840108383008601ac7148e051c3a14046bd8df7105611444698e13092a13543b68e0880d701ac0578021070604ac0fc829307be0bba095d4ed04ca09d441288d71bea0b4c12b84d51d3501ae0fe806b052639bc05783851c7e3b843d987bb0f2a53b43398df51db61dac18c406b85260f7c356806b08ca11741ef829305c202bc01083830f6607f43dd8795063a02041ee830f0b0e15fc3b7815d12ba2bcc5788afd0c262c82035c3df05260b84057802107061ecc0fe87bb0f2a0c74040800704ca09d44168883070a09c4118804b082e0a1c27985011da204ac7d98543069e030c0bd893700d50c765178929061f16042c28df6804302bc1c2829303fa0f7ca768345061e17143d987bb0f2a0f6c1ef8e291c0a38746f18e090a021db41c88087184228d4611802117e10c6613283db07be0c72187c30f29da02bc1c281fd04ca1eec1ed87b307be0cfc1a287950632381c7348e4f1bd238b43b6831d85a60e445f84319a9da09941ed83dd063238a47028de31c120d6c1c8876d18090c66a76826507ba0c741ad831905a638046f5876d11490c76717885f1bcd0c6604083dd07be2fac5f18be90b0a1262187d4ed1bea387419f83451cba217c73742e185220cfc1c983a6852312e40d1829085271f143d982030d921b0c007826504e2076c139c393016d080e132827107261d1c05b41fd86960f7c0fe8273040617141a18e068407080c3dd87b307be0fb2101c1a5040509ce10181a504061cf40fe83790526054c1a4833704ca09c41ef8273016e1712139c26507b60f747028e0906b624145a34203868607f41ee837f120d07f61ee808106fe0d0c132827107be01ec70341dd83ba140c0e1c041028a4bdc20040738c0601ca0bcc99f1ac643540fe417181be045a00cc153071a09341ed81c3003208dc0b8896101ca3b64a3941718032020426480b7263a05c400c823701021324344824d0a8242dc14587d90e3e226471140bd81ce51aa00cc54105c2093405e81790406166c3b180810a7e09cc64a80192269080e0e183cb0b2e4c3410092df040505e617085410a7e070c1ed824d02f2166c3ea8759196905e605e853f038609341ed8aa30d2202042a08273002e1d8c64a81790abe271c22084430fd20f1ca398309809a0d5a170c24d1c4509ce0e183db09da47ec139831d09d64c5c3b18ac1279a1764551801884e713b41ed82730b36153c1dc848d04062a8c37585d71d6e21ba101c4890612122a05ec5410a7e093404080bd09da080c1e38386840713b40e18203063a0e5c27584110ec62b0400c93cc817b0c3c0e183db049a02f44b089691a8902f61e3822b0a82070c1ed824d01020814100864f0b1602f464a80450b36204c3ac930d05c2271a187c541038609341ed853f0f8e1ccc39e838f0102005c0c1830f28d628ec18c812f0f1a3ac218cd065235217f428380411ade197c8b484ed23410c3e3a081c3049a0f6c29f87c70e661cf43a381d30102223c1878e0d07d202040c1839506310fa600b812f0f1a17121cac3db002e28ec521926107e6095218cd0652352431c34b894724ca113a187c081016e17145fb430b8bfa1bda119c5e704650c1618c87268607194c6bf82bb09c2041c2ab4211899a15ac1089358857f020451042bd8d9e540a14dc00719cd07963c48973155619144ed41e186ae0d3c02581e503f602049f940bd872e02f406641998d56376a064c6470ea502ee00780171256095205cd4610b8902ce120861f036102c604081a103320322028c6071261011e1548b008077111c8a6400d8bfe00d41548268801345bc00680092396108c09d8f82801b) (ReplayFast.packedGroup 6 0x17dc36880870dee03ec47788f10c7a227c46d92bb0b82151460390550a9e042e232905681f717dc2a386f681a7195425e8c88819b24dc19c833f1e3a10943a3908280ff09642e583fb11a6046c36b830a80d70e24747400b84f2002c13e4055810e412a000c4530001011e2cc85971f2100ee08e86d10625000632b800102fa405a000c00108be48540408657046e132434487d90d850006000803b019900fe1a08327244205dc8e2403b88ca486c000845f242a01ac845803b24423a8490d828d1f5614542a18047129a14c401f40478456486c750805524321cfc8f280470b16013487b40558a5200fe20e92088077119490d845f242a07fc8fe81d3000201ac84580410bf202bc75085070ed610cc21a9219238a142409a86e909de13b408a868d0a52034c5278c772412107407d400188be4854232921b00d6422c02085f91d42042408581031f5600ec00081d303fe47f401f92210ed610cc21a9219238a14243748114807f1454541818b0e7e479201dcea109e6141c27e922124321b740fe81e28003117c90a81091f56042c232921b00d6422c20e8237241211f4000803b0f561f540268e77037100ee90d86571d4202c4284921900fe488401d85a10a8a12cc44f88ef11ca294c8fe403b809a488490d8ea10b2a00eca1c8aba80771d9c08f8041243617e47508e9f1d461e1c11791fd0e961d544728239086623bc47a88f703aa227c40484b3007e050c480851f02d622e46c58987103a44dc2f78055007502c603f85a50b3a2e5c3ea87870d0501fe28a95270f021ddc4fa400188be48542fc8465243601ac084919d21163eac20e920921ee0a940208269105a202441588d3046e11f47d580ef211602c409291e50316000403f4125a442422c7508745138e0af490c85090aa2164a058c7092a4d01ae750804b03f602c40358127024a4a52058c1fb00963a84058411583ee04544a642778102003ca41417182e24a82032c5fb00c9098e0108276848717e46e8416d848605b2047c773011d097e01086f481cb03948f342339d9602a600780a8839707c40108742839309744b54167849e059a031c61d00c506f638391e282431b240ed86c2814b0294165411385920b345b280a481d7035493d8a1281c704f411b40db81c64382054c0a901b606f406a812f0226124c33983df04c60204325875d182603ac00d9465187e1d644e3837f0482299459a8b2b164a2d6c2c38a5524fd03ae33983f701521d743258c13295e07246b180df01b604bc1758081051604841208b37204203aa090c64b182652bc054812f07be06f41bc8367106619744e4931926124e8409089b503960a9c0758b36839302a406f80db025e0bac089867307ee06f408582e9295e08ca089c67307ee036c05483df022604bc6498759138e19cc1fb811319261d6405480df01b6098c09782eb07be06f411a81c9134a351434e85d30b2a52a20e4c081266607241ab804b2165036e040800301b619cc14782a901520b7c6b183df037a097c4b785f51a1a0b3c1e489c9027a0bbe29780e6859f0b7c1ef943d07a2039c91f872d204219746c69003183d0aa605494510bea0a3e06d8673015206f4085810905d252bc1199451046d08ce649875905be285414540db87ee3434301944c815319cca0387590152098c1e482f281531e3c0de94071282252405480db09da373206dd4e70f1e098c28b8d0d0c161c3c39b8356815314eca73864b059625040de836301521ef406d41bd8102192c12f824f0ce6539c1479469037a0b2ca038eb7232208a4009801b079647ec98585170e1e0c542998232851f19cc14783cd01be19cc12782630c96097ca3e86a919261b2c175428f810219cca738599172e0d8a13dc64b29ce16d2131c6091a19084e04084a48297108479440b9912212dc4d84037a996153c2ef8c6b09de36841ff40298052098c84b40298172429c014803708d2114c7ec908f1b8a3cb4159841d210d00de01b904305de3cb421290a50c0e00a420e8b4f210d00de1778f2d1aea084c7ec8425214a10748438037211e11dc273814b046900de05c90a705de3cb414782131fb2109485282a9083a421c30e8d7f04ce20a446d8df709e6040c01b8d7510461d9c13d894d0b4909ee05c90a7061e4282109c28f01de0bbc79682a90172429c2fc81b5083a416c843821304f50aa615482ad059d0c3e31f85f904d237dc412882924a6236c41185f30aea14a421b846f081d084e05c90a704260bbe01480568173098c84b82ef0c0641bc09780291aea19fc039830f0c3e1dcc05c430f902208d2147c0290991084e796870320dd019622d8095106a084c31f845b049215f42b9402980523cb403284252149019683780651fb200a479680f1001e284c83780291e5a0abc147406580ca0bbe8528029084a3cb2159c477046d019603292d7208501960148f2d20de0a940328933006a09a441488db214e003c34c84231ba2425c8478425083a4294843839706e50196837806500523cb415982af059f4294147c747210101960148f2d001e0a3c7ec906f142603dc84b86bb0d7a0192147c0291e5a003c75c906e80530bbc014908684f7543484740298052106c8524263884610847968029214905460408eb0827701240978003057e25fc044412d80ba0222014d06f0052425c09d8419210d)) (q (ReplayFast.packedGroup 6 0x1b44283830b00fe23c446d88231e0a1a74123854509663c2201dc009126e013c013833906823f147cf803b1eba045421a88e70eda200c4038fbd109a227c4408eef24e60e3c06d81c70d3a091c2a284b31f7100ee1a0804f126e3f14013850700120ce47cf839101423bbc7878853009a202447381d300764e8c7d6411583a607640768f0e821739dc9d183b11f5e114c5cf40ed809a523201bcce308be114c7da80371f5d00e601c81d9042d036e4ee92d480131d1c1938937009e00248e884251f0100261938341001203b43b580db126e009c0858f7f0a0e170c20e88f52382220c159800124e5042e19383410012036c49b8027084a01042838f610d3e106c6c98f7705663de207dc509006d03b61938937067246f42128f7481b70c9c49b8981239210944c08f7a819f142421e802319b1032e1c8809b0581028e939888111a6541a04cc5070131004e00992da8143076401c811d0da20e446b48144813317f408e86d1013101561ed8196809f2fec050860b06724f2c02780550c1602849e58339009e1d1c3cf944c8143076c050802706720cfc9998bfb019a267c77e8f6503b20352050c0a12666182c036920f0ce2191c0518aad138d028600781db00da0ce402780a1017f1d1ca2640a383b60ce4036804f00ab1714018d44d0f862fda014c1d91c11009e19c832706820cfc0148747071a000c02a933301b6009c8418fd520f63ca482c803101da1b44049908b0c86032c3f8887d11de02fc84e80310bfa1154a0a84010de2074c29b40278672015406d860b071a000c1c48747067e0c9c12d84251e3a3c6c78b839101460de400780cf171a2e7453d8447004e2e92076c0552666182c324838d01da17740ed40ed8426281a02ac33f00aa0e3400187471401033e99e906104fd028e0ed80a2819b02a422340a1857e281a02ac341067e00a42fb80cd0ed6033c02a8469014204542e040a181f61d1c076833f01420acc32b813081f71d1c19f893713d103b619f86a3084624dc78c407f8bee1bdc8a0924280ab0cfc19380551f9a02841a08029019a1dac03f8fc90c82042c043839101961194279891f10d23f4c1e2854f18c901fe19f832700aa3f3406780a1068200a4066876b06721a747e5807f123e14042a78fd280ff151401485f70cae1bdc47788f1113e236c6038fd10a9e3f4c3cc84650fca01fc5b340cf80aa0d0419f8029019a1dac2fb83270b921b447e684690cca237c441924309e617241a0833f005217dc066876b064e01543688fcd08d2199446f88830d9e41dc36680a107d641e43ef8c530a52007483888bb0269028602a8341067e00a4066876b0bee195c19385db0142172436686d10d9e19947e6907320ee236446f8095007a494c441843b110e151427984e90a52050a051c91d0846052a050c33f01421d1c8458937084a3c82050c341067e00a42fb80cd0ed6195c02a85db0c7e04543324055a5ae01540268341067e00a4066876b0bee0c9c051800105da096436880ed014227fc96a80cf001e173c0e98c89071e47ec1e28b3917c221a432c862e81db114c82886410196236460193d48147028c02a804d06820cfc01480cd0ed617dc193812701f604942b1810b11b2350c46b9253084a3c6c83982571b760fdc09982d108de518c07681ed033504ce1fb81a8824b41340929050824f013419392d51cee2f142e78d8519110496368876b0bee208c08ad51111b9042e3b585f70c82158c46c80cb91ae213406540fba0f6422c82c839103bd032e3688bec81470ce41a08055067e033432b879900521dac1808bc480ff0bf4617405586820cfc01480cd0ed6195c19c832700aa034c065807f01461e6407d906325aa181c362884b17c1028e05189bd2995028e193833901a6028c64083b300fe032c02a8341067e00a4066876b02161904043839120ce195c08a909108be1a8c60c8bfd182d045601485f71d1630d435194e9109d042e014905320aa117c27d8bba80ff0d0419f802901961b4412c83270672034c02a8429019a1dac2fb8379021615a403f80870dee34ec477884d113e00dc82a8c350622301ca5d854527ae4b4c95d88b508ee18f442c904f119a185ca4e407f867e0d0419c80cd00aa0c9c06980cb021600a427d807f1a7600dc82a407f86820cfc01484fb01460ce40668055064e034c065810b1902139c368804d0ed617dc12d864107220454a65854f0bbe4b4c63587df09de01fc23b86771b4204cc11482650c2e353a08ac33f1aba271a085c0290ed6195c3cc80fb0be61634280905707220fe460c40fb8ed6021c0858c4c819701541a0833f005203343b5865706720c9c065811501f61e6483c8465189903ee19f8341064e015419c80cb022a417427380d3209a19046a180a3190203ec01b907681f70c9c19f8d43068200a4066876b0d9e03ec34f82f120f504566a18029090a140401b90788197028c0268029022a121428090792996153c66c864d25a6302c0654115a0ea117c5dd405589e603341a0833f00520ce419380d3024a01540bb8087022a34ec82c86a30b52049c8294177867e0c9c092874720f5050e49b9071026b107478d4127a576139c15b82f0824b0c9c19c80d309e603341a0833f0052049402ac05520b90496193833901a60d0419f8029019a1a7c08a8937084a3c6a08ac4f30ed6) (q (ReplayFast.packedGroup 6 0x2bc019821f044e00a201dc02704ca00cc01c8e07053e0f746c0803b0006060c0d28d3f02823864a808e0506b62c9201dc033004e18b460640398066009c31681a6804f009c01c80331c1100e601c826504e20f6c3e2803b195600f401f8033070a099411683db043e0f746f18cfb1c0a00841c880971a7e00047068e07035e32cc1ad818b151d00fe22a84610066384ca958e16807b0f6c3e2826504e200ec6558027043e089c1ef8e211bf2217c1698e6116f62de41c883bd1c821b6c06a403b87b60f7c01d80af004253141c2809704ca0f6c1ee80010066378c01e8e04807700e401983d8807300e4132827101ea00fa01cc039004e09941ed821f044e0f741ef8e091bc636f4709940729da0b241638e2519f618f42ef80230bf20c8c702803b06b6381c0218029840200a406a404387b60cfc1488d81049215cc1e194b280770f6c1ee8b8d171e0ef41df8458807300e4021803b1c4234fc0008e07045a087c7068cb3035e0b9a021c039004e099410f822707be025c057820101aa4fb40144039804e008401c82910076360467d8267012620b43fb941503a6015201cc265004e00e4199826507b60f747048e05000200f61c88e0706b62e32014c0291a7d00ee132803985a61bba013c033004e00e469f8041007600f41c280971c0a0d1c0008e291c1a2da470385fd0a0e537ca878cb2807b02bc23083d91c2e1aec021403b804e34fc01c803b07b654041988e19025638a408f85fd24e6220446981c32a2a3d9a01dcd3f00763604878873d1c5100ee1a38154804f00e4010803b19f6009c7128203007a010e23384551c3a384c3c78884807b00ec1ef821f045a009c712827b1bc6008467d83451b021804148803d04d220b43fb87a703a637dc44184f3004233ec1a48e2907d60b5470e402780760d146c086010522008467d803d04d220a446d882d11062094929813907b60f7c234924309e6009c6f18dbd1c2609240328823012a18fc21d81d31c3a1d9c2a2859e804f180401e8269105a220c92184691052236c3fb882511ae06d401387a68077008401d87bb0f661f042bc833b04ca09c4139403f87be4a3201dc3f7155900e6710803384ca09c41ef807a8017099430a838500660e0c04b804304d600844128d2b19fa20c41ad800a806f141c2f84033830a008404b402b801e0eb2013c23b08d24a146df93030f4e158c2c787c90782205ca4f40258c3e1bca004c5292a7100063a38025084a00ac01c80330ed617dc01b8009126e009c28384350146021c0e9800101da26bc1598f58806700dc02680390012009c019809100763bbc42988091946239a01dc037001200ac012804f071e0e4406d842522c500ce01c8027005600940198009023a013c20e803b00a600fc4268ebb1dde0d641c88071071e036a038d15f247e444a01fc5070066200c038403b823a09643ed87e1100623bc4288098806f013c01b8027126e0024012802b00720d0446789ad03b2047428381c3014211c421289f302fa54348b14037805600e43b5804f0682233c0128009126e009c01d803f084629a401b88ea80df14a4067403f83b210d201cc7470072013c1a08a03004900e601c893706821d1c12840398e8e00e449b83410d6201d40378cd7007d01be49b834100ea003c6ec800f068224dc35885af071248fc1598237000251440c4403f874a287a01cc025068203c401c8747084a40aa01cc04d25b6009407b83410076489c1a080ef13fe45940158027004a00cc004811d04b224dc03785af056600e401f403b884a009201cc0cb013620fa015c02b06720d0449b8747040d00ae0138009005617f401c8937009e0ce43a3920480570ce4027802b126e481419c804f00564b5c806402b8e8e17dc0048027004a24dc19c802b2402109401bc0a305660002012c0270012047449b8339064e0d0401d80371f4217f4283802500723c0406980ed1f2a074c22981c28073141c01c9242804b24dc19c803706823e8401380090a0e17f4012927300732cf4440402580760ce401b89371ea619041a08fa1004e010400486d1004a3e6c2fe845f08d2114c7cb8f011f2a013401c8f9927463e8428386d1197a09640e981f703da239c401889f119a52ec308851f080e2a8c7c94039926e00dc19c803b06823e84013804100121b440128f9b197a03ea01bc03b004e002408e8937009e0ce41938341067e01fc01c8ce3022a3d7c0208641021604947d7812708be11a47da8f11006e051440188d7109a2fb407d83e6806f11a478884f3006e3c92093c93706820cfc19c8027001200ec03f8039009e04747af832702160e442fc81c309e63c942c68b9e824b0e4422980cb0fce235c23788d9024a090a085c03903b23c447af8391023a04540e9804d021500e636885f70ed601042838435010e00e418581d31df623d40268883110e4e8c7ab407f8076009c004811d126e013c19c8341067e01fc08a876b086a074c0768ef6822b3efc33185f903b901fe01d80270012047449b8341067e01fc2fc81151e22076423481c31e4a091c7d78469012a1d6c3f887f924a6238421c824308de049624f82371f69045649b834119c64b544ff80ed25ae17342e78321129a35fc2d7407f8076002401386d10bee1dac03f88ef0a0e1bda03fc03b001224dc013884d113e3bbc1c780db0ed6) (ReplayFast.packedGroup 6 0x374a62831b23f5037608b80e10202037409f9311088e2fda064d4af0c060324032413f822e0374070800f027e104c31485d7295e00cc6778b2b088e21c209fc1170202351208bc24f022d04ae2f18007258a07fc34689971316266ca51898c81c3093c0708116822311fc043410f825e3ac40c3812081fb2cd45ee82fd1765026e3398b970135029607e80a501e2003c00b873d0d0103f639f80f0814b1ad40788609014a191c3ba40f1801e04241cb86bb0d6a03c40ed897b0fb203f405b410999421acc032800f002e18dc11840098a16002204fc09f020b042400b8105008a1fa4a318191046d041602f8a3680cf019c00e804b03ce07c4088405b80b6516a078ced9013f027404f817c80b7016c02c81ca81a710e4927824281670124096409b81f6125a01ec24f01020de4001819b0136031406180b304b64b5c4eb933325aa200401e85cd02e2040c069810501e201a408740b38136030c062808100060de40cd824f027e02cc0d8825d02e2200408180cf020a1cf439c83568137066c0408003049e0de486a8d6302f23afc04d80df025604fc9e881b08257303c19687ad0f6a04ac1b7419b81020dfa02ac59500a9065e249842d1485064e31a8a3c8323020400b847f00be013a0c5ce0d06a505b65d68b2f001e2f443e88081150605b443b88c7105e2f3a085c10b1d7d044e80080428017002c08940b1801602c20c4c00b06050616005828682fb002c4b14073801601ca0bcc00b02f105de00582e482cf002c0f240bb801602ea0b2c00b13b5036600580d882af002c0c8415580160e8a0a8c00b06b9041e00581068297002c2c541498016138a053c00b014d050e00582fe8277002c33e4135801611ea099c00b0ab504c6005894c8223002c088412b80160f8a093c00b07f904960058ab4816b002c05a411580160eaa085c00b02cd041600581f481ff002c38740fd80160da207dc00b0e2503de005849a81eb002c4e440f18016148a06dc00b0f0d034e00581c8819f002c55040cb8016292205cc00b0f610296005855e8147002c34740a1801616ca04dc00b09a102660058462812f002c1eb409580162082049c00b04a90246005822e810f002c114407b8016291a015c747005501e602f82e280eb002c0f38ce903e21baa01fc00b0e461a84628935b0716020400b803f00ea1f6403c807b278e0cd440987490c72245c96d885b0d1e004430287a480f7314403c803f06c21c2c38480750fb21a8404080170e7a03f401f935b00ea314403c83610e7a1f6404080170d421c2c42d836b0ebd01e60058723071601d43ec8699007e4d6c3a886a10102005c19b81530e92245c13183d708f21a3c03d8979047d01d601f8c510716020403a805d00f2187c70680871bbe0d5a043c70b0c7501e6391838b1d6a314403a805d02a2020401f85411bbe0b8c2d38149041901d60a8808118a200fc391875107161c5c29f8d8b00f23ad403a83b480f3002c01f854126b614fc2768c511b161c5c0a88081062e1c8c3a881730c3e1cf402888410c76270c3a0836102ae068444b8229163201e40e8868300ea463c453809080f304f43e584c72466064c03d918680eb02e4055949b00ea01e201fc081010e3ac40058087025e4d6c19887230ea231441c58081002e1f641ba863926ce0aec01f83ce810f002c9ad832f0e4605cc60783310d420e2c0408017010e1c5c413849701260f5c48b4093a6b60cc4197853f0a8213b41dd80810125021e9ad832f0e460cc41dd8c5107160204043846b06ea150429f84ed0127419c048c20f1311021e9ad832f0e4605cc60783310ea20e2c040808706ea150429f84ed01ce419c09e8b2f01fe131c10c4087812214fc043409198a20a0439182d100ba05cc6078751010221042d382cd27220204919884105c6169c4e184c7059a40648d3408798a20a049ad832f02e60cc41dd838b0102005c3ec85270c72134c2a0836b09c22f341d7849320ce262201fc71718a2020429f8d8b0e461d441c58087050204f475883750c7200fa043c05d08d60a4c2e2407f85f60bf4516800f17c101ee06a80758fd60412038cf71031641b2032c00b0469018e00589db06e9015628c823680a7002c4e3404f8016093429040438f72003c66f403f8fb21a2c9ad8c51046e0dac95b4033807a000c648803d126e00cca28803d0092000c040815f039a0152019c03f007a0124021800300a603442e78063009e0ccc0d5819d00660194747854108550196279820b20cd013e01e800300a601240d2804e80c700f40248345065a013a02ac03d00060204263923305b1014e464803c809f010c01e800301020d347558164808700f400181ad19aa04ec01e403f926e00f601f89a900860ac401e4043808600fc4d48f4b052e00f2021c03f13520abc01e403f935200fc01e82b5053a447a01fc9a91e863dbc14f803d80020a8201dc35500020d4201cc00b0c0e1d1c30e80510c46362c240923f0b761afc2979393060608d201bca7f00fa2caa019c00b014900a63448063158d009e9e7944c80430e6c264400b84ca0f6c1ee8027006600e4703829f00520e1467d800b1c0a0084a76835b1a7e378c01b8e29068e38241c88b8c805300ec013862d006600e40148d3f0696534a014c139007600cc01c8e07004e09940148347065a38a401b8e048053)))) (q (q (ReplayFast.packedGroup 6 0x2b406a805b001e03f403f809f02da20bc4608815117e218c17e84470572033405780b519122c9c3299409189e2ce42b481bc816b016c0078253025e027c0b680ad0e1a111c6d58ccf01da012c1258053116502b602d800f01fa01fc129809f02da20bc4608893025e03bc17e853b01ce1f8c3b9844705ba0204001800b1fd63afc2a98b39015e2434021858508d9026e1bf949d164901fe5d98b29014a016c0078253025e09143e780ad09263a64461880f00fe026c5c79465016a016c007825302da02943b9844705ba0204001854d0a8601f4085937101a902d659480a50a76035c5d7409b9652365c052407f814a091405684931d3222fc4318b2900b6020400180cd05620abc1bf809b1f822944882807e8137016c3b9800f04a602041bf82810e4604bca328b29007a035415182af06f2111c15c8003019a02d403280510e9602e486a8ef90136228c2828f35060e2e740eb839e817336ac12f824a815b2ca402d808100060334223812f0426480c05682af06fe141435387230e8222ba056c05b04262ca40408003017202b496b8747055502e62578042815b016c0408003019a3ffc00091ea814b016c040800f14fa299417e8a88813704bc99b83a9015a0f3c06d811280b7016c0c38eb10a9a04bc04c86c3024232fa02dc09f0baa288429d80e70a82000c75887d9013604bc11b94510a3204f4072876300b6134c029837f08e9027e1fc804280ff01fc5db409b9d62288404d92b6813b3114021409b81363ac42a6812f01323ac435c8b6b0e66028a04dceb1025e051a04cc89d00c9025e05493b4811f469415a8f6a80cf2f749f38bb48057019c030802b046d022e248879b0efd00ae01586b711aa18e405282db0fb2003c00b80650e66138403d85190922089410e8177024e02da02dc6390c6e1f64007801700ca1ccc29d83f309c2261c0a1805b27a1021e052816e80cf1d1c030c7d9014a063a02dc061050601ec248404f8e9225ec3918cba8057003c3ec802b00b6013c37c81f103ce02e43db8067016e362c97385310221019e05287d90e8e1b0a027c0170e3e021c03386d28057013c05287d9001e14ec2a080211b1600ac361404f814a003c0278023003a4a540828fb10fb200740438091001e005c00a892705b6002c3618d7f0c721d1ca5f84e1016e04dc08388ec809f013c3ec800f002e3ec40438091013e022c31b863926221d1ca5e8d7f016e05440c488ec81171f640278fb1014a1b0a027c05f00d202dc1c6806900be013c2a140878f6a1c840aa405980b2124203dc09109c2045202dc16100b621aa03bc00f0c5501ae863851120c9013e0798236809b003c00b885a808f0b4414a88b680171c2400540118022469c22e91b28023117c2c8400b808e002c1e68011009a054c49e835717f62652026c04d02ba011c00889fc809b011c008800b079a082425189950b32026a008c04700160f3406e8017009a000c02787d700d60d5c96d8607053602dc00886690d6620f403d406b8fae0f34272834f016e187c14d86b301321b52027c047079a002c02680dd1d620ddc521804f22ee13c40ba404d82a624f47068356808f1d1c02680dd03b6011c7588ce51441011e023804d01ba076c0d1800106f201ac03b87d7272a048203bc0dd148501ae8638f6b234a0ab417a404d808e068c0a98379079a0374432804d032e107c758893b05ea228403b84c91ed5013602393ad03d207cc1e6800b0346056c0a9814d01ba013414d804f148613c41af8f6a809f0374264404d81ba0bdc758404786f2002c1e680dd041220ec01d85690b32011c026804f17aa17b4249823700d6288404792d9027901ae833808a809f01341e6800b0412000406e877903b619a405d87d7079a00ec104804701ba1d9c0e986c9025e1a2451d809c809b0f3401d800b0412011c00080dd0ece074c7588a4309920272005c3cd01ba002c022804b009a00ec1ab804f00d64eb402380dd1d62419c2b48d4b06f21882035ceb103b602fa027c04f001600541e6804b00764d8c026835701ba1f5c5fe81db0cd202ec0878ca88017013c1e6806b010e00ec06881f701be02943eb83cd01ba21941f88bd5083e026404b800b0301037e1e6808701a21664035800106f2013c06e85691d963ac45218169011503461e68087007601ac000804f01ba4eb4068823307aa0602068c7d72a62053a04ed0c720ca1cbc8d4408780d6037406f81a303b60424758803080d7013c1e680dd00d605ec0fd814d069e4d8c179406b809e0f3406e803b06ae4ccc9d6886513fe07dc986806b0faa04ea035c3cd06ae4ccc9d680dd0456052a027c3cd01ba005c0278225043a08ac0358389010e052c1024087813a0f340fd8ce90ca20184222406b809e08ac1e6804b009a0d84035404f879a0e24027804b0611013e06e801702020e241e68927009e021c08b81fb0b32078401d80d10c0e0db475a411782fe0f34698815d0a85021e1e68131010e4eb40f8842e809f05cc0274101872e03760708117079a03740808709085e1e62080c117079a093c0df80dd00021f543848389029d037607083cd01ba079c067824f022e040c0ab815d0201045e06e80e103fe166406280070186040c0988677020302042a140e1849e0204001895a81bb037410940df83f2065206ec11701be0314070812b11fa) (q (ReplayFast.packedGroup 6 0x10c619403f80b621fa00fc7d504dd003600f803f000602040af81a5126e2fec02d800d0a8214fc872897b008e1f6409282f90679011e0018541003e00fc040815f034a24dc5fd805b001a01b403580570b9a1744991807f0f3a51440234057926e007c00690e5000614fc2a08bfb00b60694040815f002e0d5c06c8057101a1f543c78649024a07bc521849c80af016c001808100d6150400f803f02be069449b8bfb001a01b483087cd28324c8c03f93910f3a011e833808e803f24dc5fd800d0006069404080170c061ccc3a080a3003e011c4b3403f807e000a023cabf00e61ccc07a401f81e200a44b6400d801a0234339400d801e000c0d680170e7a003402381670c560224019801f1655003630480030e7a017402b86b5035a08dc00689091691023e5a08b5716da16dc50d405d85c60fdc00b873d000606b4023806d0066015c02d8167011208dc6c6945114322cfc5aa85b716c5011e001809b00ba18240d68093008e023a049c25d0bb2024c145409b80b6017498a843f0f161e2410640938bbe1b7c5b9408d87ee016c3c58789011a18ac0d2820c811f0524007801715560592044c00f006622a4046819d035606942d38649121234042248b490c120b841ba808f156603ac04480ae811f04d4661408980b611dc5f3402d805a12dc4684085863e4ee2037c0d500de123c6264047808e51e203dc00f013501be2c7857d189101ae26392330011017e264800880b32adc1b8404b93065132014c3f7002e1f6431b863902be02341c9873d0e661d1c01486b7047a062c01f80a08053012c39983f7011a14fc2d386390c6e1f6400b80090052016436386850139016639986390c6e02e404984e11156133c00f8042809718dc1fb808d0a7e1ccc2d386390fb2005c249804b00531a2403d802880970fdc51d404996c62a941c08c2a8083124c5218ac7147500d63ea8184805b003c0f5401180b60022006c05f00b10026004800d002213cc0258bf70c3a14a4a5f840f003a4c5c2e886e5033e0192008c04b0e8e00b4006800900222fda016c00d0012023c8d28bf70c0e174c3a380ba801b002400691a9005a023c39e91a4805b002401691a510160222016c00d0e7a46a2006c035005a0024a3680091ed6431c006806e805b00b401ac6ed0012023c8d2806b09ca4192016c82b11a620b444186ed005a13cc8d080091ed6431c01a85ff009601ac20090650a2e468c42183f509ee13548c3402da34200247b5804123521b3c02490c7006a17fc0169065023e13fc0428825105a20ac44f880911a649a40a28f670a8a074c2be87670b46468a042c02d20ca01248638041235200244a3806b101500b6016804ba34a00242128f6a805b00247b58049218e00d402091a9234200b48b48123009644740d9827906b601be3a39176809700248d080412352012401691690e8e13ec8638f6b22ee00345fb88250742362a016d1a1008246a427d8049001201bc30f802d0096149419482aa80970984278844d0c0619242f586e30dce024c95c402d825200240258bf700d24b9c01693d10d2a3b4a037d1a909f6431c0048f6b03660ca48bb8525016e137c5b7865b0062469a024c0090092419404784e523490126020806b0012023c8d2404180121cf4a364009926e0e4c8328041234a00240248089025a0b62004c08504320024832401180de149400885d3017a513400494f920c902f642e8603017702dc5a7406f84322174155401190e201bc008408f8c5a00048bb808f011318b405d9065289a465402f89370012012404440bb8c5a02161c9944c80d746840208f6b235217f43a3808522ed0106020806b23421cf48d485fd0436197a035c73d1c1a46a428385fd126e45dc1fb804100d65364001815f017501ae8638267105a202439e91a90a0e01ac8d0800303061fcc08d811d017745a4374807e80d7086c0a04009a89a002486382671056234c05d91a9104a227c3008139204e4a8c64591a10a3e047c27e806b09ae2e142a281d30af62c4c8d140bba18e180415e902723424a8ca364009a34a45dc86382671056234c41688830c02010430880092352064c93985070b861a643b3865b20c2469a004d0c7204e017c0018089030600540a08009234102d6279906326560a62057d01f11d6106c676900e814f15dc0194007814e066c00340a78ef2029c00780ae814f003c05a400781761e3c00387830f12439424b826d246232fc05e85410b2a029c02d94a4814f33b452d84c91c3e043405340bd972e07bc52d8ced18d102ee3c780070ef202d405cc6b3013102d65a18064815f19cc39180fb04d902b63a0873300f5029602d82f4813f016c3cb409b801619ca03fc5410a7e4c5a02dc54d00b6003c0408773088e0334129800304e20b7405280fd00fe2ed459b838101362e9404f80d521324d5487a816d092614ec05e9234813f003c0058feb17c2124c02183bf018d026e122800f0586026c06a800b1fd6093c75f80c508862f8424988010cee13145cd85e117ad026e007909517c20f244c9407f80b6003c07e877304e20204001807f05fa027c0b6853b166220bc4618859015e43540568505013502b605680d5014a016c00780fd00fe094c04f816d105e22fc43188c3115a0bf429d8b3102d6039c22382b9164e04f41de81b7165a0e743d1913e815f) (ReplayFast.packedGroup 5 0x2c8bf8119084e4022003c747000d004e06a8b55008e0f0c5b3400780b6001c009824f07ee256c127825d0206031406180151b1601a404a401587ee50f2009c013000e000400a808107ee51d4a1e804b1b1614ec058802f12210056009800700020fdc6b18081287a174c8058c7f1b1606ec29d821500de02c4488401380021cea003c00107ee003c019805b00da19cc614400189261c240008013002a3ad4003802c802b0de405240138e120304032800f0cfe002c3ab8733002a014c06487470026022200ac001000f124c1dd803e80031f54060870907ee001c00180010e8e1cdc011803b00161efc280809f01b6020a003c0c10e120fdc007801d003e00cc0d880650e66181c3ac80132666001c07a90d51d1e152c28e40138c0e2d3c03280151c3e004c640401580ca1d5c02b92db002a00d200fc53b0faa0304384800f1b164d9c00f80650e6601444e187570eb202243be80e3261e009418b832f0265007e3ea804f012e015400f408990f636ba00ec7d501821c2400e802d01221d5c75a800b00a705b402d8081001e088405a80ff016100763ea80c10e12020402d805314a2090475a897b246200cc1a2871d0196007440c816c80a7003c03282210eae1df405a816c807705b4011c0c100a61d5c1c487370e8e1f5438480890f32145c11b803b26c6008c08a80a681131d5c1c480010faa030438483f70676036c0998023003a092c4d493b50509019e24980a480bb0d9413a4031810209dc53f4027804e003c00b80b8804f016c01387d7001e498403340278d6e003c00b80988007009c02d80090006076a013c7470926000c02d80268007003c02e805b0102000c007803080bb0174044818d0152020424983790cae3bac019808d166d017603d805c811b016c5328b29061a2c8a044c73107ee02a402d888d06550176054849306f2195ca3a94af0e8e006406a805d00b63bac0198b230b7a2ca202ec05d0511013698787d9060a0134269407f8b9e177c32482d680e7016c8ca40679476002202fca4300bd00b6328800707e100665da801910ae016c5ee802d084d006600c8081145612b45e1401980e6035403f807301aa016c5da8067077e00645d240738a822f445ee81d300b62ed40338073188d01fe0058be080e72ed4a4d81c107760f845da80d500fe088c0398a8906fa14145cd407f976a40845cd837b166d01ce5da87d30102290c11281cf17b615c464c8d19118622fc1bc88ad116214fc5eb807317a2056430793311c1a2cdc059803280e708442a483e5080610a45cd88670f7a10142488bca80db003c2a9406b80b650f202ed391046d015e1a580f8808f))) (q (ReplayFast.packedGroup 4 0x142498bb900fe002c5b5800680170014249800317721a2400780410332005c03f866b0fae1d5c4918090800f000c0394005801a016c00183d30011000e0018005001a1a24003800300ca191c07b8059247e02da003c003000e16ec05b40078d12003c00b800305de039c2058062800b4b9c00680b6800300040078019000e001405580810472016c1fb8493001e19cc08c800b002a2d6454c807d1ee1005602d87d107de21d44718bc716ea2b3c042400b847201245b18c2b0c660eda003c05b000a03540038b39176e02045458493070234642c38bc4800f016c00280d50926240c46588791c222ca45d480d50926240c46288e3001e006432d8bc6800b00141bc800700cd001604080150016001c39d895301c20014011801d00b6159c8d9401d802a0204005873b01c2030c01183f7000e254c002801d081a0c9441c801f0b0a01d40e2401d81860314005873b07ee200406787390039008e007800b000e154a002c0c3018a040c00780190102002c0fd813102c619dc4008325000a00c432d8838800b0204206800b0e76001c0e983f7003e016c53e8a8514f23dc4836871b270a001200fc3f7003b016c0384005801e03bc0028425100a201c8db87ed105623fc133912100a2433200ac05b0029001e003805b007a0056249800f00f6) (q (ReplayFast.packedGroup 3 0x46000801101d2002a008c00d016d00060068001016e002c008847700310046008800b0c3e1a2400b801b0c72005200bc61f0d120a249c8813d0caa005a008c00d00d6002c23b8ca08003002c3a38001002211dc02d800d287900660008010800b01dc010802b0fb2001404386390f6e1a2c02680b680030064000402180b61d1c030800e800300044744015802a02b200fc0150071007600080208033000447d401792b200560008016801f000402f400982e600345fc4001801e016c00081eb001100360058689001a00ac02280790fdd0036014800680172ee411b8010800f000c16240058d8e000e00780170006) (ReplayFast.packedGroup 2 0xb6003c0008747000d0006000800d002a010c005800908de001400186991ee23da40698efc80130044000800d002a02dc005801d00860024045943c8013005401b8007001a005405b8d8b0022002c00085770012124c39e8027003e14f42e980131776169402e401580020014001805b0375)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36086 : (runProg 6 (evenMask 217) (s36086,get4 s36086 0) p36086).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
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
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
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
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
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
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3906 := (m.poolC true [19] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 44] [16] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4617 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [42, 44] [16] 0 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [30, 46] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5895 := (m.poolC false [20] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6617 := (m.poolC false [36, 51] [30] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h34 h36 h84 h86 h88 h90 h96 h98 h100 h102 h108 h112 h124
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have good : Claims4 f s36086 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3399,Z6975,(R u1 Z3 1)⟩,⟨Z718,(R Z4720 u112 112),Z7715,Z718⟩,⟨(R u34 (R Z1737 u33 33) 34),Z5507,(R u34 (R Z1737 u33 33) 34),(R u34 (R Z1737 u33 33) 34)⟩,⟨(R u49 (R u34 Z2551 34) 49),Z6346,(R u49 (R u34 Z2551 34) 49),(R u49 (R u34 Z2551 34) 49)⟩⟩,⟨⟨Z172,Z3637,Z7117,Z172⟩,⟨Z961,(R (R Z4944 u22 22) u86 86),Z961,Z961⟩,⟨Z2015,(R Z5859 u112 112),Z2015,Z2015⟩,⟨(R u63 Z2824 63),Z6579,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨Z380,Z3874,Z7280,Z380⟩,⟨Z1202,(R Z5158 u102 102),Z1202,Z1202⟩,⟨(R u34 Z2153 34),Z6054,(R u34 Z2153 34),(R u34 Z2153 34)⟩,⟨(R u90 Z2998 90),Z6720,(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨Z562,(R (R Z4266 u22 22) u86 86),(R Z7511 u88 88),Z562⟩,⟨Z1411,(R (R Z5320 u22 22) u86 86),Z1411,Z1411⟩,⟨Z2360,(R Z6178 u88 88),Z2360,Z2360⟩,⟨Z3215,Z6816,Z3215,Z3215⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3465,Z7020,(R u65 Z27 65)⟩,⟨(R u79 Z746 79),(R (R Z4784 u22 22) u86 86),Z7816,(R u79 Z746 79)⟩,⟨(R u36 (R u34 Z1830 34) 36),(R Z5704 u112 112),(R u36 (R u34 Z1830 34) 36),(R u36 (R u34 Z1830 34) 36)⟩,⟨(R u113 Z2632 113),(R Z6390 u88 88),(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3701,Z7169,(R u65 Z226 65)⟩,⟨Z980,(R Z5023 u102 102),Z980,Z980⟩,⟨(R u36 Z2037 36),Z5956,(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨Z2874,Z6618,Z2874,Z2874⟩⟩,⟨⟨(R u1 Z424 1),Z4020,(R Z7318 u88 88),(R u1 Z424 1)⟩,⟨Z1274,Z5191,Z1274,Z1274⟩,⟨(R Z2210 u44 44),Z6091,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u127 (R u124 Z3050 124) 127),Z6740,(R u127 (R u124 Z3050 124) 127),(R u127 (R u124 Z3050 124) 127)⟩⟩,⟨⟨(R u108 Z604 108),(R (R Z4304 u22 22) u86 86),(R Z7546 u88 88),(R u108 Z604 108)⟩,⟨Z1478,(R (R Z5356 u22 22) u86 86),Z1478,Z1478⟩,⟨(R (R Z2398 u102 102) u112 112),Z6212,(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,⟨(R u63 Z3234 63),Z6838,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z3536,Z7051,(R u34 (R u1 Z44 1) 34)⟩,⟨(R u15 Z763 15),(R (R Z4872 u102 102) u112 112),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1912,(R Z5791 u102 102),Z1912,Z1912⟩,⟨(R u49 Z2707 49),Z6438,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R Z273 u22 22),Z3759,(R Z7203 u88 88),(R Z273 u22 22)⟩,⟨(R Z1048 u22 22),(R Z5053 u112 112),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R (R (R Z2078 u100 100) u102 102) u112 112),Z5994,(R (R (R Z2078 u100 100) u102 102) u112 112),(R (R (R Z2078 u100 100) u102 102) u112 112)⟩,⟨Z2906,Z6659,Z2906,Z2906⟩⟩,⟨⟨(R Z482 u26 26),(R Z4108 u112 112),Z7387,(R Z482 u26 26)⟩,⟨(R u90 Z1329 90),(R Z5215 u84 84),(R u90 Z1329 90),(R u90 Z1329 90)⟩,⟨(R u124 (R u108 Z2284 108) 124),(R Z6116 u88 88),(R u124 (R u108 Z2284 108) 124),(R u124 (R u108 Z2284 108) 124)⟩,⟨(R u124 (R u108 Z3114 108) 124),Z6763,(R u124 (R u108 Z3114 108) 124),(R u124 (R u108 Z3114 108) 124)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4542 u96 96),Z7602,(R u79 Z646 79)⟩,⟨Z1510,(R (R (R (R Z5386 u22 22) u86 86) u102 102) u112 112),Z1510,Z1510⟩,⟨(R u49 Z2510 49),Z6250,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3259 127),Z6881,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3587,(R Z7084 u88 88),(R u65 Z126 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4917 u112 112),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u34 Z1937 34),(R Z5819 u112 112),(R u34 Z1937 34),(R u34 Z1937 34)⟩,⟨(R Z2776 u22 22),Z6482,(R Z2776 u22 22),(R Z2776 u22 22)⟩⟩,⟨⟨(R u79 Z335 79),Z3817,Z7236,(R u79 Z335 79)⟩,⟨Z1171,(R (R Z5081 u22 22) u86 86),Z1171,Z1171⟩,⟨Z2115,Z6024,Z2115,Z2115⟩,⟨(R u113 Z2952 113),Z6698,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z507,(R (R Z4212 u84 84) u96 96),Z7471,Z507⟩,⟨Z1369,(R (R Z5280 u84 84) u102 102),Z1369,Z1369⟩,⟨Z2343,Z6148,Z2343,Z2343⟩,⟨(R u127 Z3165 127),(R Z6793 u88 88),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z694,Z4638,Z7658,Z694⟩,⟨Z1617,(R (R Z5416 u22 22) u86 86),Z1617,Z1617⟩,⟨(R u113 Z2535 113),Z6292,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3323,Z6914,Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3418,Z6985,(R u1 Z8 1)⟩,⟨Z722,(R (R Z4752 u22 22) u86 86),Z7773,Z722⟩,⟨Z1783,(R Z5607 u96 96),Z1783,Z1783⟩,⟨(R u113 Z2572 113),(R Z6358 u88 88),(R u113 Z2572 113),(R u113 Z2572 113)⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),Z3654,Z7148,(R (R Z190 u84 84) u100 100)⟩,⟨(R Z966 u84 84),(R (R Z4949 u22 22) u86 86),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2024,Z5887,Z2024,Z2024⟩,⟨(R u127 Z2840 127),Z6590,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z392,Z3881,Z7290,Z392⟩,⟨Z1247,(R Z5164 u102 102),Z1247,Z1247⟩,⟨(R u108 Z2163 108),Z6067,(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨(R u124 (R u90 Z3004 90) 124),Z6725,(R u124 (R u90 Z3004 90) 124),(R u124 (R u90 Z3004 90) 124)⟩⟩,⟨⟨Z577,(R (R (R Z4277 u22 22) u86 86) u102 102),(R Z7516 u88 88),Z577⟩,⟨(R u124 (R u90 Z1424 90) 124),(R (R Z5324 u22 22) u86 86),(R u124 (R u90 Z1424 90) 124),(R u124 (R u90 Z1424 90) 124)⟩,⟨Z2364,Z6186,Z2364,Z2364⟩,⟨Z3220,Z6822,Z3220,Z3220⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3491,Z7034,(R u65 Z31 65)⟩,⟨(R u79 Z750 79),(R (R (R Z4795 u22 22) u86 86) u112 112),Z7839,(R u79 Z750 79)⟩,⟨Z1871,(R (R Z5720 u96 96) u102 102),Z1871,Z1871⟩,⟨(R u113 Z2636 113),(R Z6398 u88 88),(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3716,(R Z7174 u88 88),(R u65 Z237 65)⟩,⟨Z984,Z5029,Z984,Z984⟩,⟨(R u36 Z2041 36),Z5962,(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨Z2880,Z6624,Z2880,Z2880⟩⟩,⟨⟨(R u65 Z440 65),Z4038,Z7334,(R u65 Z440 65)⟩,⟨(R u90 Z1317 90),(R (R (R (R Z5197 u22 22) u84 84) u86 86) u96 96),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R u108 Z2217 108),Z6096,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u127 Z3061 127),Z6745,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z608,(R Z4328 u96 96),(R Z7551 u88 88),Z608⟩,⟨Z1482,(R (R (R (R Z5364 u22 22) u86 86) u96 96) u102 102),Z1482,Z1482⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6224,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3247 63),Z6855,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3547,Z7067,(R u65 Z64 65)⟩,⟨(R u15 Z767 15),(R Z4879 u112 112),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z1922 u102 102),(R Z5797 u102 102),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u113 Z2732 113),Z6444,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R Z295 u102 102),Z3763,(R Z7211 u88 88),(R Z295 u102 102)⟩,⟨(R Z1071 u86 86),(R Z5061 u84 84),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R (R (R Z2082 u100 100) u102 102) u112 112),Z6002,(R (R (R Z2082 u100 100) u102 102) u112 112),(R (R (R Z2082 u100 100) u102 102) u112 112)⟩,⟨(R Z2910 u88 88),Z6664,(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨Z486,(R Z4146 u96 96),(R Z7399 u88 88),Z486⟩,⟨(R u90 Z1333 90),(R Z5240 u84 84),(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨Z2317,Z6124,Z2317,Z2317⟩,⟨(R u124 Z3119 124),Z6772,(R u124 Z3119 124),(R u124 Z3119 124)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4592 u102 102),Z7615,(R u79 Z657 79)⟩,⟨(R u90 Z1533 90),(R (R (R Z5393 u22 22) u86 86) u112 112),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u49 Z2518 49),Z6266,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3266 63),Z6886,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3598,(R Z7091 u88 88),(R u65 Z130 65)⟩,⟨(R Z887 u22 22),(R Z4924 u84 84),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u34 Z1943 34),Z5825,(R u34 Z1943 34),(R u34 Z1943 34)⟩,⟨Z2781,Z6490,Z2781,Z2781⟩⟩,⟨⟨(R u79 Z344 79),Z3830,Z7245,(R u79 Z344 79)⟩,⟨(R Z1179 u88 88),(R (R Z5085 u22 22) u86 86),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2130,Z6030,Z2130,Z2130⟩,⟨(R u113 Z2958 113),Z6704,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4228 u84 84),(R Z7494 u88 88),(R u15 Z518 15)⟩,⟨Z1381,(R (R Z5288 u84 84) u112 112),Z1381,Z1381⟩,⟨Z2348,Z6158,Z2348,Z2348⟩,⟨Z3194,(R Z6798 u88 88),Z3194,Z3194⟩⟩,⟨⟨Z704,Z4664,Z7670,Z704⟩,⟨Z1627,(R Z5439 u112 112),Z1627,Z1627⟩,⟨(R u113 Z2539 113),Z6302,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3327,Z6930,Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3437,Z7006,(R u65 Z19 65)⟩,⟨(R u15 Z731 15),Z4767,Z7795,(R u15 Z731 15)⟩,⟨(R Z1813 u100 100),(R Z5639 u112 112),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2594,(R Z6368 u88 88),Z2594,Z2594⟩⟩,⟨⟨Z194,Z3668,Z7152,Z194⟩,⟨Z972,Z4990,Z972,Z972⟩,⟨Z2029,Z5907,Z2029,Z2029⟩,⟨(R u127 Z2849 127),Z6596,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z401,Z3978,Z7296,Z401⟩,⟨(R Z1259 u26 26),Z5175,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2169,Z6074,Z2169,Z2169⟩,⟨(R u90 Z3009 90),Z6730,(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R Z590 u44 44),(R (R Z4288 u22 22) u86 86),(R Z7532 u88 88),(R Z590 u44 44)⟩,⟨Z1452,(R (R (R Z5343 u22 22) u86 86) u102 102),Z1452,Z1452⟩,⟨Z2368,Z6200,Z2368,Z2368⟩,⟨Z3224,Z6828,Z3224,Z3224⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3498,Z7038,(R u1 Z36 1)⟩,⟨(R u79 Z754 79),Z4812,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1879,(R (R Z5734 u96 96) u112 112),Z1879,Z1879⟩,⟨(R u36 Z2663 36),Z6414,(R u36 Z2663 36),(R u36 Z2663 36)⟩⟩,⟨⟨Z249,Z3733,Z7181,Z249⟩,⟨Z988,(R Z5038 u112 112),Z988,Z988⟩,⟨Z2045,Z5970,Z2045,Z2045⟩,⟨Z2885,Z6630,Z2885,Z2885⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4060 u22 22) u86 86),Z7345,(R u65 Z449 65)⟩,⟨(R u90 Z1321 90),(R (R (R Z5202 u22 22) u84 84) u86 86),(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨(R u108 Z2224 108),Z6102,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u124 (R u108 Z3100 108) 124),(R Z6750 u88 88),(R u124 (R u108 Z3100 108) 124),(R u124 (R u108 Z3100 108) 124)⟩⟩,⟨⟨Z618,Z4360,(R Z7561 u88 88),Z618⟩,⟨Z1494,(R (R (R Z5368 u22 22) u86 86) u96 96),Z1494,Z1494⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6230,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3251 127),Z6866,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨Z88,Z3559,Z7074,Z88⟩,⟨(R u79 Z789 79),(R Z4890 u112 112),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R u34 Z1929 34),(R (R Z5803 u102 102) u112 112),(R u34 Z1929 34),(R u34 Z1929 34)⟩,⟨(R u113 Z2743 113),Z6458,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z3771,Z7225,(R (R Z299 u86 86) u102 102)⟩,⟨Z1129,(R Z5070 u84 84),Z1129,Z1129⟩,⟨Z2095,Z6008,Z2095,Z2095⟩,⟨(R u49 Z2921 49),Z6670,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z496,Z4186,(R Z7407 u88 88),Z496⟩,⟨(R u90 Z1337 90),(R Z5251 u84 84),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨Z2327,Z6135,Z2327,Z2327⟩,⟨(R u63 Z3140 63),(R Z6779 u88 88),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z669,(R Z4610 u102 102),Z7630,Z669⟩,⟨Z1553,(R (R Z5400 u22 22) u86 86),Z1553,Z1553⟩,⟨(R u113 Z2527 113),Z6279,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3273 63),Z6895,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u36 Z150 36),Z3615,Z7098,(R u36 Z150 36)⟩,⟨Z917,(R Z4931 u84 84),Z917,Z917⟩,⟨Z1998,(R Z5843 u112 112),Z1998,Z1998⟩,⟨(R (R Z2802 u86 86) u102 102),Z6524,(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩⟩,⟨⟨Z365,Z3845,Z7263,Z365⟩,⟨Z1188,Z5101,Z1188,Z1188⟩,⟨Z2135,Z6036,Z2135,Z2135⟩,⟨(R (R Z2987 u26 26) u60 60),Z6710,(R (R Z2987 u26 26) u60 60),(R (R Z2987 u26 26) u60 60)⟩⟩,⟨⟨(R u79 Z543 79),(R Z4242 u84 84),(R Z7501 u88 88),(R u79 Z543 79)⟩,⟨Z1389,(R Z5297 u84 84),Z1389,Z1389⟩,⟨Z2352,Z6163,Z2352,Z2352⟩,⟨Z3200,(R Z6804 u88 88),Z3200,Z3200⟩⟩,⟨⟨Z708,Z4684,Z7677,Z708⟩,⟨Z1631,Z5453,Z1631,Z1631⟩,⟨(R u49 Z2543 49),Z6326,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3372,(R Z6950 u88 88),Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3456,Z7014,(R u65 Z23 65)⟩,⟨(R u79 Z742 79),(R (R Z4775 u84 84) u102 102),Z7805,(R u79 Z742 79)⟩,⟨(R u36 (R u34 Z1819 34) 36),(R Z5679 u102 102),(R u36 (R u34 Z1819 34) 36),(R u36 (R u34 Z1819 34) 36)⟩,⟨(R u113 Z2621 113),(R Z6378 u88 88),(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R u1 Z211 1),Z3683,Z7159,(R u1 Z211 1)⟩,⟨Z976,(R (R Z5008 u96 96) u112 112),Z976,Z976⟩,⟨Z2033,Z5943,Z2033,Z2033⟩,⟨Z2859,Z6608,Z2859,Z2859⟩⟩,⟨⟨(R Z405 u88 88),(R Z4006 u96 96),(R Z7309 u88 88),(R Z405 u88 88)⟩,⟨(R u90 Z1265 90),Z5182,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R u108 Z2178 108),Z6086,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R u63 Z3036 63),(R Z6734 u88 88),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u108 Z595 108),(R (R Z4296 u22 22) u86 86),(R Z7539 u88 88),(R u108 Z595 108)⟩,⟨Z1468,(R (R (R Z5348 u22 22) u86 86) u112 112),Z1468,Z1468⟩,⟨Z2393,Z6206,Z2393,Z2393⟩,⟨Z3228,Z6833,Z3228,Z3228⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3517,Z7046,(R u1 Z40 1)⟩,⟨(R u15 Z759 15),(R Z4858 u96 96),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z1894 u33 33),(R (R Z5749 u96 96) u112 112),(R Z1894 u33 33),(R Z1894 u33 33)⟩,⟨(R u124 Z2684 124),Z6424,(R u124 Z2684 124),(R u124 Z2684 124)⟩⟩,⟨⟨(R Z268 u22 22),Z3741,(R Z7188 u88 88),(R Z268 u22 22)⟩,⟨Z1023,Z5044,Z1023,Z1023⟩,⟨(R u36 Z2049 36),Z5982,(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨Z2896,Z6648,Z2896,Z2896⟩⟩,⟨⟨Z459,(R Z4088 u102 102),Z7375,Z459⟩,⟨(R u90 Z1325 90),(R (R (R Z5207 u22 22) u84 84) u86 86),(R u90 Z1325 90),(R u90 Z1325 90)⟩,⟨Z2241,Z6108,Z2241,Z2241⟩,⟨(R u124 Z3108 124),Z6757,(R u124 Z3108 124),(R u124 Z3108 124)⟩⟩,⟨⟨(R u15 Z622 15),Z4466,(R Z7565 u88 88),(R u15 Z622 15)⟩,⟨Z1499,(R (R (R Z5382 u22 22) u86 86) u102 102),Z1499,Z1499⟩,⟨(R Z2476 u44 44),(R Z6238 u88 88),(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨(R u127 Z3255 127),Z6872,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3575,Z7079,(R u65 Z115 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R Z4905 u22 22) u86 86),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1933,(R Z5810 u102 102),Z1933,Z1933⟩,⟨Z2756,Z6468,Z2756,Z2756⟩⟩,⟨⟨(R u15 Z320 15),Z3810,Z7230,(R u15 Z320 15)⟩,⟨Z1154,(R (R Z5076 u22 22) u86 86),Z1154,Z1154⟩,⟨(R Z2107 u33 33),Z6019,(R Z2107 u33 33),(R Z2107 u33 33)⟩,⟨(R u113 Z2940 113),Z6692,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u90 Z501 90),(R Z4196 u84 84),Z7427,(R u90 Z501 90)⟩,⟨Z1341,(R (R (R Z5264 u84 84) u96 96) u112 112),Z1341,Z1341⟩,⟨Z2338,Z6142,Z2338,Z2338⟩,⟨(R u127 Z3154 127),Z6786,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z688,Z4624,Z7652,Z688⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R (R Z5408 u22 22) u86 86) u112 112),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2531 113),Z6284,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 (R u124 Z3295 124) 127),Z6900,(R u127 (R u124 Z3295 124) 127),(R u127 (R u124 Z3295 124) 127)⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3619,Z7103,(R u36 Z159 36)⟩,⟨Z939,(R (R Z4939 u22 22) u86 86),Z939,Z939⟩,⟨Z2006,Z5851,Z2006,Z2006⟩,⟨Z2806,Z6571,Z2806,Z2806⟩⟩,⟨⟨Z374,Z3854,Z7275,Z374⟩,⟨Z1192,(R (R Z5144 u96 96) u112 112),Z1192,Z1192⟩,⟨Z2143,Z6044,Z2143,Z2143⟩,⟨(R (R Z2991 u26 26) u60 60),Z6714,(R (R Z2991 u26 26) u60 60),(R (R Z2991 u26 26) u60 60)⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4254 u22 22) u86 86),(R Z7506 u88 88),(R u79 Z551 79)⟩,⟨Z1394,(R (R Z5315 u22 22) u86 86),Z1394,Z1394⟩,⟨Z2356,Z6168,Z2356,Z2356⟩,⟨Z3211,Z6810,Z3211,Z3211⟩⟩,⟨⟨Z714,Z4706,Z7703,Z714⟩,⟨(R u36 (R u34 Z1723 34) 36),(R Z5463 u96 96),(R u36 (R u34 Z1723 34) 36),(R u36 (R u34 Z1723 34) 36)⟩,⟨(R u49 (R u34 Z2547 34) 49),Z6338,(R u49 (R u34 Z2547 34) 49),(R u49 (R u34 Z2547 34) 49)⟩,⟨Z3380,(R Z6956 u88 88),Z3380,Z3380⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3412,Z6980,(R u1 Z4 1)⟩,⟨Z719,Z4728,Z7716,Z719⟩,⟨Z1765,Z5591,Z1765,Z1765⟩,⟨(R u113 Z2568 113),Z6348,(R u113 Z2568 113),(R u113 Z2568 113)⟩⟩,⟨⟨Z178,Z3639,Z7125,Z178⟩,⟨Z963,(R (R Z4945 u22 22) u86 86),Z963,Z963⟩,⟨Z2016,(R Z5863 u112 112),Z2016,Z2016⟩,⟨(R u63 Z2826 63),Z6580,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z383,Z3875,Z7282,Z383⟩,⟨(R Z1203 u22 22),(R Z5159 u102 102),(R Z1203 u22 22),(R Z1203 u22 22)⟩,⟨(R u34 Z2154 34),Z6058,(R u34 Z2154 34),(R u34 Z2154 34)⟩,⟨(R u90 Z3001 90),Z6722,(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨Z565,(R (R Z4268 u22 22) u86 86),(R Z7513 u88 88),Z565⟩,⟨(R (R Z1418 u26 26) u60 60),(R (R Z5321 u22 22) u86 86),(R (R Z1418 u26 26) u60 60),(R (R Z1418 u26 26) u60 60)⟩,⟨Z2361,(R Z6180 u88 88),Z2361,Z2361⟩,⟨Z3217,Z6817,Z3217,Z3217⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3467,Z7026,(R u65 Z28 65)⟩,⟨(R u79 Z747 79),(R (R (R Z4788 u22 22) u86 86) u96 96),Z7817,(R u79 Z747 79)⟩,⟨(R u36 (R u34 Z1831 34) 36),Z5706,(R u36 (R u34 Z1831 34) 36),(R u36 (R u34 Z1831 34) 36)⟩,⟨(R u113 Z2633 113),(R Z6392 u88 88),(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3703,Z7170,(R u65 Z227 65)⟩,⟨Z981,(R Z5024 u102 102),Z981,Z981⟩,⟨Z2038,Z5958,Z2038,Z2038⟩,⟨Z2875,Z6619,Z2875,Z2875⟩⟩,⟨⟨(R u1 Z426 1),Z4028,(R Z7319 u88 88),(R u1 Z426 1)⟩,⟨Z1287,(R (R (R Z5193 u22 22) u84 84) u86 86),Z1287,Z1287⟩,⟨(R Z2211 u44 44),Z6092,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u127 (R u124 Z3051 124) 127),Z6741,(R u127 (R u124 Z3051 124) 127),(R u127 (R u124 Z3051 124) 127)⟩⟩,⟨⟨Z605,(R (R Z4310 u22 22) u86 86),(R Z7548 u88 88),Z605⟩,⟨Z1479,(R (R (R Z5359 u22 22) u86 86) u112 112),Z1479,Z1479⟩,⟨(R Z2399 u102 102),Z6218,(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨(R u63 Z3237 63),Z6849,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),Z3539,Z7052,(R u34 (R u1 Z45 1) 34)⟩,⟨(R u15 Z764 15),(R Z4873 u102 102),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R Z1918 u102 102),(R (R Z5792 u102 102) u112 112),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u49 Z2719 49),Z6439,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z275,Z3760,(R Z7204 u88 88),Z275⟩,⟨Z1063,(R (R (R Z5057 u22 22) u84 84) u86 86),Z1063,Z1063⟩,⟨(R (R Z2079 u100 100) u102 102),Z5995,(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨(R Z2907 u88 88),Z6660,(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R Z483 u26 26),Z4112,Z7395,(R Z483 u26 26)⟩,⟨(R u90 Z1330 90),(R (R Z5218 u84 84) u112 112),(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨(R (R u108 (R Z2290 u100 100) 108) u112 112),Z6118,(R (R u108 (R Z2290 u100 100) 108) u112 112),(R (R u108 (R Z2290 u100 100) 108) u112 112)⟩,⟨(R u124 Z3115 124),(R Z6765 u88 88),(R u124 Z3115 124),(R u124 Z3115 124)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4544 u96 96),Z7604,(R u79 Z647 79)⟩,⟨Z1516,(R (R (R Z5387 u22 22) u86 86) u102 102),Z1516,Z1516⟩,⟨(R u49 Z2511 49),Z6258,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3260 127),Z6882,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3589,(R Z7087 u88 88),(R u65 Z127 65)⟩,⟨Z864,Z4920,Z864,Z864⟩,⟨Z1940,Z5820,Z1940,Z1940⟩,⟨(R Z2777 u22 22),Z6483,(R Z2777 u22 22),(R Z2777 u22 22)⟩⟩,⟨⟨(R u79 Z340 79),Z3823,Z7237,(R u79 Z340 79)⟩,⟨Z1174,(R (R Z5082 u22 22) u86 86),Z1174,Z1174⟩,⟨Z2121,Z6026,Z2121,Z2121⟩,⟨(R u113 Z2953 113),Z6699,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z512,(R (R Z4220 u84 84) u102 102),Z7486,Z512⟩,⟨Z1370,(R (R (R Z5281 u84 84) u102 102) u112 112),Z1370,Z1370⟩,⟨Z2344,Z6154,Z2344,Z2344⟩,⟨(R u127 Z3166 127),(R Z6794 u88 88),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z695,Z4640,Z7659,Z695⟩,⟨Z1621,(R Z5432 u96 96),Z1621,Z1621⟩,⟨(R u113 Z2536 113),(R Z6294 u88 88),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3324,Z6916,Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3420,Z6989,(R u1 Z9 1)⟩,⟨Z723,Z4756,Z7779,Z723⟩,⟨Z1808,(R Z5622 u102 102),Z1808,Z1808⟩,⟨(R u113 Z2574 113),(R Z6359 u88 88),(R u113 Z2574 113),(R u113 Z2574 113)⟩⟩,⟨⟨(R (R Z191 u84 84) u100 100),Z3656,Z7149,(R (R Z191 u84 84) u100 100)⟩,⟨(R Z967 u84 84),(R (R Z4951 u22 22) u86 86),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2025,Z5891,Z2025,Z2025⟩,⟨(R u127 Z2841 127),Z6591,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z394,Z3883,Z7291,Z394⟩,⟨Z1248,Z5167,Z1248,Z1248⟩,⟨(R u108 Z2165 108),Z6068,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R u124 (R u90 Z3006 90) 124),Z6727,(R u124 (R u90 Z3006 90) 124),(R u124 (R u90 Z3006 90) 124)⟩⟩,⟨⟨Z579,(R (R (R Z4278 u22 22) u86 86) u102 102),(R Z7518 u88 88),Z579⟩,⟨(R u124 Z1430 124),(R (R Z5326 u22 22) u86 86),(R u124 Z1430 124),(R u124 Z1430 124)⟩,⟨Z2365,Z6190,Z2365,Z2365⟩,⟨Z3221,Z6823,Z3221,Z3221⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3493,Z7035,(R u65 Z32 65)⟩,⟨(R u79 Z751 79),(R (R Z4796 u22 22) u86 86),Z7841,(R u79 Z751 79)⟩,⟨Z1873,(R (R (R Z5721 u96 96) u102 102) u112 112),Z1873,Z1873⟩,⟨Z2645,(R Z6400 u88 88),Z2645,Z2645⟩⟩,⟨⟨(R u65 Z238 65),Z3718,Z7176,(R u65 Z238 65)⟩,⟨Z985,Z5030,Z985,Z985⟩,⟨(R u36 Z2042 36),Z5963,(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨Z2882,Z6626,Z2882,Z2882⟩⟩,⟨⟨(R u65 Z441 65),Z4040,Z7336,(R u65 Z441 65)⟩,⟨(R u90 Z1318 90),(R (R (R (R Z5199 u22 22) u84 84) u86 86) u102 102),(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨(R u108 Z2218 108),Z6098,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u127 Z3062 127),Z6746,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u108 Z609 108),Z4340,(R Z7553 u88 88),(R u108 Z609 108)⟩,⟨Z1490,(R (R (R Z5365 u22 22) u86 86) u96 96),Z1490,Z1490⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6226,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3248 127),Z6860,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3551,(R Z7068 u88 88),(R u65 Z66 65)⟩,⟨(R u15 Z768 15),(R Z4885 u112 112),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1923,(R (R Z5798 u102 102) u112 112),Z1923,Z1923⟩,⟨(R u113 Z2733 113),Z6446,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z3764,(R Z7212 u88 88),(R (R Z296 u86 86) u102 102)⟩,⟨(R Z1072 u86 86),(R (R Z5062 u84 84) u96 96),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2083,Z6004,Z2083,Z2083⟩,⟨(R Z2911 u88 88),Z6666,(R Z2911 u88 88),(R Z2911 u88 88)⟩⟩,⟨⟨(R u90 Z488 90),Z4164,(R Z7400 u88 88),(R u90 Z488 90)⟩,⟨(R u90 Z1334 90),(R (R Z5243 u84 84) u112 112),(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨Z2318,Z6126,Z2318,Z2318⟩,⟨Z3124,Z6776,Z3124,Z3124⟩⟩,⟨⟨(R u79 Z658 79),(R Z4593 u102 102),Z7617,(R u79 Z658 79)⟩,⟨Z1536,(R (R Z5394 u22 22) u86 86),Z1536,Z1536⟩,⟨(R u49 (R Z2524 u33 33) 49),Z6268,(R u49 (R Z2524 u33 33) 49),(R u49 (R Z2524 u33 33) 49)⟩,⟨(R u63 Z3267 63),(R Z6887 u88 88),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨Z139,Z3602,(R Z7092 u88 88),Z139⟩,⟨(R Z888 u26 26),(R Z4925 u84 84),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1944,(R Z5828 u112 112),Z1944,Z1944⟩,⟨Z2790,Z6492,Z2790,Z2790⟩⟩,⟨⟨(R u79 Z346 79),Z3831,Z7246,(R u79 Z346 79)⟩,⟨(R Z1180 u88 88),(R (R Z5087 u22 22) u86 86),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2131,Z6032,Z2131,Z2131⟩,⟨Z2961,Z6706,Z2961,Z2961⟩⟩,⟨⟨(R u15 Z519 15),(R Z4232 u84 84),(R Z7497 u88 88),(R u15 Z519 15)⟩,⟨Z1382,(R Z5289 u84 84),Z1382,Z1382⟩,⟨Z2349,Z6159,Z2349,Z2349⟩,⟨Z3195,(R Z6799 u88 88),Z3195,Z3195⟩⟩,⟨⟨Z705,Z4673,Z7671,Z705⟩,⟨Z1628,Z5442,Z1628,Z1628⟩,⟨(R u113 Z2540 113),Z6306,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3328,Z6931,Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3451,Z7009,(R u65 Z20 65)⟩,⟨(R u15 Z732 15),(R (R (R Z4768 u22 22) u84 84) u86 86),Z7799,(R u15 Z732 15)⟩,⟨(R Z1814 u100 100),(R Z5647 u112 112),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u49 Z2597 49),(R Z6370 u88 88),(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3672,Z7155,(R u1 Z200 1)⟩,⟨Z973,Z4997,Z973,Z973⟩,⟨Z2030,Z5911,Z2030,Z2030⟩,⟨(R u127 Z2850 127),Z6599,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R Z402 u88 88),(R Z3984 u84 84),Z7305,(R Z402 u88 88)⟩,⟨(R Z1260 u26 26),Z5177,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2172,Z6078,Z2172,Z2172⟩,⟨(R u90 Z3010 90),Z6731,(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨(R Z591 u44 44),(R (R Z4290 u22 22) u86 86),(R Z7535 u88 88),(R Z591 u44 44)⟩,⟨Z1453,(R (R Z5345 u22 22) u86 86),Z1453,Z1453⟩,⟨Z2369,Z6202,Z2369,Z2369⟩,⟨Z3225,Z6830,Z3225,Z3225⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3500,(R Z7039 u88 88),(R u1 Z37 1)⟩,⟨(R u79 Z755 79),(R Z4838 u96 96),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1880,(R Z5735 u96 96),Z1880,Z1880⟩,⟨(R u36 Z2666 36),Z6416,(R u36 Z2666 36),(R u36 Z2666 36)⟩⟩,⟨⟨Z256,Z3735,Z7185,Z256⟩,⟨Z989,Z5039,Z989,Z989⟩,⟨Z2046,(R Z5974 u88 88),Z2046,Z2046⟩,⟨Z2886,Z6632,Z2886,Z2886⟩⟩,⟨⟨(R u65 Z450 65),Z4064,Z7346,(R u65 Z450 65)⟩,⟨(R u90 Z1322 90),(R (R (R Z5203 u22 22) u84 84) u86 86),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R u108 Z2225 108),Z6103,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u124 (R u108 Z3105 108) 124),Z6752,(R u124 (R u108 Z3105 108) 124),(R u124 (R u108 Z3105 108) 124)⟩⟩,⟨⟨(R u15 Z619 15),Z4440,(R Z7562 u88 88),(R u15 Z619 15)⟩,⟨Z1495,(R (R (R (R Z5369 u22 22) u86 86) u96 96) u112 112),Z1495,Z1495⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6231,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3252 127),Z6867,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3560,Z7075,(R u1 Z91 1)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4894 u112 112),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u34 Z1930 34),(R Z5804 u102 102),(R u34 Z1930 34),(R u34 Z1930 34)⟩,⟨(R u113 Z2744 113),Z6460,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z300,Z3773,Z7226,Z300⟩,⟨Z1130,(R Z5072 u84 84),Z1130,Z1130⟩,⟨Z2096,Z6015,Z2096,Z2096⟩,⟨(R u49 Z2927 49),Z6671,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u90 Z497 90),(R (R (R Z4190 u22 22) u84 84) u86 86),(R Z7408 u88 88),(R u90 Z497 90)⟩,⟨(R u90 Z1338 90),(R Z5257 u84 84),(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨Z2328,Z6136,Z2328,Z2328⟩,⟨(R u127 Z3151 127),Z6782,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z671,(R Z4617 u102 102),Z7631,Z671⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5402 u22 22) u86 86),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2528 113),Z6280,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3274 63),Z6897,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u36 Z154 36),Z3616,Z7099,(R u36 Z154 36)⟩,⟨Z922,(R (R Z4933 u84 84) u112 112),Z922,Z922⟩,⟨Z2001,Z5846,Z2001,Z2001⟩,⟨(R (R Z2803 u86 86) u102 102),Z6526,(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩⟩,⟨⟨Z366,Z3847,Z7264,Z366⟩,⟨Z1189,Z5126,Z1189,Z1189⟩,⟨Z2136,Z6038,Z2136,Z2136⟩,⟨(R (R Z2988 u26 26) u60 60),Z6711,(R (R Z2988 u26 26) u60 60),(R (R Z2988 u26 26) u60 60)⟩⟩,⟨⟨(R u79 Z544 79),(R Z4244 u84 84),(R Z7503 u88 88),(R u79 Z544 79)⟩,⟨Z1390,(R (R Z5307 u84 84) u112 112),Z1390,Z1390⟩,⟨Z2353,Z6164,Z2353,Z2353⟩,⟨Z3201,(R Z6805 u88 88),Z3201,Z3201⟩⟩,⟨⟨Z710,(R Z4694 u112 112),Z7684,Z710⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5455 u96 96) u102 102),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 (R u34 Z2544 34) 49),Z6328,(R u49 (R u34 Z2544 34) 49),(R u49 (R u34 Z2544 34) 49)⟩,⟨Z3375,(R Z6951 u88 88),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3458,Z7015,(R u65 Z24 65)⟩,⟨(R u79 Z743 79),(R Z4777 u84 84),Z7812,(R u79 Z743 79)⟩,⟨(R u36 (R u34 Z1821 34) 36),(R Z5689 u112 112),(R u36 (R u34 Z1821 34) 36),(R u36 (R u34 Z1821 34) 36)⟩,⟨(R u113 Z2622 113),(R Z6380 u88 88),(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3684,Z7162,(R u1 Z213 1)⟩,⟨Z977,(R Z5009 u96 96),Z977,Z977⟩,⟨Z2034,Z5947,Z2034,Z2034⟩,⟨Z2870,Z6614,Z2870,Z2870⟩⟩,⟨⟨Z406,(R Z4014 u102 102),(R Z7312 u88 88),Z406⟩,⟨(R u90 Z1267 90),(R Z5183 u112 112),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2181,Z6087,Z2181,Z2181⟩,⟨(R u63 Z3037 63),Z6735,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z599,(R (R (R Z4298 u22 22) u86 86) u112 112),(R Z7542 u88 88),Z599⟩,⟨Z1470,(R (R Z5349 u22 22) u86 86),Z1470,Z1470⟩,⟨(R (R Z2395 u102 102) u112 112),Z6208,(R (R Z2395 u102 102) u112 112),(R (R Z2395 u102 102) u112 112)⟩,⟨Z3229,Z6835,Z3229,Z3229⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3521,Z7047,(R u1 Z41 1)⟩,⟨(R u15 Z760 15),(R Z4868 u102 102),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1896 u33 33),(R Z5751 u96 96),(R Z1896 u33 33),(R Z1896 u33 33)⟩,⟨(R (R Z2696 u84 84) u100 100),Z6426,(R (R Z2696 u84 84) u100 100),(R (R Z2696 u84 84) u100 100)⟩⟩,⟨⟨(R Z270 u22 22),Z3746,Z7200,(R Z270 u22 22)⟩,⟨Z1037,(R Z5047 u112 112),Z1037,Z1037⟩,⟨Z2050,Z5984,Z2050,Z2050⟩,⟨Z2897,Z6650,Z2897,Z2897⟩⟩,⟨⟨Z472,Z4092,Z7380,Z472⟩,⟨(R u90 Z1326 90),(R Z5209 u84 84),(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨(R u124 (R u108 Z2271 108) 124),Z6110,(R u124 (R u108 Z2271 108) 124),(R u124 (R u108 Z2271 108) 124)⟩,⟨(R u124 (R u108 Z3109 108) 124),Z6760,(R u124 (R u108 Z3109 108) 124),(R u124 (R u108 Z3109 108) 124)⟩⟩,⟨⟨(R u15 Z632 15),Z4488,Z7577,(R u15 Z632 15)⟩,⟨Z1500,(R (R (R Z5383 u22 22) u86 86) u102 102),Z1500,Z1500⟩,⟨(R Z2477 u44 44),Z6242,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u127 Z3256 127),Z6873,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3579,Z7081,(R u65 Z116 65)⟩,⟨(R u113 (R u65 Z847 65) 113),(R Z4910 u96 96),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1934,(R (R Z5811 u102 102) u112 112),Z1934,Z1934⟩,⟨Z2767,Z6470,Z2767,Z2767⟩⟩,⟨⟨(R u79 Z328 79),Z3813,Z7231,(R u79 Z328 79)⟩,⟨Z1155,(R (R (R Z5077 u22 22) u86 86) u96 96),Z1155,Z1155⟩,⟨(R Z2108 u33 33),Z6020,(R Z2108 u33 33),(R Z2108 u33 33)⟩,⟨(R u113 Z2943 113),Z6694,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u90 Z502 90),(R Z4204 u84 84),Z7436,(R u90 Z502 90)⟩,⟨Z1343,(R (R Z5265 u84 84) u96 96),Z1343,Z1343⟩,⟨Z2339,Z6144,Z2339,Z2339⟩,⟨(R u127 Z3162 127),Z6790,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z689,Z4625,Z7653,Z689⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5409 u22 22) u86 86),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2532 113),Z6286,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3317,(R Z6903 u88 88),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3620,Z7104,(R u36 Z160 36)⟩,⟨Z940,(R (R Z4940 u22 22) u86 86),Z940,Z940⟩,⟨Z2007,(R Z5853 u112 112),Z2007,Z2007⟩,⟨(R u63 Z2814 63),Z6572,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z375,Z3861,Z7276,Z375⟩,⟨Z1199,(R Z5145 u96 96),Z1199,Z1199⟩,⟨(R u34 Z2144 34),(R Z6046 u88 88),(R u34 Z2144 34),(R u34 Z2144 34)⟩,⟨(R u124 Z2992 124),Z6716,(R u124 Z2992 124),(R u124 Z2992 124)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4256 u22 22) u86 86),(R Z7508 u88 88),(R u79 Z555 79)⟩,⟨Z1399,(R (R (R Z5316 u22 22) u86 86) u96 96),Z1399,Z1399⟩,⟨Z2357,Z6170,Z2357,Z2357⟩,⟨Z3212,Z6811,Z3212,Z3212⟩⟩,⟨⟨Z715,(R Z4710 u112 112),Z7705,Z715⟩,⟨(R u36 (R u34 Z1724 34) 36),(R Z5478 u102 102),(R u36 (R u34 Z1724 34) 36),(R u36 (R u34 Z1724 34) 36)⟩,⟨(R u49 Z2548 49),Z6340,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3392,(R Z6957 u88 88),Z3392,Z3392⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3413,Z6983,(R u1 Z5 1)⟩,⟨Z720,(R Z4734 u84 84),Z7730,Z720⟩,⟨(R u36 Z1770 36),Z5597,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u113 Z2569 113),(R Z6350 u88 88),(R u113 Z2569 113),(R u113 Z2569 113)⟩⟩,⟨⟨(R Z188 u84 84),Z3641,Z7142,(R Z188 u84 84)⟩,⟨(R Z964 u84 84),(R (R Z4946 u22 22) u86 86),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2019,Z5875,Z2019,Z2019⟩,⟨(R u127 Z2834 127),Z6587,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z386,Z3879,Z7288,Z386⟩,⟨(R Z1205 u22 22),(R Z5160 u102 102),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2155,Z6060,Z2155,Z2155⟩,⟨(R u124 Z3002 124),Z6723,(R u124 Z3002 124),(R u124 Z3002 124)⟩⟩,⟨⟨Z567,(R (R (R Z4270 u22 22) u86 86) u96 96),(R Z7514 u88 88),Z567⟩,⟨(R (R Z1420 u26 26) u60 60),(R (R Z5322 u22 22) u86 86),(R (R Z1420 u26 26) u60 60),(R (R Z1420 u26 26) u60 60)⟩,⟨Z2362,Z6182,Z2362,Z2362⟩,⟨Z3218,Z6818,Z3218,Z3218⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3488,Z7031,(R u65 Z29 65)⟩,⟨(R u79 Z748 79),(R (R (R Z4790 u22 22) u86 86) u102 102),Z7830,(R u79 Z748 79)⟩,⟨(R u36 (R u34 Z1834 34) 36),(R (R Z5718 u96 96) u102 102),(R u36 (R u34 Z1834 34) 36),(R u36 (R u34 Z1834 34) 36)⟩,⟨(R u113 Z2634 113),(R Z6394 u88 88),(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3704,Z7171,(R u65 Z232 65)⟩,⟨Z982,(R (R Z5025 u102 102) u112 112),Z982,Z982⟩,⟨Z2039,Z5959,Z2039,Z2039⟩,⟨Z2877,Z6620,Z2877,Z2877⟩⟩,⟨⟨(R u65 Z434 65),(R Z4034 u112 112),Z7321,(R u65 Z434 65)⟩,⟨(R u90 Z1315 90),(R (R (R Z5195 u22 22) u84 84) u86 86),(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨(R Z2212 u44 44),Z6094,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3056 127),Z6742,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u108 Z606 108),(R (R Z4312 u22 22) u86 86),(R Z7549 u88 88),(R u108 Z606 108)⟩,⟨Z1480,(R (R Z5360 u22 22) u86 86),Z1480,Z1480⟩,⟨(R (R Z2400 u102 102) u112 112),Z6220,(R (R Z2400 u102 102) u112 112),(R (R Z2400 u102 102) u112 112)⟩,⟨(R u63 Z3238 63),Z6853,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3542,(R Z7054 u88 88),(R u65 Z62 65)⟩,⟨(R u15 Z765 15),Z4876,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R Z1919 u102 102),(R Z5795 u102 102),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u113 Z2727 113),Z6440,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨Z284,Z3761,(R Z7207 u88 88),Z284⟩,⟨Z1064,(R Z5058 u84 84),Z1064,Z1064⟩,⟨(R (R Z2080 u102 102) u112 112),Z5996,(R (R Z2080 u102 102) u112 112),(R (R Z2080 u102 102) u112 112)⟩,⟨(R Z2908 u88 88),Z6662,(R Z2908 u88 88),(R Z2908 u88 88)⟩⟩,⟨⟨(R Z484 u26 26),(R (R Z4126 u22 22) u86 86),Z7396,(R Z484 u26 26)⟩,⟨(R u90 Z1331 90),(R Z5235 u84 84),(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨Z2295,Z6120,Z2295,Z2295⟩,⟨(R u124 (R u108 Z3116 108) 124),Z6766,(R u124 (R u108 Z3116 108) 124),(R u124 (R u108 Z3116 108) 124)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4550 u96 96),Z7609,(R u79 Z648 79)⟩,⟨(R (R Z1525 u22 22) u26 26),(R (R (R Z5389 u22 22) u86 86) u102 102),(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨(R u49 Z2514 49),Z6262,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3261 127),Z6883,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3595,(R Z7088 u88 88),(R u65 Z128 65)⟩,⟨(R (R Z885 u22 22) u26 26),(R (R (R Z4921 u22 22) u84 84) u86 86),(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,⟨(R u34 Z1941 34),Z5823,(R u34 Z1941 34),(R u34 Z1941 34)⟩,⟨(R Z2778 u22 22),Z6484,(R Z2778 u22 22),(R Z2778 u22 22)⟩⟩,⟨⟨(R u79 Z341 79),Z3828,Z7240,(R u79 Z341 79)⟩,⟨(R Z1176 u88 88),(R (R Z5083 u22 22) u86 86),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2122,Z6027,Z2122,Z2122⟩,⟨(R u113 Z2955 113),Z6700,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u15 Z513 15),(R Z4224 u84 84),Z7487,(R u15 Z513 15)⟩,⟨Z1375,(R (R Z5282 u84 84) u102 102),Z1375,Z1375⟩,⟨Z2345,Z6155,Z2345,Z2345⟩,⟨Z3175,(R Z6795 u88 88),Z3175,Z3175⟩⟩,⟨⟨Z697,(R Z4658 u112 112),Z7664,Z697⟩,⟨Z1623,(R Z5434 u102 102),Z1623,Z1623⟩,⟨(R u113 Z2537 113),(R Z6296 u88 88),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3325,(R Z6918 u88 88),Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3432,Z6990,(R u1 Z12 1)⟩,⟨(R u15 Z727 15),(R Z4757 u96 96),Z7792,(R u15 Z727 15)⟩,⟨Z1809,(R Z5634 u112 112),Z1809,Z1809⟩,⟨(R u113 Z2576 113),(R Z6360 u88 88),(R u113 Z2576 113),(R u113 Z2576 113)⟩⟩,⟨⟨(R (R Z192 u84 84) u100 100),Z3661,Z7150,(R (R Z192 u84 84) u100 100)⟩,⟨Z969,(R Z4957 u102 102),Z969,Z969⟩,⟨Z2027,Z5895,Z2027,Z2027⟩,⟨(R u127 Z2846 127),Z6592,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z397,(R Z3906 u84 84),Z7292,Z397⟩,⟨(R Z1256 u26 26),Z5173,(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R u108 Z2166 108),Z6070,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u124 (R u90 Z3007 90) 124),Z6728,(R u124 (R u90 Z3007 90) 124),(R u124 (R u90 Z3007 90) 124)⟩⟩,⟨⟨(R Z588 u44 44),(R (R Z4282 u22 22) u86 86),(R Z7519 u88 88),(R Z588 u44 44)⟩,⟨(R u124 (R u90 Z1436 90) 124),(R (R Z5340 u22 22) u86 86),(R u124 (R u90 Z1436 90) 124),(R u124 (R u90 Z1436 90) 124)⟩,⟨Z2366,Z6198,Z2366,Z2366⟩,⟨Z3222,Z6826,Z3222,Z3222⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3495,Z7036,(R u65 Z34 65)⟩,⟨(R u79 Z752 79),(R (R Z4798 u22 22) u86 86),Z7852,(R u79 Z752 79)⟩,⟨Z1874,(R (R Z5722 u96 96) u102 102),Z1874,Z1874⟩,⟨Z2647,Z6402,Z2647,Z2647⟩⟩,⟨⟨(R u65 Z239 65),Z3719,Z7177,(R u65 Z239 65)⟩,⟨Z986,Z5035,Z986,Z986⟩,⟨(R u36 Z2043 36),Z5964,(R u36 Z2043 36),(R u36 Z2043 36)⟩,⟨Z2883,Z6627,Z2883,Z2883⟩⟩,⟨⟨(R u65 Z446 65),(R Z4056 u84 84),Z7340,(R u65 Z446 65)⟩,⟨(R u90 Z1319 90),(R (R (R Z5200 u22 22) u84 84) u86 86),(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨(R u108 Z2219 108),Z6099,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u127 Z3063 127),Z6747,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u108 Z611 108),Z4348,(R Z7554 u88 88),(R u108 Z611 108)⟩,⟨Z1491,(R (R (R Z5366 u22 22) u86 86) u96 96),Z1491,Z1491⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6227,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3249 127),Z6861,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3553,Z7069,(R u65 Z67 65)⟩,⟨(R u79 Z785 79),Z4886,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u34 Z1925 34),(R Z5801 u102 102),(R u34 Z1925 34),(R u34 Z1925 34)⟩,⟨(R u113 Z2738 113),Z6448,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z3765,(R Z7213 u88 88),(R (R Z297 u86 86) u102 102)⟩,⟨(R Z1074 u86 86),(R (R Z5064 u84 84) u102 102),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2084,Z6006,Z2084,Z2084⟩,⟨Z2912,Z6667,Z2912,Z2912⟩⟩,⟨⟨(R u90 Z491 90),Z4169,(R Z7403 u88 88),(R u90 Z491 90)⟩,⟨(R u90 Z1335 90),(R Z5246 u84 84),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨Z2319,Z6128,Z2319,Z2319⟩,⟨(R u63 Z3127 63),Z6777,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4600 u102 102),Z7622,(R u79 Z659 79)⟩,⟨(R u90 Z1545 90),(R (R Z5397 u22 22) u86 86),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u113 Z2525 113),Z6270,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3268 63),Z6888,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨Z141,Z3613,(R Z7093 u88 88),Z141⟩,⟨(R (R Z889 u22 22) u26 26),(R (R Z4926 u84 84) u96 96),(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨Z1948,Z5838,Z1948,Z1948⟩,⟨(R Z2800 u102 102),Z6510,(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨Z349,Z3832,Z7259,Z349⟩,⟨Z1181,(R Z5091 u96 96),Z1181,Z1181⟩,⟨Z2133,Z6034,Z2133,Z2133⟩,⟨Z2965,Z6707,Z2965,Z2965⟩⟩,⟨⟨(R u15 Z531 15),(R Z4236 u84 84),(R Z7498 u88 88),(R u15 Z531 15)⟩,⟨Z1383,(R (R Z5294 u84 84) u112 112),Z1383,Z1383⟩,⟨Z2350,Z6160,Z2350,Z2350⟩,⟨Z3196,(R Z6802 u88 88),Z3196,Z3196⟩⟩,⟨⟨Z706,(R Z4678 u112 112),Z7674,Z706⟩,⟨Z1629,(R Z5443 u96 96),Z1629,Z1629⟩,⟨Z2541,Z6316,Z2541,Z2541⟩,⟨Z3352,(R Z6947 u88 88),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3452,Z7012,(R u65 Z21 65)⟩,⟨(R u15 Z735 15),(R Z4771 u84 84),Z7800,(R u15 Z735 15)⟩,⟨(R Z1815 u100 100),(R (R Z5659 u96 96) u112 112),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u49 Z2598 49),(R Z6372 u88 88),(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R u1 Z201 1),Z3680,Z7156,(R u1 Z201 1)⟩,⟨Z974,(R Z5006 u96 96),Z974,Z974⟩,⟨(R u36 Z2031 36),Z5931,(R u36 Z2031 36),(R u36 Z2031 36)⟩,⟨(R u127 Z2852 127),Z6600,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R Z403 u88 88),(R (R Z3986 u22 22) u86 86),(R Z7307 u88 88),(R Z403 u88 88)⟩,⟨(R u90 Z1262 90),Z5178,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R u108 Z2174 108),Z6079,(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨(R u90 Z3011 90),Z6732,(R u90 Z3011 90),(R u90 Z3011 90)⟩⟩,⟨⟨Z593,(R (R Z4292 u22 22) u86 86),(R Z7536 u88 88),Z593⟩,⟨Z1464,(R (R Z5346 u22 22) u86 86),Z1464,Z1464⟩,⟨Z2380,Z6203,Z2380,Z2380⟩,⟨Z3226,Z6831,Z3226,Z3226⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3505,Z7041,(R u1 Z38 1)⟩,⟨(R u79 Z757 79),Z4848,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1885,(R Z5737 u96 96),Z1885,Z1885⟩,⟨(R Z2669 u60 60),Z6420,(R Z2669 u60 60),(R Z2669 u60 60)⟩⟩,⟨⟨Z258,Z3737,Z7186,Z258⟩,⟨Z990,Z5041,Z990,Z990⟩,⟨(R u36 Z2047 36),(R Z5976 u88 88),(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨Z2888,Z6640,Z2888,Z2888⟩⟩,⟨⟨(R u65 Z452 65),Z4072,Z7367,(R u65 Z452 65)⟩,⟨(R u90 Z1323 90),(R (R (R (R Z5204 u22 22) u84 84) u86 86) u112 112),(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨Z2229,Z6104,Z2229,Z2229⟩,⟨(R u124 Z3106 124),Z6753,(R u124 Z3106 124),(R u124 Z3106 124)⟩⟩,⟨⟨(R u15 Z620 15),(R Z4456 u112 112),(R Z7563 u88 88),(R u15 Z620 15)⟩,⟨Z1496,(R (R (R Z5370 u22 22) u86 86) u96 96),Z1496,Z1496⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6232,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3253 127),Z6868,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3561,Z7076,(R u1 Z100 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4898 u112 112),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u34 Z1931 34),(R Z5806 u102 102),(R u34 Z1931 34),(R u34 Z1931 34)⟩,⟨(R u113 Z2745 113),Z6462,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u15 Z308 15),Z3774,Z7227,(R u15 Z308 15)⟩,⟨Z1141,(R (R Z5073 u22 22) u86 86),Z1141,Z1141⟩,⟨(R Z2104 u33 33),Z6016,(R Z2104 u33 33),(R Z2104 u33 33)⟩,⟨(R u49 Z2930 49),Z6672,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z498,(R (R (R Z4192 u22 22) u84 84) u86 86),Z7412,Z498⟩,⟨(R u90 Z1339 90),(R (R (R Z5259 u84 84) u96 96) u102 102),(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨Z2329,Z6138,Z2329,Z2329⟩,⟨(R u127 Z3152 127),Z6784,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z677,(R Z4618 u102 102),Z7632,Z677⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R (R Z5404 u22 22) u86 86) u112 112),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2529 113),Z6282,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 (R u124 Z3291 124) 127),Z6898,(R u127 (R u124 Z3291 124) 127),(R u127 (R u124 Z3291 124) 127)⟩⟩⟩,⟨⟨⟨(R u36 Z157 36),Z3617,Z7100,(R u36 Z157 36)⟩,⟨Z934,(R Z4936 u84 84),Z934,Z934⟩,⟨Z2002,(R Z5847 u112 112),Z2002,Z2002⟩,⟨(R (R Z2804 u86 86) u102 102),Z6530,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨Z369,Z3848,Z7268,Z369⟩,⟨Z1190,(R Z5134 u112 112),Z1190,Z1190⟩,⟨(R u34 Z2141 34),Z6040,(R u34 Z2141 34),(R u34 Z2141 34)⟩,⟨(R (R Z2989 u26 26) u60 60),Z6712,(R (R Z2989 u26 26) u60 60),(R (R Z2989 u26 26) u60 60)⟩⟩,⟨⟨(R u79 Z545 79),(R Z4250 u84 84),(R Z7504 u88 88),(R u79 Z545 79)⟩,⟨Z1392,(R (R Z5309 u84 84) u112 112),Z1392,Z1392⟩,⟨Z2354,Z6166,Z2354,Z2354⟩,⟨Z3208,Z6807,Z3208,Z3208⟩⟩,⟨⟨Z711,(R Z4696 u112 112),Z7685,Z711⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5457 u96 96),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2545 49),Z6334,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3376,(R Z6952 u88 88),Z3376,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3460,Z7018,(R u65 Z25 65)⟩,⟨(R u79 Z744 79),(R (R Z4780 u84 84) u112 112),Z7813,(R u79 Z744 79)⟩,⟨(R u36 (R u34 Z1822 34) 36),(R Z5694 u112 112),(R u36 (R u34 Z1822 34) 36),(R u36 (R u34 Z1822 34) 36)⟩,⟨(R u113 Z2623 113),(R Z6386 u88 88),(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3686,Z7167,(R u65 Z221 65)⟩,⟨Z978,(R Z5011 u96 96),Z978,Z978⟩,⟨(R u36 Z2035 36),Z5951,(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨Z2871,Z6616,Z2871,Z2871⟩⟩,⟨⟨(R u1 Z414 1),(R Z4016 u102 102),(R Z7313 u88 88),(R u1 Z414 1)⟩,⟨(R u90 Z1268 90),Z5186,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R Z2187 u98 98),Z6088,(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨(R u127 (R u124 Z3045 124) 127),Z6737,(R u127 (R u124 Z3045 124) 127),(R u127 (R u124 Z3045 124) 127)⟩⟩,⟨⟨(R u108 Z600 108),(R (R (R Z4300 u22 22) u86 86) u112 112),(R Z7543 u88 88),(R u108 Z600 108)⟩,⟨Z1471,(R (R (R Z5352 u22 22) u86 86) u96 96),Z1471,Z1471⟩,⟨(R (R Z2396 u102 102) u112 112),Z6210,(R (R Z2396 u102 102) u112 112),(R (R Z2396 u102 102) u112 112)⟩,⟨(R u63 Z3232 63),Z6836,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z3522,Z7049,(R u34 (R u1 Z42 1) 34)⟩,⟨(R u15 Z761 15),(R Z4870 u102 102),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1897 u33 33),(R Z5789 u102 102),(R Z1897 u33 33),(R Z1897 u33 33)⟩,⟨Z2700,Z6428,Z2700,Z2700⟩⟩,⟨⟨(R Z271 u22 22),Z3756,Z7201,(R Z271 u22 22)⟩,⟨(R Z1044 u22 22),Z5050,(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2066,Z5986,Z2066,Z2066⟩,⟨Z2899,Z6652,Z2899,Z2899⟩⟩,⟨⟨(R Z480 u26 26),Z4098,Z7381,(R Z480 u26 26)⟩,⟨(R u90 Z1327 90),(R (R Z5211 u84 84) u96 96),(R u90 Z1327 90),(R u90 Z1327 90)⟩,⟨(R u108 Z2272 108),Z6112,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u124 (R u108 Z3111 108) 124),Z6761,(R u124 (R u108 Z3111 108) 124),(R u124 (R u108 Z3111 108) 124)⟩⟩,⟨⟨(R u15 Z634 15),Z4504,Z7585,(R u15 Z634 15)⟩,⟨Z1503,(R (R (R Z5384 u22 22) u86 86) u102 102),Z1503,Z1503⟩,⟨Z2478,Z6246,Z2478,Z2478⟩,⟨(R u127 Z3257 127),Z6879,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3582,(R Z7082 u88 88),(R u65 Z117 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4912 u102 102),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u34 Z1935 34),(R (R Z5813 u102 102) u112 112),(R u34 Z1935 34),(R u34 Z1935 34)⟩,⟨Z2774,Z6478,Z2774,Z2774⟩⟩,⟨⟨(R u79 Z331 79),Z3814,Z7232,(R u79 Z331 79)⟩,⟨Z1167,(R (R (R Z5079 u22 22) u86 86) u102 102),Z1167,Z1167⟩,⟨(R Z2109 u33 33),Z6022,(R Z2109 u33 33),(R Z2109 u33 33)⟩,⟨(R u113 Z2946 113),Z6695,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u90 Z504 90),(R Z4208 u84 84),Z7458,(R u90 Z504 90)⟩,⟨Z1364,(R (R Z5267 u84 84) u96 96),Z1364,Z1364⟩,⟨Z2340,Z6146,Z2340,Z2340⟩,⟨(R u127 Z3163 127),Z6791,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z690,(R Z4634 u112 112),Z7654,Z690⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R (R Z5412 u22 22) u86 86) u112 112),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2533 113),Z6288,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3319,Z6905,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3632,Z7106,(R u36 Z161 36)⟩,⟨Z941,(R (R (R Z4941 u22 22) u86 86) u96 96),Z941,Z941⟩,⟨Z2009,Z5856,Z2009,Z2009⟩,⟨(R u63 Z2815 63),Z6576,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z377,Z3866,Z7277,Z377⟩,⟨Z1200,(R Z5147 u96 96),Z1200,Z1200⟩,⟨(R u34 Z2145 34),Z6050,(R u34 Z2145 34),(R u34 Z2145 34)⟩,⟨(R u124 Z2994 124),(R Z6717 u88 88),(R u124 Z2994 124),(R u124 Z2994 124)⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4262 u22 22) u86 86),(R Z7509 u88 88),(R u79 Z556 79)⟩,⟨Z1400,(R (R (R Z5318 u22 22) u86 86) u102 102),Z1400,Z1400⟩,⟨Z2358,Z6174,Z2358,Z2358⟩,⟨Z3213,Z6812,Z3213,Z3213⟩⟩,⟨⟨Z716,(R Z4712 u112 112),Z7709,Z716⟩,⟨(R u36 (R u34 Z1725 34) 36),Z5493,(R u36 (R u34 Z1725 34) 36),(R u36 (R u34 Z1725 34) 36)⟩,⟨(R u49 (R u34 Z2549 34) 49),Z6342,(R u49 (R u34 Z2549 34) 49),(R u49 (R u34 Z2549 34) 49)⟩,⟨Z3395,Z6970,Z3395,Z3395⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3417,Z6984,(R u1 Z6 1)⟩,⟨Z721,(R (R Z4735 u22 22) u86 86),Z7731,Z721⟩,⟨(R u36 Z1773 36),(R Z5601 u96 96),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R u113 Z2571 113),(R Z6354 u88 88),(R u113 Z2571 113),(R u113 Z2571 113)⟩⟩,⟨⟨(R Z189 u100 100),Z3652,Z7144,(R Z189 u100 100)⟩,⟨(R Z965 u84 84),(R (R (R Z4948 u22 22) u86 86) u112 112),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z2022,Z5879,Z2022,Z2022⟩,⟨(R u127 Z2837 127),Z6588,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z390,Z3880,Z7289,Z390⟩,⟨Z1235,(R (R Z5161 u102 102) u112 112),Z1235,Z1235⟩,⟨(R u34 Z2156 34),Z6066,(R u34 Z2156 34),(R u34 Z2156 34)⟩,⟨(R u124 Z3003 124),Z6724,(R u124 Z3003 124),(R u124 Z3003 124)⟩⟩,⟨⟨Z576,(R (R (R Z4272 u22 22) u86 86) u96 96),(R Z7515 u88 88),Z576⟩,⟨(R u90 Z1423 90),(R (R (R Z5323 u22 22) u86 86) u112 112),(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨Z2363,Z6184,Z2363,Z2363⟩,⟨Z3219,Z6820,Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3489,Z7032,(R u65 Z30 65)⟩,⟨(R u79 Z749 79),(R (R Z4792 u22 22) u86 86),Z7831,(R u79 Z749 79)⟩,⟨(R (R u36 Z1843 36) u44 44),(R (R Z5719 u96 96) u102 102),(R (R u36 Z1843 36) u44 44),(R (R u36 Z1843 36) u44 44)⟩,⟨(R u113 Z2635 113),(R Z6396 u88 88),(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3706,Z7172,(R u65 Z233 65)⟩,⟨Z983,(R Z5028 u102 102),Z983,Z983⟩,⟨Z2040,Z5960,Z2040,Z2040⟩,⟨Z2878,Z6623,Z2878,Z2878⟩⟩,⟨⟨(R u65 Z437 65),(R Z4036 u112 112),Z7331,(R u65 Z437 65)⟩,⟨(R u90 Z1316 90),(R (R (R Z5196 u22 22) u84 84) u86 86),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R Z2214 u44 44),Z6095,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3057 127),Z6744,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u108 Z607 108),Z4320,(R Z7550 u88 88),(R u108 Z607 108)⟩,⟨Z1481,(R (R Z5362 u22 22) u86 86),Z1481,Z1481⟩,⟨Z2401,Z6222,Z2401,Z2401⟩,⟨(R u63 Z3241 63),Z6854,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3546,Z7062,(R u65 Z63 65)⟩,⟨(R u15 Z766 15),Z4877,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z1920 u102 102),(R Z5796 u102 102),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u113 Z2731 113),Z6442,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R Z294 u86 86),Z3762,(R Z7208 u88 88),(R Z294 u86 86)⟩,⟨(R Z1070 u86 86),(R Z5060 u84 84),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R (R Z2081 u100 100) u112 112),Z6000,(R (R Z2081 u100 100) u112 112),(R (R Z2081 u100 100) u112 112)⟩,⟨(R Z2909 u88 88),Z6663,(R Z2909 u88 88),(R Z2909 u88 88)⟩⟩,⟨⟨(R Z485 u26 26),(R (R Z4128 u22 22) u86 86),(R Z7398 u88 88),(R Z485 u26 26)⟩,⟨(R u90 Z1332 90),(R (R Z5236 u84 84) u96 96),(R u90 Z1332 90),(R u90 Z1332 90)⟩,⟨Z2300,Z6122,Z2300,Z2300⟩,⟨(R u124 (R u108 Z3117 108) 124),Z6767,(R u124 (R u108 Z3117 108) 124),(R u124 (R u108 Z3117 108) 124)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4590 u102 102),Z7611,(R u79 Z656 79)⟩,⟨(R u90 Z1532 90),(R (R Z5390 u22 22) u86 86),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u49 Z2515 49),Z6264,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3263 127),Z6884,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3596,(R Z7089 u88 88),(R u65 Z129 65)⟩,⟨(R (R Z886 u22 22) u26 26),(R Z4922 u84 84),(R (R Z886 u22 22) u26 26),(R (R Z886 u22 22) u26 26)⟩,⟨(R u34 Z1942 34),(R Z5824 u112 112),(R u34 Z1942 34),(R u34 Z1942 34)⟩,⟨(R Z2779 u22 22),Z6486,(R Z2779 u22 22),(R Z2779 u22 22)⟩⟩,⟨⟨(R u79 Z343 79),Z3829,Z7241,(R u79 Z343 79)⟩,⟨(R Z1177 u88 88),(R (R (R Z5084 u22 22) u86 86) u112 112),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2125,Z6028,Z2125,Z2125⟩,⟨(R u113 Z2956 113),Z6703,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u15 Z517 15),(R Z4226 u84 84),(R Z7490 u88 88),(R u15 Z517 15)⟩,⟨Z1376,(R (R Z5284 u84 84) u102 102),Z1376,Z1376⟩,⟨Z2347,Z6156,Z2347,Z2347⟩,⟨Z3177,(R Z6797 u88 88),Z3177,Z3177⟩⟩,⟨⟨Z702,(R Z4660 u112 112),Z7665,Z702⟩,⟨Z1624,Z5436,Z1624,Z1624⟩,⟨(R u113 Z2538 113),Z6298,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3326,Z6921,Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z3434,Z7002,(R (R u1 Z18 1) u33 33)⟩,⟨(R u15 Z730 15),(R Z4759 u102 102),Z7794,(R u15 Z730 15)⟩,⟨(R Z1812 u100 100),Z5637,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R Z2593 u98 98),(R Z6366 u88 88),(R Z2593 u98 98),(R Z2593 u98 98)⟩⟩,⟨⟨(R (R Z193 u84 84) u100 100),Z3665,Z7151,(R (R Z193 u84 84) u100 100)⟩,⟨Z971,Z4979,Z971,Z971⟩,⟨Z2028,Z5903,Z2028,Z2028⟩,⟨(R u127 Z2847 127),Z6595,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R Z400 u88 88),Z3976,(R Z7293 u88 88),(R Z400 u88 88)⟩,⟨(R Z1257 u26 26),(R Z5174 u112 112),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨Z2168,Z6072,Z2168,Z2168⟩,⟨Z3008,Z6729,Z3008,Z3008⟩⟩,⟨⟨(R Z589 u44 44),(R (R Z4286 u22 22) u86 86),(R Z7521 u88 88),(R Z589 u44 44)⟩,⟨Z1447,(R (R (R Z5341 u22 22) u86 86) u96 96),Z1447,Z1447⟩,⟨Z2367,Z6199,Z2367,Z2367⟩,⟨Z3223,Z6827,Z3223,Z3223⟩⟩⟩,⟨⟨⟨Z35,Z3496,Z7037,Z35⟩,⟨(R u79 Z753 79),(R Z4809 u112 112),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1875,(R (R Z5724 u96 96) u102 102),Z1875,Z1875⟩,⟨Z2654,Z6406,Z2654,Z2654⟩⟩,⟨⟨Z247,Z3721,Z7180,Z247⟩,⟨Z987,Z5037,Z987,Z987⟩,⟨Z2044,Z5966,Z2044,Z2044⟩,⟨Z2884,Z6628,Z2884,Z2884⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4058 u22 22) u86 86),Z7341,(R u65 Z447 65)⟩,⟨(R u90 Z1320 90),(R (R (R Z5201 u22 22) u84 84) u86 86),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨(R u108 Z2223 108),Z6100,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u124 Z3099 124),Z6748,(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨Z612,(R Z4356 u112 112),(R Z7556 u88 88),Z612⟩,⟨Z1493,(R (R (R Z5367 u22 22) u86 86) u96 96),Z1493,Z1493⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6228,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3250 127),Z6862,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3557,Z7073,(R u65 Z69 65)⟩,⟨(R u79 Z786 79),Z4888,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1927,(R Z5802 u102 102),Z1927,Z1927⟩,⟨(R u113 Z2739 113),Z6450,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z3769,(R Z7214 u88 88),(R (R Z298 u86 86) u102 102)⟩,⟨Z1075,(R (R Z5069 u84 84) u112 112),Z1075,Z1075⟩,⟨Z2086,Z6007,Z2086,Z2086⟩,⟨(R u49 Z2920 49),Z6668,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u90 Z495 90),Z4180,(R Z7404 u88 88),(R u90 Z495 90)⟩,⟨(R u90 Z1336 90),(R (R Z5247 u84 84) u96 96),(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨Z2326,Z6134,Z2326,Z2326⟩,⟨(R u63 Z3128 63),Z6778,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4606 u102 102) u112 112),Z7629,(R u79 Z660 79)⟩,⟨(R (R Z1550 u86 86) u96 96),(R (R (R Z5399 u22 22) u86 86) u112 112),(R (R Z1550 u86 86) u96 96),(R (R Z1550 u86 86) u96 96)⟩,⟨(R u113 Z2526 113),Z6278,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3272 63),Z6893,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u36 Z148 36),Z3614,(R Z7094 u88 88),(R u36 Z148 36)⟩,⟨(R (R Z913 u84 84) u86 86),(R Z4929 u84 84),(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨Z1977,(R Z5839 u112 112),Z1977,Z1977⟩,⟨(R Z2801 u86 86),Z6518,(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨Z353,Z3842,Z7262,Z353⟩,⟨Z1187,Z5099,Z1187,Z1187⟩,⟨Z2134,Z6035,Z2134,Z2134⟩,⟨(R Z2986 u60 60),Z6708,(R Z2986 u60 60),(R Z2986 u60 60)⟩⟩,⟨⟨(R u79 Z539 79),(R (R Z4240 u84 84) u112 112),(R Z7500 u88 88),(R u79 Z539 79)⟩,⟨Z1388,(R Z5295 u84 84),Z1388,Z1388⟩,⟨Z2351,Z6162,Z2351,Z2351⟩,⟨Z3197,(R Z6803 u88 88),Z3197,Z3197⟩⟩,⟨⟨Z707,(R Z4680 u112 112),Z7675,Z707⟩,⟨Z1630,Z5447,Z1630,Z1630⟩,⟨(R u49 Z2542 49),Z6322,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3357,(R Z6948 u88 88),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3455,Z7013,(R u65 Z22 65)⟩,⟨(R u15 Z741 15),(R (R Z4773 u84 84) u96 96),Z7801,(R u15 Z741 15)⟩,⟨Z1817,(R Z5677 u102 102),Z1817,Z1817⟩,⟨(R u49 Z2610 49),(R Z6374 u88 88),(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3682,Z7157,(R u1 Z206 1)⟩,⟨Z975,(R Z5007 u96 96),Z975,Z975⟩,⟨Z2032,Z5939,Z2032,Z2032⟩,⟨Z2855,Z6604,Z2855,Z2855⟩⟩,⟨⟨(R Z404 u88 88),(R (R Z3988 u22 22) u86 86),(R Z7308 u88 88),(R Z404 u88 88)⟩,⟨(R u90 Z1264 90),(R Z5179 u112 112),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R u108 Z2175 108),Z6080,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z3018,Z6733,Z3018,Z3018⟩⟩,⟨⟨Z594,(R (R Z4294 u22 22) u86 86),(R Z7537 u88 88),Z594⟩,⟨Z1465,(R (R Z5347 u22 22) u86 86),Z1465,Z1465⟩,⟨Z2384,Z6204,Z2384,Z2384⟩,⟨Z3227,Z6832,Z3227,Z3227⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),Z3510,Z7044,(R u34 (R u1 Z39 1) 34)⟩,⟨Z758,(R (R Z4855 u96 96) u112 112),Z758,Z758⟩,⟨(R Z1892 u33 33),(R (R Z5747 u96 96) u112 112),(R Z1892 u33 33),(R Z1892 u33 33)⟩,⟨(R u124 Z2678 124),Z6422,(R u124 Z2678 124),(R u124 Z2678 124)⟩⟩,⟨⟨Z262,Z3739,Z7187,Z262⟩,⟨Z995,Z5042,Z995,Z995⟩,⟨(R u36 Z2048 36),Z5978,(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨Z2891,Z6644,Z2891,Z2891⟩⟩,⟨⟨Z455,(R Z4086 u102 102),Z7374,Z455⟩,⟨(R u90 Z1324 90),(R (R (R Z5205 u22 22) u84 84) u86 86),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2230,Z6106,Z2230,Z2230⟩,⟨(R u124 (R u108 Z3107 108) 124),Z6755,(R u124 (R u108 Z3107 108) 124),(R u124 (R u108 Z3107 108) 124)⟩⟩,⟨⟨(R u15 Z621 15),Z4460,(R Z7564 u88 88),(R u15 Z621 15)⟩,⟨Z1497,(R (R (R Z5372 u22 22) u86 86) u96 96),Z1497,Z1497⟩,⟨(R Z2475 u44 44),Z6234,(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨(R u127 Z3254 127),Z6870,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3572,Z7078,(R u1 Z104 1)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4902,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1932,(R (R Z5807 u102 102) u112 112),Z1932,Z1932⟩,⟨Z2753,Z6466,Z2753,Z2753⟩⟩,⟨⟨(R u15 Z309 15),Z3794,Z7229,(R u15 Z309 15)⟩,⟨Z1142,(R (R Z5075 u22 22) u86 86),Z1142,Z1142⟩,⟨(R Z2105 u33 33),Z6018,(R Z2105 u33 33),(R Z2105 u33 33)⟩,⟨(R u49 Z2932 49),Z6691,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u90 Z499 90),(R Z4194 u84 84),Z7422,(R u90 Z499 90)⟩,⟨(R u90 Z1340 90),(R (R Z5261 u84 84) u96 96),(R u90 Z1340 90),(R u90 Z1340 90)⟩,⟨Z2330,Z6140,Z2330,Z2330⟩,⟨(R u127 Z3153 127),Z6785,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z679,(R Z4620 u102 102),Z7634,Z679⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5405 u22 22) u86 86),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2530 113),Z6283,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3292 127),Z6899,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨Z158,Z3618,Z7101,Z158⟩,⟨Z935,(R (R Z4937 u22 22) u86 86),Z935,Z935⟩,⟨Z2004,(R Z5849 u112 112),Z2004,Z2004⟩,⟨(R (R Z2805 u86 86) u102 102),Z6532,(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩⟩,⟨⟨Z372,Z3849,Z7269,Z372⟩,⟨Z1191,(R (R Z5139 u96 96) u102 102),Z1191,Z1191⟩,⟨Z2142,Z6042,Z2142,Z2142⟩,⟨(R Z2990 u26 26),Z6713,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4252 u84 84),(R Z7505 u88 88),(R u79 Z550 79)⟩,⟨Z1393,(R (R Z5314 u22 22) u86 86),Z1393,Z1393⟩,⟨Z2355,Z6167,Z2355,Z2355⟩,⟨Z3209,Z6809,Z3209,Z3209⟩⟩,⟨⟨Z712,Z4700,Z7702,Z712⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5460 u96 96) u112 112),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2546 49),Z6336,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3378,(R Z6955 u88 88),Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3462,Z7019,(R u65 Z26 65)⟩,⟨(R u79 Z745 79),(R Z4781 u84 84),Z7815,(R u79 Z745 79)⟩,⟨(R u36 Z1828 36),(R Z5702 u112 112),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u113 Z2624 113),(R Z6388 u88 88),(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3697,Z7168,(R u65 Z225 65)⟩,⟨Z979,(R Z5022 u102 102),Z979,Z979⟩,⟨(R u36 Z2036 36),Z5954,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨Z2872,Z6617,Z2872,Z2872⟩⟩,⟨⟨(R u1 Z415 1),Z4018,(R Z7317 u88 88),(R u1 Z415 1)⟩,⟨Z1273,(R Z5189 u112 112),Z1273,Z1273⟩,⟨Z2189,Z6090,Z2189,Z2189⟩,⟨(R u127 (R u124 Z3049 124) 127),Z6739,(R u127 (R u124 Z3049 124) 127),(R u127 (R u124 Z3049 124) 127)⟩⟩,⟨⟨Z602,(R (R Z4302 u22 22) u86 86),(R Z7544 u88 88),Z602⟩,⟨Z1473,(R (R (R Z5354 u22 22) u86 86) u102 102),Z1473,Z1473⟩,⟨(R Z2397 u112 112),Z6211,(R Z2397 u112 112),(R Z2397 u112 112)⟩,⟨(R u63 Z3233 63),Z6837,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3524,Z7050,(R u1 Z43 1)⟩,⟨(R u15 Z762 15),(R Z4871 u102 102),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1911,(R Z5790 u102 102),Z1911,Z1911⟩,⟨(R u49 Z2706 49),Z6434,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R Z272 u22 22),Z3758,(R Z7202 u88 88),(R Z272 u22 22)⟩,⟨(R Z1046 u22 22),(R Z5051 u112 112),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R (R (R Z2077 u100 100) u102 102) u112 112),Z5988,(R (R (R Z2077 u100 100) u102 102) u112 112),(R (R (R Z2077 u100 100) u102 102) u112 112)⟩,⟨Z2902,Z6658,Z2902,Z2902⟩⟩,⟨⟨Z481,Z4100,Z7382,Z481⟩,⟨(R u90 Z1328 90),(R (R Z5213 u84 84) u102 102),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R u124 (R u108 Z2278 108) 124),(R Z6114 u88 88),(R u124 (R u108 Z2278 108) 124),(R u124 (R u108 Z2278 108) 124)⟩,⟨(R u124 (R u108 Z3113 108) 124),Z6762,(R u124 (R u108 Z3113 108) 124),(R u124 (R u108 Z3113 108) 124)⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4538 u96 96) u112 112),Z7587,(R u79 Z645 79)⟩,⟨Z1504,(R (R (R Z5385 u22 22) u86 86) u102 102),Z1504,Z1504⟩,⟨(R Z2479 u44 44),Z6248,(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨(R u127 Z3258 127),Z6880,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3585,(R Z7083 u88 88),(R u65 Z118 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4916,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u34 Z1936 34),Z5817,(R u34 Z1936 34),(R u34 Z1936 34)⟩,⟨(R Z2775 u22 22),Z6479,(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨(R u79 Z334 79),Z3816,Z7235,(R u79 Z334 79)⟩,⟨Z1168,(R (R Z5080 u22 22) u86 86),Z1168,Z1168⟩,⟨Z2110,Z6023,Z2110,Z2110⟩,⟨(R u113 Z2947 113),Z6696,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u90 Z505 90),(R (R Z4210 u84 84) u96 96),Z7459,(R u90 Z505 90)⟩,⟨Z1366,(R (R Z5278 u84 84) u102 102),Z1366,Z1366⟩,⟨Z2342,Z6147,Z2342,Z2342⟩,⟨(R u127 Z3164 127),Z6792,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z691,(R Z4636 u112 112),Z7657,Z691⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R (R Z5414 u22 22) u86 86) u112 112),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2534 113),Z6290,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3320,Z6906,Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z162,Z3635,Z7112,Z162⟩,⟨Z960,(R (R (R Z4943 u22 22) u86 86) u102 102),Z960,Z960⟩,⟨Z2010,(R Z5857 u112 112),Z2010,Z2010⟩,⟨(R u63 Z2821 63),Z6578,(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨Z378,Z3868,Z7279,Z378⟩,⟨Z1201,(R Z5157 u102 102),Z1201,Z1201⟩,⟨Z2146,Z6052,Z2146,Z2146⟩,⟨(R u124 (R u90 Z2995 90) 124),Z6719,(R u124 (R u90 Z2995 90) 124),(R u124 (R u90 Z2995 90) 124)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4264 u22 22) u86 86),(R Z7510 u88 88),(R u79 Z557 79)⟩,⟨Z1402,(R (R Z5319 u22 22) u86 86),Z1402,Z1402⟩,⟨Z2359,Z6176,Z2359,Z2359⟩,⟨Z3214,Z6815,Z3214,Z3214⟩⟩,⟨⟨Z717,(R Z4718 u112 112),Z7710,Z717⟩,⟨(R u36 (R u34 Z1727 34) 36),(R Z5503 u112 112),(R u36 (R u34 Z1727 34) 36),(R u36 (R u34 Z1727 34) 36)⟩,⟨(R u49 Z2550 49),Z6344,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3397,Z6974,Z3397,Z3397⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36086 ok36086)
