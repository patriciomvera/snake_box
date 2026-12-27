import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1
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
private def s31193 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3318163) (lf 1044942872669356068) (lf 57349)) (node (lf 12953329821) (lf 1008885487810838544) (lf 12953329821) (lf 12953329821)) (node (lf 8781650092566125297862) (lf 954863182198439990) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16040943791) (lf 105014769352746) (lf 16040943791) (lf 16040943791))) (node (node (lf 5033271307) (lf 981874338628845584) (lf 936859778536783920) (lf 5033271307)) (node (lf 131403384971407) (lf 8265096187314162008080) (lf 131403384971407) (lf 131403384971407)) (node (lf 64327672045637) (lf 14362001484) (lf 64327672045637) (lf 64327672045637)) (node (lf 136905708339384) (lf 945864786217418822) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 720655664502898824) (lf 963877534318641198) (lf 8117477227315245695044) (lf 720655664502898824)) (node (lf 16711622839) (lf 131948912148504) (lf 16711622839) (lf 16711622839)) (node (lf 68725987057693) (lf 8855401042256591503444) (lf 68725987057693) (lf 68725987057693)) (node (lf 17249018081) (lf 891787500795248648) (lf 17249018081) (lf 17249018081))) (node (node (lf 12550643867) (lf 16644333688) (lf 12550643867) (lf 12550643867)) (node (lf 11953940565911115702338) (lf 8043600166933097791534) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 7047258149) (lf 1044940126306500620) (lf 7047258149) (lf 7047258149)) (node (lf 3506487) (lf 828743699055116308) (lf 3506487) (lf 3506487)))) (node (node (node (lf 1335435) (lf 3375473) (lf 882796790993616934) (lf 1335435)) (node (lf 1315106069256880132) (lf 7895990169053459496976) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 12396716473473078771788) (lf 116560715481146) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 1153054011731804368) (lf 111057050353712) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 15944059559941) (lf 100066497314840) (lf 7748569357542543196210) (lf 15944059559941)) (node (lf 11289920815357227327522) (lf 864776894657298456) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 5839151127) (lf 131955623329876) (lf 5839151127) (lf 5839151127)) (node (lf 16846119099) (lf 114356994695248) (lf 16846119099) (lf 16846119099))) (node (node (lf 10134659219) (lf 927848737836482614) (lf 1044949470544724048) (lf 10134659219)) (node (lf 94905178124558541550600218) (lf 95667980976156) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1135030266232520916) (lf 630578720997998600) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 3293449) (lf 7231871351402665394188) (lf 3293449) (lf 3293449))) (node (node (lf 85835946946058649289785356) (lf 1008919577168183374) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 127008023109831) (lf 8265006131814288850990) (lf 127008023109831) (lf 127008023109831)) (node (lf 16040911015) (lf 936853735786283028) (lf 16040911015) (lf 16040911015)) (node (lf 3522881) (lf 882786895388966932) (lf 3522881) (lf 3522881)))) (node (node (node (lf 9463472261) (lf 3416479) (lf 93466273480746) (lf 9463472261)) (node (lf 15637880999) (lf 8264979093723850162192) (lf 15637880999) (lf 15637880999)) (node (lf 102157552558725185994768402) (lf 117660629778496) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 13724936103172250681428) (lf 97864320278578) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 5301723147) (lf 119859854393368) (lf 8117477220718175928376) (lf 5301723147)) (node (lf 12349489300) (lf 1116988373152940056) (lf 12349489300) (lf 12349489300)) (node (lf 6510256153) (lf 138555109113976) (lf 6510256153) (lf 6510256153)) (node (lf 1007711) (lf 6789068426640514777096) (lf 1007711) (lf 1007711))) (node (node (lf 10182981046451145187332) (lf 981891933633462330) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 1423205656265465884) (lf 864776895462899740) (lf 1423205656265465884) (lf 1423205656265465884)) (node (lf 106390194929471084095471648) (lf 936823495659749384) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3473693) (lf 8560117989505461846028) (lf 3473693) (lf 3473693))) (node (node (lf 990878240020267148) (lf 1080981571400237142) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 129206509461643) (lf 1116988373153185838) (lf 129206509461643) (lf 129206509461643)) (node (lf 16175145189) (lf 6375833636) (lf 16175145189) (lf 16175145189)) (node (lf 3342667) (lf 990873289667346452) (lf 3342667) (lf 3342667)))) (node (node (node (lf 13355835527) (lf 878301992559493136) (lf 107756703416368) (lf 13355835527)) (node (lf 15772115115) (lf 119856431841296) (lf 15772115115) (lf 15772115115)) (node (lf 8929206034056095482002) (lf 8265096213702441074752) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577650871) (lf 127556167467068) (lf 16577650871) (lf 16577650871))) (node (node (lf 44533509398543) (lf 927831143905607708) (lf 990900775847247932) (lf 44533509398543)) (node (lf 100617327796375) (lf 1008911876090232856) (lf 100617327796375) (lf 100617327796375)) (node (lf 120410684874907) (lf 1135030259721961548) (lf 120410684874907) (lf 120410684874907)) (node (lf 2105473) (lf 882780298319101960) (lf 2105473) (lf 2105473))) (node (node (lf 14429642887) (lf 1116999922857476160) (lf 14429642887) (lf 14429642887)) (node (lf 106115624272032) (lf 981870486714155036) (lf 106115624272032) (lf 106115624272032)) (node (lf 1990885) (lf 76972189679628) (lf 1990885) (lf 1990885)) (node (lf 3309863) (lf 8117477196528920117260) (lf 3309863) (lf 3309863))) (node (node (lf 1237135) (lf 1117024659922944112) (lf 1237135) (lf 1237135)) (node (lf 51132458639373) (lf 9298239972726016966702) (lf 51132458639373) (lf 51132458639373)) (node (lf 2072811) (lf 7785406500) (lf 2072811) (lf 2072811)) (node (lf 3277139) (lf 936846584397053988) (lf 3277139) (lf 3277139))))) (node (node (node (node (lf 286739) (lf 3473761) (lf 990906273405468708) (lf 286739)) (node (lf 15101075617) (lf 6715317483540607893520) (lf 15101075617) (lf 15101075617)) (node (lf 8781650092016033906830) (lf 1116992771199696950) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8855513644349823500462) (lf 891817740988891178) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 11476770955) (lf 1080953530431176720) (lf 945870276460675120) (lf 11476770955)) (node (lf 1071961176664227982) (lf 9150548910053085855760) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 121510330785989) (lf 16643981388) (lf 121510330785989) (lf 121510330785989)) (node (lf 8389615723) (lf 108859436556358) (lf 8389615723) (lf 8389615723))) (node (node (lf 936836693155233928) (lf 1116988376039227438) (lf 8117504248913009967172) (lf 936836693155233928)) (node (lf 1581241) (lf 1008919572671741976) (lf 1581241) (lf 1581241)) (node (lf 68725718491165) (lf 8855446079352376918102) (lf 68725718491165) (lf 68725718491165)) (node (lf 17248821441) (lf 1044909888126124040) (lf 17248821441) (lf 17248821441))) (node (node (lf 12550627467) (lf 113262784528460) (lf 12550627467) (lf 12550627467)) (node (lf 97926681115943859833552900) (lf 102266258800686) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1908965) (lf 105013292859412) (lf 1908965) (lf 1908965)) (node (lf 3391803) (lf 945837291111579668) (lf 3391803) (lf 3391803)))) (node (node (node (lf 7158066364012550996100) (lf 3539313) (lf 7674728331454972461094) (lf 7158066364012550996100)) (node (lf 10846928735012479320070) (lf 6863008529720864587792) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 123709085573265) (lf 136351925076026) (lf 123709085573265) (lf 123709085573265)) (node (lf 8255332403) (lf 115455096930352) (lf 8255332403) (lf 8255332403))) (node (node (lf 9887797112474035109892) (lf 105564055535640) (lf 990893079265771576) (lf 9887797112474035109892)) (node (lf 12282388627) (lf 1080949679992307736) (lf 12282388627) (lf 12282388627)) (node (lf 1108007568553951430) (lf 123159664394326) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 68727329235005) (lf 115461539659858) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 12013723795) (lf 1116992774085738550) (lf 12013723795) (lf 12013723795)) (node (lf 855786745484361882) (lf 9150368772665060474908) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1135030266232471708) (lf 1004384089891045384) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 3375377) (lf 882782497342357516) (lf 3375377) (lf 3375377))) (node (node (lf 85837127663780156267462668) (lf 1117005970372755534) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1035941177349128326) (lf 11677564974) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 9076870068535266164902) (lf 990873288258060308) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3227973) (lf 7674728321559367811092) (lf 3227973) (lf 3227973)))) (node (node (node (lf 13221601413) (lf 3383707) (lf 8117504234619358806058) (lf 13221601413)) (node (lf 15570763942) (lf 864770298393133072) (lf 15570763942) (lf 15570763942)) (node (lf 120410953392339) (lf 136352327729216) (lf 120410953392339) (lf 120410953392339)) (node (lf 2023543) (lf 936853738202202168) (lf 2023543) (lf 2023543))) (node (node (lf 9731956871) (lf 131954482479128) (lf 8560226100085774745656) (lf 9731956871)) (node (lf 31339772796967) (lf 1080963973643681816) (lf 31339772796967) (lf 31339772796967)) (node (lf 1549291054145634328) (lf 1135020364117164108) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 2105583) (lf 8559955857719852957704) (lf 2105583) (lf 2105583))) (node (node (lf 10537312389) (lf 1116994973108994106) (lf 10537312389) (lf 10537312389)) (node (lf 516151) (lf 10469605404) (lf 516151) (lf 516151)) (node (lf 1013431976714698912) (lf 1044940126038065160) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3408159) (lf 936825693676208140) (lf 3408159) (lf 3408159))) (node (node (lf 778273) (lf 1008926176385433690) (lf 778273) (lf 778273)) (node (lf 1053955576127045770) (lf 9150512897748741242926) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1925227) (lf 108858027065380) (lf 1925227) (lf 1925227)) (node (lf 3457357) (lf 936839987327189028) (lf 3457357) (lf 3457357)))) (node (node (node (lf 7305658333200028598407) (lf 878304191582781456) (lf 120952453562416) (lf 7305658333200028598407)) (node (lf 1392780) (lf 138548129792016) (lf 1392780) (lf 1392780)) (node (lf 7852433491) (lf 8855401031261475225664) (lf 7852433491) (lf 7852433491)) (node (lf 8121147497) (lf 909834883244310596) (lf 8121147497) (lf 8121147497))) (node (node (lf 44533509398537) (lf 1008895937198424092) (lf 1044946171204288572) (lf 44533509398537)) (node (lf 9076653869361651925142) (lf 622616) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9224371956382669815962) (lf 7896161339924160348238) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8658067521) (lf 828737102253850632) (lf 8658067521) (lf 8658067521))) (node (node (lf 1677893641) (lf 1135014321366990912) (lf 1677893641) (lf 1677893641)) (node (lf 1153027620231119008) (lf 1134992876326453276) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1990887) (lf 882810539720867852) (lf 1990887) (lf 1990887)) (node (lf 3359023) (lf 8560226075896518934540) (lf 3359023) (lf 3359023))) (node (node (lf 1318945) (lf 1135043458626453624) (lf 1318945) (lf 1318945)) (node (lf 61028197556295) (lf 105565330604086) (lf 61028197556295) (lf 61028197556295)) (node (lf 138554573144292) (lf 860288695038050342) (lf 138554573144292) (lf 138554573144292)) (node (lf 3211609) (lf 990893079265738788) (lf 3211609) (lf 3211609))))) (node (node (node (node (lf 1204357) (lf 3162467) (lf 801731996492890150) (lf 1204357)) (node (lf 352291) (lf 8264843985735028801552) (lf 352291) (lf 352291)) (node (lf 44535523155985) (lf 9298239977124063477814) (lf 44535523155985) (lf 44535523155985)) (node (lf 13577380161132323209296) (lf 105015306240048) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 11476885643) (lf 1134986279256350736) (lf 115456506216496) (lf 11476885643)) (node (lf 62125695688721) (lf 9298140877041540218896) (lf 62125695688721) (lf 62125695688721)) (node (lf 120960574963908) (lf 119860592590926) (lf 120960574963908) (lf 120960574963908)) (node (lf 16980599027) (lf 1044946171204460618) (lf 16980599027) (lf 16980599027))) (node (node (lf 1812111379) (lf 837769597188259894) (lf 945863681672626244) (lf 1812111379)) (node (lf 33539064487979) (lf 1080981565829988376) (lf 33539064487979) (lf 33539064487979)) (node (lf 123709890977949) (lf 9298239994716249522262) (lf 123709890977949) (lf 123709890977949)) (node (lf 3219847) (lf 666609718449569804) (lf 3219847) (lf 3219847))) (node (node (lf 1286173) (lf 119859854393420) (lf 1286173) (lf 1286173)) (node (lf 1026937276495052932) (lf 8264979110216524578862) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7047274567) (lf 105013292957716) (lf 7047274567) (lf 7047274567)) (node (lf 3277117) (lf 7231952420594004721684) (lf 3277117) (lf 3277117)))) (node (node (node (lf 2483101701) (lf 3309941) (lf 936839989743452198) (lf 2483101701)) (node (lf 12282355879) (lf 7822239221555506102288) (lf 12282355879) (lf 12282355879)) (node (lf 123159329751184) (lf 1116994970222952506) (lf 123159329751184) (lf 123159329751184)) (node (lf 16846315731) (lf 127550328922160) (lf 16846315731) (lf 16846315731))) (node (node (lf 10537279629) (lf 5100560408) (lf 7748515317645549535288) (lf 10537279629)) (node (lf 16308920467) (lf 11677319192) (lf 16308920467) (lf 16308920467)) (node (lf 9076798001593970114710) (lf 131956025983066) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 14020088513050675216444) (lf 127556167565416) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 14161436819) (lf 864793393975787578) (lf 14161436819) (lf 14161436819)) (node (lf 9224227823600260169882) (lf 8855256896282189807644) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 778327) (lf 105012487651336) (lf 778327) (lf 778327)) (node (lf 3178773) (lf 1044912086343614476) (lf 3178773) (lf 3178773))) (node (node (lf 121506572230797) (lf 1008922875703066708) (lf 121506572230797) (lf 121506572230797)) (node (lf 50033081294923) (lf 119858445107246) (lf 50033081294923) (lf 50033081294923)) (node (lf 1621357445551800420) (lf 105014500835364) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3162439) (lf 882786898610257940) (lf 3162439) (lf 3162439)))) (node (node (node (lf 2617319431) (lf 3539327) (lf 101159096746032) (lf 2617319431)) (node (lf 1400875) (lf 8043645186436697161744) (lf 1400875) (lf 1400875)) (node (lf 120410819158163) (lf 1008911876090331200) (lf 120410819158163) (lf 120410819158163)) (node (lf 16712130803) (lf 1044940129259290680) (lf 16712130803) (lf 16712130803))) (node (node (lf 13892706443) (lf 138551552344088) (lf 891820483057057852) (lf 13892706443)) (node (lf 93694038668630720082395158) (lf 1080966172666970136) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 104576584825608357357961242) (lf 1008923970718318668) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2056431) (lf 74770817515528) (lf 2056431) (lf 2056431))) (node (node (lf 1237015) (lf 12886237248) (lf 1237015) (lf 1237015)) (node (lf 1564855) (lf 119857237147676) (lf 1564855) (lf 1564855)) (node (lf 843877) (lf 666609717040283660) (lf 843877) (lf 843877)) (node (lf 3178789) (lf 7453367388276404027404) (lf 3178789) (lf 3178789))) (node (node (lf 86441664369572614215221262) (lf 1135026963804553306) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 51132727140427) (lf 8265105211006091182126) (lf 51132727140427) (lf 51132727140427)) (node (lf 2056427) (lf 114355585286180) (lf 2056427) (lf 2056427)) (node (lf 3490127) (lf 4026925092) (lf 3490127) (lf 3490127)))) (node (node (node (lf 1188963496369373188) (lf 13087408144) (lf 909834881834975280) (lf 1188963496369373188)) (node (lf 26941189316623) (lf 1116971880478769168) (lf 26941189316623) (lf 26941189316623)) (node (lf 46734814781461) (lf 8855446067257749012544) (lf 46734814781461) (lf 46734814781461)) (node (lf 8121131065) (lf 945863680263340100) (lf 8121131065) (lf 8121131065))) (node (node (lf 82209907429036952849072136) (lf 1116999920441557020) (lf 115456506216508) (lf 82209907429036952849072136)) (node (lf 35737953558553) (lf 14630469656) (lf 35737953558553) (lf 35737953558553)) (node (lf 53332555816989) (lf 8855401038958056620110) (lf 53332555816989) (lf 53332555816989)) (node (lf 8657969249) (lf 828737106011947016) (lf 8657969249) (lf 8657969249))) (node (node (lf 84626873552489231146975240) (lf 13826023502) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 614467) (lf 9298140883638609985564) (lf 614467) (lf 614467)) (node (lf 1925315) (lf 909832137485139980) (lf 1925315) (lf 1925315)) (node (lf 3326257) (lf 81367081975828) (lf 3326257) (lf 3326257))) (node (node (lf 6509830173) (lf 837748699420622864) (lf 6509830173) (lf 6509830173)) (node (lf 114912858300615) (lf 9298023804341949300790) (lf 114912858300615) (lf 114912858300615)) (node (lf 7584210991) (lf 891817740720455718) (lf 7584210991) (lf 7584210991)) (node (lf 3359067) (lf 108856349261860) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1204359) (lf 3211625) (lf 936839987327270950) (lf 1204359)) (node (lf 1466531) (lf 7084333429808762830864) (lf 1466531) (lf 1466531)) (node (lf 62128917192781) (lf 8855301948771138011194) (lf 62128917192781) (lf 62128917192781)) (node (lf 16175194321) (lf 107764957872176) (lf 16175194321) (lf 16175194321))) (node (node (lf 1155085) (lf 89620666875928) (lf 882803388063383602) (lf 1155085)) (node (lf 1369155862660497424) (lf 9150666003643397701648) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 990909030104334484) (lf 138552290541646) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16846315739) (lf 990906280049344592) (lf 16846315739) (lf 16846315739))) (node (node (lf 5570224147) (lf 13087719478) (lf 8560226109981379395658) (lf 5570224147)) (node (lf 67623924949035) (lf 1117024657037197336) (lf 67623924949035) (lf 67623924949035)) (node (lf 139103322218709) (lf 105014501302310) (lf 139103322218709) (lf 139103322218709)) (node (lf 3318163) (lf 882782497342259212) (lf 3318163) (lf 3318163))) (node (node (lf 33537050976269) (lf 131954482479180) (lf 33537050976269) (lf 33537050976269)) (node (lf 12027664488512300269574) (lf 105564793733166) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16577798375) (lf 882786897200971796) (lf 16577798375) (lf 16577798375)) (node (lf 3408193) (lf 7748461254658811691028) (lf 3408193) (lf 3408193)))) (node (node (node (lf 4630618117) (lf 3187075) (lf 7674674290458467172394) (lf 4630618117)) (node (lf 15503646887) (lf 7084387473004291375120) (lf 15503646887) (lf 15503646887)) (node (lf 131956429430928) (lf 9298276008120105762874) (lf 131956429430928) (lf 131956429430928)) (node (lf 66528306159701) (lf 891817741525762098) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 1140973579) (lf 113262784528408) (lf 7674737348549831868472) (lf 1140973579)) (node (lf 8929061901273685835922) (lf 963865983540641816) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 8120967255) (lf 136354475212896) (lf 8120967255) (lf 8120967255)) (node (lf 140754468946140) (lf 666607514057605128) (lf 140754468946140) (lf 140754468946140))) (node (node (lf 10182728842672787832836) (lf 927843788759089210) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 68723839311901) (lf 8264979100320919928860) (lf 68723839311901) (lf 68723839311901)) (node (lf 1827031) (lf 882810539452432392) (lf 1827031) (lf 1827031)) (node (lf 3424537) (lf 7305739392490930634764) (lf 3424537) (lf 3424537))) (node (node (lf 121506572181645) (lf 1135023665269669972) (lf 121506572181645) (lf 121506572181645)) (node (lf 99740291179273090748661770) (lf 138550143057966) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 136905372803303) (lf 105015306240036) (lf 136905372803303) (lf 136905372803303)) (node (lf 3293511) (lf 8117504222524730900500) (lf 3293511) (lf 3293511)))) (node (node (node (lf 10134560903) (lf 878287698908119056) (lf 936849882931986480) (lf 10134560903)) (node (lf 12550791339) (lf 9664299024) (lf 12550791339) (lf 12550791339)) (node (lf 8929206034056162730178) (lf 8043708263219759530048) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16577880279) (lf 107764957872188) (lf 16577880279) (lf 16577880279))) (node (node (lf 7600842263877932630150) (lf 10940022812) (lf 990899676335603772) (lf 7600842263877932630150)) (node (lf 93696104730988573316399126) (lf 927847081589604376) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 121510733439131) (lf 1080983764853276748) (lf 121510733439131) (lf 121510733439131)) (node (lf 2023615) (lf 74774575611912) (lf 2023615) (lf 2023615))) (node (node (lf 5838921751) (lf 1008911880586788928) (lf 5838921751) (lf 5838921751)) (node (lf 70922862534705) (lf 138548935098396) (lf 70922862534705) (lf 70922862534705)) (node (lf 942187) (lf 747674510333100044) (lf 942187) (lf 942187)) (node (lf 3309861) (lf 7453376395475658784780) (lf 3309861) (lf 3309861))) (node (node (lf 1564833) (lf 1117015863829921888) (lf 1564833) (lf 1564833)) (node (lf 51132458688525) (lf 8855446057362144362542) (lf 51132458688525) (lf 51132458688525)) (node (lf 16040943787) (lf 120952655151140) (lf 16040943787) (lf 16040943787)) (node (lf 3342673) (lf 120952453464100) (lf 3342673) (lf 3342673)))) (node (node (node (lf 9731907717) (lf 927848735286345744) (lf 1044942872669356080) (lf 9731907717)) (node (lf 91277957943850287122137102) (lf 8265069165716397735952) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 6241820693) (lf 9298239982621621616704) (lf 6241820693) (lf 6241820693)) (node (lf 141303956185273) (lf 1044942872669577284) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 88520417976457) (lf 95668450983982) (lf 7453376426261984362564) (lf 88520417976457)) (node (lf 1405189058732695606) (lf 16912449560) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 68725718605853) (lf 9298140911126400680014) (lf 68725718605853) (lf 68725718605853)) (node (lf 17249050865) (lf 74774575808520) (lf 17249050865) (lf 17249050865))) (node (node (lf 6107144219) (lf 14631329882) (lf 6107144219) (lf 6107144219)) (node (lf 1663171) (lf 9150666010240467468316) (lf 1663171) (lf 1663171)) (node (lf 8929278100447367282850) (lf 945860934504169484) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3309875) (lf 936830091722522644) (lf 3309875) (lf 3309875))) (node (node (lf 4362346513) (lf 927820693310210064) (lf 4362346513) (lf 4362346513)) (node (lf 114912858267791) (lf 123157516910646) (lf 114912858267791) (lf 114912858267791)) (node (lf 16175194343) (lf 990896932522786854) (lf 16175194343) (lf 16175194343)) (node (lf 3490139) (lf 120952453562404) (lf 3490139) (lf 3490139)))))) (node (node (node (node (node (lf 155653) (lf 3375457) (lf 107759924707364) (lf 155653)) (node (lf 15100813469) (lf 1080943082922508304) (lf 15100813469) (lf 15100813469)) (node (lf 8191291231262545068174) (lf 963870381587398710) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16040911055) (lf 93464864096298) (lf 16040911055) (lf 16040911055))) (node (node (lf 5033517067) (lf 981891930814890000) (lf 990902974870536240) (lf 5033517067)) (node (lf 855780147877691534) (lf 8855391997673941401616) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 51132995510293) (lf 14630469708) (lf 51132995510293) (lf 51132995510293)) (node (lf 1153058410315186360) (lf 990900782491205702) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 7674566190327676371080) (lf 981891932828155950) (lf 8560199085085080240196) (lf 7674566190327676371080)) (node (lf 12953526455) (lf 136347495530520) (lf 12953526455) (lf 12953526455)) (node (lf 68725718556749) (lf 8265123246295321624660) (lf 68725718556749) (lf 68725718556749)) (node (lf 17249018049) (lf 909801899304763400) (lf 17249018049) (lf 17249018049))) (node (node (lf 14698127515) (lf 16644595832) (lf 14698127515) (lf 14698127515)) (node (lf 11953868503918561476612) (lf 8264961095818015064110) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 7852564549) (lf 1044912086343999500) (lf 7852564549) (lf 7852564549)) (node (lf 3522871) (lf 81367887380500) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1597579) (lf 3457393) (lf 936839987327369254) (lf 1597579)) (node (lf 1368103) (lf 8264925050528321617936) (lf 1368103) (lf 1368103)) (node (lf 12396644407632502292496) (lf 119859250413626) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 1990771) (lf 114362027737136) (lf 1990771) (lf 1990771))) (node (node (lf 42333143965709) (lf 107214597963800) (lf 882806686598266936) (lf 42333143965709)) (node (lf 11289920813158002606098) (lf 10469212184) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 135804116164807) (lf 136353669906516) (lf 135804116164807) (lf 135804116164807)) (node (lf 9298289549712696230074) (lf 990907379560972370) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10403094675) (lf 1008906383028650038) (lf 990907374527807570) (lf 10403094675)) (node (lf 102816351084699) (lf 783712102170083356) (lf 102816351084699) (lf 102816351084699)) (node (lf 1008927827197329564) (lf 666607515869544456) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3326217) (lf 7674593209172499939340) (lf 3326217) (lf 3326217))) (node (node (lf 85837127537679366701088780) (lf 1008919579315667022) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 118211393151111) (lf 8855301942174068244526) (lf 118211393151111) (lf 118211393151111)) (node (lf 16577781959) (lf 936830092729516052) (lf 16577781959) (lf 16577781959)) (node (lf 3547567) (lf 936830091722719252) (lf 3547567) (lf 3547567)))) (node (node (node (lf 10000343173) (lf 3506557) (lf 7674728333653995716650) (lf 10000343173)) (node (lf 15637733513) (lf 9150422809263519252496) (lf 15637733513) (lf 15637733513)) (node (lf 102158438002440724053245970) (lf 119859653066816) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 13724918087124272316500) (lf 882810542673657912) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 5301723143) (lf 123156241842200) (lf 8560199078488010473528) (lf 5301723143)) (node (lf 1458324) (lf 1135002771930857496) (lf 1458324) (lf 1458324)) (node (lf 8120868889) (lf 963883575726948428) (lf 8120868889) (lf 8120868889)) (node (lf 115457138689183988937637950) (lf 7305577260705321746440) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 10537312403) (lf 1008908582051905594) (lf 10537312403) (lf 10537312403)) (node (lf 1564735) (lf 8265006121918684200988) (lf 1564735) (lf 1564735)) (node (lf 141302345474257) (lf 945860934235734024) (lf 141302345474257) (lf 141302345474257)) (node (lf 3490077) (lf 882782497342455820) (lf 3490077) (lf 3490077))) (node (node (lf 990879889489035404) (lf 1117010366271782998) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 129207314768011) (lf 1135002771931103278) (lf 129207314768011) (lf 129207314768011)) (node (lf 16712016101) (lf 107764957872164) (lf 16712016101) (lf 16712016101)) (node (lf 3375437) (lf 1044916485195890708) (lf 3375437) (lf 3375437)))) (node (node (node (lf 11208417415) (lf 837748699420712976) (lf 108856349261872) (lf 11208417415)) (node (lf 102816082649227) (lf 123154966773776) (lf 102816082649227) (lf 102816082649227)) (node (lf 1744981) (lf 8855392024062220468288) (lf 1744981) (lf 1744981)) (node (lf 9150697582724241866934) (lf 7785406524) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 26939175837705) (lf 954870333855924252) (lf 936859778536783932) (lf 26939175837705)) (node (lf 135801968418983) (lf 1080969471201902616) (lf 135801968418983) (lf 135801968418983)) (node (lf 8191345281055680184474) (lf 1117024657037197388) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 8658067577) (lf 936823494652854280) (lf 8658067577) (lf 8658067577))) (node (node (lf 14429905047) (lf 1135012667535654947) (lf 14429905047) (lf 14429905047)) (node (lf 140750441922744) (lf 1008892084881031196) (lf 140750441922744) (lf 140750441922744)) (node (lf 1876163) (lf 860285394758287372) (lf 1876163) (lf 1876163)) (node (lf 3162411) (lf 8560199054298754662412) (lf 3162411) (lf 3162411))) (node (node (lf 1564823) (lf 1117024662070427760) (lf 1564823) (lf 1564823)) (node (lf 12249052440094493458444) (lf 9298276001523035996206) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 1974501) (lf 860280998456541222) (lf 1974501) (lf 1974501)) (node (lf 3293523) (lf 101159096746020) (lf 3293523) (lf 3293523))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490145) (lf 1044949469739221028) (lf 77978150488493595035746308)) (node (lf 1008911880453062800) (lf 6862891436130552741904) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 1712209) (lf 1135007169977614390) (lf 1712209) (lf 1712209)) (node (lf 1974385) (lf 936842187357421610) (lf 1974385) (lf 1974385))) (node (node (lf 13624254603) (lf 1080971122617221136) (lf 990906273405468720) (lf 13624254603)) (node (lf 8781505959233624260750) (lf 9298122862643030704144) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 121510330785941) (lf 16912449612) (lf 121510330785941) (lf 121510330785941)) (node (lf 8389615707) (lf 936859785985917002) (lf 8389615707) (lf 8389615707))) (node (node (lf 936836693155217544) (lf 1116999921649516590) (lf 8560226106682844512324) (lf 936836693155217544)) (node (lf 16711688377) (lf 1080977167783411736) (lf 16711688377) (lf 16711688377)) (node (lf 105181121531399715726983196) (lf 9150593984532266614870) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 9482761497348356702400) (lf 666609713886167052) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 14698111115) (lf 116559171977292) (lf 14698111115) (lf 14698111115)) (node (lf 125358554259650) (lf 837765193303277614) (lf 125358554259650) (lf 125358554259650)) (node (lf 15638241477) (lf 81370236092436) (lf 15638241477) (lf 15638241477)) (node (lf 3440955) (lf 990873288056373268) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1089541) (lf 3178869) (lf 7674737338654227218470) (lf 1089541)) (node (lf 10847144912193109418018) (lf 7084369458605781860368) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 132505178595473) (lf 138550948364346) (lf 132505178595473) (lf 132505178595473)) (node (lf 7718199347) (lf 120959097602096) (lf 7718199347) (lf 7718199347))) (node (node (lf 9731940491) (lf 107215269134360) (lf 7305793459875714990136) (lf 9731940491)) (node (lf 16308953267) (lf 1134992876326060056) (lf 16308953267) (lf 16308953267)) (node (lf 999917328870719638) (lf 131955757547606) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 14020102025499227619388) (lf 115456506323026) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 14161207443) (lf 1116999922186387510) (lf 14161207443) (lf 14161207443)) (node (lf 1126004372998078634) (lf 9297942725255005323292) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1826911) (lf 105012487553032) (lf 1826911) (lf 1826911)) (node (lf 3457297) (lf 909804095509233676) (lf 3457297) (lf 3457297))) (node (node (lf 85837127663781805736230924) (lf 1135020366734786638) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1035945575395639430) (lf 113261375242286) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1908841) (lf 1044940126843371540) (lf 1908841) (lf 1908841)) (node (lf 3260741) (lf 7748515297854340235284) (lf 3260741) (lf 3260741)))) (node (node (node (lf 13221666949) (lf 3408255) (lf 936842188766707754) (lf 13221666949)) (node (lf 15570616456) (lf 7600923328666862616592) (lf 15570616456) (lf 15570616456)) (node (lf 133605092925651) (lf 138551351017536) (lf 133605092925651) (lf 133605092925651)) (node (lf 8121147479) (lf 936849883938816056) (lf 8121147479) (lf 8121147479))) (node (node (lf 11745239183) (lf 136350381572120) (lf 936849885348102200) (lf 11745239183)) (node (lf 65424767508519) (lf 864793387331960856) (lf 65424767508519) (lf 65424767508519)) (node (lf 1549304248285167640) (lf 963886874261880908) (lf 1549304248285167640) (lf 1549304248285167640)) (node (lf 2105567) (lf 666607519426314248) (lf 2105567) (lf 2105567))) (node (node (lf 14295474325) (lf 1116999922454822970) (lf 14295474325) (lf 14295474325)) (node (lf 516143) (lf 113260167282716) (lf 516143) (lf 516143)) (node (lf 1153045214564941984) (lf 105012488208392) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3440927) (lf 945832893065166860) (lf 3440927) (lf 3440927))) (node (node (lf 221199) (lf 1080983768276009050) (lf 221199) (lf 221199)) (node (lf 1053962173196812426) (lf 9298086850338686091310) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 8255266859) (lf 111063492804644) (lf 8255266859) (lf 8255266859)) (node (lf 3359055) (lf 882798990016725028) (lf 3359055) (lf 3359055)))) (node (node (node (lf 1122313) (lf 864780748316999696) (lf 127550328635440) (lf 1122313)) (node (lf 1433647) (lf 927820693310636048) (lf 1433647) (lf 1433647)) (node (lf 5704933397) (lf 9150548936441364922432) (lf 5704933397) (lf 5704933397)) (node (lf 70926621122665) (lf 936856487451033668) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 82208726765350394861289480) (lf 1008913529384468508) (lf 111058459639868) (lf 82208726765350394861289480)) (node (lf 9076653869361651826838) (lf 13825064984) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1810525) (lf 8043735292514105196622) (lf 1810525) (lf 1810525)) (node (lf 8658034801) (lf 7231952413996934955016) (lf 8658034801) (lf 8658034801))) (node (node (lf 3825410069) (lf 1335372) (lf 3825410069) (lf 3825410069)) (node (lf 1597507) (lf 8043708243428550230044) (lf 1597507) (lf 1597507)) (node (lf 1892547) (lf 882782499154460684) (lf 1892547) (lf 1892547)) (node (lf 3457327) (lf 936825696092291084) (lf 3457327) (lf 3457327))) (node (node (lf 2214830105) (lf 702640708586242064) (lf 2214830105) (lf 2214830105)) (node (lf 100949364644900102929465414) (lf 864791189114060854) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1957999) (lf 105014501015590) (lf 1957999) (lf 1957999)) (node (lf 3277145) (lf 1044936275599491108) (lf 3277145) (lf 3277145))))) (node (node (node (node (lf 1335429) (lf 3260771) (lf 91263492030502) (lf 1335429)) (node (lf 417827) (lf 9150287701274697891856) (lf 417827) (lf 417827)) (node (lf 62128917192783) (lf 105565599039546) (lf 62128917192783) (lf 62128917192783)) (node (lf 13577380161132323209264) (lf 105015708942384) (lf 13577380161132323209264) (lf 13577380161132323209264))) (node (node (lf 13624369291) (lf 1134996725959720976) (lf 1044956066809086000) (lf 13624369291)) (node (lf 62126769446929) (lf 8855446040869469945872) (lf 62126769446929) (lf 62126769446929)) (node (lf 990909030104334484) (lf 123159127523406) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16980599019) (lf 111058459811914) (lf 16980599019) (lf 16980599019))) (node (node (lf 3422724115) (lf 878304194132918326) (lf 990899677946413124) (lf 3422724115)) (node (lf 67624059232307) (lf 1117010363385823256) (lf 67624059232307) (lf 67624059232307)) (node (lf 139103053766869) (lf 9150666047623862812768) (lf 139103053766869) (lf 139103053766869)) (node (lf 3260675) (lf 76969035464716) (lf 3260675) (lf 3260675))) (node (node (lf 15944730714125) (lf 123156241842252) (lf 15944730714125) (lf 15944730714125)) (node (lf 1630279) (lf 8855274920576303972398) (lf 1630279) (lf 1630279)) (node (lf 7047274535) (lf 81370236190740) (lf 7047274535) (lf 7047274535)) (node (lf 3326269) (lf 7305739396888977145876) (lf 3326269) (lf 3326269)))) (node (node (node (lf 4630585349) (lf 3342709) (lf 93462515286058) (lf 4630585349)) (node (lf 11745419399) (lf 8264961079325340647440) (lf 11745419399) (lf 11745419399)) (node (lf 131955422773392) (lf 9298113878533520130106) (lf 131955422773392) (lf 131955422773392)) (node (lf 16846315699) (lf 12818743344) (lf 16846315699) (lf 16846315699))) (node (node (lf 10537246853) (lf 10939367448) (lf 8117450199120411656248) (lf 10537246853)) (node (lf 102816619585683) (lf 95662612267032) (lf 102816619585683) (lf 102816619585683)) (node (lf 6510272597) (lf 136354072559706) (lf 6510272597) (lf 6510272597)) (node (lf 14020102025498824769596) (lf 127551134302303) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 1220629) (lf 13087752250) (lf 1220629) (lf 1220629)) (node (lf 35738222026781) (lf 102265050841116) (lf 35738222026781) (lf 35738222026781)) (node (lf 778319) (lf 74773166424072) (lf 778319) (lf 778319)) (node (lf 3277077) (lf 76973598965772) (lf 3277077) (lf 3277077))) (node (node (lf 88521223348365) (lf 1008922877850550356) (lf 88521223348365) (lf 88521223348365)) (node (lf 58829174317131) (lf 123156980039726) (lf 58829174317131) (lf 58829174317131)) (node (lf 1621361843598311524) (lf 105014769303588) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3211591) (lf 891794097865015316) (lf 3211591) (lf 3211591)))) (node (node (node (lf 4764803079) (lf 89619861536784) (lf 882806686598234160) (lf 4764803079)) (node (lf 10994520702000933650442) (lf 8265006115321614434320) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 133605361377491) (lf 1080969471202000960) (lf 133605361377491) (lf 133605361377491)) (node (lf 16712130791) (lf 1044936275599810616) (lf 16712130791) (lf 16712130791))) (node (node (lf 11745222791) (lf 819744752848519196) (lf 909834881834975292) (lf 11745222791)) (node (lf 93696104730989123407855654) (lf 1135009369000722456) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 104576584825608357357895706) (lf 1117010363385823308) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2056383) (lf 891787497707962376) (lf 2056383) (lf 2056383))) (node (node (lf 3691192343) (lf 12885450816) (lf 3691192343) (lf 3691192343)) (node (lf 1564847) (lf 123155772080156) (lf 1564847) (lf 1564847)) (node (lf 876645) (lf 105012755988492) (lf 876645) (lf 876645)) (node (lf 3195173) (lf 7674728317161321299980) (lf 3195173) (lf 3195173))) (node (node (lf 1319067) (lf 1135026965952036954) (lf 1319067) (lf 1319067)) (node (lf 44535388921869) (lf 8855401021365870575662) (lf 44535388921869) (lf 44535388921869)) (node (lf 1925323) (lf 115461539381284) (lf 1925323) (lf 1925323)) (node (lf 3539279) (lf 107756703318052) (lf 3539279) (lf 3539279)))) (node (node (node (lf 1188963496839159814) (lf 89619861962768) (lf 936856480001851440) (lf 1188963496839159814)) (node (lf 25841409253391) (lf 1134986279256686608) (lf 25841409253391) (lf 25841409253391)) (node (lf 64327135158293) (lf 9150593972437638709312) (lf 64327135158293) (lf 64327135158293)) (node (lf 8658034793) (lf 990899682979577924) (lf 8658034793) (lf 8658034793))) (node (node (lf 79724190736521) (lf 1134996726765027356) (lf 1044956066809086012) (lf 79724190736521)) (node (lf 66524816023607) (lf 15033171992) (lf 66524816023607) (lf 66524816023607)) (node (lf 68725718605909) (lf 9150548944137946316878) (lf 68725718605909) (lf 68725718605909)) (node (lf 8657969217) (lf 882780298319200264) (lf 8657969217) (lf 8657969217))) (node (node (lf 1269787) (lf 14228676692) (lf 1269787) (lf 1269787)) (node (lf 680003) (lf 8855446047466539712540) (lf 680003) (lf 680003)) (node (lf 1925283) (lf 909804096918732812) (lf 1925283) (lf 1925283)) (node (lf 3162419) (lf 828743699055018004) (lf 3162419) (lf 3162419))) (node (node (lf 2214797329) (lf 864770297587499024) (lf 2214797329) (lf 2214797329)) (node (lf 131405666967755) (lf 12214435894) (lf 131405666967755) (lf 131405666967755)) (node (lf 7449960495) (lf 909832139229970470) (lf 7449960495) (lf 7449960495)) (node (lf 3391835) (lf 111055640952868) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1335431) (lf 3309929) (lf 1044926379994775590) (lf 1335431)) (node (lf 160531180961796) (lf 95667175669776) (lf 160531180961796) (lf 160531180961796)) (node (lf 53331750395921) (lf 9150449853951027707962) (lf 53331750395921) (lf 53331750395921)) (node (lf 17248952553) (lf 107758515421232) (lf 17248952553) (lf 17248952553))) (node (node (lf 15944059559947) (lf 107212852920344) (lf 936846584397135922) (lf 15944059559947)) (node (lf 1369155863667154960) (lf 9298275985030361579536) (lf 1369155863667154960) (lf 1369155863667154960)) (node (lf 120960574849172) (lf 117661971955796) (lf 120960574849172) (lf 120960574849172)) (node (lf 16846315707) (lf 990906273606893648) (lf 16846315707) (lf 16846315707))) (node (node (lf 3422773267) (lf 100066497495094) (lf 936859780952752202) (lf 3422773267)) (node (lf 94902964506261946789871642) (lf 1135039055815114776) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 123709890928797) (lf 108864469721158) (lf 123709890928797) (lf 123709890928797)) (node (lf 3326211) (lf 909804095509135372) (lf 3326211) (lf 3326211))) (node (node (lf 51129237020685) (lf 136352529055820) (lf 51129237020685) (lf 51129237020685)) (node (lf 12027736546106338197510) (lf 864786791067549742) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15638257863) (lf 891817739512496148) (lf 15638257863) (lf 15638257863)) (node (lf 3440961) (lf 8117396136133673811988) (lf 3440961) (lf 3440961)))) (node (node (node (lf 2483200005) (lf 3219847) (lf 882798990016872490) (lf 2483200005)) (node (lf 15503515783) (lf 102264245534736) (lf 15503515783) (lf 15503515783)) (node (lf 1728595) (lf 12885524544) (lf 1728595) (lf 1728595)) (node (lf 68727597867109) (lf 936846585403932722) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 1140973575) (lf 116561319460888) (lf 8117459206319666413624) (lf 1140973575)) (node (lf 12416606357) (lf 981880382318559256) (lf 12416606357) (lf 12416606357)) (node (lf 6510272537) (lf 138553498501216) (lf 6510272537) (lf 6510272537)) (node (lf 1056891) (lf 6124985639985762959368) (lf 1056891) (lf 1056891))) (node (node (lf 10182981046451145187346) (lf 927848738104918074) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 1423172670715281436) (lf 9150422815860589019164) (lf 1423172670715281436) (lf 1423172670715281436)) (node (lf 1827023) (lf 891817738707189768) (lf 1827023) (lf 1827023)) (node (lf 3375389) (lf 7453313345080875483148) (lf 3375389) (lf 3375389))) (node (node (lf 720662262378037388) (lf 981902379597906006) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 99740291233317385788735498) (lf 927837185985052718) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16175145191) (lf 105015708942372) (lf 16175145191) (lf 16175145191)) (node (lf 3342663) (lf 936830094138802196) (lf 3342663) (lf 3342663)))) (node (node (node (lf 11208302727) (lf 783715955024183312) (lf 990893079265738800) (lf 11208302727)) (node (lf 11745452171) (lf 113259361976336) (lf 11745452171) (lf 11745452171)) (node (lf 8043744303020015894674) (lf 8265069192104676802624) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16577880247) (lf 107758515421244) (lf 16577880247) (lf 16577880247))) (node (node (lf 1187857) (lf 13087506460) (lf 1044942872669356092) (lf 1187857)) (node (lf 101717107957927) (lf 954868679756480536) (lf 101717107957927) (lf 101717107957927)) (node (lf 138003542139083) (lf 1135026961187029068) (lf 138003542139083) (lf 138003542139083)) (node (lf 1958111) (lf 747672312719130632) (lf 1958111) (lf 1958111))) (node (node (lf 12282159251) (lf 1008913531800387648) (lf 12282159251) (lf 12282159251)) (node (lf 96718788228421268288241696) (lf 927827290380402716) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 106994141370981130044981282) (lf 860280996711710732) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3326245) (lf 7674737324360576057356) (lf 3326245) (lf 3326245))) (node (node (lf 1269911) (lf 1117015865977405536) (lf 1269911) (lf 1269911)) (node (lf 51132727140421) (lf 9150593962542034059310) (lf 51132727140421) (lf 51132727140421)) (node (lf 16846250187) (lf 127556167467044) (lf 16846250187) (lf 16846250187)) (node (lf 3162451) (lf 127550328537124) (lf 3162451) (lf 3162451)))) (node (node (node (lf 79174032212100) (lf 954852740864573456) (lf 107759924707376) (lf 79174032212100)) (node (lf 91277957943849737030778894) (lf 9150512881256066826256) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 7852433477) (lf 9298276011418640646208) (lf 7852433477) (lf 7852433477)) (node (lf 140754200477928) (lf 107764958265412) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 114908697043081) (lf 107214061273134) (lf 7674737355146901635140) (lf 114908697043081)) (node (lf 1405189058262908952) (lf 113254932774936) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 53332555767885) (lf 9150593980134220103758) (lf 53332555767885) (lf 53332555767885)) (node (lf 17249050849) (lf 7674728314962298044424) (lf 17249050849) (lf 17249050849))) (node (node (lf 6107389979) (lf 15033720928) (lf 6107389979) (lf 6107389979)) (node (lf 1728707) (lf 9298275991627431346204) (lf 1728707) (lf 1728707)) (node (lf 1876069) (lf 945832893937762316) (lf 1876069) (lf 1876069)) (node (lf 3326259) (lf 81371645378580) (lf 3326259) (lf 3326259))) (node (node (lf 6509830161) (lf 954842291477086224) (lf 6509830161) (lf 6509830161)) (node (lf 131405532717255) (lf 131953610063926) (lf 131405532717255) (lf 131405532717255)) (node (lf 16175194319) (lf 1044940128051331110) (lf 16175194319) (lf 16175194319)) (node (lf 3539291) (lf 127550328635428) (lf 3539291) (lf 3539291)))))) (node (node (node (node (node (lf 155655) (lf 3408225) (lf 936859778536783908) (lf 155655)) (node (lf 12953329809) (lf 1116971880478343184) (lf 12953329809) (lf 12953329809)) (node (lf 8781650092566125297806) (lf 981884780365316150) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16040911023) (lf 882810541734133802) (lf 16040911023) (lf 16040911023))) (node (node (lf 9597722763) (lf 1008895936393117712) (lf 1044946171204288560) (lf 9597722763)) (node (lf 1071961176664260774) (lf 8265105194513416765456) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 64327672045589) (lf 15033172044) (lf 64327672045589) (lf 64327672045589)) (node (lf 140754200363192) (lf 1044943978019749958) (lf 140754200363192) (lf 140754200363192))) (node (node (lf 936828446616682632) (lf 1008901984982138926) (lf 909834884653596740) (lf 936828446616682632)) (node (lf 136902151184567) (lf 138546787221528) (lf 136902151184567) (lf 136902151184567)) (node (lf 51132995575837) (lf 8855446078252865290324) (lf 51132995575837) (lf 51132995575837)) (node (lf 17248952545) (lf 8117504215927661133832) (lf 17248952545) (lf 17248952545))) (node (node (lf 12550627475) (lf 16912769148) (lf 12550627475) (lf 12550627475)) (node (lf 11953940561512599404548) (lf 9297978763947629002798) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7852564517) (lf 105012756643852) (lf 7852564517) (lf 7852564517)) (node (lf 3277113) (lf 882786895388868628) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1335443) (lf 3482023) (lf 990883183661121574) (lf 1335443)) (node (lf 30239724199943) (lf 9150368766067990708240) (lf 30239724199943) (lf 30239724199943)) (node (lf 12396716473473078771728) (lf 123157785346106) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 7852679251) (lf 114355585286192) (lf 7852679251) (lf 7852679251))) (node (node (lf 9887580933094851559428) (lf 102265520603160) (lf 909828284765143096) (lf 9887580933094851559428)) (node (lf 11289920815357025861650) (lf 85767007469592) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 118211661586583) (lf 138552693194836) (lf 118211661586583) (lf 118211661586583)) (node (lf 2072701) (lf 1044950575089516626) (lf 2072701) (lf 2072701))) (node (node (lf 12013707411) (lf 1008913531129298998) (lf 12013707411) (lf 12013707411)) (node (lf 138001260109995) (lf 8264925057125391384604) (lf 138001260109995) (lf 138001260109995)) (node (lf 1135030266232520860) (lf 860268901815189512) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 3244301) (lf 828739301008605196) (lf 3244301) (lf 3244301))) (node (node (lf 85837127663781805736280084) (lf 1080977171206242382) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1035945575865442498) (lf 9150449847353957941294) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16577781927) (lf 945860935041040404) (lf 16577781927) (lf 16577781927)) (node (lf 3178821) (lf 81371645575188) (lf 3178821) (lf 3178821)))) (node (node (node (lf 13221568645) (lf 3539325) (lf 8560172049193664806954) (lf 13221568645)) (node (lf 15637880969) (lf 9297996761853464100880) (lf 15637880969) (lf 15637880969)) (node (lf 102158438020455122562727954) (lf 123158187999296) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 13724936101522781798484) (lf 882806688410271800) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 5301985295) (lf 123158389325848) (lf 909828287583830072) (lf 5301985295)) (node (lf 1507476) (lf 12214255640) (lf 1507476) (lf 1507476)) (node (lf 8120967193) (lf 981897974504865868) (lf 8120967193) (lf 8120967193)) (node (lf 2105595) (lf 7453151213295266594824) (lf 2105595) (lf 2105595))) (node (node (lf 117108525670547) (lf 1008913531397734458) (lf 117108525670547) (lf 117108525670547)) (node (lf 532543) (lf 8855301932278463594524) (lf 532543) (lf 532543)) (node (lf 123709890896033) (lf 945830694914506760) (lf 123709890896033) (lf 123709890896033)) (node (lf 3522845) (lf 891789696731414540) (lf 3522845) (lf 3522845))) (node (node (lf 270363) (lf 1117010368419266646) (lf 270363) (lf 270363)) (node (lf 1053962173398212802) (lf 8043708253324154880046) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16712081641) (lf 107758515421220) (lf 16712081641) (lf 16712081641)) (node (lf 3391821) (lf 91262686642212) (lf 3391821) (lf 3391821)))) (node (node (node (lf 13355901063) (lf 837759150552727568) (lf 111055640952880) (lf 13355901063)) (node (lf 8633913991695749628042) (lf 131951059927056) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 6241820755) (lf 9150539929242110165056) (lf 6241820755) (lf 6241820755)) (node (lf 2039929) (lf 891820491177246788) (lf 2039929) (lf 2039929))) (node (node (lf 44531361882121) (lf 963877533110681628) (lf 945866977925742652) (lf 44531361882121)) (node (lf 7010591510958326464662) (lf 1116998268757737496) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9224371956933029675162) (lf 1135039055815114828) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8658067569) (lf 990866690986606600) (lf 8658067569) (lf 8658067569))) (node (node (lf 963870385950048390) (lf 1135012670153392192) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1153027620231119008) (lf 1080949679992700956) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1876131) (lf 860288693293219852) (lf 1876131) (lf 1876131)) (node (lf 3244331) (lf 7748569336651822268428) (lf 3244331) (lf 3244331))) (node (node (lf 1564815) (lf 1135039060579942512) (lf 1564815) (lf 1564815)) (node (lf 12249052440094493409292) (lf 837769591349788726) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 2072817) (lf 105014500917286) (lf 2072817) (lf 2072817)) (node (lf 3342675) (lf 882806686598234148) (lf 3342675) (lf 3342675))))) (node (node (node (node (lf 1106053) (lf 3514795) (lf 114356994572324) (lf 1106053)) (node (lf 303139) (lf 7084252365015470014480) (lf 303139) (lf 303139)) (node (lf 53331750412365) (lf 8855392018564662329398) (lf 53331750412365) (lf 53331750412365)) (node (lf 62129856913457) (lf 1044940128319766570) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 11476787339) (lf 1116982327450206224) (lf 1044949469739221040) (lf 11476787339)) (node (lf 35737416622097) (lf 8265123208911926280208) (lf 35737416622097) (lf 35737416622097)) (node (lf 117112149942421) (lf 116562057658446) (lf 117112149942421) (lf 117112149942421)) (node (lf 8389615675) (lf 936859779543466058) (lf 8389615675) (lf 8389615675))) (node (node (lf 1204243) (lf 1135002774548742190) (lf 936856482417868868) (lf 1204243)) (node (lf 2039993) (lf 1080980466318344216) (lf 2039993) (lf 2039993)) (node (lf 123709890978005) (lf 9298167937122211463254) (lf 123709890978005) (lf 123709890978005)) (node (lf 3162371) (lf 6789068428839538032652) (lf 3162371) (lf 3162371))) (node (node (lf 14698373275) (lf 116561319460940) (lf 14698373275) (lf 14698373275)) (node (lf 116561454579844) (lf 7600896323561772761134) (lf 116561454579844) (lf 116561454579844)) (node (lf 1876165) (lf 860278798225293332) (lf 1876165) (lf 1876165)) (node (lf 3506491) (lf 1044916484390125588) (lf 3506491) (lf 3506491)))) (node (node (node (lf 872488965) (lf 3195253) (lf 7674755353052736733222) (lf 872488965)) (node (lf 10847144907794593103878) (lf 100065222246416) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 132506252353681) (lf 963872580610654266) (lf 132506252353681) (lf 132506252353681)) (node (lf 16577880275) (lf 120952655151152) (lf 16577880275) (lf 16577880275))) (node (node (lf 10537246859) (lf 1335320) (lf 7453367412465659838520) (lf 10537246859)) (node (lf 12550824083) (lf 837765192095219736) (lf 12550824083) (lf 12550824083)) (node (lf 1108007568553951382) (lf 136353804124246) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 114852675792889672658288700) (lf 1044956066809110620) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 12013756563) (lf 1135007172595253302) (lf 12013756563) (lf 12013756563)) (node (lf 1126004372998078618) (lf 7084369465202851627036) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 794719) (lf 74773166325768) (lf 794719) (lf 794719)) (node (lf 3490065) (lf 936825693676109836) (lf 3490065) (lf 3490065))) (node (node (lf 86322065875085) (lf 1135020368882270286) (lf 86322065875085) (lf 86322065875085)) (node (lf 8486466157489704943750) (lf 116559910174766) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 66528037642341) (lf 105013293514772) (lf 66528037642341) (lf 66528037642341)) (node (lf 3293509) (lf 8117450179329202356244) (lf 3293509) (lf 3293509)))) (node (node (node (lf 882786900221427845) (lf 3473791) (lf 97860561813552) (lf 882786900221427845)) (node (lf 127555698213000) (lf 7822284257551779889168) (lf 127555698213000) (lf 127555698213000)) (node (lf 118211795902611) (lf 927847081589702720) (lf 118211795902611) (lf 118211795902611)) (node (lf 8121147447) (lf 945860937456959544) (lf 8121147447) (lf 8121147447))) (node (node (lf 13892722831) (lf 136352529055768) (lf 945857084602859576) (lf 13892722831)) (node (lf 30239992635415) (lf 12482723864) (lf 30239992635415) (lf 30239992635415)) (node (lf 1794139) (lf 1008922871206674508) (lf 1794139) (lf 1794139)) (node (lf 2105535) (lf 765686706262540296) (lf 2105535) (lf 2105535))) (node (node (lf 14295408773) (lf 1135009371618508858) (lf 14295408773) (lf 14295408773)) (node (lf 1581247) (lf 116558702215196) (lf 1581247) (lf 1581247)) (node (lf 9445746397716005126304) (lf 74774576095240) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3490079) (lf 1044912086343712780) (lf 3490079) (lf 3490079))) (node (node (lf 778267) (lf 1080983770423492698) (lf 778267) (lf 778267)) (node (lf 8634058124478159274122) (lf 8855392014166615818286) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7181262891) (lf 111057050353700) (lf 7181262891) (lf 7181262891)) (node (lf 3408207) (lf 936842186350477348) (lf 3408207) (lf 3408207)))) (node (node (node (lf 9739988966106397196292) (lf 878307490117713936) (lf 7785119792) (lf 9739988966106397196292)) (node (lf 26941189349415) (lf 1008885487811264528) (lf 26941189349415) (lf 26941189349415)) (node (lf 51132995624981) (lf 8265123235300205346880) (lf 51132995624981) (lf 51132995624981)) (node (lf 8121131113) (lf 936856481008582724) (lf 8121131113) (lf 8121131113))) (node (node (lf 82209907356971112272592904) (lf 1080953531236483100) (lf 990906273405468732) (lf 82209907356971112272592904)) (node (lf 9076653868811560468630) (lf 14227767320) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332555817037) (lf 9150539936938691559502) (lf 53332555817037) (lf 53332555817037)) (node (lf 8658034785) (lf 7674674271766769500168) (lf 8658034785) (lf 8658034785))) (node (node (lf 2214797321) (lf 622659) (lf 2214797321) (lf 2214797321)) (node (lf 565315) (lf 9298113862040845713436) (lf 565315) (lf 565315)) (node (lf 1892515) (lf 891817738975625228) (lf 1892515) (lf 1892515)) (node (lf 3522863) (lf 945832895347048460) (lf 3522863) (lf 3522863))) (node (node (lf 2214830097) (lf 783705503086870544) (lf 2214830097) (lf 2214830097)) (node (lf 100949364644900102929465358) (lf 8265006136212335362102) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7584211051) (lf 122606687060006) (lf 7584211051) (lf 7584211051)) (node (lf 3293529) (lf 101162854842404) (lf 3293529) (lf 3293529))))) (node (node (node (node (lf 1597573) (lf 3342691) (lf 882796790993518630) (lf 1597573)) (node (lf 1368227) (lf 9297861653864642740240) (lf 1368227) (lf 1368227)) (node (lf 53331750412305) (lf 7822284280641524072506) (lf 53331750412305) (lf 53331750412305)) (node (lf 13577380161132323012656) (lf 12818284592) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 13624500363) (lf 1134986279256612880) (lf 120954064437296) (lf 13624500363)) (node (lf 1369129474381430800) (lf 9150593946049359642640) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 120960574963860) (lf 131955220676686) (lf 120960574963860) (lf 120960574963860)) (node (lf 16980599003) (lf 945870283775557712) (lf 16980599003) (lf 16980599003))) (node (node (lf 5570207763) (lf 864791194952532022) (lf 1044942873474957380) (lf 5570207763)) (node (lf 67624059232299) (lf 1080987063388209176) (lf 67624059232299) (lf 67624059232299)) (node (lf 121510733455517) (lf 105013293342740) (lf 121510733455517) (lf 121510733455517)) (node (lf 3285391) (lf 828739301008506892) (lf 3285391) (lf 3285391))) (node (node (lf 33537051025421) (lf 123158389325900) (lf 33537051025421) (lf 33537051025421)) (node (lf 56630687883271) (lf 9150422825756193669166) (lf 56630687883271) (lf 56630687883271)) (node (lf 6912794663) (lf 860288693830090772) (lf 6912794663) (lf 6912794663)) (node (lf 3350935) (lf 7453313349478921994260) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1409392645) (lf 3252619) (lf 936842186350526506) (lf 1409392645)) (node (lf 15503581351) (lf 9150404794865009737744) (lf 15503581351) (lf 15503581351)) (node (lf 1080987069898670224) (lf 8265105217603160948794) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 16309182643) (lf 7785406512) (lf 16309182643) (lf 16309182643))) (node (node (lf 702640716170477700) (lf 5100822552) (lf 8560172056890246201400) (lf 702640716170477700)) (node (lf 133602945163411) (lf 927837185984806936) (lf 133602945163411) (lf 133602945163411)) (node (lf 8120885333) (lf 138553095848026) (lf 8120885333) (lf 8120885333)) (node (lf 16980599005) (lf 630578718649188360) (lf 16980599005) (lf 16980599005))) (node (node (lf 15944596496389) (lf 102265520750650) (lf 15944596496389) (lf 15944596496389)) (node (lf 68723839311931) (lf 837755297698627612) (lf 68723839311931) (lf 68723839311931)) (node (lf 1843423) (lf 860285394489851912) (lf 1843423) (lf 1843423)) (node (lf 3293461) (lf 828739301277106188) (lf 3293461) (lf 3293461))) (node (node (lf 121506840682645) (lf 1080980469741125716) (lf 121506840682645) (lf 121506840682645)) (node (lf 50032947060747) (lf 131953073193006) (lf 50032947060747) (lf 50032947060747)) (node (lf 1621361844068098150) (lf 12818186276) (lf 1621361844068098150) (lf 1621361844068098150)) (node (lf 3227975) (lf 7748542319452104507412) (lf 3227975) (lf 3227975)))) (node (node (node (lf 4765048839) (lf 107212047581200) (lf 891813885987192880) (lf 4765048839)) (node (lf 10994736874783047434250) (lf 9150449830861283524624) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 133605092909203) (lf 1116998268757835840) (lf 133605092909203) (lf 133605092909203)) (node (lf 16712130775) (lf 105015709433912) (lf 16712130775) (lf 16712130775))) (node (node (lf 13892706439) (lf 837759151358033948) (lf 936856480001851452) (lf 13892706439)) (node (lf 93696104730989123407855638) (lf 12885426200) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 121510733439179) (lf 1135024762163740748) (lf 121510733439179) (lf 121510733439179)) (node (lf 2023663) (lf 936823494652755976) (lf 2023663) (lf 2023663))) (node (node (lf 5838675991) (lf 13087801408) (lf 5838675991) (lf 5838675991)) (node (lf 1581121) (lf 131951865233436) (lf 1581121) (lf 1581121)) (node (lf 942181) (lf 76972189581324) (lf 942181) (lf 942181)) (node (lf 3227941) (lf 8117450174931155845132) (lf 3227941) (lf 3227941))) (node (node (lf 1319063) (lf 1080987066810892384) (lf 1319063) (lf 1319063)) (node (lf 51132458688581) (lf 9150548926545760272430) (lf 51132458688581) (lf 51132458688581)) (node (lf 1925291) (lf 115455096930340) (lf 1925291) (lf 1925291)) (node (lf 3211601) (lf 108856349163556) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1188963496839159812) (lf 107212048007184) (lf 945863679390810160) (lf 1188963496839159812)) (node (lf 61026049810471) (lf 7896134284241535614992) (lf 61026049810471) (lf 61026049810471)) (node (lf 6241820741) (lf 9298167925027583557696) (lf 6241820741) (lf 6241820741)) (node (lf 8121032761) (lf 990899676537126980) (lf 8121032761) (lf 8121032761))) (node (node (lf 114908697059469) (lf 11678277678) (lf 120954064437308) (lf 114908697059469)) (node (lf 66524279136281) (lf 16107044888) (lf 66524279136281) (lf 66524279136281)) (node (lf 68725718605901) (lf 9298122896727891165262) (lf 68725718605901) (lf 68725718605901)) (node (lf 8657838145) (lf 936823494652952584) (lf 8657838145) (lf 8657838145))) (node (node (lf 1946378259) (lf 14362894422) (lf 1946378259) (lf 1946378259)) (node (lf 1614019) (lf 9150593952646429409308) (lf 1614019) (lf 1614019)) (node (lf 1990851) (lf 936853735249412108) (lf 1990851) (lf 1990851)) (node (lf 3195187) (lf 882786895388770324) (lf 3195187) (lf 3195187))) (node (node (lf 4362346521) (lf 9663873040) (lf 4362346521) (lf 4362346521)) (node (lf 114912858300559) (lf 116560447045686) (lf 114912858300559) (lf 114912858300559)) (node (lf 7449731119) (lf 936853736994242598) (lf 7449731119) (lf 7449731119)) (node (lf 3440987) (lf 114354578489380) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 1597575) (lf 3342697) (lf 801731997163995174) (lf 1597575)) (node (lf 160535408844834) (lf 783705505100316688) (lf 160535408844834) (lf 160535408844834)) (node (lf 62127843418129) (lf 12482871354) (lf 62127843418129) (lf 62127843418129)) (node (lf 16175145169) (lf 108864469516336) (lf 16175145169) (lf 16175145169))) (node (node (lf 42332338626571) (lf 95668450738200) (lf 7674728338052042227762) (lf 42332338626571)) (node (lf 1466419) (lf 783712100156669976) (lf 1466419) (lf 1466419)) (node (lf 1761367) (lf 119860995244116) (lf 1761367) (lf 1761367)) (node (lf 16846250203) (lf 1044949469739343952) (lf 16846250203) (lf 16846250203))) (node (node (lf 5570256915) (lf 107214598144054) (lf 945866980207509578) (lf 5570256915)) (node (lf 94905178124558541550665770) (lf 6862972507520915324956) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 139103322218653) (lf 12818743391) (lf 139103322218653) (lf 139103322218653)) (node (lf 3211529) (lf 936825693676011532) (lf 3211529) (lf 3211529))) (node (node (lf 51131384569877) (lf 138551552344140) (lf 51131384569877) (lf 51131384569877)) (node (lf 12027736550504384708614) (lf 7822284274044454305838) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15638257831) (lf 909832138022010900) (lf 15638257831) (lf 15638257831)) (node (lf 3473729) (lf 8560117993903508357140) (lf 3473729) (lf 3473729)))) (node (node (node (lf 4630683653) (lf 3375485) (lf 936842186350624810) (lf 4630683653)) (node (lf 8486322024707295297670) (lf 837748700628860944) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 50033618231379) (lf 113262583201856) (lf 50033618231379) (lf 50033618231379)) (node (lf 68727597867093) (lf 1044940128856637490) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 3154255887) (lf 117658683621400) (lf 891813889074315320) (lf 3154255887)) (node (lf 12349489300) (lf 1008901980485435416) (lf 12349489300) (lf 12349489300)) (node (lf 8120885273) (lf 136355548954736) (lf 8120885273) (lf 8120885273)) (node (lf 1056863) (lf 666607514862911496) (lf 1056863) (lf 1056863))) (node (node (lf 10182981044251920580612) (lf 954865386523361338) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1423205656265465914) (lf 9297996768450533867548) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 1843297) (lf 909801897895477256) (lf 1843297) (lf 1843297)) (node (lf 3391773) (lf 7674674273965792755724) (lf 3391773) (lf 3391773))) (node (node (lf 990879889489084564) (lf 1008923975214694486) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 129207314800843) (lf 1008901980485681198) (lf 129207314800843) (lf 129207314800843)) (node (lf 16712016103) (lf 101161445556260) (lf 16712016103) (lf 16712016103)) (node (lf 3162443) (lf 8117513229723985657876) (lf 3162443) (lf 3162443)))) (node (node (node (lf 13355786375) (lf 878297594512916496) (lf 1044936275599491120) (lf 13355786375)) (node (lf 15772016811) (lf 116557896908816) (lf 15772016811) (lf 15772016811)) (node (lf 8929188018558074372242) (lf 9150512907644345892928) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16577781975) (lf 108864469516348) (lf 16577781975) (lf 16577781975))) (node (node (lf 26939175854093) (lf 89620667269148) (lf 107759924707388) (lf 26939175854093)) (node (lf 135802102669491) (lf 963875879145439256) (lf 135802102669491) (lf 135802102669491)) (node (lf 121510733373595) (lf 1080987063388209228) (lf 121510733373595) (lf 121510733373595)) (node (lf 1958079) (lf 828737101985349640) (lf 1958079) (lf 1958079))) (node (node (lf 14429642899) (lf 1080969474624847936) (lf 14429642899) (lf 14429642899)) (node (lf 96718788228421268288176160) (lf 954848888547278876) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 1892581) (lf 765688908842614796) (lf 1892581) (lf 1892581)) (node (lf 3162407) (lf 7674755338759085572108) (lf 3162407) (lf 3162407))) (node (node (lf 1269903) (lf 1135030262339436640) (lf 1269903) (lf 1269903)) (node (lf 44535388872717) (lf 9298167915131978907694) (lf 44535388872717) (lf 44535388872717)) (node (lf 15772246187) (lf 127550328922148) (lf 15772246187) (lf 15772246187)) (node (lf 3195219) (lf 7785021476) (lf 3195219) (lf 3195219)))) (node (node (node (lf 1138699) (lf 954870333050617872) (lf 990900775847247920) (lf 1138699)) (node (lf 96218744414351) (lf 9298086833846011674640) (lf 96218744414351) (lf 96218744414351)) (node (lf 5704818709) (lf 13825065036) (lf 5704818709) (lf 5704818709)) (node (lf 1153058410315186360) (lf 107759924928580) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 114909770817677) (lf 927837191689322542) (lf 7674755369545411149892) (lf 114909770817677)) (node (lf 12953526455) (lf 117653516156952) (lf 12953526455) (lf 12953526455)) (node (lf 68725987057741) (lf 9150666037728258162766) (lf 68725987057741) (lf 68725987057741)) (node (lf 17249050817) (lf 8560172030501967134728) (lf 17249050817) (lf 17249050817))) (node (node (lf 10537361555) (lf 15033983072) (lf 10537361555) (lf 10537361555)) (node (lf 1613893) (lf 7084369475098456277038) (lf 1613893) (lf 1613893)) (node (lf 7852597349) (lf 990896930777956364) (lf 7852597349) (lf 7852597349)) (node (lf 3359031) (lf 747678909788897300) (lf 3359031) (lf 3359031))) (node (node (lf 6510092321) (lf 963849490866044944) (lf 6510092321) (lf 6510092321)) (node (lf 113813078204559) (lf 136351656640566) (lf 113813078204559) (lf 113813078204559)) (node (lf 16175194287) (lf 105014501474342) (lf 16175194287) (lf 16175194287)) (node (lf 3293533) (lf 909834881834975268) (lf 3293533) (lf 3293533)))))) (node (node (node (node (node (lf 155659) (lf 3440993) (lf 945870276460675108) (lf 155659)) (node (lf 15100813457) (lf 1134986279256260624) (lf 15100813457) (lf 15100813457)) (node (lf 8781650092566125265038) (lf 1008906378532192310) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16040714415) (lf 882798991828877354) (lf 16040714415) (lf 16040714415))) (node (node (lf 10403029131) (lf 1008913528579162128) (lf 111058459639856) (lf 10403029131)) (node (lf 1071961176664260750) (lf 8855401004873196158992) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 64327135043605) (lf 16107044940) (lf 64327135043605) (lf 64327135043605)) (node (lf 2056315) (lf 108864469893190) (lf 2056315) (lf 2056315))) (node (node (lf 936836693155233932) (lf 1008913530592428078) (lf 7748569367438147846212) (lf 936836693155233932)) (node (lf 16711622839) (lf 981897974504865816) (lf 16711622839) (lf 16711622839)) (node (lf 68725718556701) (lf 9150666041026793046100) (lf 68725718556701) (lf 68725718556701)) (node (lf 17248952513) (lf 945830696323792904) (lf 17248952513) (lf 17248952513))) (node (node (lf 14698111123) (lf 16913031292) (lf 14698111123) (lf 14698111123)) (node (lf 11953940565910645915652) (lf 7084387489496965791790) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 6778560549) (lf 76973599350796) (lf 6778560549) (lf 6778560549)) (node (lf 3359035) (lf 936830091722620948) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1597587) (lf 3506545) (lf 7453367402570055188518) (lf 1597587)) (node (lf 56628540203047) (lf 9297942718657935556624) (lf 56628540203047) (lf 56628540203047)) (node (lf 132506252353743) (lf 131953878499386) (lf 132506252353743) (lf 132506252353743)) (node (lf 7852679219) (lf 115461539381296) (lf 7852679219) (lf 7852679219))) (node (node (lf 9887797105876965343236) (lf 107214866432024) (lf 936849882932019256) (lf 9887797105876965343236)) (node (lf 12550856883) (lf 1008892084880637976) (lf 12550856883) (lf 12550856883)) (node (lf 135804116066455) (lf 119861129461846) (lf 135804116066455) (lf 135804116066455)) (node (lf 68727732084829) (lf 1044950569250971730) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 14161191059) (lf 1080963977066709046) (lf 14161191059) (lf 14161191059)) (node (lf 138001260109979) (lf 8855220867485170778140) (lf 138001260109979) (lf 138001260109979)) (node (lf 1135028616763703452) (lf 666607518017028104) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 3293453) (lf 76969840869388) (lf 3293453) (lf 3293453))) (node (node (lf 85837127663781805736280076) (lf 1080977173353726030) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 963883583311200390) (lf 9298023799943902789678) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 15503777959) (lf 945837291984273428) (lf 15503777959) (lf 15503777959)) (node (lf 3195205) (lf 7453367392674450538516) (lf 3195205) (lf 3195205)))) (node (node (node (lf 10000375941) (lf 3359103) (lf 882798993238163498) (lf 10000375941)) (node (lf 12349390984) (lf 105562780467216) (lf 12349390984) (lf 12349390984)) (node (lf 102158438020456222074355730) (lf 131954281152576) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 13724936103172250566740) (lf 891817741928415288) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 9731956875) (lf 131952334995480) (lf 8117504242315940200504) (lf 9731956875)) (node (lf 1499191) (lf 100060658843672) (lf 1499191) (lf 1499191)) (node (lf 1549304248956272724) (lf 1117005965339246668) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 2105591) (lf 7674512142180183867400) (lf 2105591) (lf 2105591))) (node (node (lf 14295408787) (lf 1080966176089964602) (lf 14295408787) (lf 14295408787)) (node (lf 516155) (lf 9150449837458353291292) (lf 516155) (lf 516155)) (node (lf 1153045214564942032) (lf 990866691188293640) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3359007) (lf 909804095509331980) (lf 3359007) (lf 3359007))) (node (node (lf 270351) (lf 1135024766928781398) (lf 270351) (lf 270351)) (node (lf 981897982089117834) (lf 8265069182209072152622) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1117024664621465828) (lf 108864469516324) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3440973) (lf 91263491948580) (lf 3440973) (lf 3440973)))) (node (node (node (lf 13356032135) (lf 837748700024881168) (lf 114354578489392) (lf 13356032135)) (node (lf 1400973) (lf 136349106503696) (lf 1400973) (lf 1400973)) (node (lf 5704933445) (lf 8265105220901695832128) (lf 5704933445) (lf 5704933445)) (node (lf 66528440393833) (lf 909834889686761540) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 44533509398541) (lf 981874339434151964) (lf 990902974870536252) (lf 44533509398541)) (node (lf 9076653869361651925158) (lf 1135012667535654936) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9224371956933029609626) (lf 1135043453861691468) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 8658067553) (lf 74774575710216) (lf 8658067553) (lf 8658067553))) (node (node (lf 31337759285257) (lf 1135012667535679552) (lf 31337759285257) (lf 31337759285257)) (node (lf 140750441922720) (lf 1116978477548535836) (lf 140750441922720) (lf 140750441922720)) (node (lf 1925351) (lf 76972189777932) (lf 1925351) (lf 1925351)) (node (lf 3309867) (lf 8117504218126684389388) (lf 3309867) (lf 3309867))) (node (node (lf 8191210140627507527822) (lf 1135043456478969976) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1695823) (lf 8855274924974350483510) (lf 1695823) (lf 1695823)) (node (lf 2072805) (lf 860285396503117862) (lf 2072805) (lf 2072805)) (node (lf 3178841) (lf 936849882931986468) (lf 3178841) (lf 3178841))))) (node (node (node (node (lf 1138821) (lf 3539297) (lf 127551134302244) (lf 1138821)) (node (lf 319523) (lf 85771570872336) (lf 319523) (lf 319523)) (node (lf 62127843434573) (lf 9298167919530025418806) (lf 62127843434573) (lf 62127843434573)) (node (lf 62129454063665) (lf 93466273767466) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 13624270987) (lf 1116999919636250640) (lf 114356994572336) (lf 13624270987)) (node (lf 62126769446959) (lf 9150566924451595370512) (lf 62126769446959) (lf 62126769446959)) (node (lf 121510330671253) (lf 117661569302606) (lf 121510330671253) (lf 121510330671253)) (node (lf 8255135803) (lf 1044946177043005514) (lf 8255135803) (lf 8255135803))) (node (node (lf 1543675923) (lf 1135014320159031342) (lf 8117513256112264724548) (lf 1543675923)) (node (lf 1531963) (lf 1008923970718318616) (lf 1531963) (lf 1531963)) (node (lf 139103322218715) (lf 9150666042126304673878) (lf 139103322218715) (lf 139103322218715)) (node (lf 3187075) (lf 7674512144379207122956) (lf 3187075) (lf 3187075))) (node (node (lf 8043618171440365453450) (lf 117660831105100) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 125357547602052) (lf 7822257252446690033710) (lf 125357547602052) (lf 125357547602052)) (node (lf 1892455) (lf 860280997248581652) (lf 1892455) (lf 1892455)) (node (lf 3522875) (lf 81371645476884) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1409359877) (lf 3277173) (lf 8117504232420335550502) (lf 1409359877)) (node (lf 10847144912192639614982) (lf 819734302119346192) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 131956429430990) (lf 1008908577555447866) (lf 131956429430990) (lf 131956429430990)) (node (lf 16577880243) (lf 127556167467056) (lf 16577880243) (lf 16577880243))) (node (node (lf 9731940485) (lf 1597464) (lf 7674728341350577111096) (lf 9731940485)) (node (lf 16308986035) (lf 864786790262095896) (lf 16308986035) (lf 16308986035)) (node (lf 1108007568553853078) (lf 123159932829786) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 14020102025499227422780) (lf 120954064461916) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 14161240211) (lf 1135014320695902262) (lf 14161240211) (lf 14161240211)) (node (lf 1126004372998013082) (lf 819740899189112860) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 778331) (lf 860278797419986952) (lf 778331) (lf 778331)) (node (lf 3522833) (lf 990868890009862156) (lf 3522833) (lf 3522833))) (node (node (lf 121506572230805) (lf 963886881576763476) (lf 121506572230805) (lf 121506572230805)) (node (lf 1663051) (lf 117659421818926) (lf 1663051) (lf 1663051)) (node (lf 13282196226605860044900) (lf 81371645861908) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3342661) (lf 8560172037099036901396) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1105927) (lf 3506559) (lf 936846584397054000) (lf 1105927)) (node (lf 15570763912) (lf 7896071233846752313360) (lf 15570763912) (lf 15570763912)) (node (lf 133605361361107) (lf 963875879145537600) (lf 133605361361107) (lf 133605361361107)) (node (lf 7986667575) (lf 990896933730746424) (lf 7986667575) (lf 7986667575))) (node (node (lf 11745222795) (lf 138549404860440) (lf 8560280143281303289912) (lf 11745222795)) (node (lf 65424633258023) (lf 102259682131992) (lf 65424633258023) (lf 65424633258023)) (node (lf 104575551798932480008470554) (lf 1135023662652096588) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 2056439) (lf 74770012209160) (lf 2056439) (lf 2056439))) (node (node (lf 954848892909928580) (lf 1135014320964337722) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1564859) (lf 117658213859356) (lf 1564859) (lf 1564859)) (node (lf 1153045214564843680) (lf 860268902083624972) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3522847) (lf 76973599064076) (lf 3522847) (lf 3522847))) (node (node (lf 516111) (lf 1117012567442522202) (lf 516111) (lf 516111)) (node (lf 44535388921925) (lf 9150539919346505515054) (lf 44535388921925) (lf 44535388921925)) (node (lf 1958123) (lf 114362027737124) (lf 1958123) (lf 1958123)) (node (lf 3457359) (lf 101158828245028) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1188959098322862084) (lf 10939924496) (lf 891820483057057840) (lf 1188959098322862084)) (node (lf 61026184060971) (lf 1080943082922934288) (lf 61026184060971) (lf 61026184060971)) (node (lf 64327135158341) (lf 9150566950839874437184) (lf 64327135158341) (lf 64327135158341)) (node (lf 66528306077753) (lf 945863686705791044) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 82209907429036952849072140) (lf 1116982328255512604) (lf 1044949469739221052) (lf 82209907429036952849072140)) (node (lf 1515577) (lf 14362001432) (lf 1515577) (lf 1515577)) (node (lf 68725987057755) (lf 8043744299713359953998) (lf 68725987057755) (lf 68725987057755)) (node (lf 8658034753) (lf 8117396129536604045320) (lf 8658034753) (lf 8658034753))) (node (node (lf 3825410057) (lf 1597516) (lf 3825410057) (lf 3825410057)) (node (lf 581699) (lf 8265105201110486532124) (lf 581699) (lf 581699)) (node (lf 1990891) (lf 891789698409218060) (lf 1990891) (lf 1990891)) (node (lf 3244337) (lf 765693303332306964) (lf 3244337) (lf 3244337))) (node (node (lf 4362346525) (lf 819734300642705424) (lf 4362346525) (lf 4362346525)) (node (lf 100949364644900102929432590) (lf 9150449851752004452406) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7584211023) (lf 882810541465698342) (lf 7584211023) (lf 7584211023)) (node (lf 3342681) (lf 107756703416356) (lf 3342681) (lf 3342681))))) (node (node (node (node (lf 1138823) (lf 3178857) (lf 891803990382477350) (lf 1138823)) (node (lf 1400995) (lf 6862972500923845558288) (lf 1400995) (lf 1400995)) (node (lf 62127843434513) (lf 8265006138411358617658) (lf 62127843434513) (lf 62127843434513)) (node (lf 16175194345) (lf 6375833648) (lf 16175194345) (lf 16175194345))) (node (node (lf 7453250302387237781643) (lf 1135014318145765392) (lf 127551134302256) (lf 7453250302387237781643)) (node (lf 1369155863667154990) (lf 9298167898639304491024) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 117112082825364) (lf 136353267253326) (lf 117112082825364) (lf 117112082825364)) (node (lf 16980598971) (lf 945870277333106768) (lf 16980598971) (lf 16980598971))) (node (node (lf 3422740499) (lf 878307492667850806) (lf 8117504252211544850506) (lf 3422740499)) (node (lf 32439015923739) (lf 1117015860944044056) (lf 32439015923739) (lf 32439015923739)) (node (lf 139103053766813) (lf 12818571300) (lf 139103053766813) (lf 139103053766813)) (node (lf 3293443) (lf 76969840771084) (lf 3293443) (lf 3293443))) (node (node (lf 33537319477261) (lf 131952334995532) (lf 33537319477261) (lf 33537319477261)) (node (lf 12027736550504854511682) (lf 9297996778346138517550) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16040927463) (lf 882810540257738772) (lf 16040927463) (lf 16040927463)) (node (lf 3375425) (lf 7674674278363839266836) (lf 3375425) (lf 3375425)))) (node (node (node (lf 2483134469) (lf 3449251) (lf 801734196187250730) (lf 2483134469)) (node (lf 12282290311) (lf 9297978747454954586128) (lf 12282290311) (lf 12282290311)) (node (lf 1080987069898670224) (lf 9298167921729048674362) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 1126035163082014898) (lf 882810542271004722) (lf 1126035163082014898) (lf 1126035163082014898))) (node (node (lf 1171471) (lf 13086851096) (lf 882806689819557944) (lf 1171471)) (node (lf 133603213598867) (lf 954858784151683096) (lf 133603213598867) (lf 133603213598867)) (node (lf 5839167513) (lf 131956428636256) (lf 5839167513) (lf 5839167513)) (node (lf 17249050845) (lf 8117197971152999383048) (lf 17249050845) (lf 17249050845))) (node (node (lf 46731190542357) (lf 107214866579514) (lf 46731190542357) (lf 46731190542357)) (node (lf 68723570860061) (lf 7822257242551085383708) (lf 68723570860061) (lf 68723570860061)) (node (lf 1827035) (lf 860288693024784392) (lf 1827035) (lf 1827035)) (node (lf 3326229) (lf 7231952416195958210572) (lf 3326229) (lf 3326229))) (node (node (lf 121506840682637) (lf 1117009268907638868) (lf 121506840682637) (lf 121506840682637)) (node (lf 99739700883462732043010058) (lf 136351119769646) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1621361844068098148) (lf 6375735332) (lf 1621361844068098148) (lf 1621361844068098148)) (node (lf 3260743) (lf 909808496374530068) (lf 3260743) (lf 3260743)))) (node (node (node (lf 9597689991) (lf 734172510832263184) (lf 909828284765110320) (lf 9597689991)) (node (lf 10994736881380117200906) (lf 9298023783451228373008) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 133605361344659) (lf 1135012667535753280) (lf 133605361344659) (lf 133605361344659)) (node (lf 16712130743) (lf 101162855161912) (lf 16712130743) (lf 16712130743))) (node (node (lf 13892968591) (lf 864780749122306076) (lf 945863679390810172) (lf 13892968591)) (node (lf 93696104730989123407757334) (lf 105558217064472) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 138003542139091) (lf 1008926169741606988) (lf 138003542139091) (lf 138003542139091)) (node (lf 2023647) (lf 1044909887320260616) (lf 2023647) (lf 2023647))) (node (node (lf 3691175943) (lf 105564055633984) (lf 3691175943) (lf 3691175943)) (node (lf 35738222010417) (lf 136349911810076) (lf 35738222010417) (lf 35738222010417)) (node (lf 942183) (lf 860278797688422412) (lf 942183) (lf 942183)) (node (lf 3260709) (lf 8560172032700990390284) (lf 3260709) (lf 3260709))) (node (node (lf 1319055) (lf 1080987068958376032) (lf 1319055) (lf 1319055)) (node (lf 42336231399437) (lf 8265123225404600696878) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040943819) (lf 120959097602084) (lf 16040943819) (lf 16040943819)) (node (lf 3244369) (lf 114354578391076) (lf 3244369) (lf 3244369)))) (node (node (node (lf 9731907719) (lf 927831143100301328) (lf 990899676335603760) (lf 9731907719)) (node (lf 91277957943850287122169870) (lf 8043708236831480463376) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 7852499029) (lf 9150666030031676768320) (lf 7852499029) (lf 7852499029)) (node (lf 136905775456441) (lf 1044942878508122180) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 114908697059465) (lf 13087653934) (lf 127551134302268) (lf 114908697059465)) (node (lf 66524816023577) (lf 16643981336) (lf 66524816023577) (lf 66524816023577)) (node (lf 51133398229021) (lf 9150566958536455831630) (lf 51133398229021) (lf 51133398229021)) (node (lf 17249050873) (lf 990866690986704904) (lf 17249050873) (lf 17249050873))) (node (node (lf 3959660571) (lf 14631067738) (lf 3959660571) (lf 3959660571)) (node (lf 1630403) (lf 9298167905236374257692) (lf 1630403) (lf 1630403)) (node (lf 1990819) (lf 936825694683004940) (lf 1990819) (lf 1990819)) (node (lf 3227955) (lf 909808493555646484) (lf 3227955) (lf 3227955))) (node (node (lf 6509830169) (lf 79169937670160) (lf 6509830169) (lf 6509830169)) (node (lf 131405666967751) (lf 117659958689846) (lf 131405666967751) (lf 131405666967751)) (node (lf 16175194347) (lf 945860936248999974) (lf 16175194347) (lf 16175194347)) (node (lf 3473755) (lf 115454224334884) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 1204363) (lf 3285391) (lf 7674674288259443916838) (lf 1204363)) (node (lf 1315106069256880132) (lf 7822203192758487072784) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 62128917192721) (lf 113262180548666) (lf 62128917192721) (lf 62128917192721)) (node (lf 17248952529) (lf 108858027065392) (lf 17248952529) (lf 17248952529))) (node (node (lf 42333143932939) (lf 107214061027352) (lf 882803391284674610) (lf 42333143932939)) (node (lf 32439284424723) (lf 837755296490422296) (lf 32439284424723) (lf 32439284424723)) (node (lf 5839151175) (lf 123159530176596) (lf 5839151175) (lf 5839151175)) (node (lf 16846250171) (lf 114362028032080) (lf 16846250171) (lf 16846250171))) (node (node (lf 5570453523) (lf 927841589735833654) (lf 8560280156475442823248) (lf 5570453523)) (node (lf 94905178124558541550665754) (lf 7084333436405832597532) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 139103053717661) (lf 860264503768612872) (lf 139103053717661) (lf 139103053717661)) (node (lf 3260681) (lf 1044912086343516172) (lf 3260681) (lf 3260681))) (node (node (lf 51131384569869) (lf 963883583041880142) (lf 51131384569869) (lf 51131384569869)) (node (lf 98531217821735768159698950) (lf 7896071250339426730030) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16040911047) (lf 909808494965243924) (lf 16040911047) (lf 16040911047)) (node (lf 3506497) (lf 828743703081713684) (lf 3506497) (lf 3506497)))) (node (node (node (lf 4630814725) (lf 3391869) (lf 990885382684377130) (lf 4630814725)) (node (lf 12416508041) (lf 7600896307069098344464) (lf 12416508041) (lf 12416508041)) (node (lf 102158438020456222141603906) (lf 116561118134336) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 13724936103172250681444) (lf 105015306780722) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 5301739535) (lf 117660831105048) (lf 7674755362948341383224) (lf 5301739535)) (node (lf 1507506) (lf 1080959575597105176) (lf 1507506) (lf 1507506)) (node (lf 8120967253) (lf 138554572243056) (lf 8120967253) (lf 8120967253)) (node (lf 1007727) (lf 6567707497755597504520) (lf 1007727) (lf 1007727))) (node (node (lf 10182981046450943836164) (lf 981886984287633466) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1423205656064114716) (lf 105563585773596) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 6510321745) (lf 936853734980976648) (lf 6510321745) (lf 6510321745)) (node (lf 3440925) (lf 8117396131735627300876) (lf 3440925) (lf 3440925))) (node (node (lf 990879889489084556) (lf 1008923977362178134) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 120410416439435) (lf 1080959575597350958) (lf 120410416439435) (lf 120410416439435)) (node (lf 136905372803301) (lf 12818284580) (lf 136905372803301) (lf 136905372803301)) (node (lf 3244363) (lf 945837293393559572) (lf 3244363) (lf 3244363)))) (node (node (node (lf 11208351879) (lf 819744752043212816) (lf 101162854842416) (lf 11208351879)) (node (lf 12550758539) (lf 117657408552976) (lf 12550758539) (lf 12550758539)) (node (lf 8929206032956583854226) (lf 9298086860234290741312) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16577781943) (lf 114355585286204) (lf 16577781943) (lf 16577781943))) (node (node (lf 26939175854089) (lf 107212853313564) (lf 909835981346619452) (lf 26939175854089)) (node (lf 101717107859607) (lf 981890277923356696) (lf 101717107859607) (lf 101717107859607)) (node (lf 138003407855819) (lf 1117015860944044108) (lf 138003407855819) (lf 138003407855819)) (node (lf 9445859000902036996286) (lf 74770817613832) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 12282159239) (lf 1116998271643877440) (lf 12282159239) (lf 12282159239)) (node (lf 96718788228421268019740704) (lf 963856087936237596) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 1925349) (lf 105012756086796) (lf 1925349) (lf 1925349)) (node (lf 3211559) (lf 7748542315054057996300) (lf 3211559) (lf 3211559))) (node (node (lf 1564827) (lf 1135030264486920288) (lf 1564827) (lf 1564827)) (node (lf 51132727140365) (lf 9150666020136072118318) (lf 51132727140365) (lf 51132727140365)) (node (lf 1974507) (lf 12818743332) (lf 1974507) (lf 1974507)) (node (lf 3227987) (lf 97860561813540) (lf 3227987) (lf 3227987)))) (node (node (node (lf 2885787659) (lf 963877532305375248) (lf 1044943972181000240) (lf 2885787659)) (node (lf 131403384971431) (lf 7896161305839299887120) (lf 131403384971431) (lf 131403384971431)) (node (lf 7852433429) (lf 14227767372) (lf 7852433429) (lf 7852433429)) (node (lf 140754200477880) (lf 909835989198389318) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 114909770817673) (lf 927848737299611694) (lf 7748542345840383574084) (lf 114909770817673)) (node (lf 1515703) (lf 123151745384472) (lf 1515703) (lf 1515703)) (node (lf 53332555702301) (lf 9298239990318203011150) (lf 53332555702301) (lf 53332555702301)) (node (lf 17249018097) (lf 882780301540491272) (lf 17249018097) (lf 17249018097))) (node (node (lf 10537361547) (lf 16107462768) (lf 10537361547) (lf 10537361547)) (node (lf 55531042086981) (lf 100067235512366) (lf 55531042086981) (lf 55531042086981)) (node (lf 7047258181) (lf 990868890211549196) (lf 7047258181) (lf 7047258181)) (node (lf 3424567) (lf 7231889370199221420052) (lf 3424567) (lf 3424567))) (node (node (lf 10805813393) (lf 981863889643962384) (lf 10805813393) (lf 10805813393)) (node (lf 131405532717199) (lf 138550679928886) (lf 131405532717199) (lf 131405532717199)) (node (lf 16040943823) (lf 91267250511910) (lf 16040943823) (lf 16040943823)) (node (lf 3342685) (lf 936856480001851428) (lf 3342685) (lf 3342685)))))))
set_option maxRecDepth 524288 in
private def p31193 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x14cc1f743b786e20eda222c37308893ef623e8fbca2d30d3c90645378a6e45a21b2c34d06c944a61ba9128a3ff085c900518f869e463a8e4c37b23fd46e60fd91c8a32b1bd48ca42578b9a095a8d9c3792365468e31a91b8a33b0de48ce517f86da45fa8c6c2032319466e1bc91a2a3170dbc8c541c386ea070a8b7c37522dd45ae29b919a8a770d4c8b5428586a60a12145c3530515102629d8408871b0dd41c6439186ea0e421c5c37507150f361bc83cc878f0de41e343c586f20f12201c53b0805100629d8400880f14ec20342e786a20b9a175c35105d50bb61a882ec88b30dec22c4331869e0cc2195c34f06550ca61a78328847b085411e446186f6118222dc37b08b50eae1bb83aa896314e425844af8a7212ba256c53909590b961a882e485d30d441745143819e450a15cc2190571099610b826487530ddc1d443a586ee0e921d3c377074d0f261bc83c887970de41e5445f86f6117a254c539095112ae29c84aa86c70d341b14361869a0d822a5c5350a9513a629b84e889cb14dc27244e38a6e138a273c53709cd44f61bc913c8a9314d42a445478a6a151a2a6c5350a9948b610091cca2ef14e48bb518586a24612915c04922ad20de2fe86208e7320dc39c47498e9207423bfc8370efd48a602f81e6a44f190c912c3870f5a20c2911c20106cd488610c86970d220ae290fc0d3019e00a21c3c36d070d487628c854aa0d33e2c83481991e5d486e234847f08f63eaa90cc6950a2e1ae290bc353019645aa90ac1ef066605dc0d2521388e6443a908c0c703cd483e0d287458f461d12906c69706552c3e26184bf096a2c3a905c5f90bee15e2904cfb108d64442903cfc1222611c489151d786da00f409e91d7070d48161bd8375092d480e0bf80ad0375424683d8f8f08e24242900c3790bba15e2196c34f065947fe093845ea3fb0ae4014826323f7062419751f98b4a168436f51f784b20caa151c213054547d61488ba4a31f1a5c196515d8df2463a1b2c6fd06c911761bd845c8e4320043904769a2ba1da28f9c0bd04f10cbe1a7832ea3e30d3c34b832ea3df06040df51ed8a3a10e28f5c1ff0162041a144c353051147a61a6820106c1479e2bf85b2a3cb0a148f1c6050c0215e21c1c36d0705478625e84bb1971477e2bf8386a2030f7c1ee83d32201477625e91db976e31241468a6684af084404182568f5b20043d651d9822a00ec239917922e604f239ac8010e69475e3d787378f2a1cda8eac5670ad21a8a202c5350852033420251d3869a1c241048364a3a31c24104836684ef17c41a58291017a09da8e7c0cb020d473637e8366a3971ba41ad51c98a5a1bc420f8540a38f08141b3512d816202b4896805f005147163f08750a387469c37b86dea383081c8d2454f8e12153a8dfc6770cf21b7a8dec16908fe04f23b9c08304a9042e41c8772820b042c0eb8104a37705a47c2454f8a6a08242a751b98262118216ac34905a91a1634287a6a36f00cc0168f52a32b0d148ca51b580660e121d6c37700c2035c1d642b58052453415a82e8a367060c0bf83c6a36321243b451af83b2079408151ad8a5a15040d191ab900a1cf6420873ca35345743e551a78d261a442bc51a5819604228d1c08b079146862ed83c9078a008434c857886d30d341b4519f82f2134a8b1c53b01ae458a8cec08b0795466e34c844f09c9466629681fd232a15048cbc79f10172034405519583fa0d7a8c9c04722ce00a28c8c34f0d3e463e2fb86dea31b14d428d854a871f14dc1a786a10dbd070e025838e838307040e981c2a317165402a839ca31302442b6856b0ace09940c28028a30f087c8c1c06f0e3b1d4c342c83b0e391a0634286c70d010886106803704411d8e8c18762a30b19840b182e88f7b1ef48c1c8390f4946063058432a2ff160c01e8487071145f630d86170dbd45ee2398115027d45e62c28220a2ef19840b184aca2eb04fc8b9c7570e67207c399517183a21fcc4208748a2df01241c7516d83ae075414486d505d545ae2fe8288a2d31a54272482d8a6a153a38cc3790bba02541e447118afa1c7439087110e3220b440d86430aae16ca8b3c1230242079a8b2c3750b1a0e3a8b1c60708090a1e1a98286a2c314ec3038408a25b06b40d980ad03ce048410a80b5005206b40d9912ca2bf14ec20247b990021ee28aec84910411ec641c87bc8e1f1c3c3d8515b8f6220e440b47c9904a1f223f0c8390ec51c5638a87e0a2b316441cd48198e2220623d9c7110f651dd633685b28ebf1d7c41d8774a2af0dd42c5838e85070d4c1414f1f806600c4016802b1e3e3c648aac375071d3c7e78c858b1e3d1d7641c875ca2a71ddc3b2c8350ec94546404872b904a1caa8a7c15d02c200a28a6c15f02b600a21b3c34d06cd452e05e828d01e145262c48620a28f1e1c424883c86bb0d141ae514580ee01e401451438d9a1b2412d82869627130425f84b316253bbe79f80e31ddd45060ea81db037d43068a090b307ae43028a0c3d907c242b289fcb0319be12ec669513d82fe060c1e5513b8d9a1b2c0d781b503cd44e610a801d0ad608f210fc20d043d44d689a9131226f321420f8a58a26b321c899ccb708362992898c419081e324a897c05f225b018c0f3512b851e0a4c512512980920e427dec46708ea3ef2893c36d08fa0e0a892c1fd06b5) (ReplayFast.packedGroup 6 0x4cb639f873b0e721c6c06f8170a623181c988532b8506078417653298e12152a993c68b0d5d4c96148861496eb4c945ba850919bd4c9628084fd16cd4c8e021807aa643056c172531f8f9e202298ec163095d4c6e16a93198f06211a98bc0bf017a2f22934c6e724d14c5690f8288a6270dec1bc84e2a4ab17ac92a531181ae0a223e9c74b0fa54c3e36286c909ce07748af530386060da436386c926054c363a281a6a6171d0c3c6530982ee1a3442281a6a60f096c1435305868e1e1c38d831f02a20a74174530184620a1414186d526014c0e11882892603078417552ff889245da97ec259246b035c91a52fb8b6620643d352f984064a6a960c34f258147de02191f700514bde0ee8108a5eb01141c652f3830614440df524783fa491a978c18d06594bbe10386fb10590ace12f82b2a5db04dc0d152eb8fe62012974c35d034e4b9e3a1879ea5cb4a341c352e38bde02fc39752658df64992970c70510594b7e0eb882ca5bb4a8c12c836703a6075c95052db8da249ca159c2b300514b6638391c6a4971bec925417f82fa05fc8a252d784b247c294ec17725394b560be817f00514a7619b929ca5a708148e652d1830606fa967c7f30f994b364108614a59706048f852778dd20cd493b52c99e5e3ca41ea8f2aa58f196436f52c587624b0e2fa83eca5831a6c19692bf8c5e1b7a95ec20125771c1c1b352b98b664ade40c8752a56b1b2414452b3a5660f841ec9070a56741dc1eb9082a5631a7c19752af8ea2087a956c0bd0be21cba955c25924e607748f852a982ee0ccc0d352a783da4a94904c337241103be05e828d01dd4a9628086e70a814a8e12c86c50d920cbc0ee9272a54349cc368832ea53f05dc94ec68d06414a6e382854ca5331c1c310529786ba4a563579293905e1e62948c23105d6078429d5255816e072c92a528f80920e32946c75b0f5d4a2e287854aa5131a3c1d884d2a50f01e40578104a50b453417552838d4213a2940c5e30af149fe05780ab005149f627484e7089214a2904c68d0a021b9c904527b851a02f493b5279808e02d293bc35d249e03ba929c5f1051e494a93ac0cb24e709641435253a4a6490430a52718dca14240bc868b07621abc42184d2a4df1fc439d47498e7a1d22422c6af0e8b1d14422526d82f61a3c190526b819647aa934d2090a81499e2c6838aa4cb080c28e854ca4c7080c41652618816153a92fc18309cd49762d383aa90871e54421525b831a1a842735259826e069292bc6d5095d49561908251050d494e0f792518de60d72927c72d0f3d49360658286a497147491d52498dea0d7291bc0cb246d491e37a835d232f465c2a05245a0ee0f7479752438d2a139a920c7a1105148fe103854aa47b081c416523b8406152a91cc5411016209a91bc5fd050d48d63038286a46717d413c5091a4364242773cee108f63b9a918c58b07151d0607681a70e561d02917c7150f55487634584d0a41b0f5c7ff52098d5e20bc40251fd84020da28fbc05700b2079a8f9c1d110251cbe07786150e5e20a28f2c5fb080d477e3458848a3b302fc07851cb9fa6160c7ee51bd819e0a0a8dac5fd05091e3e3c7880ea35b094419051a1843247f2896c04722590ad61a882b4a33f0d4c8f2519983e246b28bcc031230d45b690d9208a2bb00bc8de5159868a46628a5c5352439449e01991de8d271a4c8ae5125869647ca428c35323ed213e1a291ca909b08348ec484b86da46d23b9c5cd0ee52126297919e908307648b6483f86de456241dc03b22f120e62c2821e906b0de48d048258dee1ae2406c581043d086e106821a86bf0d141af4255842209521ddc371077520060fc914a8a8314b42a0439786de0e5a1cec36f07390b5e1a482d6845f083c117422b841e08aa116c20f045908a6107822884f30d2c13c43b986e20ee216cc34905b10b4e1a482d285a30d24168431d868e0c7213dc34b04f50876106821c84a7084412942a584260a92150c21305411fe61a2912486b70d141ad438586da0e123d1c03d224d0e061b6838087130db41c4444386e6110a1ccc36f07310e6e1b7839a873f0dbc1cf443f86e610fa223c373088d11061b98440899f14bc26744d38a5e134a1f6c53307d91d2e3d1874a8f431e8c3d0478f8f461e3a3c1c7a30f051db63d1876c8e5f1e8c39741d1901a07423a1c80d0e851f4640687d08f2b20343fc472d901a1cb2005c79500151e4e3ca87928ee31e543b8475b8f2a1d6a391c7950e451dee3ca877a8e2f200438b47fd90021ff23f6c8010fd91c9e40087268fc720043f14823904a208a3e7c8250f9d1dae412876a905f210441f47f390821fca3e2c8410f891e26420878890232124408471b90921c6a3f8c8490fe11f2e42487ca8f0f21243c3477d90921df240fc81f105d1fae40f87ea8f23207c3c84785903e1e123ebc8350fad1efe41a87be8edf20d43b74725906a1c923f4c83b0fd11f5641d87d48e9f20e43a7470d90721c323edc8390fb51b0e42686c2908f2144361481590961b0a409c84f0d85204642386c28ab7204c2ad474f9022156a3a6c8150ab507463a681d08e971d3c0e847478e96074238dc74703a1002e38d800a8e2f1c5c00547138e26002a386c70d00154806025848f07210c6e1a3831a863f0d1c18f4321868e0c82268c52f09a10fae29983ea87df)) (q (ReplayFast.packedGroup 6 0x37ae9a18c930822298a6f3c35106a6378e2d38067047936c66d886750ce23ac26d8ce510cda39526c6c5d323390cfe2c581c286270c4c6c6833f1bde355e2c681c29a5f01ec68cc01701690cfe6fb8df9062636346d886d3069e077c1a9803f251a0f841ea8d571be6174c023808b233a09942728de327aa379c68c87570f2234bc05a81911bd60c4419f86a91bf934be6d88df71bf24a341ea8df307c2355c2e983db1bea00fc68c87590e42466c1f88df101b603ec697805300dd4a366fb8df9251a12046fe528d9b62480601f8587251937ee3ad821e9bef36c41898d8d1bee37ec9008def007e161c9ed53eb82de01c29f4c1b9029d48062c59200a7cb02043ac872701514f861f887189bef4f846fb83131b1a36c49f28def27cf012c247838ca7cb160401f846727c74b9410f53db843e1d643d693da872f16441cb53e1862636342458db10b0218fc6f7803f043e1d643d68db1007e16049edc38708f637f231fc04b07190c4e31f8312a7b313548ce53cb80ba0eaa189d3d927c21d5c40f8db100761d6439a813f27b637f418993cb0c8a0ce46f553db9b6200ec9ec93e10eb21cd409e857b0b0e37bc9db93daa7c34e9c6d853df8b221d3a31fc47f1bf90c4e6d883131bf6160431f803b043e1d5c40f8dfd27964f76336847f0c851db624383868c7f0c4c6fd8dfd0cda36c41898dfb0b0208743ab881f0eb21c9c6c6876d061a37f49e582bb1bce37ac1a78353069a306c31f864306220cdc2318de3168e17541338149071a09946ab8def00fa025401b80a907ae37ca894c757103e18fa6f4c35106a60d345be82f5155d1db612483139b621db46fe93cb1b620c4c01d821f0eae207c3ac8735225211fc6f453cb8c4e4f2c6f34de986264f641a8834d1bd22faa9ecc115022637dc9ea8de69bd3190c6d8803b027a4f7417a8de8a25336c4189803b043e1d6439a912927b2379c089847f27bb36c401d813d048a4f6e0b48d2ea7b336c4189803b043e1d5c40f87510fb64f2c9ea8df708e6213408a93d78c864f4625e8442a25336c4189803b043e1d5c40f81331bd20b049e593d51bee11cc426864502ce1a9469793d12252355a9eac34f06a24f4e098863505714f462c493b71bde0f741eb8df51be618749e7c5d30bd14f362c593b6a25336c4189803b2252087c6f48757103e04cc16093cb279d44a623184871bde162c89453cb869e0d443118625057204c46fb43139b1a36c41a783510626379c15d81251bd237f415c85850c464f2c9e6821f0eae207c9e7c6710c854f366d8802b007e455c6f753cb869e0d4409282b90c6a37dc2348dfc86270c4c14e8de5848a0afa68ccdb1043e1db62c28dfc86270c4c6f2433d8eda211a189cdb11a5e00c46f58d19069e07941a181d906a20d4c1a6821b0eaa1dbc19e8d570202038c51c8a2b14320a6c12383130be20c344f98a550c9a4dc43759318867b36c4697803104361d5c3c887510fc237ac0f281d9008e099c6f183110b120cec12b833d032237cc352808b0ba6466c2f480b508560422392c7250ea94f262c8805307394f1e01d813d22e6087a9e2c6cd0db21a0a9e1c59123cd4f062cd83aaa77f18ac08f8442a77b1b3436c867ea777087c32193b9903e1d5a9dbc04522a94ed63138642a64b17c499251e5885647929d9c3470d1a20429d8c77d0f2d4ebe3d08846a51b0e04946821ea75b085c10a8284a57f18cc95f53ab8d1a1aba9d4c029243e4c1a9d3c03b04354e9605181ed034d4e8e143828904ba08d42bc53a188524b86364882c885b081c21692e0a73f075c8af539d8baa17a29cdc1db09d14b0e06292c2a733202c3ca8541038a134a9cbc0710e3b1c7410f438380a200cc038868507054e560c686a109c94e4e37b867ea7231c0433f538f818e0324014538d8e0248ea18fc1770d1a0c7a9c5c6e709de15029c4c4ed0762103488b5387886620b29c2c64f02b20b5a94fc337253e4dc43c5c77f0f154e0e2849308a7031d6c3a6537f840a0d829bec587070d4c2619b9308a6f71a3493442a9a29a00a415482e8a6f30ab41965377a29e12ba8c9c089042e464a9bac55f0b8d4ce60f89338a6e708141848360a6e30bd49b7c1530c9a0b5a8f0caf323c232a29acd35915ed4db61a3868d0bde20429b5c16309614da619b9268a6cf4d9465684c515dd4d9625c84bb15ed4d8e262913e825704bc09581e696e313f427f84ed16e14d8622484a8a6bf4d7c27e850115494d7e58284ff15554d760a581baa6b713046515359897e2bb25b6c4fd09fe13ec5b6535782a60554601535586121b241b45353830206ea9a8c2030a3615229a7d34f152a103453d534f8836104467d534d869e06040f3534b83020cba9a4ca67197a105c64b51498d8a1a6c34f91490af14d1e52a841518b94d1630380d7080d4bee97d8384a49307f4924533d8bca4cf29a1c40d0836296a99ec40b24ca4cf48f580cd26834d04689913119bd4d0699f8ce3081a33f299fc41919114cf699e8a9515321064538533da67a106c20f8ce2a67b344c20e8cdea67707e413b86f323621e5c1af533982ee1a3c27883212616069a99bc1ed0dca028c95652cd90224b3296bc18125ad4cd612c832ea5c71bc40fd92e2a667056432781d10f020b52998c44909594cb60bb834703da4cb40d080dd01c64cbe3a3873902e1) (ReplayFast.packedGroup 6 0x1a141c3476d8eda05bc0b58d248edb160c01f821f0eb21eb439080710eda349209ccdc31a7238646cb85850062059c10f87590e6a1c8403680db01c635a405a8191109a04e4737811327aa38da333c63906a20d4c2ce823d002e013c00682430cce370c69c8e190b0a00c410f87590e421e4c3ba80db01c635a469dc1b901691e4e2c28d390062087c3ab87910eb21c8470c8017009e0034739879302de01b406d80b5032234ec72c47938b0a34e4018821f0eb21c8470c804f1ad2038c3bac16f00d9199e1a883530b3a08f400b804f001a090412186670eea120423793db1d451dd62c1877500660e1c68d87af01b61d6c3c98d43043e36d40718d529a8702d40c8821f1b7e36d46eb8d3b86ae1aa41a047758b0634ea333c58306a20d4c2ce823d0032005c027800d0482090c3338775037202d406d8d1b1a773a1c6954d1b8066346a3bac5830eea36d46958d530066038c68dc3870d0a01ba3bac5831d0d199e2c1846f0cce1dd401f821f0eb21c8468d93db1a8534de13485d504c9346e15f93d51af24d0c7134775a7b6374a333c46327d118e61a883530b3a08f400b804f001a09041218de71b76390c69b8587007e087c3ac872100de18e406d80b50482090c69b8dbb007e379c2c3821f0eb21c843d683870c72199c0dc84751c9d19ae30e85c68ccf0d441a98241048634dc6dd803f0b0e167411e804f1b2a356c3ac821e8c73391c7098d6500a64d0a08bc09f022e0e761ce85810afe370a1cece770b0e376a08bc09f062637c408b839d1ced17b63bf8746873b00fc10f87590f5a0e1c23d8eb08543159c2f441178626027c6f8820d073a1dd41b6803f043e1d443ac87530e1e042c39087ad103234ec425912708c6121c240846f1d0235b48f385b10cce19ac31c874f0bda045c0298e54822f0bbc1898de70686346c73f8d9b1c120aec2e58e391cba211c1888783054a0a8408b82d69adb379c1a883530b1e164411e8d9b1d06003402780191c3a053c03780e3037235b2740cde71b62164474093dba7aa0afa6d8cdb123cd34ee6f8835106a634ec02d823f047a15a49f74d3b9bce34ec33693da8eeb08743a988190626379c04f8e650b221dd29f7d3ef05893a1e01f93e2873b0e7474353f18ade17a2743c09f1cf50e761898de71d0e0c4c04f8df1007e087c3ac87ad070e11f4189809f1be24f6c2c8803f043e1d643d683870e421d44387839d27e2349411f86751b294fc69f8823f1a954fc66a5835106a6016c11e856927df0afc9f6c34f06a24f1609282b8873b014c9b184b707391da614893250ed244928c0c29305222e726f8cdc3278a376c6f88dc31bb6377c23d866d194544e62e9919a9be3379c6e3859106da0d441a984631be234ac02d823f047a36ec9f6881710361c3c3d68387000200e46a991811b9644e401e8d88a2730d441a9805b047a15a489c8215069e010c0a38029057236e410980891b6617343a786271bbd4fb69e1866f1bbd37c62c8805308c60db489387a50e1e0e743d388190f5e1c8c0198df127854f1618693c4a7b700fc946821ea6c7014c038534381c601ba73fc2671bde35b41eb8e7ea573087495b85aea51b1d4c40c93c2a35f022413251818ace163c8cd83e7073544fe10f87590f5a0e1272ac39d1be312f40384def869e0d4c6a4c5dd012a099204fc58d013d34d63a8821c9a3f4adc2d8481d8b2216cc40e816d8eb637da04fc313013e05b40e1916f22aa01146a48d251be2347a668ce5519a24d8c57e416d86260d441a98dee813f027c1898d3502d93a16149829117352c0e5818e3f9c7e302269acde7069e0d441a981c322aa0e2c00680110056118c11e85690b3a0ae489f8d351d0944fe0ec86cd093e2ba425d8169190a3694244854a943b292450e828f14dd395624e913f097212f457f4e518ace0f2271fc2f105ea31520b6c31306a20d4c0b68def8b3a08f4006915482db027c36c83131bce078c2578afd02da05bc6f78e3f1996130c7284e3f8db20c4c6f381e3095e37bc57e8e3f1ca30c346694e3f86a21b641898de703c612bc601834d189e1b340ec86ef26e213143be8cd10f2e452c8c6835b19aa0ce45af4def8d9a1b643418db119a5027e1898def0716027c8aa4d718afa35c271ec39d0aae110a6fec7150f6d37e62c092b9101937de018880c9beb12f42628a849be72a2450284bb152937c66f38d3b0b2200d46958581043e1d4c40c85b30cda352a6d0c533018a07424f7c9ef05e627ca6adc72102d201c204fc4631bce0d3c1a88353001a003c008802b00960114024823d0ace15a42c7859d0572356c04f8e851a7634d66cd8dc71c721604089821f0eb21cd40b4813c813f027c6d58da11a4a36242c08053043e1d443ac87530e1e1c8440c839b00de16c41f380db2301027e1a783510572027c6958d491a6a160410d8757103e352c6b8c62727b9027e1b7834f06a20ae402984630d9a1b6433d8df1013e376c6b88dde9be31b3436c867b1c7a38fc6b8c1690cda2bda04fc20d0226027c406821f0b0a3ac204fc7510eb21c3439a809f027d356e1a7835304ca36046b68d1f1aa6356c02983c9101a0f9c41fc7510e1e20fa6adcd811a9e35b46b18d711a3e354c6ad836f0426044c0298083101a1c5e38b87589bdf102c0f286dd1bce101c36681d922aa011402491af105a))) (q (q (ReplayFast.packedGroup 6 0x118c6dc4d43808a012c76581151db2499c231802b001a371c7848d430e6236e609f81991df1350e040820d022a0dcc3ed870d1b72372c2aa8d429b9704546df4dc7822a16046dfcd8f1df136ee30e85e90ace17442e791bf0cd5350e221849d093e350a6dcc59d0b363b6c02a8f009b67166c1d44db1827e11143ed87309b570eac7614da59bfa10fa6cec66d098d36560cc917a9b1f06648ba821e9b13174c1e44d798bba0f2a6b2d2b7043d356e0c184e89aa71d6c41d4d4f8b220e6e029839a9a870eac7804d2f8cc24daa68ac55f0aba0fc41d48017079130ce12f818906510d0e08f82a50686087a60ac03f26f92e7623187708ebf1614313821f05460d0e085875084570d0c3a8821f0aaa1544151875f04550d0e3ae810b06852e3e00f8264967b07bc9744b378b0e00fc10f477b9b42204a03ec09f041e0d3c1a98227044a1d3438685c900fa09923bcc0df05851dde00382a48ee3161c743476581be370c6a98db90e6636246ad8ddf08f6189c2c180471b7e1b4c1a786cd06221d94001810d023e374c3b8864510621eb41c487770372052c35c8c328eef36fc18886d3069e1b340ec814f0916375c35c854b167a13fc61b4771869e0d343548dd70372122c59b833918291d961888627054a1de43bb810b0fc61d9441586450d52375c12b8dcb1b1a133426a84451ba51cce09982c28ccf0a943bd874c8ab71e841af436d83f249da1a1c22b0aae0a8a12ac2ef0579037e06f8ddf01be354c6ad80df27aa374c31283431aa6370c237825527da36241a783510572043400c86670c8a190c371803d013e1b4c0ef8353069a0db46c684cd09ca111427587e50e6e04fc09e81eb261236fc6da833904da2e1a1b6cdd308de189433386430cca0db404f820f1b96173439987ab0ab645fc2c78593079e376c3358dce8e6700f439987150ecf4f4409e466788de18941b6809f041e20ac40f87e10fb6110c222849d099a199c8ce8dcb1a2a1dca333c09f041e17242b3855b075616546e34255a7aa374c23786250ade36c46d986670ece191441587db088a13348ce8dcb0106173412a4767a7aa374c237856f1b6236cc1588575013e0d3c1a98db504da36fc3548dd70ece020c6e58d8d0ee20cd419c8b8f0a2a2c723b8c34f06a60d345c38b9d066e145458f4767813e09b41b68219041e0d3c1a9834d0ece2e1c19b8b1f037202b40598d89005200f409f804f0e1a1cc23b3c09f04da0d5c19a83391b76094c15d87671b121cd401e813e8ccf4f5400386671b120aec6dd8dbf0ade36c46d98dd308de18943b886431bce36d23b8c8330ee220ac0238db11b66027c36981df04aa17346e5808b1b1a13940dc80b501b637c46da42558fc236c46d9809f04aa34561368db4876b1d74116434381be0d0c2c18dc28687377c06fc0df0b0e161473d40df9a8635946f48e3901be36146f48d651a8638e406f8d4f27aa35e401f8e1c81bf037c9ea8e8708e2121c7544297808234ba08ec011003e02d206fc03f06da4f5404f820f069e0d446d58da51c8e36546d6846f0c4a037c15c810d048a087c69287510eb201443ed870d0f5a11141c484cd076a36346ce40dfa7aa36947238dad0c4a11bc14e809f06a60d342b78db11b1e037c24b8d9104da2e7450f85c505262f3206fcd910ade36c46c785610ad2365468a803f013e083c1a1826d043e1d443aa87e10eba1f6c3b787731b3a46742e384cd0c160914222843f052e0a646928005023a07e406f9333045138e671c8d651c8f0bbc1624e399bd235946a1803f1c8e393471c848727c538e606d93d5013e3aa46a584711c713936723803f27aa393c726847127c5393e01f93d5048a3a947588e1d9c3a087a723cdab1b2a391c1228d249c8f4f546d28dad08de036c04f8e3980a2346a335c5890cd537a66b28de91b2d38763128473022a38263a887590eae1f6c39a881f088604f425e86429bd300ec9ea8e6f043e1d5c40f87510fb6045473d84730c4a21369eb884c9acb4fb42b78561057635946b48e43008e08743a887550fc21dbc6d88e051cb2027c6f480db1c3237c61368357052937a670c8db11c0a396404f820f0d9a09b41ab8773052e399c3058d8d011617a490c80b49bcf027c1ab826d1bd10a5e13682969b630d3c1a991ae9acb4f54743847b08ce3aa26a1cd43007e359415d880d0ea6206404f85930b5636c26cdc66f0c8535966a193d51aca36942338d6d807e4b944064d659a8600fc40687590f5a11f41c34d43843a35a43a887550fc21d743b78d651a7201046a18e051ada386404f859304da08b414c804f01b601ea6b6cd431c0a027c2c9820f0c163864307826d1cd608b43b980fb00aa399c73283f1086535963a8875d1ad2027c2c98051045a350c702826d1c31350e1a783530baa46ba695c56904791dd630785b0862716442d8413985220a4c5574117869e0d4c69b409f8626027c08b82430c7204e43ba8d43007e00cc6954d439a86377a6adc2671b65350e2c3821f0eb21c841a883530b3a08f40278d4300e2090c6a54d43848605bc6a5479397d20bd462447758c72090c6f38e651b8634e4018868504351db62b782648d0b1d64390816f26c5199e08981151b724f546e941398c720d441a9859d047a005c027800d0486379c33381390b061db46e38d2b1b1200cc0b3848726c6) (ReplayFast.packedGroup 6 0x2eeaa15c2a72309412e0b182eca063412c1369030a85308c412453a380ba100a9c2d3a306e54c661a4864f26324e12a13c1d309c9509665e84c31941508e28c849aa843057422f541f85fe0922a0ec1531e11506e27f8ce2a32f1bd48cb87f8a833312462284c515a9505e28784e6a82b04cc14e82c2a82716446fc5411a2ce0592a07c4c518915036214923c9a4b00c469253a1840e4e82a05c12d03cd5026338910ca80f06340c2845e8423084410f5405806237dc02991829acb3594189540382c60baa69ac3730eba34d21dac3b50ea1500600c807aa7ff139c52853fd807e44fa108c2110ea145468a880ec86e716541b953d183de0ce4427530d82024f4408252e18fe61e62392c725043d07160bc930d264d06ae10392e0835306a40e281aaa7f71dfc78453f98752034c14153f79a262c6425d8d0ea667473c99953f5988e2fec1788af4a7e706148a25333a666041a9eec0590961341e9ee8af49a0b341458c8d070982344a9f4caf527c732f49eec4c5196d4f6e2628a02a6b71bbc0fa935a9a0b341458a84bf1619341626284c31a094f5e2628cbca6b349dc9ac53d1840e10ba9d8c6c90daa1a0a9d4c64d02a647ca9d1c7610f72462a9bec60708654dae1fb936380ce0ea2962c00f25894d6e9b893b106b54d0e338900ea6771b2436a85c30cf908463f08210a66f07840805333819a1822994c20506d14c7e0958460a63b1b2436a867aa6370fcc38c5309857606ea97dc05d1b654bce0c0832ca5d30cb40949144a5cb146c21b52e381960a0a308c80910461842964c27f0c114b1600b807aa56f074c0ee8100a56707fc0dd413f80ba0ea2054c62702260a92003c13f000e02a2896c21522594abe2bf92fa868718ac1a152ada75a4ea2954d1e3274545263689148a54b0a4495642b58aea0ad26cdc57d1b3535b62bf8d6c9b1f00dc6c747698be21da294bc41725c54a2620e9336a4a71bcc929527b83f249ea8bdc47b22f53afe2cb8ebe9b7300e46dc41198b2604626cac0351b2936861a58da0a4ef13149ad525d85264cea927c0c5258946be0bd928881df07e40774ea98b0e46ba0afc15f1d510c7e19b831ea44f080c97951e583e24a923b9c6fb2295084610887729077083441d47f98dea1fe28e2c0cd23c946be01f8384a347074c0ee8106929b16442c9902a91e7468c8d7894d066623ca8d7c335067223528d1c93112ca0cdc46b517f882202fc0fc884f249e03b28bdc583070d45d626a83caa2b3198498e51278b2e166436f4ed38a2a3b4a784c64d05a93c0e12c88309e03022404282869db7150498f83ee9da71124766c18309c93b2610185489d8b15ac2b185c69d87175c1e64ebf8b9e16242bc4ebb8b3e0ea2758c06103cd3aa611b82ea9d4b106c20f8c869d4727d42608a5c8e3b32ec65284c115f108b62c9822c80db1c7403648bf842a0ddc2d391a6917b22f445f85789a1707bc0fc81f513d5276633291e09387270c25d89d8962f2c4c58b8b13096e342a741c5dd012a145c1e54e818c42092c2fc823c9cff17fc2bc4e658dea456272ec0bf082e17bc1f74e5584124ca2727c09309ba0f2a726c6f70cf5391e34b82a7065a076c1724e3983de4aa270ec20d107647143b94e098f721d626f9d1c504ad37a68b98de89be311cc32147758b0235943ba4de9807604f26f3c03f244d377e02893968eeb16043ba4817902e1c3c8c54dd780a245e22d7c66d0b5d374e08f82a49b971f4c1f64dc78b020882389c7150e2536fe2c6916e9b730f5c1c44dab8ade11826a9c40d08262c02585cafb08322c2a6a1c2e905d60aac694c2390af1349e3f487a69a4b1c7403a4d2386f6468a426c5d3078920ce02e83a690631a840c6832e8fc70ce419b8aca8ecf1ba434592968e9f4acc96445f3842a09222e4c06724b9111637f8682823315fc33a85b280130024222811924cd0ee66fa8df282330464418804500963ae408a862508c600ac7688d950e621f6c2218d43093e3b4c2cd8ed70afa4f7208cc04500963ae401587351b7d00260158009088a16149338463023208343128e0910750e5639a87e30ecd0dce02a822c8233002422285850c4a499c2318045009600ac006821f0ea21d5c3ed881f0886190c24e849f0cda3b0c9e08ec8801311142c2802b255e002422292670096011408a811f1d7e34a46928119000a1614106862508c61634015801306ea0dcc10f8757103e191432186a50bd219b476486170c364afc2bc858f0e9e16142318757103e191432186710dc61a242c7875d1a46349c3368ec90b3a3aec116822f0be6193498d4009888a189493384630b1a0114025802b001a0dcc2e485670ba60e540048007022a3ae46928d291d8a161441c87510eae1ec43a7881f0c8a190c352866d0ce23b2476082411d76165476183a907ce0ee41e98dbb1d8d0e5693384450ba618942318045009600ac00688331d723b14106858501024abc2b385c906e61f6c3a7870d088612741ca8daa9067111493380451b72371c6a98dc70b0a189423187e5106621326e3c0450ace18940158d430fca1cdc6dfcd951da1350e2318045001a350c2214db9841a08442ea8ecc9a87127424f83ab1da511160228d431e063b640258ecb022a499c231802b001e174c1e584cd1b721f6c22285551b7d36e6933804500963b2c08a802b0e62)) (q (ReplayFast.packedGroup 6 0x2a8c56a8ae90dda53b457584ff0a82203c3d0835b06662b349f99500a6cb2f3c68985e32942178c36a85fb0bf24d929d0c6e318e924ae4b082f112554d964c1898119724d949054d139a265344364922329ad344ea5a85cf1a2654149d086090b42507aa82cd13179e54145e785cf29fa1824a79947328da01dc75d820700f21b4436486d52a0e09a4a8891890e324ba4a0b94e7003e48fc0b285192841541e2e794fd2a1d541603b80792a05535ea6b8af49a2753446898af4a9a3173c5e7950b040e534405894fd28e652dca79817f0bd214740df54d1aa162f3c03b80792a0653f4a5b85cf0d925344a129513247d54061969507065d5346a858bcf00ee01e4a8194fd296e51b475d85cf0d921b54a68923f0bd214642879500aa07081c36480fb01e65414a81854d0a320864a8ad4650585534636491c729a1544e28c85e8aa2301e403b86d104d248448c495070659540e10386dd0db603ec07994812a05543ea5b85e8aa1b09a4a4091a32a0e463aa85cd1327c554261288268a6130604984832c9a271b248e38d12aa0f086412f82ad228954162e786dd0db603e407d80f30bd252042b29503a4fe459ca0582c285570aac15f540b8dba1b6c094940aaa035084a7454ff84be025a908c6dd0db6539ca5c9210a7e706249f952e984be4ba2a7ec207019a10a408354d98de60d6a176c2e9047e0bb2a5cc09129cd4fa668993e8a81f4c143cb4d139a26533c26294d69a2753649f194d91a2652e4a0754fb898a25eaa7cc219025a4512a7bc4ad17ed53d64f0895f051e2422a79c56d0ae61822a61c6ef06b552061bb94f2a6d72d0c60b833718e94d8e093814e979f1b248e386dd0da21b6c36a8bcf0bf617e48be8619085a52045fb9363095d2f3e2e786c90daa4dac91f923d085251b4a5b86090bd2167c287851928422f3a9b5d4b50daa2fdca2a94cf26b24dac0829287290202ac25784ad0496019c226821500514daea5a86d529864cdc257859f07ee4daaa61c6d5015e02ac217824b07ee08549bb42d182a60b429fbc33516653426a618c3a96234fdc6848b111629342626284bd1a112c4625c8b1088a3114427454f386f251cca78c0cd0805114627384510a5153be064806888af115c31b54c980a645e28c1c0312306086aa62c06329512f3ea6294c9298212d465e84b7179d53b60fe81f103ee2a82154c15f055153ae2578bf6a9d3130c25e8c9a896b2bb457784b515ed539e2ec826496e72dcc5a15159a2b22fdaa72c58b28d5538e0ff80b10201538691f842ea9bf167c1d2533783aa4cdaa6cd4d9163152de2ae94b6a9bb092c12782ff295131961478b7e979f31941478bcea9b731e45a2833718315366572828f1581535e56a828f156147869bb8bf7a6ce47820aac15502a62fda15ac15f05694ddea2a9376a9030754a4054d595c207ac5a154d3898a3112a68d4b91891533e62294b1a96232daa66cb5529970a3c59054c9a98212d4a63cca1051e2eb2a62cc41189212d461f54c3990e0a3c5d454c199560a3c5d754bf89722eba2cbc5970b42092aa5ecbb729770a3c65e54b9851e2edaa5ac58928d52dcea5a8b72a96f157c30454b5851e2c9266bc50909f2335aa39c56b28e552a636e86d10db61b24a5454b38bae0f22689cd1318e60a3c5ed54b1851e2ecaa57c087010a079aa56ced90cda3b5aa55c061075152a68fc823ca5ef074c97b54a783b60ba2a52d453092d49de93b8cb8a947007c0a754a1898a2762a4fc1dd066131862628c60a8ff0754a3f5147a28e4eaa437c5f90bf61b5426184bd10e221bc52e868914bd52763448bae93b317e42fd86d509862764a2b897d193e25ec225920aa937054417641758c7605d2a4cc4bd17a1525e2618c3e98c3130c63054958d1a1a2c60b92f118d9524e29993b2a6cb04fc9ac9365289232b2a48c4ff23314bce15792f2a8c31454a30548f85de091aa46c4c513e5245e45582f5122d522e43082f510a94cae10b821504324caa8c2c6d502be46140b18ebb28a612c2a44c30b23a5521e1d881791b95521610a8246a907114c31b546d8ad215bc30454598a6646bc347946c8d13516490541758c9a054c1a586e303d61df438d881126e23c240ba8688a7f7075425652f1855e4bc23a3d3fb0e8d52060f08108a8ff0784083547d853a517aa3dc44b095951e60e98366a8ef0c3433f5475840e51940238079261951ce2b88608a8e30a9c196546f842a086417346ada7661a3419b883d0d5951b63f98814a8d7165c2e354698062460c6fb4e7f8c0639faa33c2af0659519636e86db22ce053aa31c30d272151862278ecca8b70bfc118945aa8bf1b4436a844b0c6d5176023814ea8b70aac17354598896515e25684a902c20ea2a2ac37b06ee12a2a29c21906f618d42bc545183aa495a981c303260608c4420544f86120d8aa26c2ab05d1512e10b821525c5512622584a8a88f0e4c76d5445866a1a34a21c63d0d59510606c81e6a84312bca1084a8a59f46bc3a2d2cf249d06963a281a4a87f0ec4871543d8a362eb2575cae9081a2baaa1dc223049150e6346831ca86f13145db543582c608f2344c689044e199a9b5d36b027e092a9b1d363049550ce051833922fd50c62628a54a6770c3499d45178a2e497a9a7d34f14e150be5e08411179150b6a168bbd08222f1aa16c4150836) (ReplayFast.packedGroup 6 0x29e468582f7141628cc0bb868d0a66031442782ff281d31ce6fa8c6b01da17ec5e785eb0daa53b426289eb13da281c4fc8501018a12e425f89fd13f627dc2068c731db60e4c9b04df598d603b42fd85f90bee021c5e786d104d218642f18217291a2804a8284c3055e2a04a2f8df4a91b523426289eb10aa281c4fc89f726be0ce42bc840d21da4bc429254d785fe529a635c0ed0bf62f3c54a94d716522f8ca92952718d64792a93d527051a48245ca5527a412306aa92cbcf152a2ca45f18501121225842fd85f90bee021c36886190bc62ae45ea857901464bc42928f66aa374c1440154dba58a5372a19c6dd0da21b6c36482ff0556546475f91f9283d4ffe0a581c0a74315845ba52598a0e49629a3c6d505fe51bc2e785e717260aac75f5147863e0a741604b9fa53a1e1c41e93ab09d613e49ff4a0d9416283419b8a3895bb451c94e40ed81da2e7c8e88bb481db2f3c364944f15c5021e04386c915ba27640764ac395860a345734c73940e27b44fc89f713fe27c427a92ce93b3186493140ed8d922b7491180ed179e27645708c7314012416482888493b32f3c07686c915ba488c04385e313b124164ac828d120927664ec8a94946747745298a79152e28cc52081f50a66193419a93b30f2e530a4adc887120e0a344ad51dd8dde4e828c0c0bf017a2f1a5efcbed051a2e0a54acbdf1529432e02080b4a09331442848c74a05f4124136902e98330a345928bdd177a50cc5e34bcd94a205e45064a0b866a0ce45054087810e102c0768bcf0d922b74911926315252efe00c950e95bb2f3c5df8d192a1e5372043cadd010e1b249118bb495bb021c5e786c924462a62043c0ed179e1b2456e80870d92513c549813917462f342618741a3021d046314bcd97461b24a27813909862a0a5d1c6d10d922e6e28c86b897270bfca0f8239055615e25a2c1f503d62832043c6c9179e2b745df8b9f0d92513c04381388e830a345e6408783e61b24a2780990da23464a6e806b008202d40448087065e2e4ca8d8b450dc62e6c60c8c5329b62e8c0bb8509017a1d025cfcb9f0d92513a541ca8314992eee864866d21952a0e541828f143d2dd62e785e895bb513c50140ed8d92513c9a385fb23ba03b455cc41b082a2eec1468c4c81db47749a385fb16ea03b405980ad098a12e42f281fb0bd61b5455c828d017a22a45738ad715b22b7427e9524957307ec2f586d5113a2b0c5598ab5157213f405f9525a6ee0e4c76d40ed96ea13148ee9347177e2f3c0fd85fb0dda026468c94dd00d603b439588090bca4d7c2a040ed83f603b426280bf017a2ad2a91c4c510a95486127951f8492016ca87551d9432292c524924f14a147765ba8bcf23b94d1e364944f268d54662e794478bce15e2a17c24f0492016ca545347979e2dd42628138a453502c014496192c2223a638c6dd0db65314914823c98d7106c20a8cc697ab31541468bc096532d1c1468b2896eb2f3c364944f18e21b24a2794d7179e280c48485e517c61b9c2fd931703ee17ac36a8b75016602b49a384bb17aa0a3462e8c55285e31aa5eac6e70bd61b545e48bc117aa50be27e944726ed2fbe1a5828d10222fbc3278c6a974b2e9419a8b9496eb1b24a278bcf140617945f186e70bf64c5c0fb853d177e026468c8b7529ba01ac8a89347a68e0a34a175151a2a215025f1cbe3051a31eaa6bcbcf14cd477626289f497c304c422f46898bf61b548ee84c329ae1a225ecc28d2a322f645584bd39bd629625dfc6c9289e2f4a5a2cb4505222c7a5cdc29117364e0c5c34b9383e60a4c14682f717c22c9c5df8b930672142471c92e72985529e36886d5054e529c196551b98f20a445d34bd9a3ba130c5ec5519851a2eda5e9c61717a5545e2848a70aa2705440a9944d14692a3e0bc8177151d543e020807a93df543c4f782f705ea28aaa87ca55140a0bc451a4edb8dce3b6aa85c28d03f2530c54e8339158525864b0828d121524264af828d12115416442888724155406455828d113d535e47b828d12a952760eb8402a7b72224147886aa3eb0e8c034512b977e0a346294c69851a2b52344c951187e1a246204bd98bf61b5447b88f5293a2eb2547ca4325e22a3a5e9cbb5173f2f3c54cca471532299255fc61729692a1e5cf8a8714412a4e55f8a92973f2e7c148828d18d12afe5ec8293157d2e7e5cf829317a52a4ea828a92950f293c1478a8698ef2b84639c28d157931c65728a0497bf2f6c1468c7295cb2b941468ac095c7280c5718bb5a9ae2ed25eccc71051a2f62571cae327b62a4a571ca4715330a3c50d4a0394062a6463b828d17bd2a6689591f49407540454c4139940604e44f9828f13d92afe1488ba094072b8c501828d157d541e4fa8af505222ac2a82ca23051e294aa80d12b14a949de9ac92770986327aa6bc29305222e62a68c4bb17a952662629498a6cb049c24851858026008405a4dd397660a345314d19801a34625dacbb5051a311a689c6271ba52f3e5e78d13230a4d9405880770bf63aec30c947f24ad4d962168bf6a573050c0dd51859a2610b48c2494d929a160495c4aeb95d62bca8c2cd1326ca17ec2fb85f90bc60bfc8c28bf6a6cb344c9b282ef179e01dca5482490da21b7436d86d522f9528648b82f311454d9636491c7179e344c9b28af70bf61b444578af3115a)))) (q (q (q (ReplayFast.packedGroup 6 0xd2c36885eb17da4ea40bd8c6d1ab6113c630427b898a03b42fd8175010e09a438c8251039e0e4c36492230c2e2ae4296874d03e6178c2f285f90bee2f3c36885eb12c2282c54d931717aa1a242bc86e709fa4bcc2a08c1b10061a348d887cb04f6493c1118c6f283e356c2298bee8e9b0e4c0f980ed0bc6179430c86c902ea488c2fd85f90bee021c5e786d1051a50b43a68a9512b6241451191dd05ee15e45de92f304d22e4438c833521c63d24a6183d90f3220bc9d5474d872603b42fd828d285a07cc2f185e50d9205d491185f90bee021c5e786d1039e1314344c96114162f542bc84fd25e62e545d2937a872703b42f185e50d9205d491185fb0bf217dc5e786d1072627dc50389f3140221544f68a0513f2214c27e86e303fa10342bc854110061f2c961924f075e27fc6ad946108a62c4c4fd43938d9205d49118bcf072650c4529439381da178c2f286c902ea488c2fd8087179e1b442f582690e320e4c9a782f7098a2a5c536950525e62904519833505fe42941e98f3487df21e420688748727021c0ba81f501da178c2f28bcf072613140fa85fb0da22a5c53c950507de0cd49798a408727073c36492230bf617e42fb86d10bd6258454a8a0b1536289453885790dce031427e92f31db61504521839310060cd48d8894c82eb05d42f280ec82eb2f3c04380ed115605d42f186890e991f4e55a828d15b11d36134861729ce005ca6d4689839e18644578a1882eb1b24a2781750e9a2ca45e780ed0bc617e43448bcf01da178c2fc8bd90e9b05d45e780ed0bc621bc50943b38a1a139a0bac08701da22ac484817507661d3407685e30bf22f3c344474d83d617ec17b828d0672213c3cb885b0e9a006c47e861729ba1f4c47c485b8bf623fc00e83390c2e537447d87d380d6028c8bf474d8f0e178c2fd82690c32094450c929d171a216c5c543b38bc61f4c4b485f90bee25942bc8623174e259c4b185fb18be09a430b86190e32286462b94e70146104400b8f691e3a3d745c98581043a0ecc50894a90eb61d341138f228fa70a343e985fb179618645e1885b814610447a447d3921e24341998b970c3228620e7c21704d105d648488ab01da021c5e787d30816178c42d86e3112205d4436886b0bf61b4413482510e32286451c94b9173d05d65e7808701da24242f1885b1122225429981eb05ee213c3cc882f0f2e1e1c37185f90bee17ac1348617042e094494e8a1f039e28f44318867142e21a4284857917261acc31181751451287e0438269042e03b430b8bcf0fa6102c2f188ab0d92535c50c8015003a01ec7404a198bf217dc36886c90af20abc19681d3105922560f582f7109e1e6441787970f0e1b8c44a48918dc607ac2fd85f90bee1b442f58a0d0672535c4358a19149621b451585790696031429992f1179a294434593a890b72f3c53447d3921207ac0768087179e22443e983ef144d073e29986e303d617ac0e780c51432217442d8a1705ee130c427920b0d1a287c3cb88110f0e192c18f947d14410fbe2fd860b0bd609a430b86190bc6085c8778f491fea1c642c0820d006e371c87187510eb21d541b880810e4e1dbc053829905360ecc1eb80c505ee213c86a879f06ea1f4490583ef0c464f7a513c6e303d617ec52582f7109e1e5c3cc8787105e22562fd887910ee1b4413485e304a229ac905929d0a1228fc99392f114ed1f4e0f585fb0da2283419c94d710d62864525886d0bc628ac1a580c50a66482c0a992f12a3a2f343e9489183d617ec2f58a57144e29f417b80c5146a530c3cf87d107de0fb42fd8a7d112e225444888930c2e18642f190ef1e923fd4539920b0b02371c2c883b30c464e0251ac5fb14fa14cc1a28897112607ac36885eb066629142f194d714e6482c51b92f102a6521c548490981da2f3c2fd8a9b146a2a3c4848a0a951f10445ea490981da17ec5e78a9b12c2021c48486191e92028c5ea4909921217ec3688339066e09a460d86190bc62f5438c920b01464bc47ae83b118dd28d65e780ed0bf62a6c2998a0b03d61b5452a8a250dd20ce40628a3505de27bca538a4302ee1a34982883d2a2e4eaa51acbcf01da17ec54d8a25018a282c52a83390dd20d14446853312c207ac1ad879f0bc6482c0f586d10daa2a3c0e881532a260bfc51a494d8c1617ac13486170c3209448778ff504f6088c4a64a9b94f62f241468c5c94172f8c54d48ab8d92513c5058a9d18ee282c54e8a2301da17ec8c08c6b23ba2f3c04388ab0bd61b540f98acb182e2d0c62d8347066e05dc346853327522f7c17f93050e7641249d28c50959707cc8c0834505ee0a345928b91178e0ce40bb868d0a66213c3cf879703a2054c5c182ff26092a765e7808701da31ac50588ab0bf61bb4a768b8515862a741468ad915422b2c556c415254d2a7654e8aad156a140490484150a812e162628c6a915717ec2fc85f70da2535c13486170bc6085ca1782ef115647744ad8bdf0af2193497882af065a05cc63b8a2306921b442f581f302a62e145d08c6d18b65254297877a970b0a3460c8b25177a2f5c07183390a120712511cc75051a2f72455c6ed29da2ae4262935f0a82200c40787cb0f42542c56c88ab15ae2abc2bc924f25e22b7a508cbf1051a2e12505cc6b01da17ec5e785eb0daa37d46398a531402288c54b8a111482) (ReplayFast.packedGroup 6 0x2c5e02e93dc961f2c945878b1696970fdc75d4b3b9676338a5a1c2070a992cee66e84c516012ce61f083db1e79270e3388675212d26f64de89c3119526f659c88c3097a26f259cc4c5097222f2594c3db07a241c2587cb0f164b327c65184b919352c6626c818e9483290423d847d1f1d2b962eb83c4912322448f14ae180ba3aea56fcfd70ee241ca56dc25b04d12b668b6921b08fa119c7df4ad180865192565c58d276d2b262cf83fb027d2b0e0ed84e495770f547ae4ab9812613840c74ab79e3a0f3c78d4a7994f23c5a55ac3df07c241ca557caaf1f1e12047c24aaf890a120c83d4aa78c32041254ecc1f183a103c6134a9b96962d542078b48952f032c080496792ce2842547c6f124721852414ca8f1421156e2cb86f303ea156c41446118de218442a04a958b424b22304c59f07ee18224b3d24112cd2a46547925092d325a46434a8fa482165a1a1c311068529e67f783d71fe529ce102836494d7160c8074a579f223e7c2378f9894a70b144af82be94a30b1416d82c29497472c2c2858720f511ce239848708e24332239d0b708e642c2521c6270c89290683d847f1f0928fe023848b26c528f665484b715e5218e4318c8493034784456c98129f622b251cc40d192928d628c854c94671b2436a867e9457119c23d8f06944f086491446358c6a2f82512c05300a240aa511cae90986322250cd33729d523f647e8a189443311c61d84191889284e5098cbc943f05e40bb8c22943353b4a6a4a1385e60bdc56444b5896a53a465184b71959243636a859f28ae537a431d131196d216e0fe81f511851d36486874c90872f9c1788ad08a3b4d6493b8af282b724944d188eb132a25144e4864d09ee516200dc01b0bfa056c303924b10c5056e28e801b289617f436486d504d209fc12d885b05fe507c175815b048e19fc4214a118de60d7a505c3d713ff161c9fe485b80361474134825b04b2032ca2586070c0a17f4986807700f2216c01385750572379400d851d04d20964a25860504b617f430380cb261a01e403b885b0aea009c15c813f0daa4c748f08207174654524b4c41318f9245e17982f7158d2436a5082f7122d147600d80cb2896181c30285fd0a3a10bc07e80af0156099c5d192e328ca08cc42d890d061a0b12486c6d513065154a7488ae8b2f1bcc30a451d8036512c30386050daa147403c813f0b2e02ac13392e304864c748f045978a3a03e400d80cb0c0e17f4364854d0a3251d413382c5047e4b8a28ec01b289618148e092f7250e02ac13391f125c608c4119885b004e15d415c88af057e0c340d5c983098a25f200dc5e5003503b69ac8c8480371b2436a94770b2e02c44b4826903fe06ac20586c9238e1b445e7801b00ee52a4a5a824905de4c2407694b922824d74275851d24ee27e47328af28b2f1b2436a947703561b248e38bcf003601ac07d859712d22434a0c496984d2073ca6b94330046539a486d4b5121a50ba2cbc1ab003603ec13481cf01fe01e403b85cf0da21b542148ba328da51cc3048ebb0e324d1ca88918925d2505ca73801f2842059200dc5cf0daa165c304842907ee52d4a6e800d002e006c8f041ab8b9e06ac8f580b1018e0414134950d04c906ae36486d528ee06aa4afc125029d25364af84c5115106ae4a686c9238e06aca0c494d979e520436491c7296a282c0358a11129a50bc2f99432929b0bfc486c2ef11fa17ac4b486f5232a1e744a68823121a17ac47e82ef232a27fc4a6496991fa17ac4b486f306be1e6c4a687390efe2fe45798153283a50540b84a1180ee4a1c103950304d251fca86921094174a1c36a94dd04964bdc2cb8017003608dc0338c71040e4782486c615083224324ffc4c515e927e693b935915c127b60f592ec93b30bdc17988a092d34f8c58a49678de6184a4b2c5931bf1258e3798613248249424b0c2ff28de350a4adc2ff28de058ca01944d1a51040e0ea81e1020525363ce8823129a32e437a895b267e18524add41b16f125363cf880b19721bd42a0933f27c62c62495c47b1ad924362628ae8921313145514905920a0f6c1e890d2920b439c1e790d891fb53b40fa81ef154d23e647c833506722ce247ccc3706662dda455c131092d227612c934a84f713d413d48958d1a05dc0d2489184b20abc8b44875813209a20d2c1a50d5d21bea0582b890db03ec91e486785720b0a431c42f24d5216e36886d50052546415882c3024e18da3c7d1e50f1e4a72421cec522891f4e998852488a3061c228474d9256233236dc6db066a0ce459d46db96f60ccc61c4689a96e2dd22fcc3d7217d17de5068a5682eb175c1f983c481db1b7436d85d904ca52e404681e6810f1b240ba808713b203b2227d30921890e4e288923a84f71ba419a91af10864eaa043c6c902ea488c07685fb0bf217dc36885e50bc60e4c0438ac315ca1f4ca8086e304f622a45578ae115ae15e40fd8ab909fa150440187cb249e4b0c56f83af1ab6113c2298b1315b509ee36492230fa602fc57286e32a021b442f5828d03f2227455e942d156615e427e854110061f2c1f683af07622aec6ad844f08a62c4c55b4087872603b42f185e50d9205d491185fb0bf217dc0438bcf03e61d3413d8a9512b646044828a230af21b249118c5b0a664774368949525e609a460b87190d120bfc15546899742)) (q (ReplayFast.packedGroup 6 0x118c3eb847108c61f9c3f787db0eb610fc3ec84891bee37623eccdf71ba91f5e2318d4708e212243f38d271a891f5693384248f6711fc6d4442189d60f7c9338421092917362e98578884314bc2988420884b1f5c03785cd07ba0f6c3d9857d1a2e1fb4045842508f61f547438dd88fab174c9ec8e871ba910962be85330a5a11bc26e843f005600fc01e87dd1bb236dc6c587d50372183c21280b48f67345c3f68d7f0f6635ec237843f0fba1fa423847b38afa135423d87b30fb200f42458d509a2f15f472b438580720edc3de83848fdb15f468b8dcc8b9b01bc2be8df4810714cc29780830b9a0eea3ebcdc500de36bc6cc8dfb0eb21fb4238847708d239d47388a3f0fad37ee0378dc50afa08726d7c57d08fe00ec2388dfb0fdd109606d8424870316341c04c378dfe30da6cec701186d34b600c814e88e314c42968d9c884332042248c82870301bc1c0847108411f5e6b58e1b0a6614b43078dc701ce3b6a238cdc50b1239e42bd87d71c3614cc296860f08e210923ebcdc50b1239e42bd841d043a1d4c40c866d0b6d10861c08dc50b1215ec73c85330a5a386c307842108e31f5c10e44418ce231da1c0c06f08e20e042204d278fb610fa220c57b08820f6c6ec8d17807e1ece298852d08f619b46938386888315ec6fa438188e201bc2bd838107ba37d21c0cdaf08e201bc2bd8d551d0211bc26e843f005600cc01e87dd0e2a1ecc3d5839707020f3c2b285630abe14ac68b8d2d1b1637246e6805d0372022c8cd802902421102740c06f08e236bc6aa855f0af637549ec8dcd1caf0f3c6fac5310a5a11ec33683811a4f349c2634daf80de15ec23d8e86876f14cc29783b688e311c403747d98a5e3272238c57b0fb200fc26e847113fe1f62238c3db08e1137623784dc8fb316246ee447187ba0f3c23844dd870e48bc21f44718abe16246c18ead1d224f64753443f8a5e14c4312843e888301048ce83fd011613740f380f901690d0e045802880df01bc1a18daf0a5e14c43ec8e7d007a0f741ed83cf1b0e3abc74985d327b23aac08a847108821c543d583870b0e37823ecc3431b5e2b2c6a68df51d5616348b787d91b0d37d6298852d02d211ac2648e410fb61f9a3ecc06f07a60f7c7498eaf0f47174c2449175001e0e42037c7a31cfa01bc5658d4c80df14cc2968e8100de395c1a18daf02ce1f643918e3501d20002211c0850116457a037c42300de37d4759442380de3acc7548d4d0fb21d6c6fb8de080df0d0c6d78ea91a9a00bc299852d048238d46ff80e900a2108c03787230fb13a0674084229d531e8c5658e7c872f14cc29883969a3b1fac26447a3868636bc29985310a5a11f43d187a50f5e1eac3d3870f0eb61fac3ea84c9084605ac0b480db1cae353468e82452a1e3acc6f08dc71b0d0ede04083b69c8314bc2988115088137d6299852d0842183c71a4b9d824e00a2425c7050a8d1ea6029839886870d0c6ab8e7c868714cc2988de10b0e2e746a683431d12014c1cc870f0f4a212c1ee83db079e361c7578e93008e06e40458de4868737845ce8d4d06863a043d443439bc22e746a68df51bfe019c1bb8215007e161c1ee83db079e361c7578e93008e022c6c6802909aa099c0928eab1cc6383c1a18e408f5314cc29687a89a3b14cc298804f00ba0e647444b9d9bc214cc2968e35173a361c1ee80e70f533aa43d48422973b37842c393fd0086378468e852b07b60f3c7578e930372174c045919b016a033407c9167173a053a76dc4250faf1f5c3aa4e8181d238d26face350b0e03a46eb42a38c560a8a6f5c6fd06c5379601880b501b6461a0b6c16d0f751d1e3788540822307f48cb410f8222043c089874697a72f4c6f58c85082a31f26e5c6490daa0b5c11182889b77177c9404d79812a35e2694c0671a51356e9cf85489a8744bc11e4d298b4e0ea2671c65d095d337634583b102f2212493793a498f305dc94e930b274931de2c293ba8c5b18c431686de98eb196436f8631096131ce24492668f531f5c3d44c6f8286052490f4c6b818a48ca630c5890b8d317e32986510af131762f0944698b71c0c18591fc8c2b17bc20b8614987314642a34c378caa19ea611c2931421306621385fb0e0a188260bc7032651008601083ca80eb03348f540738caa12ba000c075000201ca541d09508ea41ea3a0c74115052fc62d186de97df449c2e34bb58b3a091a54ccbb515312f9e2e482890c0e537a5f1c7010a952f869d68029243e016c1444bdf842a0a2a1aec1f915210cf60fc835c84f314cc1a585f5067a09e25eec2470b3a171a5ecc56929552abe5579077212a121c7c54061875601848af45bf83ae077405892b3257205249c745b98bb60f120a0c5bf0b72469a09dc7011059000e0a0800302752f5610680510e2f1c5c10d4bcf8336067c7c14bcd8b1a17a25e5c0951a924de401448f991f24daa5e4c6f10dce31e25e3c4870ee12e9e65d8c4506722d4a5d2d0791e620f5c8424ba385224a2254ac25f23f517662ec8a94947f06e451f4a358df628d25a2c1f316892e8632c947a973f1a54a0b4b978dfa513a5cac65b28b52e4e17a941c97231a849784b8d8cb251225c5c03322f52e1634d92f28a2f1a5428b4b838cc2500a5bdc5331b95199e1098666872b04541ca4b798b1236ea5bbc04305892c9602e805929d5) (ReplayFast.packedGroup 6 0x10962c0881c876b0ed410f43fd8306080c28881bc877b07fc05881be874b482c31043a38b7e47aa1c0c59b0749062e37d850f0a8d061e0c58186868701041a141cd840e15220a0c56127e1040e34c8579077a139a037c18d0d420cb2022c59b27950086205806f0702008408180450a8e20b428781d70282073421284a6839b0504081840b008a20b40ec81d703aa00842a3850d247a0ff41c0852b08b607344c6898b0745116e43e887b07470e8c22d86d51cfe114c256445b8d321b7c8af8659077a15e20e6c1030816011401085470a1a143c27592630a9e2d3461f8ca50d82073435e8339108a4e920a0c1030042102c02285470a1a14cc646845b00de0084081840b008a151c28785330d3a040c2058045105a0764010854707fa14ac32a8141186e135c8be445b8206102c022882d03b200842a3850f247a0ff41c0806f0a6614ac22d86550282135c5ba86de88b7116c388841d19fe18f467e445b94fa18f453d40458816008408183fd0d8e116c02286fb0e0201bc299869d1919116e286933103aa15221d1c5690ada0e841d140458702040c38286fb279e102c0378381008a00841fe86c902061c04382845b1ab6100428683a10716171c6658c7e88b7118c212840107420e2c2e38d1687fb040c1c085330a62116c1fe86c90e021c1437d8cf31a1e334c20e8a89279e10121fec5330a62323c08180210816151c28685311936040c205882d03ae00842a3850d0a1e0e04037838b07fa129e8af85ff0bf617a222dc10300420e0403785330a62102c25385cd0c7a116c2a3882d0a1e075c67a842522bd116e03785cd0c7a129c0818021070214cc29887050df633d466a845b080a109621283fc8b9b102c08180210a6614c42e68ce90a1a151c2a48705040e33c453a841d1985173608180210702102c2e6850d0896151c9878705279d17362988c9a894f1994081802100de14c420586c90a8e48f4287850d19922a2c2fd8a7f08b7199431e87e9083a3442212c4630722012c23b87b309aa11fc2348da6830f061c01443fd88f611dc2348e7509aa39c21e1c449171a4d8425586cf0cba076c8a78579078613a2081c5330a5a040c64943bf88a61964a2b410380420e04037852b0a5a102c081837b0fda1124229897b193e39fc1d184a307421a642bc83bd22be079406686df14c60efc65b841d19090efe295852d0d261bfc65d863d19710e8e73f8401080e0ef40f08ce30af1040e298852d19520084205845b02061b5436883fb273612b2081c40b08b60e841bb8021070214b4081897b0d31040e010840b07fa07848af83bf02ba116c1d18377008a0e0403784a71d4e109421f87150f56040c022806f0a5a39e44bd8583070e00ac01444a78816116c1fe84a70a56078c36f802103c2457c1df815d07460e841bb838100de14b42e6802902061be42e391c3279d1be637f86f9197232ec31e8c9f029a125a081c52d190a2bcc1c581c322de4edc769810316a6298c0518d5102d234822e6c52d12f50ff6205845b07420ddc01083810a5a12b4367865907fa457c1de897b0af10ff60ee83fd09d1116e25584a903c21b5420340219b32008422d4141827619549fd40218b9a102c2a7814100de1b04299852f03921af401084ad03aa152409d84eb0fba146c61c8c5916d62c1c67b8cf905ee0ce4648d29506b530e6010840b028212b40ea882d0e0a1b240f085cd07024f3c8af47dd8a5e1f72010c5cd0816153c36386d50caa151c91e9263105a13ac0eb802122be30e2010c14108161b1c41681d509560ddc32e86590702174c0104c398a6614bc0e681c90d7a31645b58a77198a2c1c67b8cf905ee0ce49d28977a5ce0d6a010c0210af11736205814108961bec41681d508b612b432a8dfa88b714bc2988ca688971bec61c4141828236646d7837b070214cc29785310816116c36487051bea329c64889770896101420383a10b99116e0a08d991b5e102c2a7852f0a8e48f49318c3909d637d4299852f039a1af46488c43196a320c5a88a610bf60ce4051915f167a35e41469235176105066cc806f0a5e102c72b92630282149c2a341418a5e102c0378d991b5e116c6fa8e57105a07641bd85330a5614c46538c9112ee37ec32a8c370bf6050436f4dfb8a5e327465984c315e137d66588df51905116e295923d040e1b2436687010df615240958dfb0a4e116c22f8405080e15bc252913d03cd395e38086fb0fb936be20581d7105a1c146d74dfb8a6614bc2388cea9b5f14cc2978daf1922320c0668df5883a29826d7c52f19613666297852d195d349e9db81049a2f11ec73c442588c61092680c18d25052a2e29985311515332e74883cf1cf129fe53f841d1a0133266698cd50c7a332a238c5330a5e11c234ecc970c7a326234cc6990d3a15e2663c0cd080d2a2e6748cf30c7a33d226ec58309b91fb6298852d19511fa6545863d1511024e04983ca8fbb327465a863d19651f6600794a28fab166432c85788e23332431e8cc688e333dc31e8cf8884b3a9c1c5846f1cf1108623b8e74808b01bc2be8381084a10842388391251e18fc01580451aaa3544690866d08fe05a43888071000a4f1a238c7d508e11f5e0e1849488e301bc23184710fde1d6c1c0916f1a4237dc6aa4421884a10843eac381276d108621283810386109403784210faa))) (q (q (ReplayFast.packedGroup 6 0x454430884bb17390fbe0f68027003a008c00a837706f626644c48995126e207429980bf237205dc25d880f131e29fc697891c860b0c148e88886860b13ac62d8859060a222c96e88690d1e0fbc0f885e526d2225a1f7ce8b07dd0c1662d885903e23a2c43c84eb0bde1bc420985411016220c44787031d1621e4299837706f64b7443483470d1e204c324830506ce21840ea864f096221fa441c6f109d6316c42c81f11d1621e42098541101617bc299837706f64b7443483470d1e204c326864b10c234bc43f468f86f20dec343868d0d1e225c44186fd28f213a262dcc5b2a46223a769ced313b61bc44f14ed38dd61bb44eb449386ea0dec0a5849286cb08041b249a7934e255275dc37506f61242370c17725ba009c2ba930305721b848cc813306120af2370c6e1289d39ae20d84111345269e75d89a704a61c1e383944e934f3a2c1bc86fd06ce47440e993130bca275c4e689a71cd6266275dc60b172e094a754c0a316393a9e128878e9d230a9c15f41c789da071a73bc5111ced3a2e303837706f2035c2044e878caa5152740c5fb080139ee0e9854a9cef060c9894e73898a12ec73989b70caa26ba739c4bb28aa26ba737c0d722c139ae21a93889ccf0f5c4c64305860a0d8a72cc17d028606f272bc419151d394617e8a169c870f5c8744e37a6223aec14444df8dbe137c6fa4e198d6e1ad436f47d38fa614a256ec33715b938168e884389bf70fc46c44df58c5a117a6e1c705247536c60c494fe9b5f0cd49d54da58a0207c49344d999b323c6c01c8ffc9b3300dc01f8f509b2f168c32a93ca9b1f135c3514d6989be12626adc5fb15c1354e103813a9a73173c2e886de9a3f52bca2042a18aba0a8268ec25904d1345e8f185790baa0a1a688c6b50935343e35b849a99ff1bdc3414cfd8b9e17549264cf983723b22679d311296633ca67bc143058533d60eb86c9050d33ce38c8284991f057464743c181a20f02501c207020d1d06501813909861d02678ccf11f4211ec7d24cf188fa11fc86e4ce9a6221c6266acfb108ee3eb2537d12b14dd1916912864488a311442924cd38102029a5eac56f17a9333606680c70791332e86483cf218533267f5866d1fd933162fe808699871b1c36a8620872b11ac1ca43c18782457a65ad08f08f641ca653c0cb0511324e06685fb0856457a647c655095913460bc84d0987307c42788540986f1c04a064bdf8cc2412a5eac25d233d2f3e02893ea905720ac6cd4b9d9b4a4f225c6c5911a3d2e1e1f88d28878f35e491a83c68f6f34743db4b7d8ad215842e34b6b89b616e25aecd1507e24554006800f1ca20ea2596c62518ed2cae1f38d4e832708c414440eb817e14cc3cd879f0e721cb40e88171032603aa2f6c1530bda2e4a593c1ed01464a9258fc2f1051e20a258ec177066e069a0e2c4f9038913460f884f10e8e4bac2684b158b1218742f44b0b8a724b1a448d2bf0571134e149841715210fb62f38890838f0ec4347817b235e134c3fb81c70f9e0fb2584c501160f0cdc9d54aff893645d424b4a8b822a363c2aa8db09513010c5ce4a7f8692054c3a54a7d94fa2c5457f840f161129f66a98b0a94f71ba40bc84f9167929d627683b109a7150497584d294d70c2c50b4a578e060c2c1b14a178e0e0d8a4bdc41523c922de34d9466916715fc68d487d8cae1a0a239c47314ad211683d8f3307ba423a40ec8b7116600a23f4c58104391f763ee920d20091f761e983dd1ff91ece2e983ca8eef16f42e185788e2b1b3c1964711a822079a37fc3dd07ae3a2a2fcc5f91e6e3cf41e78f3a8bf317e485783d3215917e61ee85f88df315b42b285c68d8318d415f46938b0e160485a44418afe29aa1b8c46708f63db2151c5730aca17a2129c5710ac617a2116c56726e908ae10b8bde84530d4c38285fd0dbd086e96a81ba841f109c97c40a587e24bea03ece591c320d3c1a982290d26175413382651ad208ac6e180370d26086c3a887590eb61cd4393822d1c6e083c0528191033e39cc0858353069e352473383710fb2122c73d8e6f0b0a189c08f807d054502966e1803706a60d3c3498d491cce020405280db01c64b1469c42258b2616c2107c353069e1a4c6a48e6701020dc404f820f03b20d441a68d972406066408980a50e1a0a341128b2c845b0d3c1a893d3057639bc73d8d951b2d08ae70c82290d26099c6b482c51b8600dc721822b1c6e0a7415f422b869e0d449e993ed1cde39ec3118469088108a670c809f1b863964111834f0d9a0d4436c8353069a094c7028d490baa099c73382651ad20dc40408037045608a47218357170e2df410d86c1059209240738e371cd64fb42b4867f0cd508ae01b834f03b20d4c1a68d972406066410d8b1f163a0cd43608b2b0526179459342299ad200dc04f82bb1c6e08b410d822b0ea200143ae8228845b35a401b8e1904361d443ae810b0df208b43138e7a8df3027c01b821b053e2f5469c86c101b64b12360c7550ede1d64393829506660292116cd691c32027c1a781e503b20d4c1528005045a39dc1228d390202038c50b42539b860944134809901be38dc1888e7b0b0a189c10e87510fc2042c3bb82528d3b1614894821e8d27027c1368e048b9b2f3c785819d1e4d15265ae8ccf0a023332295c587007e0f3c89f44a788321d1a22dc58d279d) (ReplayFast.packedGroup 6 0x1f3c3d0874b258602fc42e888f2916201a060c1a512ea21fc0c8837728aa1b541bc837b0956078420481db0d9e13a41f5834902a23a1c275836b06ea148c231868f03d603044ed89cf135210341d88d9900161fdc3f887cf10064b0c2a0890b0dea0c12060c15106ea0de426289c913460ec46cc80c108161044a3f8886818305e429781eb06920dac00587f50fee1fec3bf87cf0e964dc496180bf0446241c90b8886801705e41098849099e1afc08f93bf16f61f9406080c300151a3e109836b06ea0de446288cd118222e434786ed03e205e420683b11872366440187f10e36133c06080c3023e1c4c9df487f9d0e1f4416c881390f2231425fc4bf11990b661bb94550daa0de41bd84ab03c210240ed86cf09d20fac1a481510c923a1c27582d9118a226c45d88cd118222e434786ed0a3e10341d888d10d164e643c088130bea227c18282f31b950b661bb837b09560a7416c84c511d626cc0ea81db26b90b661bb94550daa0de41bd84ab03c210240ed86cf09d23a1c27589db11e2273c4d482d910061fc48d7832d12951f4644187cd911625ca16ac3d721d5069616a8975034a1f3446d81a50f9a1f4444b84bb117606943e6887f0fa1225e4d9887f829648123e8c8eb0976226a3e6c88b094322bc25b8972834b069425084bd115d128616a8974834b0b541bc87d1034a271438084a1135e1464286898f138e26ec3e68897133e0ec49388f471382028c216887e912f3a2ca06864f120221fc5d189c08f9b0ce447f4709a1ae11a486e44a188c606440138375002a0dec0a78ad8834b06440d284a10322009c00a814f058912860138015029e0dd41bd830d15b226da0d2c1a50fa21464250830512aa474c38482090f9a0c2c4cd890b2576471c4f18ba3111d1f3618589e889430ce44c341a58fa212843e6889707ae23ec4cd850d0a320dd41bd84970266069447fd48912a906964c88179133a1a2c27581ef0dd2069247dc89711f6399c25048fb86f6119c23d90f091bf39cc45d48db896612dc46248a3a1fe127c87c489786ea0ddc1bd90d7093e43423e8c7d112f9207620e8b268fe717c41478e568fa30b543e547cd86ee0dec7a2849f1e951f2e4ba8795897622ba250c37706f20dec86f849f21c9113e1d8834b249e17d406287cd16f61fcc25084ce85ab0b54743898285b313040fb8e730a3e266c4f4840d27150b561bb837b095607540ed82d5089e131425f88bb05b24d7444d42d989d6064416c444f85aa0ddc1bd84ab03aa076c27588c5098626cc9ae82d885ab5154324837706f634bc74386c7095607541b4815107d60b543c0879503c20de436a840903b61b3c27484eb0fa21f2c40e888b0a4e225c45d88c111a222e48d7863d0762113c4534897898625ca445c51b11b5207640e888b0a36237a40ec027003a008c00a881c9117130c4c647cba8aa1b1c1bb837b095607543248d2f1d0e0da40a883eb05aa1df43cb878103b60de436784e903c21b543e5837706f21024013801d0046005440e8991131207ac0bc88071b4223ea3e8c51911151f2ea2a86c706ee0dec25581d5105a102c3248d2f1d0e0da40a883eb05aa1df43cb87810fa21e540f083790daa10240ed86cf09d213ac3e588c111a217b445c47cb86ee0de4204837b09d207ac40387cb112e4f448e88954912f26b492789d2900f0c149e894c3066649cc4a747cb921e23fc48185ed8762477a1f5c37706f634bc48c436985de0da216cc2d906ee0dec25581e106f2515436a840903b61b3c2748d2f098a23ac49289951392268c0f5817906922e4c29785ed0f0202fc0628795110e241c8d7927512890b661bb837b095607841bc94550daa10240ed86cf09d205443248e871a5e1274013801d0046005446088a3119a22e444d88c5103a10340f881790dda0ec42a08a75100e200c35f877f0f960b64927938507d5222e4b98883915e21e674384c3130521a632b939090c3195c17342a5823e0c44152915304ad1d360c0832886d30da43a648598046005469d480f80364932381c70306c5202e36786c50cfd1b8692783b10f9a1f141f1464f86ee0de42fd842708010c16182937312a90c164aa83050c9e0fa418491d311d6131452b88f08c9f226c1f4c30923d10c164aa89a7060a0fa432786e106ee0dec8e8880b125e277c69784bb138d202e745880b26062482405c80b23a22ab4981892490174b7498189128dc3193c96e830503da13ac745837906f60d240a991d10dc2202c49d89450a6602fc20a91e510061c6c0b98179128213a4362944e901713ac745897102ee054c1a481ed0a6602fc38d81d10e761e3458e929d01325422370c1ed135a253c4ef8533017e05dc53f880f237213144f28a6b13d1193e1828e8b0c9e02fc45c464f9d161a3c96e830503da13ac32788d11146229c346833702ee474472882fd06c6231446486c72a3646e2327ce8b0d1e4b743278177114d1a3e29988b88c9f3a2c327880f117223448e8897b1189193e1a481ed0e9605440ac85750ac615c42b5837706f622f425886c7289d0fa62f281910046005405a895507d2269a1f7c64910210fa637e836703a64b748e8830509d63a2c1ba837706f20dec21a83ef1cd6028c7ad8f531eba3d9435a8f6b09d2189423783e912761b844d143e9814607b405f83b107d227344e488c10de2)) (q (ReplayFast.packedGroup 6 0x262c43d84fd017a0a341b689b120c20f3c2b947f791aa22944a4814b098624f20d0c217039e026410c81ef27a21e7c3a187f70a120b0c09981a102e605dc19489348fef086439981a88feb086410a830710c11f3600e8219042a085c81b904d04da40723d0c30112a11e560108e5e8f17216c4ac81f7115115ce0e79065227236348c282a30a22083a28bc6492935105620c88dc8827071c488430b8dd236ba180c309142e0a8a100c20125a1007647a8215042e4b8c00e42cf84320c2c15f422b919e13144f341c78aee08642b28573042a15b45ef81c7060226f20e3c219042a2f7c2bb85650ae615b443089bc803b007447a87950f161f3421a401d91ea1fd400e944b08261fdc20a87cd111100763fa88f5003a1e5410c8215042e512c9d691b505061b542f586c90da2222405b81dd03ae4cac19883670de221ac0fe886510be14b40e383490432085410b909b207a0b3c81141c790d6219443b87a1066a073c449913910e6145c0e38880803b23d400e822b12a11f46186894c84574eb410b82150506075c9aa401d8fea07ec29688f50f2a085410b822b1006204c00e93ad05061b542f580b726561f4448f481391ea08ac4018293100f086410b904f062240d2401c7cd12fd08ae47a87f50456086410a8217275a46d414186d1293e251a3fbc795042a085c8da89a484570a4c3ca822b1272073c04c92968feb1e2c47a879513421f344ea85ef0a66086410a821728964eb4141888508261b5436486d1016e07740eb932b0662248c4a187d106ce25623e8c3490432085410b82930de607e4827903520320b3e18b82cd86320b3416791f28f9b085410b91b488271e2c47a87950f9a104c44247cd8f1623d43ca841f082e26823e5c8e90666250a3d0c86b10ca0ccc42b4413882621da115c219042e0ca419581dd0da208aa19ec33506791e5606b860704551e2e47a944b275a08549888217236a0a0c0eb86c9270d165e2f784130b2d1e06134809903891dee34a86b88e9b086410b874c8e97106427f92468d7f02c40e746bb842e1ac48c28268863f2e4c3c5831e8d67085480946b1a5a64b64151443d831a10f2347c219042e45a2327c2070ee518ae35986bb0d610fb600583ec8747002c1d145cd8c0e52ca2d9c1b90aeb022c93c45719976335c5a9456b8b26158e2c085b289a7161c2bf8fda899f133c5949083079e41da267d08121160f5483944bf88f611a4887446588ee11d423291108943173483444939e9243b40cd8fa2887b086410b86a106610fae8c281ce876313a427186950a510dee0cc8a8a86f316242f443778c4a379a1bac41f25490dae36886b886d30a346354305a1823cfa16cc6cf0d71084e8f4937f016906ae0ff80b1152d064636a840882b7094414e9438823f0a9c15e40c18462507a013c2f727a100562fa877a80170dd41bd800b004e005424888de802b009c00a8e870425009e1bb837b002a12ac0ea800b28aa1b1c2a58e8706ea23144ed84c30922030200ec5ef09a5005600585750ac615c42b587cb003a22f44df8015271a124c4e284c3135d0056005837506f6124400e88e50ae215ac2b18575117a002c0138375002a0dec4d7814f026e008e7de8fad08ca3eaa00ec00b1d761282005c01d12ea1e544be800b023e10b4327801d12ea008c00a8859016a064473b897912de1f340ad8970823f007408f897482b70de41bd843d0762056c23e8fb4803b00740c887d1035500760d5800b28aa1b1c0118015016a471c4aa837706f612ac0ea8d2f1d0e0da40f081510daa0fac04c882d085a03ec441801d24e6372c3c0874309d61f3471c8932803b3a1c762837706f634bc00e856b047a092a152cfcf13fe414a0d5ce87035622ba129c62b0549084e26084be834b033420440c388f641d2005c00b018625f2005c7950015030e061800a82b70dd41bb837906f6228a061c11f094225bc2868463085a193c4bc87cd12e221c41d880a30185047e250851904a5030e1bb837906f63d6424f8f5e8017002c4b740c19ce626ca005c37712ea515436a837906f612ac0f0840903b61b3c27483eb069205447438d2f034a13ac1b583750182030c769811f05b21a3c0c881eb0a4a056c4ed89cf1352278c20c8c390762200c6cc87f10015056e0c8837906f613a414e84c51346275c2f7918f02b5047e7438812818703044ba80c304a6492c28c889b10f2238a061c9750182069414e80c310f2133c4ba81a5053a0304061887928aa1b1c1bb837b0956075441681e102a21b541f58e8709d6047c10981eb08160d241b5837506f20ec46cc800b0fee1fec3e787a125860c1417a880711ed0c164f4890b13c649c419c830481870ddca2a86d506f20dec25581e10812076c36784e907d60d243248e8709d6233446088b911921bac2f79459065a229a060c37712ea515436a837906f612ac0f0840903b61b3c27483eb069207540a886c71d0e34bc0d284eb10fe0304416842d0816220c35f88bb118222e442a851903da030a35fc97506ee0dec25581d50182220ca2a86c7105a102c21681a510fe0fac1a481e102a21b547438d2f09d607ac08f82130186133e28c897284270ddc1bd84ab03b60de4a2a86cf09d225e2061c37506f20ec46cc80c2823f0ddca2a86d506f20dec25581e1081225c2061c1790a5e0dac00587f70ff6) (q (ReplayFast.packedGroup 6 0x464a397c00b23c51c6e00591488ddb002c8fb46bf801649fa35dc00b24151ace00591a08d63002c8cf46af801644b2355c00b23851a9e00591a68c57002c8a646118016453a2f6c00b228900a600580288af3002c2bc45a186724f44949862a8aef189c63b45738da21882139c56104e50cf6374833c897f11dc25f456589ea17b228bc33914f50e161eb8384877f15a41df422b8aee08aa0c9c5fd0325144e01b88388883161c22044f383f2308a114c5350451129e37a8bc8878317fc1e0443d8042368a20fc0211c4910560108e6c882700846a043ef80423a721f5c0211d350e460108e3a86eb0084725435d8042382a18cc0211ba10c560108d768603008474642cf80423a5a166c0211d410b2e005826b003a487a15ac349275109d619b889484e715a4a52426f83d64962115c65b056907f6298931883431ba4a22417d8b4231c209cc17d257103be178935a802b0e4411581a1002a48b4077801d02720a34148895c82734f6c00e40ef842e068413480ef002a007410a9033202609d409c888910d621cc0fe8a9108161064932888483fb068400a81fd2496221209cc1a1002a09bc0fd81f9027109be10a80ef2026085c81987cd1c2e02640d0801504de09cc37886f3027109ce0d0801512ba1bd492589d484df0074139826f063209d418b80ef034200541a582cd05962574493927b0602102c93289d48597068400a801d06ea1cbc205841d24ca264a137c219042e00548b481a1126a08ac43280ef003a17944a3922d0be20a4420e835d126103be077822b8d7e06820f8c0cd22bd03be00a85e50342005491680ee8273492c4ac40ef8342005400e826b249603bc54981f102721314a7a41f18432073a077c1f10342005492580ef045625643e885f28457068400a924b0432085c8b4801d042a17cc12582ef061a0bfc035878b14221e6c3cf877f0e5a08ac13782cb12862214461925d06222e4a165c01d098a214c20f880084df068400a801d267a2004446422b914224a4262892283e3068400a924b13aa086415f88c7061a13144f040ef843203bc0e7c30d057d03be2d581a1002a086492582c3057e052c17f89f9003a09ac3c587411a0a03bc0e3c5f112cd03be4ec80ef125106861f5801503421bec1c881c7039e48f404c82070df614d400e826b004a159410a856d002610a407d915729e6171c1238677229648fc0a787791c31071e0d080150df60854125886d039d068635d8391003a06844ac895d03e217c44ab843d083218443e885ab0be5068610c8217002a45a413787cb038e0ccc0d041c78432085c00a916904de1f2c37a81f10a5a0e440e3822b003a0d2c10a88d511da105418883150be20a3c80892cd059620a20e3c0150bca071c35d89150ada1fd417f8c610be5071e16781c711a50b3e10c8217002a45a41378333082509be00a81c709e609bc46986bb0bca245400e8927051e1d2c48d426f89e6086410b801522d209bc46a82cf0d7624c2167c219042e00548b4801d0722251c147874b126909be115801d042a0b3c1f7826f20250fbe10c8215059e4074115831709e60fbc0f880150bca0fac0e780db0d62026428988d7087a25740d391ab094d144e4ab86b110e50fbe10c8215059e40741158319062e13cc35986f5042a37b404f81f10a5a005400e834b051e0fac0e78391013223b44cb801b09fe069c812873b07de3862167c22b09e607c43e6801d04e609d4296801506960c5c16685e5059d07c60fe81fb03e2235c3588856859f1bd437686f112ba0b3c4f044f3838e08ac10c8217002a45a400e834b042a250c474892302ee1f341f586b1072225644ea925303de1bcc2f8828f0042404c13982cc887b235c27f89568723179400a43018a5a00741a58219042a1bd4924879f0f2e074428b88108457005411592d307d508ae1158015003a085c180895911d20ccc81985e5051e2752180c22b07d6005410c81cf0132179418088d712ba255c0bb86f109fe106439991988603026400e821503fa0c0419988ed11ba17c41478419100e20a407d948e8603005400e8565042e004c819828f11da265c99c84ff139640fc2899041136a0e4423d903a8457086410b801522d223544a18219042e00548b48931034307c410c8217002a45a400e85e5126a251c27f87f281df0bc417988ca802b1e8400a8219057d00561778217039e0c0400e834b04320bfc18681a101de1ba419c8803045623cc44c88ef11a610f4195832902a619346c688e70d0e05cc297801509e62382115c1cf01de0ce419a82190e9a1fdc16140ef8132007449688cf13ce07d40a986ef0c9a15cc0588893051a0d7c3cf872d0456130c07789dd1372102c9a84573860200741a58219042e23cc21e832b065236344e8868702e614bc00a89ab09e7461464982a2834306844c2436d8e0a46320d0c1cf0dd20684401884f0f3213cc41786ab06da1aba279c219042e1a1c345868d0656235445289490fee24fc1fe84c512850db60e781a11006213c3cb8787003a0d2c10c86a7058615cc29784f509e6204c3fb817b06da0c8444c88ef11a6054c9ad82730e35204e3a688dc8ae706842b9843d0e9a239a401c1f903ea214c05888988ae7086416181a10fee0864161857311de11dc1b6457384320b0c31e88d906db073c04c801d0aca004c058814b0722) (ReplayFast.packedGroup 6 0x13dc2788c8493270f841ee8e989183230467185788cbb19742d4415d82ba264a4dcc7dd156d26de59c90c707ba3cfa036c03100d9063e195818e8d471bbc59e45db8bb61a8a4dac4bb190126ce5fb91591a522f7a4d8c7e315551e4e3c98af7158a0bcc56a49af865a26b615685ec935703fc07d801502fe4d722b8c8830ae11e4e3c982f105ee2ff24d4c8e107ba0f3c79549a795d232144d2c4c51911268e0a5851c934330a45db8cb3259e325a4cfcaf915aa2a8c28b8af0933b2c0c17a891715ad0bd617a8e3e933703e44c7499989720ba24cbca4714ce03bc516499583c209041444987930e091a4c9c44d0955264655e949917b5263e07988990bd926364a483309317197c7e04989811610224c3c59d117126163168496930709fc123497d90a61de409549478b36338a44dc34f0dbe226c4a3497b8db2078c2574979828e00a24bbc69b066119ee403867a92eb1b640f194ea92e70f3c7b049718082022c1a18611025612b24b7c7cb0c22079a329c65304792586316845c92bb07640f281008ae71b142b9495b914222e24acc0fd01ea079a4abc4b90dbd24a600b892892ab3c743b88f5284f709ec53044838906008a243c023090e481a4a7c49524cd25364f882f11451252e52689fb05e228c24a4c5d1128f1a6c2bc4929801a24a24a2cb0b0cba15e24a1ca7113ee29240778a2e92832fa4624936f15a924fe58584b4927b130c624493b8936125c292844917ed24e6186851c875b0d4c2cf83ac91c71a64a4142f591c60bd45f5493798c62c341788c0c8cbf11f423f84792225196e2cf83a88973197c32d857887730ee425c44e7830e139a475c5db0dbd1e863d088ea926b17542bc493383b2079408440d9811a036233ec8070cf924c61b0836303ae4ad2497cf4901ce038c77a492d802a07740eb880303752416111809f114e0b8c291c8c70af10ec61d8852291cb241447290d48c57088c04f81e70c5622e2494c019102506de0eb81bc836306dc0d881e6924f13141868c489243229c16148e5920a24823d3cb8b0cda23943d3492586a609fc2ce891e92470adc2bc4921a1da0f54871491f8b8e247640386aa923700fc2c38d649233118c28e491588f6346a489c205020d244617f8de2921f51b43a649038c2e240a485c8a7057d241e450823c920700542dd85890c36228c2bc49019fb2480483b48ff80ae4e8a47dcde9274d001e0cd80070eb123de00d86aa91eb07640f28106800f00d439a8727000d1e8604887a091e704a40b248f194be0a34620472581ce00dc39288e891df184425548ed84321e842f688eb8252079a474c03719a5239e32a9456831306240c2802891cb20642a848e385e20bdc60448e19e5241cc1e9907091bf36fc2c68d2691bb17042bc48db906218d246cc7d526ed098e13181892541235e28693310d8e152a46ac6fb2515234e031805f03cd17fe0ee91b3227a17fc20348d1835a079a467cbf905ea2bca466c09103cd0aa617f82a8919703f439945a3831a0cbc196871928a6340229ac6d50b4607c41d440658a6a01922cfc5350b3d0fee29a83fa919314d468f48c78a6a34e226fc53509bd231629a8df4918714d470c47118a6a1c42448c5351121230629a8c74917b14d45f748bb8a6a52ba316c5350c5922e629a8d42915f14d489348a98a6a2de2453c535257d229629a934c8e6714d4399412b8a6a04aa376c5350dd9228e29a92c0914314d48fc46af8a6a1aba44fc535237d1aae29a86aa913714d48c848998a6a459a36fc5350dbd079e29a81e6912f1b8ca21489583de0ccc4bb9214912714d4316931e911b201c33f488396e2220a322c6250c8912ce51e84b309822bba29ac535061a2232447c0db23051b5e64f8c9b09762bb2365c0311bbd14e62c191d68a6b1b2c29a85390dae19fc5fb488d8a6a14e45fb44b9940227f425c8a04893f127c4468dfd277d223624f918a911700dc63b48898b0a290a43cc87916b1221e01d8df8910b48ac33d488391062da42778b60910713c42808cda90e7014c43948818ca619443fb44db89b635a243fc5e3074a16ec3fb487b8a1e2d0a2b2c1790a5e02fc8b8856490f34fdc59f47e38fc62a7c19a8aa090ef13f40884873893e05a408a84c90fce1c3c3ed8e3c8c8b161c01f846f0c8921c641882b890db17c44b1486b8caa19fa38bc4f90e2d21960f685091d51217e22484aa8e8b1d142b2406580ca3ac242ec18d0d4251c242dc0d500511fee05980ad0c2105ae0bc8339243a1c5c3fd816b241d1c5e0bc921d25c24f421fdc5d30b1a166c8aa800d001e0ea41d583cb07f61f5434c917d0dbe171c37b845a8adb16146cd93b9043901a62b6859d0b3601a401445b7841a1c5a2dac50d0a96075499845518b6e15442da459f8b3e2fc2005c00b179521660058d1690af002c98a485580162f52429c00b15111dde00587768687002c1a1484980163172081c00b02051a6600586988787002c1e147d580161f520c3c00b030d086e005821a874b002c1d2481380162f82408c00b25a916fe00585be900f002c62f4803801631ba400c00b25091fde0058dba8fe7002c51347d1801625823e6c00b12b50ace00582b28f97002c9f9417f801605fa154c00b05511e8600594f88f17002c73f474d80163afa3a5c00b25591d06005938e8e77002c95447338016)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2e8e26a9090947b28f401e80391e152e7688d83d71ed52dee7a983d921f92ab68858aad22312de641993cb0c0607c25b8d0731fae423c5e38f8696db005435549b5936a32125b0d2d30bd122ae09288aa968719b47ee4b3d86a2195c46348c1a4ae230259cd26322763b22594d0c11e6d2c9e28d93fe8cfb179c33e4b1f928a12d258ec4ff16b12c366508aed175a2fd44878c3e8ab732f457b855b18912c0e46385e895e325ec4a2495786a2255a575d0ed1ece06647dc400b8e32331c9a286d100152af637b888c956f201c67f4ab399e62a2a556c3d71ed12aae2ee826500de35e241ac8350dbd2a9e2f084b9153d26664cc8f2307ae40b254fc01b11850c8e191876d8eda0ae2517c03f145d27ee4fd8b64952310bc2048a8b9af201bc6a44a8997822ef42628ab28f171b4431b878a92d325a46424a838672304a53aca75150529fe00d8b7494f7085c09893d304be00a253ac47b08ee41da538c5e7139529b60218812949b456c9e149c393864174336905e94933f744ff907a94871cbc1444a3d9e5200d47c24a319fae27fc8394a2f80723c4a514cfd113fe4182513c6971a6d28464fb8a71098a29b2502ccfd249a006c2f44a018a0e09d20e6c8c3039927f624d84970a1a11824fdcce518a61c5c66c49f9a0f6421c1eb8f3293e3125c161813110e211824efd0571e4a0f5c82949a983aa06ea392c3d30e49232e07a88ca90b3005442c490f83ea277a10dc0150435120e205848290f7185c48743ed8d1e0fb242bd3ad10ad21562af88548f9b14244d4473b8cc21f32139c56f04e51ac600a873a84c7005435840cf819e098a319c6fb10f50c9e319832693d31354244855f0796007c2b0845e89bf088c26f40eb83e603aa4f3c5d315fd277e2f88b1e821f0d2408749db82224cca4dec11126190dee01d837a93530cdc63c42b384320aca4ccd029204e0f4c79048878b26221a35dc5e3002a1fdc35d85a891c326a4470908107ae3cb2491c185124510b623a842c931717740c3800a8cbf197c66a442d88f6262a088c42d02210b964cc821505c925ce24191171ece0f5c8844483937a25ca236c46d09064442400cfe70ee242ba088c11105fe20024b7c5290a4a136424b48ad9a6e031ca7148018222177c2f188ad015e02ac11580150fee12e411c8800915b0444456896f0be6276c11c82ab0fed276e456941f12df178c2ef82430c3a51fc17282eb043212e2456c5e30bbe52140829337154e12e430f899905d608e4482442ba8de2002158d22b049d04462f282b10b76044430b861d0c3600543fb89df085600542ef82b1245602bc05580990b8201dc07c80f30bda25f445687d50e2922b64f38bf688570ac44f3861d28fe186c30e842b17ed0f7e4db89db07be3cda2dcc62d095910ae28e8ba1115a21fa158c1110be6178c21592370196096c39d824f00f217f440982b1057d10ae08885f313ce10ac05580af0492093c6f180fb19864782215c111049e279c08885f313d227c421580ff01ee09246f18077047a169430f8223013e241c5fb936123aa16e44b749f1a8fe330c4f381110492378ca7549e98a3a279e08889e58b8a1a024f1d3bd1239248e00a8923065d278609681e693bf24cc48549dda0b2414c1ee8f2493b726dc85949d9830a1afa4ebc2ad065127460f789bf8dd23242088c5e5022126be5a98cb9188a30944d2c6ef1129220e65d8c8516a62e9c62293d10a124b9c0d441118222220c12280af015617142168015137d220e4e88111822200541868883015e02ac21689be91070c3408880af0156026400a842d1105044600a842d061a044499b89ae82ff1f2c4e34111861a10b496c811105de2b2c0bf851d08c632ec5a98ba71972269433689d59ff61dc486d417f861a005421681ff02fe4d7428e49a5990a311428485a082231794088492384c2248c196496f80f20d3c6d8896e822304444d280af01560c3400a853d137f2fdc30889af97ee14745d087f70b7626fc6718d290495269608880af0156026418680150a7a0914441c07701f603e40798acb0bda330c4be8bf70e2b18442564111861a0444082861f0c3a10ac553933712ba178c2ef80150a7a092c69488c117ed04462ef830d25b200541778245047e01dc03c8269242e2694205842b0c32187c07b80ff135e04441a787cb04be228c4b781e70fee20cc47987150b51044638c8265012214f45fb851d022213ac441844909c5044629e9419022221e419c89d3866630aa4d7c30d048a08fc90b89a50a7a26ac28e49a584d22b2c03c80770bbe00542b991a3074651fc661800b1926269412f89ae934b14f4132801f26ce1f4c25684af24fa04fc441856908be118c4d29109201235b488f49a58a7a2bac4b989a493a3091430e8104938f02441324487a40e121c90980228a9314f45b685488b7f16fca714973938e44044b949b5936a2ba22a4d35f098215224e7c0ff01ee079a4a2c9450dbd27367f09007200a3f341298ff49397201c72649718d8e1b344b849c9a0e63f5c26792009143050c2edc1490051137e04f88a089b71b7c26f862d09b6176a4e3d10922023d52408c015037e07040218810864f0c9c09682b884f3136c6c64187830e024a062c0c504f126e63ee89b91e3127161e78f6293830b0c9a982b8937f0e848e249bd87be0f441ed8f509377) (ReplayFast.packedGroup 6 0x51c8b486bf049603f407a82231222018c04f840912b2326c55c849089db13b46d042df9ad2119431a887882bb09a412584390aea0b7c0ae8a511bda272663f8c9f14ba106c108cc3f194229741498ade82bb09a42ba82df0542092c111809f02ba294411e806300be34640d8849a82bb118c134857505be050421c824b002a48d41088d29226a13b405680b305fe08cc014815d13e113b643c8ba716f620c427685251c950b7e150824b0446027c02382bb1362346493c8c3310f2084463c82df047915d61258575002a29c4161851d1a22343c1398e168aeb092c1348047136204740a789b124f202142ba811d1a32088c04f82bb008e179c21c846318f20bfc0b28e8d1532244411e94c508061694461913513913a3693c80851a320514a2f86b0984745e461149b18446027c4d84e8b9a363b425a8c5c922ee378a41fcfd120d63b7c8318df700a620fa108c26b246a10d489a91391fea40f477a90ef21c600c42c0821089db13b427f8b509d0f1bcc44a4e7fa46a34a41318bd9050518de42486a70c6d39ee78987711e5139de54c84a1156a2d22739c51f03812ad655a924521152ad655a8f2907b63cb2736cef921ee22cc86e4e6b83ba075c0dd4e678446027a517c2a1117123ae517877111d539963b88fd69cbf290440e4a839b1e368a4e9c49b0576366a43cc87913a62a0c187833710f139766238cbf06722d5272bced50ee23bea2bbca790ee243742bb9098905350647328cb710522eca42dc13913810346068885a9ca3231c30486de9c9f30ec6bb8b489c9b44dc6434e4ba2121dc48044e3f880e03443d9436b8d920daa71ec5190df61dcca118491173636ec0ea81470d2a1a442308ce307423862139c2bb04e538ee23688909c4b3c5c3b88f429c3b321c61d8b4924a62ea216cc6c705b13866a7084328cbb0e8432e4e1789be212264dce4f1935382e69c84ac86e30dc4233847b07ae447216ac2d51e9d36ae0da81af03cd363e6d58c8a8c631ad43188d8e9bfb16644614df9913e22f26a1cca118fe2c3420e8a5c903b2d3461f8ca118fe2eb440e8a5c939b36844e687711a852f864dc877117c12a9e1a885e7154d025e04b86109beb2d1c161455b976e32f42f8855a934b130c56a89a5154537b616188db15b1094e8889105213e094c82349658cda25926f4cddf00f9379e88183d31ead377e74f846f1d2937462c983b4927b368c6e583351279372e61484c3159935de1998c1c9ad335a46bb4dbb802a179c35386b8993b25cc64e4daf888216142c091149b5729a420e8cbe927b24f456a4da398962ee465f8bff121e2be26d0cff50ee243526cdc32b06521b1473d4c9d897e32945a684f9193912fe7fc877121b1119623284be93a7274c6254d9987b20f848694d6988ea11dc86e4635906218d46b444bf897e444c23391229aef43d423d90d89ad30cac1948631280d20a62f888289a5b00346964d658d9e1b544a240238576236c011418f895e217c367818e9a87410c84e90fd04a6441a6a0d02121a2426424f90d69a7700e478e4d398d9e1b5436c89448127174c04948db91b64f4a697c59f0af1349e34c84e89a3f414477480e31e692b9e4518ae71631345e77980e31e8524be49780e701d23ad2682cf2720ce039476f4cff80fa27fc6da48cd811a233258cc8a31631336652c8ae91876320c0f9876699af414c66acf2507c2416a1c0c3810756005c06a87b322bd334e52c8c3b051a2ea264dc3f503cd32460b08c90931302144c44c9793fe3c4a559c0951565324e0dc9278992303548fa4c8195462d4c2628b56811f023c0f347638ec6095a2d4c5a9113531462628cba894b315462884c515ad128e24b84a5094531ee05980ad085531e610588bb0169318e3b98c6298ef2ba45f98c3b01de32223eac4b50b3616644a3942109522bc40ea84d70a9516e64a385790faa16e263ac261065d2b9e130857895a70afc9e282c49363050c3574145808e3c0405a81450e9523e677580e31e6d1b5e2fe8856896712cc36b406180c20e023f1d0a313fe3f8a36dc8f90db6131432f46db8fc626c4573833315a5197e36d865e903b1bcc40e4c718a1e416a637d3e70a95318e28691d498bf1dc48514c5d8b36102262dc11117a530e6088843098573b3c611c7711dc1306e25c82ea96334ac42bc44a3892e126c25187d2936f0c944a24979802e006458c8064806700cc01e8ec08c8f11ec23e8f9e8c832264a2e45558c8e155432045d78c2a46a472e43ff829a25e21efc3df136e42ba1e4c5d7079213841ff81e6968f22449d082b88cbf2d1c60d833718f510b6216865e981b322457484bd19012dee6458c3b06722d2255dd2210d71274619c89d092e730fc65283391699120e241897315762dea5f7cbef2001221e336888697e311b41614a718bc229c24e2c3dd13892fbe88a9103208a38747d74be1a1a643541e98f42968f1b6c5a34abb87c22aea4d4c1db13512f6e13392e289b3126c26c84969653147442f8bf693c30d442369320890f226423682bc890b00a4236c12913c1008e2438023090a11b243ec70110f90c16860830516520f5479d4bd5a51a371a5e5c49709362bfc26a8daa89b313642304bc993f219b45d24bc18b26405a5decfd10ee24182475d2af1fb5175e2eb88ea974703344894aaf97462aba41ad4b31069)) (q (ReplayFast.packedGroup 6 0xdc44fc846920e907f66258cbf051e2ee20c8c66d0ab5063e4cb89f4828b2f24524866d1f1a3f6c5e3907881fb0aec03740238046092a01ec2d521b900ae47784b4804705140158191054603f41348387015602bc05882a1040e036c04c8223013e0bbc18682ff122222e411e92f7009e006420584290d1244e40118a4b0352156c43c8831133e130c6118b43098d008e011803d1cda27543368bb72976312201ec463029e33c2011c40b1b46050415088791cba20c401e8d9b13a6008c64e403d8dca21e44188b7b081605cc04c809f0a7a0bbc27585430a4e118c0c7829d05760c9c26c84970dbe127421d864903fa0f94220803d076107f63e387c30efe1fc44a082d3243a0a3c5c0403d88821dc4459803d1d71063e23181db0586063c1958a3f0d0e25242bd84c703fa094c3b888b31db1131e1d88efd1bca40021d8c7711a363b5a0fec66d0c1a32b40fe8bfc870f0514015819104d203f417f82a1028208f400c805f00c6346410189b1114a219a16fc7010cf506a6830906d08f62ef20a2c2670056088c04f819101fa0bfc0a28207256e28ba0a2c0fd032200ac13385d5153205140d48203037e47bc4e341a994ea2ef44b988790936097c15d8b7b15561d3a0a2c2ff04ce00ac111809f032203f40a2820302720a840a088b9035e27020a2c4eb1532244417f830d0baa088c04f82ef05422a0c11e801700c609940a281a905760c2c5208aff177a095e4708b7a83532aac03788e116f633620a2ca99081610cc2a2855b07ce326c41f8bc916f5048e1038a968243150c581402b83220a8c07e8121061a08d41188233054603f41d88267246a34a4091851b0055048e24d814707fe1afc8a184330a8d00ae1d88267246a44e415180fd0a7a0504091849713e20b0c226849d27a61afc951843300565144416412389d6099c91a913908c60aec0a6814707fe122c35f874b186610cc2f588790f2a27344ea8d8f26922a6c54e86690ce619b43564121861a08c4119822305de048461f8ca115da328c5fa80ef26e225cc3be81ab0f2e13cc52e4121824235a409182df04d226c46f6412384ce096413f81a910f10486111809f028205141348ded136251740918121023a25648e0414584ce09640a284eb10f233c40998dcb134a31246608b570dd222520a2c203028900f601e8386828b09a442d813904b6176a015c3b108c609ac0a282870e96125c16181dd00564f4c1878b190af618d41c38bef098e1f9c3f787e10eb608747e582571ff9131e26484c702d219b477f43878ee20e1c3d587eb0992131c0b494ac8c6b18d47ba8f7f1f4e37cc10e46358ee20e1c7b787631eed0ec61d882688c570dc43844575a622329c21945058e3246f21f6c3ed255513b691a8d791cdd09ce61f8ca105262972108ca59190e30ec92e8ba88323064407e8211049609cc133924b0df60bfc276881d161a102c97744ed8446027c6f680471a5a4d8c48386b508c90c2e54c8e5e842303f40c88015049609a4538821104e738f42254211a4960844082818b153220746bc88e1144508462058223013e492c37d82ff161a084454c92b7247e081c35a895a8423088c04f8a7514821ad46968906832303f492586fb0bc2179c00a89cb049608c411a88491b761a9c28c819104ce281491a8433023a51746f68a5d18fe3234208821083230d4c134827f127d03f6186827301fa13b449c830b0496244417f824b04ce041499b82a1085e08f4066801717ee217c25787b303210c2e12582310466096c133830a84e703f4125826709da0414282842f019a09cc21780cd1222006c2048a91012a0aec4f342738bce085c12d823304e61ac2282c0fd042e29c428e44fb8a0a13ec5a9453f953e1adc69c44ed89da03f4133824b04462a642ea84390a7e2ad44708095155645d415d9091092e272229fca59190a321c61d8e4d17521bd43b444ed861a13b227fc3ff124113b607e824b046208cc133851d0763096c185c217061509ce13983ff058506a60d481c081ab035411e430b87fe01341618a7b092d0b6e6d58d2c8353050c0a4874a82bb088c04f821704fa08cc12d848481fb0bbc134815d016206a407e852905be31fc64f8ca108320c2a07ec15d01fa179c00d8a0505b6092c4888cc70653218c4b4841914710b6e0ae82690bce281407e92f723e2006c0d480b1015e092c4888cc722720b6c177813306524d8c1d88464865331fc64f8c3f169a308437a84ff11290c2e63f8ca5193e30fc4b9887681fb09a40ae81a9085e092c91a840b01fa0b6e5288ded161903f607e80f50162088c04f8640835309a40ae85750162118c31584ed04964bdc0d48141058622ac16d849b10e214920d4ca210162026417781330576220c19488790ff21e7c3cc8743105e14fc0d48b3306162d62315c26902ba15d497b91f1003617842f38933002a18ac6888d0f130a0b0c4ab88ab057118ae4e5801b08c6036c0a386bf009e18ac31a8cc700ce092a31ac8632682131453e462b9cae460c80588b31ffd15d6134815d016215d412580f50542005407e842f246a02bc055862b0c6a25bc24d4635854202c405780ab002a0aec0a386bf002a2444031830d0c56063c5fb457584d20574217801b0bc2179c07a80ab013215d43bc84970586279c6888d0f28a6167c2044575803648d405880150576) (ReplayFast.packedGroup 6 0x1cbc36a851d28922fda046c3110df604fc2f085e7011a081c91f87730d6a0054319408da496474437d802305de1034046882d258a0a5c0eb8269047e18dc14482510421023621980230df6005492585e10bce0a5c11f8e3d011a1b4c319caf10969023600a86fb0bc2179c0468697163d103654c823f051215d496f4311827e0c4433989a712ea18cc663840d0a6918ce00a86328ce74b4c011823f0cf11036431840d22623252319c023085e03ec07f80f70c65191600e897f051e2542319c40900ee01e411f85e1030e0234134869704be0cb43d085ec862310e41c383110a6b41cc28e84631cc90c4609f86ad087200542f085e700464b1411f89a706222a6437e91cd03aa0eb64608bf6862317842f38285051233cc13381e1090653ac5fb86b71ac9077e00a811d068504fe18681df075a14d4011813f00361a3a09fc5350046081c02e81e500fa36d459b8751002a04fc70a810b0132099c05586bf01be38044be8e111c4e38cc1888d128a6b4744011853500ba2b845a5860724ca01ec021844b061514d601185e10bce14d4319463791c22ad428787b28c671bec2a3882d03b218da29ac023047e017417785752a1e474421983f10bc2179c134825104221d3c8f685190c6e38cc40e847b00f90eb61d6801b075a008c03c823f03be01742f085e70d4a329c3198763013202ac07c80f3002a17b44be85350ce638cc03e8db50c8a389a3b1c5e10bce23d431b8ab5134d18de00a86728c670eb401192d303be0bbc205842f01f6156c1f8854d9792269a1d6c1df0046017421c8387075a2b24518950f11c10eb621c83871c4641cc00a80230bc2179c339908b08ea39920efc02300ba17842f3823f075a4744384854d040e329c684868f0db2079403e8015027e026405586bf01f61d9406f897d0c661dc401f86371b1a37a42c783cf0eea3a3a09fc01503c6077c10385e10bce53f447a8269022e04fc41993e1003e15a45cf86fb0ee6117c705468f8df617842f380150ce648fa2a6c6fb002a1ab454c86730aea153414443ad804608fc384868f075914d602e87630a6a1c545bc47639b1a061c29b43ad804608fc1d6870995c24c4404343ad8e121ab41d6470980461bd602e950e8d5b0d341a98a98875b00543568023047e17842f392c5134e0eb45cb8a98875b0a2467984830d6a1adc4a283ac8d5b008c11f805d08722d2c347d2d30cf3329c9f446738d6a1adc4a2859f279519a65978b41154a2d944878b228c6b032c91a89bc8c1301a46f1455d892218d423043a79222092a034d23500d1034e5f380d301ae0e9a091c267261234da034ce7f1a5215749fc402380d21824011406980d2492c091451b88f611f47db83d71e21116637d88d50d2a07644574123861a048c28d80af0156005404c80230bc201a42c485c7157e15a42cd8599040e036c37d8589247e23543b988d91186116404f807d0eca1dc42c38dd71455146e186812304ce008c1208069157e0a1408e91d10cd2112c28d4669a3a238f408e851ba8ba0c2a091c02300d21bec28d820712ba048ca7e8101018e162400a8d3710f61a5c6fc454d83ae153228dc02300d21bec2c486690a8e20b435a81d90a3519a6011826904a2090403491d105de10cc9888a99042219a471e881c8cd31a942d5846314ea2904773850f1e3e35e412989f9239211ec2b486231fa63184332869c8c1b075c2a54069804601a4304c379061a08b22ffc32f0db5176e4a3807318c113264c884c9297e2b02264c9912932534222ec1db174106ae4978d04826308b41bc40f5833a067c787406986121324011824101ea04c4347834f0bc2162413380ab015e47c497181db03ba4bdc0c286bf00d253bc304891e826303d43478023048213240829337256e09a48c7825f085e03340d585ff157e31842b4859b29de10246bc93950262251c22e83ff179506ae07a834f00461a5c2c486b70a3503d626480f5035602c445640f5804603d42ed85ff0c1918d69b2849a8c1b13240118c610b32166c05780ab1301176e07a802304821324082842f0bb617fe33c85bd1b75176e55f8c610b36023207ac0230992162435a86b701ea24cc28d40f5804613242c486b50d6e176c05780ab013213ac17780f5061a162463088bd0b3616640f1807d0ef21d940348133024e1dc44d784b11625176e4ae851b861a22f227dc07d0ee21d92264c4fb0d2e13249a5826725ae10e41c38a9920e63f5c4ff8ab51d06238227dc4c900460e1c21c8241061a2afc63085990a36099c27d8285153215ee7eb907321161dc4240908e8a370c341208269098e31842cd85990872146c8a08483095e334228dc51f0a3906de20385ff036d13ee04c88c303721de2046d31104d234dc263808c89930c3401184c90d2e0d3c2c48439070e22f435b92a3153241cc7eb908b0ee213ec4ff44d980fa1dc46da44c9870e10e401184c904ce0904177830d11fa2afc1428a9910522b7c27d8a3089930e1c21c802304820c3463082690b36131c49c84631b42255472b8adf1c9e289407191830fb9131e6748d48811b02342044419977a106471242cb85960a0a20ccd1701c627fc76843b1846600a2159c2b304c9008e1848022870f3934899841d0832298a1b8c71904d10cae7e2877120290b568458f6701c63c1201ec03d0cda3d3472190da84a7))) (q (q (ReplayFast.packedGroup 6 0x82c5ba82871e0207740eb80b5037a4b949a8420b8df61a9c5cd4191828a005400c858d06a609a42ea825b04fe17a42bc86fb09fd060e1198235003216340a28023002a36fc091820b06a60b0c13485d504b209f413f85e928a638ec35b849481eb03d424941238032070413485d5179a1ad435b8122828f3b940728f2e828b499c00c41238446027c48384df109209fc490408d811a424a08bc2330e9502367728fd9084a41f2015c74b0479008e6ab801980460914005c00b002a00ac36e86d10d920bfc011830d047e023400c83a3258a04e408b80870d12051416183a9168e080c091934a828b00541d18139258a1b7436886c90daa08fc02182bb029601ec068805911fe0b6c1298d8d03660f247664117802a0e8c09c81410dba1b4436486d50992227408b8df482730044a0041178746010c0a5880300f6016416d925f23922c5c25a4019811a0504005801500561b7436886c905fe008c11f81470586006408b8269269602c45df8b46822f099c0a281ff10b500663038019022e10cc13381ff0271051e0468023047e005436e86d10286045c344814704d202b40d681b30dd9051e0a5830d028a10a428e414580464b1421c82030245045e30380190866096c2f640c39b5e1104801857d200100f652c8c3b0526321a00cd2e326f9002e01586dd0046002c14b801500ee03e42e680c30585002e01e802304d2005401582ff061a0514046811705860064344814700f201dc8d1800b29e1051e186808704a20c2417f82ef1cee08441d488e11af2143439740198dba1b2436a82590502096c5a38011003201ec5018980822f02340158b75054200f40118269002a173c36886d506120c3411f81450576094c0a38077234651fca7889db065a52dc103825b0a0a214c2948465022d051e02186d10daa01ec02c8d2d11fe118ca5b8851022f12bc43c8be1181900f6011826900560c2417f830d011a0bbc0a08117058600f403c807701fe03dc3f9825f10dd00f620584330c0e00f208bc2692636102c00a8309061a0bbc02182bb028e01dc07f80f715a2141408b4147a636102c12884330c0e021c0c882108187026412b402b8056008c061807900ee051c0ff80b10435051e01180c300ee01e404682a300560c2417f8145028e0b0c0c1809901f2095e07986bf0ef211b20c1c2c3234609a40058a7b15b2125c4b98be118fd051e011823f0186329c046802b05fe0c340a280f701fe03ec03b807905460504161826914f617540bf84970a3a10a438c81470a96138c25a86c72841051e293854309d234043698e3a818702340a0802b06120bfc011830d047e051417780c30306051c14280992a1e2a643bc805900ae10340d88ec88307050414b8147858609a41288147153208445208b71065639ec51e8672828f24a412c807b00220ae2061d2c50282102c21c8575086600f41fe82030f66216c20480572a1d00f696282970616279c29a402b802a0aec011804306120bfc186823f028a02340c18ca700ee030c66383a30056118c0a383ff0d7e1d046198a0304a60ca401e402b80861f649b1802a818701dc6538141002a010c20580fb01fe03dc13482530baa05fc548811713560ef42888cf708be17b46198b0d04ae34240614257927a18aa08bc015022e118c1ff8c33007b21e470e8e25007a29e401b8576822f053c3ec81171131060e15d802300860c24186823f028a0234962807b1252016402b8183080e2a646c4840d03522ce414b82568307015c00c8015087210cc20485d304a60f2c68c85b30306080c91d86cd0dd9132698884c8850b0a1414482671cd51a3e5c782b88c6741e43b88fda84a72acc13440c384a6030c52445cd8156266a2adc33908a3532c72e43a9870e2dc20a2c3a90046051411f808d09462b8403a8ac90d9248f4368805d05464c7438489a7099e238422886be828b0ea4011823f00ba543c03d80431592128c98e870911c20514644454d84b60b2a282cadb07fd132628285cc894701745a543a98a9a008c18684c900ba023415082a307520eac1d180cd03e2156c2518207247a25c4501455b80f208fc15d8ab304d202ac07c898f0c22214c36c84ac8947128c28e454d8046132411f8ca7011a102c011830901f60c3402e82ef05420ea421483f10c6615342ad463386120c349f444c9861a18ca1dcc4c907720a445884637803e34da319c023047e18cc02e82ff06124b14a87807b0022010c31b872f08c6279c54c88e1065605143478bfd176e089c475472f953229046a146379c6e4c445ec86368d1f41e483d8fd3110e3e1233cc66d201a1dc48864673908a0f7483c89651fa5030e23480c28c670c34319463780d209644334633804608fc21c85750046017403d80432a1e4b1417791d11bf6102c29aca99028a156a0c8cba5032227e2188cd8d04d1062e4c586971a9104fe51386b8811b0c34046801b004604fc0c5924b052d062e09f808d0a6a099c01180412a1e08fc00c82ca827f023400d80230bce178409f808d0d921b7418880150c664b1431b818b105a0f2ca4e4637827e023418886370bce178436486dd23a200543198a9905de102c1f9855b04d209445e482108c6f1b7436485e10bce0054303801b0c6710cc416844b03aa230425a4311811a04fc1888535810e006c206c439070e14d2188c5e7002a) (ReplayFast.packedGroup 6 0x125c4f8827909ae338c0f087fb08121494094808482a30b0c46d84a9096904a6177801509d615144648151025223cc43887fb095210ec66982d702d60efc1468b2113a22ee21dfcb3f188630f42068c4a82d7298450789f5148e05ac53442d786920d145f4427d84d20b0c49083250d1d09ee28786988353126c282849681ab296c51d8a4714d209ec52c40c381aa186430f802b002a0bfc12582c304d224843fb84df046a0c9431b8890810b29043198c2b0e1219b43d391bb15ed00ae0618dbf0032187c00a85df0bc619ec30c85e504ce00ac21892350352021404583a7081106a693c89b1049502d693c8c93247500ae8e8804705760bfc1258223136202d468c811d029e30cc780802b08c6241c2d291d510f216d428681a9097e334c3d0850919822be462580ef17fd03667738c2a8187005406c861f0bbe178c134867b0185036609f801908724f9c72a40c38186186406ace05027d030e2ea82bb05de005406a91d10046179430f84270bc60bfc1258d290186080c0a581430292489c91d88c5050a06bc4ad88d30d9e036425487108187109c1258d290446070c06187190c1647440998015095613ac2a2827d04be01bc2938463029a122c1ff88ef009e08ec469889b02e619240aa83d30f420b5c1df43d394b22dec20c43bf877e0f4c523833914d10f4e0f680a303450b5e39f873d0efe1e6424982d727a22ffa1dfc1a90b9e0f4a13ec27d138e22e4132895b18c61f6213ec27d0d62096c11983ff0a4e0efc25a44ab802a152c0e981d5118212ac03788b70aba12d2255c8791ad216c47128d990832250a06ac3090baa008c30f85e30862005412582bb09560e9c54580d508121b3c27fc1e129d512ae00a80d70d62096c11984ff0a39129e1038a34894b018c08884a50c7e0062252c063029a0444169915500310f4e38a87711d15018e186806307a6041499b87b90cd616642cd94ea87a7018c088922b0031042610380cd085204221e1c93b0a39018e03182d98222237c00c42d38b1a0062046cb57189232cc28b8cc080c7044400c858d049600543dc82ff061a0c242bb80630bc2023435a86b70a7e19f2046c7b904960bfc186830900c6044400c82d9011a24446df8a18811b1784161858d049608d4a29894e80c70b0c14e8111003216342bb822306fa005420582ef01b60a845e6870b0282132467e85d1118e148c48382690bb62444324800d00c6026405883c3095623f4292857108760f4c04684a507ca1f1c3e4877f10120b4c2538b7317da0ce460744a5822219a44fd84a506720a3c5e147b9840e044400c8dbf22ca499c54b8269001e17541328bcd0d2e14d23d5c0cf00511e865ab8b4f097a2a8a3bec1110651129e253854082b3044400c415582aa2bbc0ac8ac48ec7201c9c8474f82822b4a3a5c59f07551cbe4c3824e8e2f0854033802887a7438487983d31ff11a9e00a86a710491c5677991831fdd1b9e7e68fc904da3f5a2d8d0d921ea3bdc3d390f289a7134c7e9858120f10c4e18986e7166e1d443a9870f103216c483f918b20351b9e3738fda862741bc80a918b0f72206c1899078889b007c22687148dcf3f543738fc48e1341ec3b88fdc8dcf205c18945b18b620c4c5e046db84624c42357cc971e511a264c98d7d07b635d233ec4df0a4519ce83b87711fb1198e4638d2e8a472484331852281ab137c4ab80d5081119766858aa08b47168c5564631996a2b7a315c75b1019180e26f823c8bef007c49182648bb74a3c13445cf94f21dc468b4371a3360dc22e6c223013e187c30c84411121023684a90930cda02321e4c6db03550b566958ad2828f0b541e48146888308e422040d984fa03622d9c5e11239168e4e28de689f31c840028070893f35043b88fdf1f8e3fc424f8ff688d7178435b867c864711ac439416b89f205aa0efcd1903bd024604883228aef044453f456582222d8229ac6fb1735143e301865c8a0b174431844e98d3e31d2271c01510a9132610b893489431b9c5844495804a25f2249c7931281119610a89248883086448244258d42168a206c1ed0ac905ae0fa816a88070054424436386c633d41b0409783b6078404b43d3a80a3bda07ac0f515d50f2607480e71d6d024e37d850f0ef5023e049808f0f650ef61188b82876340347b5911b141644321d4c223013e1aba195c6c71a710c2e5dd86710cea448216dcc5f1fc50a8e25c87d0850b096c1d8428189d6120a12bcfb707a63c4210dc907049508462fb8a0d148a0ccc50a420b8b1a070c739418383ca1b748af4145a2be100c30183aa827f0c340114123a11e1aa4845404988761c5a011c01900924f34011858d22aa0e2c0078011027e171c2cc859b0ad208b41bc8abf04820054225838712ea230c24a814515c6048a0a2ca4319e626540ee92430bb6118209fc049045a0de400c858d22aa003c55f838b1b7e090421c85750a321bec09f41239f0e423c7718fd7203216140b486ca809301240a280188093012417f80190b1a4554007800d1b7e008c00a8123295208f42b382a1030604fc37d8ae3094232020c8ca7b0476514a0c1c223013e1ad435b88c309be24844a286628093006402482310289012600c8049028b2b2c1254035828a00d401d8f1c828b3de401b8f0e809308cc11a80190b1a05140118015030606441338049246a)) (q (ReplayFast.packedGroup 6 0x9e42f085e7065b005455e41b7836e466a105cdbf04150c9e4ae84a4864b00dc9f28220855b2b4c15f82ad064a1aca189ccc90cea4d0a17ec6cd0da61ae2026c14900990ade088827c850307341b68432839b30e4217418b84864c42044cacb0031009603c818b0b86455401281cd0222062c2e185bd048a085c04484c90baa050436e89e28113062c1228a3300f201dc121818b0b7a170c0128111011210bc10b82b71b2e0a0215bc217034a02542ee91ff098e35e401488070d360adc22b42818d56050426441658b0a161c85b4025804a09a40c5802511ea170c2de8111042e132432888f702810096140802525f6062c2de8089048609140b280ab062505963be80f901e64ef4320846302ca2b7c03c880b01e603e43be93bd0c82122c44c80770e660bf400a82bf0686139c69142fd891619549b093930d7e15c4817801c82cb03cc07c93bd0c82118c33282fd11ce03cc07c864108c601dc44c816504321afa17eca4b211e3f5c83983772111059607c80f3113201dc399866510c2059445d899b003a1b9c17e9030862703e407980990ef223b416042fd8b0a08743ab881f0c864ed431290a0850303cc8f54025848a062c140802500f201dc17e801500510bf65198422804b033403b828101f2007c04c8495031601e42e1802505fa331c647804485fb1b543f9878a8503062c1228a3303160a040128cc7008a0bf422a8c8e85fb07c42e98776850309140c585bd0b8600542f683c111ea04442f48a330b6508b67f492012165062e121811101120a0421780fb00ee01e498881110df208b42c48c61157e17a42cd81a5031609a2140d3cd02222df411680890486091406d858918c22afc2f4858f0b32166c663832905fa0a041938313099e44e455a4327a7de230a189c2810aca331c1b888e506ae5062140c56505010bf682c8e49203e42bc7f390b91186015459b803f0b0e0dc486383b50eb242fc136872707aa23a481c82671e790a068ac899c8113044404486f916fa08b4103858918c22afc2f486fb0ee61f52044c2450b860a0404442c38baa36ec2f44281842e17543b140898112073607d8268811307340448268839b01e412280b1039a129c52941cd82220a041bc408981121b3491e4089839a03cc10382170112091424342819aa608b20e6c217011223d410391cf29fa007c10b81110b1221ec69b82810b32073415042818baa085c4a485f6811301e43a085ed0112280a114c589123d064628684490b6a152c3679426811f100420381e1011d03462e284b4812f00c49cb405f990e296420b8c7c806b09f417f80190ae6330c01a80970496017c133860904f20c3400a80d117a603ae2fd84ff080d0346184830d17ee1474a75846303b61fec2ff8da080bf1c1411486df120e531468c805f03624be204bc035003209f4661830d2a1e0a5c02c805700ba06c497c94ea806b006401a824b04fa330c2b985df0bc609e4184830d05fe0054068809706e203ac5fb80191986177c2f18279061a0bfc026824b078626a413482c3032212b2075c5e3057609a45458d79046a4d1411987f711c60eaa04bc24b19860c3400a82fd17a634a4075804d17ee14744d394eb0c224d8423182810b46078404b8db104b619e44d042fd9d02458c1d340eb9a522fdc28e89a70952122c24140d184461c1411486df120e498c26f80870bf6005c41a88e116f631da01ac019006a134c11f92c504fa330c2b985df0c16178c13c8309061a0bfc17780eb17ee14744d3849d11c22ad41898d890f6613546ad80d1092d03ae16b92c500d6005438286df24c620b42fd8d5b03d207546c488c111c205543d08c8b18fa29645748c3b16f603ac4274035803209f41868cc50c421c1411f92c51986177c13482fd006a4c44132801505860abc3fb83270d7500d613e801919860c3466286210e0a0bf411f85df17a60dc401a83b1134e26642d1896513710c9e1d08bf685fb0c34592932284fb00ac1a681950c3a04fa0cbc61d0031065601581951b7e00642ef85e301321de436680150cf6027c11186cd0496543c962805d016a25d20cac02b013e088c1a7835304964b1469b402b8056187421c802b0c3a00644549157067e48c437d80110a3204fc17e8194805700ac06181970872187c2ef85e3061a0054a87805900ba0eb213cc5e50031065e0158acb0032186430f80c308620c3400c85e30bbe0bfc00a80d1047e4c4413e894517ed034611f8139002a0aec021932304a6034402e8408832b2aec16140c380562b2c00c861f0186543c14b805900ae06c491d40c380562b2c00c84270bc6177c30c861f0bca102c11f80c282e726144fe40c3a58a04e418682ff002a09a4061817304b212d44a2832b04fa16a402e932282e7224469b8a6d0585030e13492c502720c348e882ff00d60bbc00a8463164e065409982bb00864c8c409805900ae017469b88c100de16a4367832d02e6074c2a5889309d60b5c0aa849f0f422dec13c8e7b032e030a13cc08502a22d1429884bd265e299c05e8bb6832b0b0c490849b092e22ac28693d3136e11820a8c8f1175d04a62548bf68187028c0ca8a6114be296c2278a1a810b2ac463489f4805700ac06182c305fe36fc00c861f0c32248400a85df0bc615e412584df064e1a1c2d282670c1208d411d8309061a179430581510936) (q (ReplayFast.packedGroup 6 0x110a115c0e3045508967e180e3013208945ae8fb3045750147bd422580d6039c7dd81050c1e2992073c2991e22089476580611b7e3ec4073822a8533089414c838d80c2092a115c22b1f750a661128ecb1f1e044430580611f863dec1d88df71f661d543b780e3053108965658fb1036a3f0c7bd85811ef600fc0da8fc30c1620343a98819044a15447be823f0cea3e7a115c06b0222065412740e7822208ac78883dd01ce2962115c5df0bc6005408882671ef63e3c2c3803f04563b2c07491791bae014c10f8f7d00c23ecc3aa876f053108ae01f8f8f036a01047e1877513fe163c2c88593079e15e47d98f7d1f6e1824045823f0455039e0738f8e870300c44068753103216042c9877123ce130c36540979efa0e042c08096870300c47dd8f7d0b261dd47c742df87e244e20cbc61d058a00641208f7d1ef6014444782de812f00c4028821f0eb21d4c390881907023ec45e78771012e3e7c261856b032e3f0a1c0c031043e1d4c40c87590e4201445e78dd71f3e036c16f8fc3044a37441488f8e85bf16346d6861d11520e2c21c8773041204fa13dc46324cd05d62e984d522ea05d400f845f118a158435b861f279d086e10d850909fa2d4a10dcb1d1975084613d89448377162455f85c71bfa0a82094c129006b04440308195037600d20d8d50f052e015c02c81b083771b341c0412985fe01842c69155276e003409486c90da21b742fe821a825316349db848f18e60c3418482ff022201840ca85e502520d4c16f824b0ae6330c5fb82230b1a4edc6df84ad03b6075499a81bb079208440c741298b1a4edc639811100c20654186862119860e9c382812887031b7431043119af20c421bfc4cf12010d46a358c5d0b8d0bce50e8e8514dd0ba6012829683b307640f1c2e90132037c1d641d98d9a076463782f3008e0e340f186d9091a53da179c6cd0db22212174c1110dba1b34030862104fa0ba20a7c047029e04e401282f28687009417489ce85e703e4079864105d3399c12442df99861c142b985fd0dbd094e38288368433129412741e98036242a0e9c2191bde02542424189831247c20c1d2db10a1057e3128df082ab35dc61d40e18de60d14179864d275e13ca068c77314a5023627b86e08043008403080150bc6177c16f40218e0a20b40ec81d524c6005401085e30bca177c705832b118202342938ba110fd023622984d70cc5008625a850d09d61c1403080150bc60e94010882d03a622da010c0610e0a20dc2ef85e3096a112c41681d503d2498c2a78111002a18842fd82a30041018608880150c2e186c30e81830b8a16ec0af83510482094c2f2887f114e01848da80d11096153c931882d09d607a40e98977096a143417483811d02008643c82d702aa1e8406a8a1f011a02146698151004212f44d0408d811a322c64187671875023605183bf0d460232010c02119a603843a493a48357297463f841b193d034612985c517ed018630b861b0306187400a887f114e18b42ef85e504a60d4412085bb0b122acc0308343035603421a1cd2703ba0a2468089c6835714841a1852480c3094c2dd861d0c2e0d4412081830c36044400a887f114e2acc0308e8104ce18b42ef85e5048a1624425854f24c620b40e981d71242349c48182890386149c0d5846301aa21e42e78cd281a30dfc06842538b76060c30d8617002a103400a85bb0fee185c00a85bb03060d44120861d0c3616242b788a716161964129440d8c5a1fda1bfc7d709210d4630e86170306186c00a890b10fd0ba61c08e3f1099057e17f85bb0b8a060c30e861b0c2e162400a85df10fe12e44ab862d114e0ba40af869922ee07549e0808f105a26ca0d5c8e114b22dec0d54343829624820c1c5bb0b8a187430d81d9105a027c30b80150fee060c1a18d3f00a20d4403e8dcf0b0e105c3b8435183c61b6420694ea868709147248351069a1e4a0c1c5e5022200542dd87f70b8a187430d81d9105a078c0f286d906a60d3430b8bd3080e060c206807d06fe011402e84ad1742115422983430a421a246698cfe86ff01f404f8353069a106466983dd09f61d94231847b06fe49dc3658d4a883301f404f8d311b6a13640288587082f118c93b809684a716e434c945703c2457c6c68252881b166c2c4915524ce00346d983ab174207840f183fb22bd0f4e0b78d24800711e40ce8002878716141e0c031043d0ed60749178875b006415f4299849e0ed414c82950c160eb21dac26b12210ec62c08b8d1bed0eb61aa813e86ef13546bc42eba2e6000a15cc9450e9507fe34683371b4905f663d914105d5002e105804d002a492c2f2800b02fa0ae421c81ff016201dc408851f08d6147215cc2b902fa1794105804d00160dc6124836d80b601ee5bb807a857300541d1407588160ca403a838682fb01342f2820b0016093a014c029046e0ae2026c015009a00942df404d841605f4059836d0099082e105926686db05f402181b5848a0b120bed24b0bca0e1c21c85e10bce00548ab827906da0dc433286f70b7a1ddc40392190d4e188c28f82c502860aac36081b5035e0ddc461817d075a4b14376417d8bc2179c0be846504d10eb613c824686ef01f46ba8dcf1bbe222c74f4371a2ae09e492589a305890db68ab82790bca02b413392cb06da31845be85990b3a10ac569436da2ae) (ReplayFast.packedGroup 6 0x21454c8cd3066a1a348ed81f9051a0bdc07494c316fe1e7c3cc82ff0e8620bc4328b21040603dc27585032536083c1408bac81ef42a444b943c81d32a6466991db198a0a3407b80e9171103de0a982f7051a03dc59093d1067214243cd879f0efe1d0c78493a5053a05e40378bb081ef0a3400a8181114621fc213828109862eb2074ccd305ee07e4146833529861e7c2618743175a21948c68b2081a317ec0e640cd86921b8c32686c2819317ec62d40c783d607b40f789f2811317641264087810e175404485e905a602561bc824e811317540438075040e099c54b895d266e2334132810101920254a7e82170bce1bec3b986971c32196c4608a9f100e12d2043c075040e01e45658019010e492c0684087804a2b2c074801900ea099c10385d50542050404380f7004a01dc03c808928520ab2044c223013e01dc10b817f047a079c17082be810f01dc03c8207247a473c083947f0d8e08f406382b305d901d604480ff004a2b2c13382d901d251fc943812f02564a1c012868126fe085c03a830b058a3a4415f83a312be197c23190ef1fea35b486a4075804a50a4943805b0d0201d43be80cd1d220afc5298d4905c6118c0f88145010e1f4c97f857106fd04be133947f0baa085c2f382a3250e04ae02d8217058a0afc08d8125050a0b5207fc089012b099c08240898baa099c0448379012a257410c4095812a175404485e905a60de45e6814100f201dc07481cd01fe06942e4812f0cc20ab46f140958baa02241bc85e905a61a045e6931b012a01dc25180e9039a39bc8ac94a8812b1b742ea808906f20862044c01b0bce175410b8197004a01dc9db8089039a03a4111809f012a03fc0d288bf057103fe07b80ff00ee01e40e982be812b088c04f80f701fe01dc03c85d5042e1b1c35b812f081202546bc81870bda04ac29b412f8446027c07f8079042e17240b18343119a12b40bf812f1025058e10b861102c6096c6f14197842e1754133895d04321294123859d0451046e10b825f135903a600c824881c303a40cb80e081d3179408d801881c303a42f281b501c23424a14896b0bce178455b8249044631da0dac11b1451065e07485e5032e342400581b4832f002c2f2811b00320384074896b0bce178472782bf156e0a9c4ce82a481c303a461d85e50b5601345a481ef0412071c100819705de0382104c0e918761794643896b0bce1784684829306a6296406586b10ad215dc114420181d230ec0268b4903de16ac2f28c87038e21b45d440e1809a03a44b58e4f0d2e2a54070824703f7167415f82af109103860268025219603820e3c0e9187601345a481ef0b561794643896b0bc20d4c0da89630bd617bc1148c7d0b3a4c420dac0e907da393a0cbcc3b190e2ea468481c6823703a42f285e71b7e070c56582c5064e04fa070c5e50bce038407a85e5001603a461d8c8714b20a4c0cb8a2901d230ec2f28c8714b20a4c0708e4f07da046c152419781d230ec2f28c8714b20a4c357411b990e2ea42f880e101d230ec52c82930de6046c11191252362208430985ab06da093a08dc0e9032e02640708c3b036a492c7278e47023506d60748c3b19160cd460e824904d209841bc419781c203a461d8c8714b20a4c0fc86f3190a0e1c21c9059036a2ea405e85f1264a1da454788270e5a065c078907302de11d41c141b581d230ec1499059190a07e4379826b036a4c4480c8c7d252e165c2eb8099104e01549c283730e5a065c25d876123b21c848db8070836b03a461d823102372fcc1788ae881c303a461d8c870de6296414981f905de0d7c3ce88230c2a31f43cb91b10f361dfc3cf834512da2ba413e82ff061a2fcc644815317264dc4111841f26222ea405e85f104ee089c0e8896701c20c5c08d85ad0b9618a433340e981d24aec1048a57134d03a69b98a59190e03a48e98c85070e07ec37881b50402026413392a506c62ea2100c4eb23a632141058b4906ca080464584ef1905082e27591d3190a14044dd8c8b19061bf43bd41b5a3a6321437881fb0e8e2014404882f10464c945d492dd23d237ac60e8b49160e322a0cbc58d01eb070c16240e980320b4c0e18dbf26e625ac8e88269070e10e42ea85e904161bf45a4836701ea07546398e0b1369039e6df801881cb00c401d8ec6814f029c37986e919c9029e62986e518ad025e1868248800300047d88f7b007e161c10f87590f5a305423189ff014e3eec04b80e7003236b456c842d02ea093c28d80fb0361029e04b8fc301ce000400c8f9f1f623dec01f85871f1e087c3a988190c1e19d42a8409781ce000400c8f9f1f623dec2c38f8f036a3b2c04b8fbb01d20f4a04bc1b5032e3b2a000c0a7000101468b581028003025c0da8ecb24563c44072858b0716118c8aa800d01ce089402980511f663df42cd83ab0482171c24e8f9f0cca05bc00084cb0fd61c7a112c097036a3b2c9158f1101ca460c7bd40e581ce036c07284391f75029e04b922b1e22162c1c59155036a3b2c07381971f76112c072845b250e095c52c4097812e2b2c76540979f1e025c6df8f10812f3f0c01680e3012e08947db8081014e1c9c3ac8df71ef5025e7e1858d01c602641128fb704ae0f647dd8fc104563ecc9338c731ef6118c7df8dc728d2025c3a880050b4e34a42e48b510fb60fe424e88590c46))))) (q (q (q (ReplayFast.packedGroup 6 0x554192417983c605c41a9834d02f105fe0bf825110ea1de20bfc25103b209a20bcc06105e505c6012895c82a3027c2c9807d01be1d943bc803f101a07643a88d851ac61d74164815082bf059c29c40e580c20062017c0e51ef200bc76a40e182e204fc2c480f502e21784070858902be099c0bc801b20a627744ef8f25087235e41f08c7082f3096c2328cf3262210cc2fc415f82e21624134817900361ab40af85690b3a098a0afc5e10b1200540af85c682f301342f086a50b1200548298fcf007e0a5c123859d0b8e15e433286230d3a417a0b8c085004a17842c4801504d236fc00c82470b3a171c31c815f946608a20a8c75f000a08ba096c12d1f1a01847b88acb1d7a00c46c88001246231cc0dd84631f121994596412d800219b4565827b1ee23af46fb87531032158c2ab8757103e1604321412b93d21e8a08dc03b10764f1c27c87588213042497a410b81fe20ea084c0fb02960a5a036c06d000a23ea07fc757103e1d6401d8625072a057a031c11100c503f60ec899a81ef1fd407f401180221132074c1d9119500a61aa8028812306144eb408d825a0242043c5e305a50216088808680eb06cc0ec88d080df25ec4604063810e2812015c41d0822325200dc02900c601d40158111173234240a280b118862cfc04c8111188e01bc00d8085187a103c0464085828a02ac3d9840480df310c0a280b1167e05e456a81eb015602642978111188e17c43228c4b0dca4e0c3458c13069e021461e8109186e266c08f806e810b103c3a2406f97d20d2c56a8c490c9a0ad442382710f06124a031c02b00ea081c0148ad50222311c0a2809901622cfc68481eb0126312c372938318260d3c418806f031a217408d872f01fa018a03ac02b025600a4015811101d2312c0428b3f00ea304c0bb8c47299e1bc404c8d091442524409980e7058901d607b802b022201d441840f7805200ac08880e91896021459f8c4302f2533c2788c470de22b540a28a21013246640998927058903a601480e918261a940158ad50222533c0fb8c470de2058c0a28b3f013214046848a210a82201439e87c507ca0f8c1be83af01ee310c29281790d1613440d189ed087604cc24c8c3e81ef0d3c418806f24b6340408d85290916129416240e9805600a456a8111299e07dc62386f102c6051459f809927063422014c02b0222191407481f5005252f417b810b03fa05440b180f7299a213c26184bd0f3e531ca6087431a1214240a28207022203a40fa8099015e02ac0d3861102f2235c5d8828f19610516088814482c70444058814482a300ac08880e90052058ca5e410b805604440858145810e09a2085c029005605142f38dbf04f2042a0a2c02b022202bc0a28645004a01dc07d815082c71314a6741518222021c55382d903120b54124414580560444322802905fa021c2f38269015636fc13c82c51336042e0888bdd049d02169258144805300ac0888085005252c432786f70c8a179c2f09267100e09e433f40298a7a021437b802b0222191418681cf058a04ac09281d9015e02ac4cd81e9049e091c0fd8028810b00ac088830d010a05440748645039e0b140928145025602bc055945d0bda03fc23182b1021504ae088812a828b04440a241518056044407b8145816204ae03a826881ef00ac088855b03f90216015811103fa021401285bd061a04ac19c824701ee02c4228412b861a00ac0888085004a170c2de80e90c8a091c07b80b122de02bc05580ff047a0b14696846302170b6c9fa82f118c903fe32b82a881ef088c04f8025040e4adc43488b8810b0c3404240e995620a3c57a40858056093c03b82490e021a0c43e86528057005454c80ff01d200ac0428dd2805703a48ed86ef153233141a2870519a604bc2058427025603dc50d8a5b141e14cc2fa924b14d200ac530924f0d1613d43e792cf019a1b0c51d810b145903de0958a99198a1c140748015051a2c849258bb901ee2e240c08b85028a02a43fb824f058a092411d9322828b17042dd8ae682572a646628705025e109c20580e90256051414685e51771051654c8cc50e0a04bc205842702561794534412b99a603a4015812b1436296c3a28a608257142419c828d175633745d8411f85fe047a074ca9902563314074812f0e0a3114042c08523b504be030862081d32a6407485e5189503a6205812b23b62e641a58a990dc603a4622802b084e334c6218c3d0a5e1a2c27a85f5249e4b3c3e78c13019a1b0c5f4810b8c960bfca158150810b131404240e98a7a04aca0c40a9832a1882015ca99021600ac07480a9143500ae54c810b23b61b8c6698a47005604bc0f980848057291c54c810b23b61b8c6698705002a02140f98145167e028c9c18c13069e2e44015887e828b0ff40a59496825f291c6628705025e02640a28c1327060e4c59f414584ce20c2097c705244e09a42f185df00c22cfc128862104921f342138c13084a1a8426f410b8e0a005444085c5061a4ec41c7824f258a547c69b40a981d22a64669870523b602140fa82f70726283c19c850927a2130c2d0879b0f2e297431d87390efe1e1c28690a91ff20bfc10e8a2d031e1d445c981531bae09b40858171253a02a2074ca990e0a0a3409585e5177203dc5c4885d16fe03a4042412b9532041e00a80ff91021714186844481ef) (ReplayFast.packedGroup 6 0x25404d81110142055c0748049022604f40f580a702f21b6c1188ca70bd6056c3c387890f2e057462a835b05de21040e3415d868e057462b8c4d189e1a34299864b1029057617b94c282b7026c0bc8231194e1b5497182510226025408880a102ae03a40878049027a05dc18d829d05fe0b9a09ec0a702f22d945a08b69165e2d9c5af81f50db60bdca6185310c962d6c9b6879682270124087809b02f2044c11892e304b230c425e8c2c822703a404d817902262f92024c0e9013605e4024811302f204f45f2404983060254087815d01d2055c04d81110142029c0bc8049168207d41ad8b2f0f2e08c45ef878702b64b8a024c183012a043c0ae80e902ae026c0248180830703a40508179027a302a0c0c0e9012a05e409e8bea809305dc0bc93d10f3e1e5c3a1878704de4a741289235249a4b8c36a86c90c0a08c46048c01098a301c2da8c050092515a0aec17905de0ef417a410f81d2026c08880950142029c0bc8aa516022b5c5638b05068a1b6c11881a715f64b8c57b85330bde094412c8acf0d1a4a743c387890f2e20549e8864b05de0ef457e40e9812a026c0878aa5039e02845828ad702222c040ab80a702f2044c567818115ee0c3407494d90f2e1e1c94e825102b906060888b01058e193448b81810f2e53620c0c78702f24a741289235249a2bec2f59492821f025461d8179030a096c128809b05e2044404a80a1014e07d40ab835b0f361dfc0c187970f0e043c00a830d0302081c0c78193194e088c11982d1053a0b041ff85290c7e1524260822c8327044430385d913060094124418582f2026c0ab815d021d060e00a825924ea4b8c368822304660b4414e83310f96061435f92b682af026c04a81790226393a087c2f103ea026c08880950142029c0bc835b0f2e1e1c087931125c6329c12882590bd6055c3268c8b03062cd4a498b5a83074a7460e415796ce339c94e8c30821f0bc404d8111012a028405381f506b61e6c3bf8799105e088c07782d116ce339c14e803b02f2032c08881831862128466f8207030208fc25240a182f2026c042880e8137025401e81e50e0a05e404d84eb0bfa02842f181e702f2078c0308249049e08cc09c93230b9a0b02050c0a90482183429d409b812a078c727807d020e07940f6809b0bca02840e98c3b1692530c3cb878702f208c48da82510326077426384c3021e307209ec2ff0779043e0bb926d06424a7466d86870766333a050c179046246d41288aa515ae2b3c58286ef15b9026e0f681e703ca109c04a81e31c9e01f4083899d03de2a944fb8ad7116222d45638acf15f60d1437794c302ee14cc05f88950f3e1e640e8810f0e8620bc0ab8e390136028438687310bca2b3c58281a1027907be04a8c3b012a041c4ce81ed03ce079421381e31c9e01f41a294c30f3e29645f98c1d169231f40a981770a6602fc0e841ed820e32220e9c09502f2005417782f526024a44a14825d03a507a638289a683cf05e42fe812f0e0a079608389a683c705e42fe801504b249cc8da81dd046a078c38d933483c705e430f81d98bbe178c2fe801504b249cc8da81dd046a15e444d862f1319074e2e084b8839f07bc56b41a782f20c1c118865710824a440e381a6812b4dcc0bc8309142e0252089c0cb002a044a0c0c03b02f2069c0658181090e096c00a85ed152e260c0578116830300ec0d38179019600541418233058a226435f814481d305e40d3818123a6081c0e3899d01d20576926933b00c503a601d818102f2069c10380cb002a096c07484870bd903a60bc8a97234a02bc123823302ba03a415e41c781960054980823113c2096c65385ed130506060bc81a7019600540c093010db608c442089e104b607342f691a483032ba40d3818105e22fca0dac163034f00f40bc8095972e0d8c498825d046601ec04a41a5aa1e09a20d1c5b71e290666118930104b610aa0cbc2c5048e06540bc80150466065c4508803260d065e300800b01290656030824e831f30bc5b1929d19c1063600f854c822f045c42b418980c220da0c0d373187505fe042924c82f3006c383801b02f2295c8e88b3a82f305e400d8a5723a22a220bcc1710522006c8e88a57142105c69b9801a823300ec00a80fd01e603e408c415983320bac289415588f611f4000415183ba0fd4693411997e217b2089c259050e0a0c11986d11a3a276419740e58d1a1ba406f82ef137d037e9d58275107a04cc3c3914681a308cc16540c781a210e204fc585023501f60638b450cb900ee1a9834d003638cc6da807d1b22161404f8e13007638bc41d875901fe1cd471393d51c22044c8ae82451a6100ee6da807d1b22161401d880d0eae03fc40f8e271ae24f54708407d9c6636d40ec80df1c5e357c04f8e130576384403e86270cda222c23b93e71c55037e19f807c813f0bbc06f8e2f00fa027c11193cd048d037e04f85ab05de50ea03ec0df01ca0554709815100fa00e406f809f01ca05547098db5101a1d4c40c811882ab056406f85ab0dba1b34054801881cb0d4c1a6801a81bf01f41a7835302aa037c0f18d8107ae05e474740df81be078c0b8815500fa0d3c0f286d906a609a40728d490b12018437f843908664e441a840df81be01841d641799a9209a20aac17f19fe05e470681e31b020d4c1a78d491d1e39841a68ddb073a)) (q (ReplayFast.packedGroup 6 0x28c6e281450a261d543b7829b0c1610e42a191d3149e19c44358a54807700b423d8dc5005a007c003847b1c8a35ac72d83570a261d5c3c2879100760cec31e830f05f20b1c05a8e7127a60afa05ac46900590276016847b084101363ad85131b8900ee1ab8340800f007c01685330a5e14b46b0841f1b6e001c01d8e2d07b20f847108e1b0ba62b2c5ae858d24ce070c6998e1f08c6364c41d819b0ea21d6438787fd1a9e142c71886a5162900ee0268e1b00761d643d6847b182900ee0268b371c35001e2c28037000e38b40268e1b166e107c3a887590f621eb41db83891c42118c237803b1c5101362c2858d038631cc096810b1c51001e0268e1b0b1a499c0e184631b26001c41d404d8902480200fc02d04ce013420f8e031b6e007c07d8d33006220e43a8870f0f62020c71082df03ce387a00fc04d1b6e00b420f82671c06007c6df809d0872386c7188b370b121d443d880831c42363403fc093279d013600f82670a6214b403f8dbf003201341ae8319082a2cdc3a887b101060c042e991391b1a48d405a8a9314ae37ac0989520816b36fc00c809306f25482026cdbf003210e421991d1246a2a1ca90804d048e167463080af8e0221aa026c1ed034a0a5c0b0804d00e604c203fc07f01f6029602781e280ff01fc02783ee80ff0c64016879504ce0d7405780b1003e1fa43a887590eae1ec43ed87fd103e020c18085d300fe176c00c8a5280ff14bc2968463087e0b3c9ec83eb0d52142c2aa8889033a19bc1c8843d05760dd200fc267005a01fc30e801f1c0638c404ecdbf1b6e386c01f88390ea21c3c3d880831c420b7c1cb8e1e803f099c03f801f039a48d46df80110c3e187430c81110132072435e85310a5a178c2ef85e5013a20c40528a85186a34345e89383051a2dbc95e8c66814b00540c2832b03ca1a642d3801b1312044495d92bd03aa075c08e92790962060c204409d822214bc2968a8d17ae0a34a278c6c803f01fc6df861f0c3a18640888015005a14cc2978531084e178c2ef85e523a2027453b8cef18b236740c2828d08e22f14675801f03b202d40d4409d80fe187c1c981110c3a0a5c061824e80ff107c6df841504ce0d740168319007e20e43a887b101060c0489c85fb246a018494c801a805b00b46c382671c1e3784166802d1b0e36fc73e80a51a9a161c06c8b371d121d4416f87b101063a4a016c0f7005a3782028c1cd16d6150c0c0402d83d23a4c2e980a51a9a0b3410680511c1e02149f08d791d1201fc73e858d005a0274a028eb30c3a2c54049843880ff07a474982cd00a2383c9f08e89014a35342c380d880a307a474980a51a9a0b3402885891a2a3acc744816d072d014603f820d03d23a4c0528d4d005a39f42c381eb014a35341668b871bf60fc46ff80171b660e04759402d83d23a4c0528d4d005a0b3429985310a5a45946ab926716ba003c009800108c63a243d98d8906de014c09581151d561384028858f02d21edc1cd41159c820454389412b859a2d747448d57000202946a6852d02560c8c75541e98a5e07bc73e8d5724ce00042318de101ee0f647578c731d560dec73140a583e20b340f481ed1d6602947498acb1cfa378401f82671c1e020c31587c083e3361c0528e93159639f40f7c3d701ed07b62cd80250c3a10e463082451b2e4e42052cde103d20b345658e7d014a0b7c7598d871b8e1d643d681ed182907a66f08e89159639f4299853103d23acc1218dff00aa16541cf87bb0eb62cda0f4ce89159639f41cb87b50e1e1efc3d28c1503de3a4c0f480831b0e099c70741ef959639f40f6c463059a11d42338eab00763aba0f5c0d91d1107a62c3838483cf14cc29887a881ef004471a40d9807e14cc2988053043e38241cc406380a60ed2027c025022236fc00c8247015602bc02781110b3a03dc630404f810a04442ce8c611b7e00649bf802501b6018c519924d047a013c8c1801b01b1018e2ce802501b61624031823d0036013c7e98ecf1fba292c48a40ed81da0b020d0ccc5025d032e0658d2900d2329c71b8259034224320bac24b1222093a01dc03b02e9079601d821083c700ec10c41b1807606c20ddc03b0375030e01d80c283a700ec25241cf807608a2047c03b011d05ce01d8172824300ec09041c7807614fa0dac03b1ca1069e01d8960834300ec4bc4197807611b20c9c03b16d9063e01d8a9e831b00ec4e74185807625120c1c03b09b5060601d865a82f300ec48e41638076167a0aec03b07f5056e01d88c282af00ec448414d807622ea09ec03b0c59044e01d88ae821f00ec45440ed8076229a074c03b0dd902a601d889e814f00ec35540a18076226204ad33108922b0a032c03b035a22840d9806480930534162403d98b60ca200fc00f003e045a013c8a1058900460bc803d0bfa009c00881971252044403d4011807605e401e85fd0222009c00a809509c614ec4018011015224842dd88dc802300f404a8179004e14ec49680b30dae005402486c70e0a03b40088cd0812b09040bc803d0bfa044402481e9015100f604a802702c600f204dc00f03190126186802713ca06d2013c0e9004e069c5f94027821e03a40ab809b0222025405080a702f201240898347027a07ac0bb815b17d6302c604935718061a3401385310c961e7c3cb81d127661e1c92a415b821e) (ReplayFast.packedGroup 6 0x6a063ca67197a0a4c624407f8d6e1ad4089858900fe018452b80e08153179c2f080150d6e1ad405481cd07ee06145fb40a98d6a1adc0b184030a3202a42a2924b0bca1adc35a815b036a0fdc06584328153196425a40a78bda03cc0cb40a3976a318200fc50d003d01262b3855f00fd008e2c5861d276e012406380a303a6008a051c58b22aa004c051874d0c3a003c91586f70cee02a4053815b0d2e1a542cd8e1909da34da063c58b01e901262c591550716043c02440a38b160e2c30e9155002615a42b78b7d02821a440bc80a30a6a031a011ce05004503364d888030511030e2c4824e80ff01842e3404183ae1ac2019c5c9048d00260bb804d0f1a0c82000cf7300fe3e4401980411f2e16340048ec11f0200042c2916f22aa31cc786800d01c653247c98b4b018618742cd93c10376091c32a917716a2064c304825d1629030e004824e80ff3dcc031c6470ee100ce0198f0d1f363dcc0318f7300663c347c080c31f3a371c3a8870f1f364594008800f07b201fc7ca40c39f0200cc7868f9b00823e5c004861d01864594008800f00260f647ca85d31b12116c1f98bb5039d030e7b980331e1a018c7cd407f80123b040208f9716ba36245958f9280c703641f08f90806736fc7c88f9b00823e5c7c0801107aa3e5416f91390ba63e4c1f380331f3a2c541338deb00fd00ce0048ec1006615fc6a787bb0eb6087c7b9404180823e442c680631e1a01048b78f9080c7018c0048ec080c73dcc03185850001018e7c080c31f3a00540208f9100c61c947c9815d1f29030e2d5810280833dcc0208f0d06fa27fc3b883cf07b63e547cd85d327b211ca020c3dd018500260208f9715963e4408a8f9d019a03ec7c08f0d00220f841eb8f9b1f2a00247c980011ee619b45ea404195963e4406183dd079e3e047868f950082099c89c808b042601fa066c0c3258a042c08a8acb019a3e447c0952123a63c341f083d71f363e542e991750f6611cc286827282172b2c7c881151f3a182c7c0952100223c341ee83e107ae3e5c7cd8f950012042c7c94115822a3e5c01293cd1f22090c0308f81019a00448e983cf00363e5404dc09b19e50456012861d087210cc12193111f02474c00d410b92363dca081c06b049d03664ff8f90819b10e41c38f96818700447c040b58a6a10e2044c57d023501a6303806915c20222051c0250222539436486d503a619fa02bc05708110276184801a800f001c14b408384d6006a040c69909ca114c081407fa46a006a03ac2dd05c6091a036c249049e016c30140038006033202cc0030569015600193b280a3000c996404d80060742016c233005900ee02c93228073152465d8b530a0e327a003c007264500b6991824e803f064436386c50129007630e811104fa0922004c3f100ba0142003c05900ae01d2001c02d003e001c00e804d0006174c5ae9165001e36243d9801324ce163407b87ed084e01fa001c01d0b1a00b400f93b71aae499c23180091aa23554690883b0ea21d643ed8735087e35ec2448d671afe05a40014009803a00b4003926708c6355c2c693b7001234f46cf803b1b99002600e802d000e499c8b280110b1a4edc1ec8039001235142448d468073038c00883d91aae499c231805500da12246d480391bb101b66d380391ba9015604085330a5e10fc3f287df0e6e1d6c3df83bb0aa601541108d8a80ab365441d8dc0809b0c542c6926703862b2c231843d08260c6401dc0e3007316140b4806c803b001c00f802d007600e400e8315082a160c04183010ba601341f78011013a162403081bb065a0de2026c01d0076007c18a8415005a160c041830100720dd4003852f0b5619bc008809d009a0154167408387ae0edc3de8db880ab13543408cb2809b10fc31287db105500760268055007200ec00e8dbd1ada394a00ec04d00aa00ec00e87711bb90076026801d000e00441eb83e100aa00e401d802d0a6614b433780a31ada37346ec8dc90ba60fc41e2868119da143467d404d805a007401c8e4500aa39e401d801f0a6614bc72d804d1cea371413485130ada1d442ac86250f6239c41bb8e6901020eea026c52f0a5a1aa40cf804d0ffe142a02ac0070c3a162401c805501062afc2e3859d0bd215d46f5801a8107015430e858900720cb42f44055803a00b42e985d500aa39a47038083009a1f0202ac007007600442e9801d07ae1dc46e6401d803e35ac00e85d30baa35cc06c8d5c803b007c00380b50c3a162400e803900aa166c6308a33039e17a202ac01f000e00ec05a861d0b1200746b580391ade042c3b185890a6614c42e3858f0b3a356402a839f01861eea085c5890a5e14c42968caf193e32a407bc32b26c1036604187c101871d6c59b8d54816b007c01d80b4803b085c10a801d1aba09b46ac40a3949a0e5a01cc03b000e007c0168087003200442ef8039013a186430e861f014602d66b58d831ada3552051c0150c16028c73c857d1b8a00dc40687510ea61f6c40c843f1ce204f42bc858f0b5d028e00883e11d5a35b46ec409d862a0fac1f08414807300642ef8007002200ec00f802d013a0c5420a83d700720c0405184d509ba0b3a051c52f0a5a0f142fd812f0e0a04a4681403b805a11ec20a803b013b0adc00c403b800e00b400f847b082a02740088d6b0a62391472d83570076))) (q (q (ReplayFast.packedGroup 6 0x1c02f900d1fce3b547bc8b8b08fa057c3d780050e4600bc02f80711da9003601c801900ae00340308111061a09f401a8cc3016602b402287051301011693180728073006402b8061022234a401a86f5049500660068039003200d201cc057022209f402b8061183217ec00692bd0bbe044401a8dbf04ce48d401c8401080e006c8ce81b703ae14540224039806a015c08886f5006a015c0308267246a05d201ac057006a003401c8149038204a4933403980ae459401a400d80ae00345658034801b003402b8061022209f42b982ff049600e438282530c05003602b8087001a455401a403980ae0184125811104fa17940438015011600e44888d290b920e840c4914301ae458c35887b3006a020422e92668073015c2f2808b00c2044413e8cc30ae60c24186807d1b7e00e2045c057025214a201cc0391232022a01cc0390ae2086c04a89b48117392c339803d268a006a03ec057006a499c0948061022209f4661857306120c342f28bf70952025421d8571028e05aa039c1cd007a0684044405f82aa1dc202bc057061204fa015c02b00bd015e07381448093024c1bc4045811200f406480b503562abc047404380c200fa019c045006500fe122803f0b1228cca35403f800e09142c48025002a00fc2f086fb039e223422c81bb0a96151c18881d706a210ca01fc03f000e09148e98243008616249e6802506f20a849e7804909c64e446cb805703ae1024219801b11c2017c0444057a722365c057870117c604ec21980570812005409c932302e6149c0d38150807f001c0218589249600fa021c2e9000e0094925820306f206c45f18048800f09140218025000e0b12021c0a1048a1c0c0218245048601cc271802d06f101ce03e808b00360222021c0a10b8601f41228073002a4f3402184830dee174c44640a180fa022c0448245048601cc9e680250b1206ec24180a101362b8a050cdeb0085022e012838680e700941c3801100fa0222032d3b102fd008e65e82f7188d00664d8830d02960064056807300ca00540d681b302862284074838d086a3244587401980ca00640118109049500660dc8dc3003101ce03280fb03a501960a580a1002a022c3fd80150366019403940a199f21472032c14d00c9022e67c84b280ff02dc0e591ad051501f6012843880d30034068404b88720222010c0211095011e94c8a6b1989000600082ef004a17cc0258047015603f2025c2ef004a17cc07c807701e6065c35f404784aa000600081df01f60b6407c8025011617cc05380fd0581000614b80fb004a00046df8085008e00440258ccb2169012e11f830925c6006a023c001004a01a482e4001852e36fc023804b000201a4295905280d3044407340019b7e011c02580f900ee03cc08880110c1e0f3c1e880150d7e0284073811116aa2bd4859800100fe04dc16d93731cb9012e07d8089009620048578463029e191a025c23f06122f6c00d404781f6044402380e7217d011e07c807701e604446df8047042a08fc82b90ad0c1e35b457a8b550d7e04dc0508000808f04442d580e70491010e9e784828027036400985890086011c0ca824717ba1674081803fa73a09a2009c043049d003e0238145008e010c00780d900263a4469b8231048d004e023800d00860364070803f1a3a01f406980131dde01a43a74013808e012c02180d9001a038407a8a57007e347403e80d311f2004c00783ff08ea09ca069c00d0086036407a803f008e347403e8013001e22841ff804b0226034c08780ff1fca3bac08590aa81a7034c32a80af27263a8c5a9871d0a0e2a02089c00d0086036407080f514ae00fc0238d1d00fa004c00788a1026628ec5078a471d0e2992087cfed1de242f4085c165299103fe2408a5c80fb003402180d901c203d452b8013001e228403e83ff026603fc0858359021e0a4c49b824f0b7a170c081811305e22cc45008c1082272aa45008b1a821f0d6452b807d1296043c4f5824f0b7a170c0818a01140d043e52b807d05e2282412785bd0b86040c5008a3682170034009800f07fe036407080f514ae09cc52b8ad5098212dc62280af1881040e01686a681ff295c60988430526253207ac0e101b2010c051824e81c3010c0ca80d98096032e01a8018807f093c123859d047900de065803f006e3d4a065cd3b1ffd02d620583871d022f4a054c0110111015e02e80568113423c0548b71016a3b8c0449066816b3f5c2c280a91f0e20ec07f90890eae207c23f93cd211a19b42aa906718e6048a044c0a91f0e3f5c23f81690112423491581591e5902260b4847f011102a66ab857b27ce18c2036c2f1145900b6054807f0d6e1ad416280b500da00b412440b58d6a17842f280150d6e044c0dd8a33039d02a603f80a90b1202d406140a98bc202a205ac249046e01ea054c0150d6e1ad44ab82ab0e9a15e411c824880ff044400a86b70d6a17842f3888d0376063c36a84b902fe01b2034c06900fe005423585e70bc202a428c81c7096902a6034807f002a11ac2f385e1038e2fda034c0a900fe005423585e51bd601a41c3830b018e4162034cdeb015201fc00a846b0bce17842f286b70d6a14644169267096a075406c818500de01a400d40a980fe005423585e50d6a10e421980b50126474c93380a90196036682f89c320a611ec65140cb89da) (ReplayFast.packedGroup 6 0xfc9808a33142500fe4c1827f007d01361aa8054806b0054014835500c60a4c01a801f002200ac02b806500d232fc0268055a6024fd2026c68d04a24a7418e8b55053a033415e401186aa018c0158057052601a465f868d00ca00a4008832104a248d464a80bf00520d5400f80630056015c149806500d232fc346801103f21ba41ad879f068a01340174011803e018c14983550056015c0328011196e3a9421c90a6809b0134190815304a24c045fd4011803e018c1498069197e0d54015805700ca05dc0bd8b55196214441fe80112152052c2818272803f0d54031802b00ae0a4c0348cbf0d1a1ba403281f900520d1417782ff061a0d6c0178bfb018e1e7c3cb81530c9a03bc3c38055044650949f184bd0bd632ac03f801f009a05ec658403586aa018c0158057052601a465f868d00ca00a400a8269005e003412e803500474fd401180c1172a1dda01ac1f9137e347c2758acb006a1f8a034c0710051019619a8333197e002c5aa402b80c60a4c1aa8029002a00ac1f680691cb9018e1aa802914ca018c3798065008a01b451d83ed1e0634745348a6101320ce40e2406d805201b45348071801a003e01682bf058a0dac092800f022d01b61aa8065008a0ccc03180110a120392032c029002a01a451d8065002101a668e80b300b90196006800b14d20cd43468355005e018c01482c5001e050c0a5811704e61b54281819900da26fa031c35503ea00ba02fc4c304e5017612c809100d21eaa015c293005200ac7818cb0805713341aa805d008a0a4c01492fd192a09640fc80cf00be0cbc0ee82871d8600aa02fc2590d2e32fc374878080bb0a4c01492fd192a227478180cf0d3e0f34658802b802210cc015943e80af304c1498c26807f00fc1244053801a01841b8824e809f4c8c11a80498c3e03b43fb4039801a177c2f182e50882306a019c707009200cc9309134806700cc01c805314ae013a019c03926060c0c8e9803280a7474496e8032809f00e402491d1086e309465c83e9172e0c244678b5319760cdc853403994ae012401c804f2a0d00e629e913525ba00e456683e9172e014c55140398a7a44d496e83e9172e0c24262803906c62d5c7538cc080a707fc57c404987d22e5c18491d314ae0124a838033009f50dc027829127ad013e2628a6680934bf40248af918a23302024d23504a24c4411186db009232e46128b5315e64a7c5fc4049a46a09441c380390f1e24245ab4039959a13146144033996e298c1488bb2805f2b5457a829313e9009601f824680030064000806b020a000403580a4800300640128001159600bc00c80251b7e0002012c03300720094023c0ab0231009600680250092011c012801928fe022404285d3199a280c489801b00ca493491a8b2915c9011e012804915920064023808902fe006a024c01906fa26e42d1892b1739011e00c8913174633342b394aa80730064054403380323b542c380db001a3bb49bf8ef501120d5c10e87550ede020c14a4031801a028a017c1050033015c0528144800b16f43404001809e00c400082ef006600e402e923504b6458c0188001008e3bec17780531ffe018c1e087510fb6127488680050e2e043400c8125024e42748838627088e13341e3401985de014c01c805d246a096c01880050e2e04340008fff008e3ea400c802f11f5001601880010072017491a825d04b6458c177804700c20224007801907960124002405d80620bbc69480538062000401c8247008f062c97d40398002018401f803100720bbc1238de3058e3ffc0318efb07821d5c3c2804728120bea023c03902de3bea01cd0af013a0222000c00d0062093c02e800100f500c6018808900720184023801a807300c4044801b0072013e00690ae807300c4177944f06c21b1c0ea84af23a6000401c8088806f00341274031806e3ffc13590fb00020034018951f00c6090c69a9028806342bc7ff8efb00621a1402f4037801a014c7ff90af006e3d4c87d8071221619d40274071811209ac0008063043e1d443aa875d0ede0dcc814824304623bec071829506aa27ba029cfff006e43ec332804f1ffe00dc7a9808904d6018c10f87510eba0dcc814824300a63bea031c5852219014e02980e32305013e87d941322150006027800101f20512027c00d049e013c082400180c63ffc00093730112473c00d4063811246940b840018162000202fc3c32219015e07d814480731c0c1dc4035807200d418285d307be335c0618057087210cc2f491d307e60fd437d801b050e026c11a82c280af00d40ca403999ae0c142e98ccd010a00d431a8101040a006a01ac3050ba60f7c01a8085004a17cc03b8079030e063401c8429246a335c00d811114e6305c1508bf7286a092201cc03507be0c146c481cd23a6015c01c905280af474c6c48cd50073006c8a1923e806b0c1401c8034808b2d545078293167d00e602283df060a00fc01c84391caa00fc1f98cd5003624a43408439007e395499180c700c60c4a022c3df060a0fc4305861d008a3cdc85590b51fca1a4c5c68dc6808b187430583f1008a0f8478a8f3912363d02022cfe92176246c8674039887242d472a90b70d0219b40639052806b4b146c4402f82aa443423f8fa880333bec0b38fa8800f170c3404005800e00148868fa91df63ffc23f809e800b)) (q (ReplayFast.packedGroup 5 0x640018009048e093c2ce823d058a049400380170036007c134401b811a003c3b640198012093c03a8019000700240014019a7220002004cacb0012010c00d805b0196092200ac00d0cae2cf400e801503b60062001c0030061007600181210001004600680c28003000c000400f916e13a400e40018002003c0084015802a0a8a00fc00f1a31007600a8578801f051400780a48037003c9914019837e06f472c83a902f900461c3804a801f011c0a24003801a279403080030816003c661801101d600f2008c00308160082001c019020e004430f80030bf6003c20481e1084e00542f185df00de2fda00cc003002200640068111002a279400d861f0bf6513c00e805b2646012411c87928037178c00685d3022200544f280030022109c007851d17ee03dc3d992c50022000430e800f0c16003476e905d20aa0ec47e740038006006600681948007004430e8acb001e182c0068001020e000c829905d1f9e246c82a4003802200340e691d300321874124861f0c3201ac2ef85e30bca044400187930222005401c803b023d000e11180150006006c4f780d512ae08e434c401b803602f405f8baa8007000461e8c4918962e6460986e30d1a31ac2fa80c50ed6000c3258be90e76310200dc00103f203c4394872b23621e7400d833d177231ac64c401b983e0da45c440198c3a0034124805b0c32044400a804e80230004044400f80c20034124800d02220184033807b049d002600682c480030024042800926e6006c00c924d246a1b2491e803d00010026029801100660094063802f29a600cc012802f001a031c00d802700122c9c02f40098066006c0118025001a009c0078793005e031c0088be905ae291c00f80090089009e133952116fa1624018824304c50026625815303e6254c00d8d1d182621e418f800900a20a7c05c80dd017604d40d1400f80660034007801a80130cdc346817702a61bac004805904a217bc91a8c3c804b0c34019801b004a08d4008802b004e312c34085890d4d009e0198027008a00440178a4703e600a4609801f0dca0cdc06f802b0066009c022801b0022140462294630d022f8c32885c3008100ae00f8033002200b462586e5004e00a443c84eb008a291c01781f301be304a013c033003600941198015004e26c4162402784d2096c01340298066006c01280150052090402e8013058900a6019801b001a548468e4025812e0c3401240238066006c11880c105fe009200fc011188e295c65e91d11a0d004600a83550052018c0fc82930056015c0328069197e007c00887870f2e213c026825d004600ba008c01f00c60a4c0148011006a) (q (ReplayFast.packedGroup 1 0x28cc0014005801200da000c00d002e0b14004824f001600040088003040604ec380801504060494003800514662f8c38081af001e055a00bc009049e) (ReplayFast.packedGroup 0 0x1a0afc0068005058a04940008013022e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31193 : (runProg 6 (evenMask 217) (s31193,get4 s31193 0) p31193).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1.H2 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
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
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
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
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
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
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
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
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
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
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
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
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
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
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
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
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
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
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4001 := (m.poolC true [7, 28] [16] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4045 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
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
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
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
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5919 := (m.poolC false [34] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [30] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  intro h36 h44 h76 h82 h84 h86 h88 h90 h94 h100 h102 h108 h118 h122
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u22 := (R u86 Z1076 86)
  have u26 := (R u90 Z1288 90)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s31193 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3756,(R Z7254 u82 82),(R u1 Z3 1)⟩,⟨(R u79 Z787 79),(R Z4747 u76 76),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z2024,(R Z5618 u102 102),Z2024,Z2024⟩,⟨(R u127 Z2847 127),(R Z6294 u88 88),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u1 Z201 1),Z4030,(R Z7539 u88 88),(R u1 Z201 1)⟩,⟨Z1171,Z4885,Z1171,Z1171⟩,⟨Z2153,(R (R (R Z5755 u36 36) u100 100) u102 102),Z2153,Z2153⟩,⟨(R (R Z3121 u108 108) u122 122),Z6578,(R (R Z3121 u108 108) u122 122),(R (R Z3121 u108 108) u122 122)⟩⟩,⟨⟨(R Z400 u88 88),Z4348,Z7744,(R Z400 u88 88)⟩,⟨(R u90 Z1424 90),(R (R Z5026 u76 76) u102 102),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2364,Z5840,Z2364,Z2364⟩,⟨(R u127 Z3296 127),(R Z6855 u122 122),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4582 u36 36) u100 100),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1733 u36 36),Z5438,(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u49 Z2545 49),Z6090,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3578,(R Z7083 u88 88),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3826,(R Z7343 u94 94),(R u65 Z29 65)⟩,⟨(R (R Z889 u22 22) u26 26),Z4807,(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨(R Z2051 u36 36),(R (R Z5665 u36 36) u100 100),(R Z2051 u36 36),(R Z2051 u36 36)⟩,⟨(R Z2910 u88 88),(R Z6371 u88 88),(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨Z258,(R Z4070 u76 76),Z7612,Z258⟩,⟨(R Z1257 u26 26),(R Z4910 u76 76),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨(R u44 Z2193 44),(R (R Z5771 u36 36) u100 100),(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨(R u127 Z3166 127),(R Z6651 u122 122),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u65 Z434 65),Z4440,(R Z7831 u122 122),(R u65 Z434 65)⟩,⟨Z1471,(R (R Z5092 u36 36) u100 100),Z1471,Z1471⟩,⟨(R Z2395 u102 102),Z5955,(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨Z3357,Z6922,Z3357,Z3357⟩⟩,⟨⟨Z692,Z4634,Z692,Z692⟩,⟨Z1808,Z5460,Z1808,Z1808⟩,⟨(R u113 Z2633 113),Z6142,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3619,(R Z7118 u94 94),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3875,(R (R Z7443 u94 94) u122 122),(R u65 Z62 65)⟩,⟨(R u84 Z1005 84),Z4845,(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨Z2105,(R (R Z5711 u36 36) u100 100),Z2105,Z2105⟩,⟨(R Z2988 u26 26),(R Z6447 u122 122),(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨(R u15 Z315 15),(R Z4104 u76 76),Z7663,(R u15 Z315 15)⟩,⟨(R (R u90 (R Z1338 u82 82) 90) u122 122),(R Z4964 u76 76),(R (R u90 (R Z1338 u82 82) 90) u122 122),(R (R u90 (R Z1338 u82 82) 90) u122 122)⟩,⟨(R u44 Z2255 44),(R (R Z5788 u36 36) u100 100),(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨(R u63 Z3239 63),Z6736,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R Z485 u26 26),Z4496,(R Z485 u26 26),(R Z485 u26 26)⟩,⟨(R (R Z1526 u22 22) u26 26),(R Z5139 u102 102),(R (R Z1526 u22 22) u26 26),(R (R Z1526 u22 22) u26 26)⟩,⟨Z2478,Z6003,Z2478,Z2478⟩,⟨Z3455,Z6979,Z3455,Z3455⟩⟩,⟨⟨(R Z722 u94 94),Z4684,(R Z722 u94 94),(R Z722 u94 94)⟩,⟨Z1913,(R Z5479 u102 102),Z1913,Z1913⟩,⟨(R u84 Z2686 84),(R (R Z6191 u82 82) u94 94),(R u84 Z2686 84),(R u84 Z2686 84)⟩,⟨Z3670,(R Z7169 u122 122),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4000,(R (R Z7512 u88 88) u94 94),(R u65 Z127 65)⟩,⟨(R u86 Z1058 86),(R (R Z4863 u36 36) u100 100),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2135,Z5734,Z2135,Z2135⟩,⟨(R u127 Z3063 127),(R Z6522 u94 94),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z363,Z4158,(R Z7701 u94 94),Z363⟩,⟨Z1381,(R Z5008 u76 76),Z1381,Z1381⟩,⟨Z2339,(R Z5813 u102 102),Z2339,Z2339⟩,⟨Z3264,(R Z6796 u88 88),Z3264,Z3264⟩⟩,⟨⟨(R u79 Z556 79),Z4548,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R (R Z1653 u88 88) u94 94),(R Z5160 u102 102),(R (R Z1653 u88 88) u94 94),(R (R Z1653 u88 88) u94 94)⟩,⟨(R u113 Z2527 113),(R Z6047 u88 88),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3505,Z7012,Z3505,Z3505⟩⟩,⟨⟨(R u79 Z751 79),Z4722,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1942,Z5507,Z1942,Z1942⟩,⟨(R u118 (R u86 Z2788 86) 118),(R (R Z6231 u82 82) u122 122),(R u118 (R u86 Z2788 86) 118),(R u118 (R u86 Z2788 86) 118)⟩,⟨Z3703,(R Z7220 u82 82),Z3703,Z3703⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3761,(R Z7274 u82 82),(R u1 Z15 1)⟩,⟨(R u79 Z794 79),Z4755,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z2029,(R Z5623 u102 102),Z2029,Z2029⟩,⟨Z2855,Z6314,Z2855,Z2855⟩⟩,⟨⟨(R u65 Z226 65),Z4038,(R Z7546 u88 88),(R u65 Z226 65)⟩,⟨(R Z1180 u88 88),Z4892,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2167,(R (R (R Z5759 u36 36) u100 100) u102 102),Z2167,Z2167⟩,⟨(R u63 Z3126 63),(R Z6599 u122 122),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R Z404 u88 88),Z4362,Z7750,(R Z404 u88 88)⟩,⟨(R u90 (R u84 Z1431 84) 90),(R Z5032 u76 76),(R u90 (R u84 Z1431 84) 90),(R u90 (R u84 Z1431 84) 90)⟩,⟨Z2368,Z5857,Z2368,Z2368⟩,⟨(R u127 Z3300 127),(R Z6882 u122 122),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4592 u102 102),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1737,(R (R Z5444 u36 36) u100 100),Z1737,Z1737⟩,⟨(R u118 (R u113 Z2568 113) 118),(R Z6102 u82 82),(R u118 (R u113 Z2568 113) 118),(R u118 (R u113 Z2568 113) 118)⟩,⟨Z3591,(R Z7089 u88 88),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3832,Z7355,(R u65 Z34 65)⟩,⟨(R Z938 u20 20),Z4826,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z2065,(R (R Z5670 u36 36) u100 100),Z2065,Z2065⟩,⟨(R u49 Z2930 49),(R Z6379 u88 88),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R Z272 u22 22),(R Z4078 u76 76),(R Z7639 u94 94),(R Z272 u22 22)⟩,⟨(R u90 Z1264 90),(R Z4918 u76 76),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R Z2236 u108 108),(R (R Z5775 u36 36) u100 100),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3196,(R Z6670 u122 122),Z3196,Z3196⟩⟩,⟨⟨(R u65 Z446 65),Z4462,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1494 u94 94),Z5100,(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R Z2400 u102 102),Z5960,(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨Z3392,(R Z6949 u88 88),Z3392,Z3392⟩⟩,⟨⟨Z696,Z4644,Z696,Z696⟩,⟨(R Z1814 u100 100),(R (R (R Z5464 u36 36) u100 100) u102 102),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2645,Z6155,Z2645,Z2645⟩,⟨Z3635,Z7130,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3881,Z7470,(R u65 Z68 65)⟩,⟨(R (R u84 (R Z1018 u82 82) 84) u88 88),(R Z4850 u102 102),(R (R u84 (R Z1018 u82 82) 84) u88 88),(R (R u84 (R Z1018 u82 82) 84) u88 88)⟩,⟨Z2110,(R (R Z5715 u36 36) u100 100),Z2110,Z2110⟩,⟨Z3018,Z6466,Z3018,Z3018⟩⟩,⟨⟨(R u79 Z331 79),(R Z4112 u76 76),Z7670,(R u79 Z331 79)⟩,⟨Z1343,(R Z4988 u76 76),Z1343,Z1343⟩,⟨(R u44 (R Z2264 u36 36) 44),(R Z5795 u102 102),(R u44 (R Z2264 u36 36) 44),(R u44 (R Z2264 u36 36) 44)⟩,⟨(R u127 Z3250 127),Z6745,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u90 Z502 90),Z4506,(R u90 Z502 90),(R u90 Z502 90)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R (R Z5148 u36 36) u100 100) u102 102),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R Z2502 u108 108),Z6018,(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨Z3462,(R Z6985 u94 94),Z3462,Z3462⟩⟩,⟨⟨(R u15 Z730 15),Z4696,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1920 u102 102),Z5486,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2700,(R Z6199 u82 82),Z2700,Z2700⟩,⟨Z3675,(R Z7181 u82 82),Z3675,Z3675⟩⟩⟩,⟨⟨⟨Z139,Z4004,(R (R Z7518 u88 88) u94 94),Z139⟩,⟨(R (R (R u86 (R Z1123 u82 82) 86) u88 88) u94 94),(R (R Z4867 u36 36) u100 100),(R (R (R u86 (R Z1123 u82 82) 86) u88 88) u94 94),(R (R (R u86 (R Z1123 u82 82) 86) u88 88) u94 94)⟩,⟨(R u44 Z2139 44),Z5740,(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨(R u44 Z3079 44),Z6539,(R u44 Z3079 44),(R u44 Z3079 44)⟩⟩,⟨⟨Z372,Z4174,(R Z7709 u94 94),Z372⟩,⟨Z1390,(R (R (R (R Z5012 u36 36) u76 76) u100 100) u102 102),Z1390,Z1390⟩,⟨Z2347,Z5817,Z2347,Z2347⟩,⟨(R u63 Z3268 63),(R Z6818 u94 94),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u44 Z580 44),Z4552,(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R Z1657 u88 88),(R Z5164 u102 102),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u113 Z2531 113),Z6062,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3536,Z7019,Z3536,Z3536⟩⟩,⟨⟨Z758,Z4732,Z758,Z758⟩,⟨Z1989,(R (R Z5598 u36 36) u100 100),Z1989,Z1989⟩,⟨(R u118 (R Z2800 u102 102) 118),Z6246,(R u118 (R Z2800 u102 102) 118),(R u118 (R Z2800 u102 102) 118)⟩,⟨Z3726,(R Z7234 u82 82),Z3726,Z3726⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3765,(R Z7307 u88 88),(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4764,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2034,Z5651,Z2034,Z2034⟩,⟨(R Z2880 u54 54),(R Z6350 u88 88),(R Z2880 u54 54),(R Z2880 u54 54)⟩⟩,⟨⟨(R u65 Z237 65),Z4045,(R (R Z7556 u88 88) u122 122),(R u65 Z237 65)⟩,⟨Z1192,Z4897,Z1192,Z1192⟩,⟨(R (R Z2183 u108 108) u122 122),(R (R Z5763 u36 36) u100 100),(R (R Z2183 u108 108) u122 122),(R (R Z2183 u108 108) u122 122)⟩,⟨(R u127 Z3151 127),Z6619,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u1 Z411 1),Z4422,(R Z7758 u122 122),(R u1 Z411 1)⟩,⟨Z1452,(R Z5044 u76 76),Z1452,Z1452⟩,⟨Z2378,Z5861,Z2378,Z2378⟩,⟨Z3320,(R Z6900 u122 122),Z3320,Z3320⟩⟩,⟨⟨Z671,(R Z4604 u102 102),Z671,Z671⟩,⟨(R Z1763 u102 102),Z5450,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u49 Z2597 49),(R Z6114 u88 88),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3602,Z7108,Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3848,(R Z7382 u122 122),(R u1 Z38 1)⟩,⟨(R u84 Z948 84),Z4831,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R (R Z2078 u100 100) u102 102),(R Z5678 u102 102),(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨(R u113 Z2955 113),(R Z6391 u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u86 Z287 86),(R (R Z4085 u76 76) u102 102),Z7646,(R u86 Z287 86)⟩,⟨(R u90 Z1271 90),(R (R (R Z4956 u36 36) u76 76) u100 100),(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨Z2241,(R (R Z5780 u36 36) u100 100),Z2241,Z2241⟩,⟨(R Z3202 u54 54),(R Z6706 u122 122),(R Z3202 u54 54),(R Z3202 u54 54)⟩⟩,⟨⟨(R u65 Z452 65),Z4470,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1499,Z5124,Z1499,Z1499⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z5974 u88 88),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3412,(R Z6956 u88 88),Z3412,Z3412⟩⟩,⟨⟨Z706,Z4658,Z706,Z706⟩,⟨Z1873,(R (R Z5468 u36 36) u100 100),Z1873,Z1873⟩,⟨(R (R Z2670 u20 20) u36 36),(R Z6170 u82 82),(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,⟨Z3642,(R Z7136 u122 122),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3886,(R (R Z7501 u88 88) u94 94),(R u1 Z91 1)⟩,⟨Z1023,Z4854,Z1023,Z1023⟩,⟨Z2116,(R Z5721 u102 102),Z2116,Z2116⟩,⟨(R u127 Z3045 127),Z6482,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4120 u76 76),(R Z7688 u94 94),(R u79 Z341 79)⟩,⟨Z1362,(R Z4999 u76 76),Z1362,Z1362⟩,⟨Z2318,(R Z5803 u102 102),Z2318,Z2318⟩,⟨(R u127 Z3254 127),(R (R Z6753 u82 82) u94 94),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z512,(R (R Z4514 u36 36) u100 100),Z512,Z512⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5152 u36 36) u100 100),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2509 49),Z6031,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3488,Z6993,Z3488,Z3488⟩⟩,⟨⟨(R u15 Z741 15),Z4706,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1926,Z5495,Z1926,Z1926⟩,⟨(R u118 (R u113 Z2731 113) 118),(R Z6207 u82 82),(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩,⟨Z3686,(R (R (R Z7204 u82 82) u88 88) u94 94),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),(R (R Z4012 u36 36) u100 100),(R Z7523 u88 88),(R (R Z165 u20 20) u36 36)⟩,⟨Z1135,(R Z4874 u102 102),Z1135,Z1135⟩,⟨Z2145,Z5747,Z2145,Z2145⟩,⟨(R u44 Z3087 44),Z6547,(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨Z378,Z4184,(R (R Z7722 u94 94) u122 122),Z378⟩,⟨Z1400,(R (R (R Z5016 u36 36) u76 76) u100 100),Z1400,Z1400⟩,⟨Z2352,Z5825,Z2352,Z2352⟩,⟨(R u63 Z3272 63),(R Z6828 u122 122),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z586,(R (R Z4560 u36 36) u100 100),Z586,Z586⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5186,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2535 113),Z6070,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3551,(R (R Z7039 u82 82) u88 88),Z3551,Z3551⟩⟩,⟨⟨(R u15 Z762 15),(R Z4739 u76 76),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2004,Z5607,Z2004,Z2004⟩,⟨(R u63 Z2815 63),Z6258,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3733,(R (R Z7239 u82 82) u94 94),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3794,(R Z7313 u88 88),(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4802,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2044,Z5660,Z2044,Z2044⟩,⟨(R u118 Z2888 118),(R Z6362 u88 88),(R u118 Z2888 118),(R u118 Z2888 118)⟩⟩,⟨⟨Z247,(R Z4050 u76 76),(R Z7578 u94 94),Z247⟩,⟨(R (R Z1205 u20 20) u22 22),Z4901,(R (R Z1205 u20 20) u22 22),(R (R Z1205 u20 20) u22 22)⟩,⟨(R Z2187 u122 122),(R (R Z5767 u36 36) u100 100),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u127 Z3162 127),Z6638,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u1 Z421 1),(R (R Z4432 u36 36) u100 100),Z7800,(R u1 Z421 1)⟩,⟨Z1465,(R Z5054 u76 76),Z1465,Z1465⟩,⟨Z2386,Z5891,Z2386,Z2386⟩,⟨Z3326,(R Z6907 u82 82),Z3326,Z3326⟩⟩,⟨⟨Z688,(R Z4612 u102 102),Z688,Z688⟩,⟨(R Z1787 u36 36),(R (R Z5454 u36 36) u100 100),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2622 113),Z6131,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3615,Z7112,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3866,Z7427,(R u1 Z42 1)⟩,⟨(R u84 Z952 84),Z4838,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R (R Z2082 u100 100) u102 102),Z5707,(R (R Z2082 u100 100) u102 102),(R (R Z2082 u100 100) u102 102)⟩,⟨Z2968,Z6414,Z2968,Z2968⟩⟩,⟨⟨(R u15 Z302 15),(R Z4092 u76 76),Z7653,(R u15 Z302 15)⟩,⟨Z1287,(R Z4960 u76 76),Z1287,Z1287⟩,⟨(R u44 Z2248 44),(R (R Z5784 u36 36) u100 100),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R (R Z3226 u94 94) u122 122),(R Z6731 u82 82),(R (R Z3226 u94 94) u122 122),(R (R Z3226 u94 94) u122 122)⟩⟩,⟨⟨(R Z480 u26 26),Z4482,(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z1516,Z5134,Z1516,Z1516⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5990,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3434,Z6973,Z3434,Z3434⟩⟩,⟨⟨Z715,Z4670,Z715,Z715⟩,⟨Z1894,(R (R Z5472 u36 36) u100 100),Z1894,Z1894⟩,⟨Z2678,(R Z6182 u82 82),Z2678,Z2678⟩,⟨Z3649,Z7154,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3980,(R Z7505 u88 88),(R u65 Z116 65)⟩,⟨(R u86 Z1051 86),(R (R (R Z4859 u36 36) u100 100) u102 102),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2130,Z5727,Z2130,Z2130⟩,⟨(R u127 Z3056 127),(R Z6494 u94 94),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z349,(R (R Z4150 u36 36) u100 100),(R Z7693 u94 94),Z349⟩,⟨Z1367,(R Z5004 u76 76),Z1367,Z1367⟩,⟨Z2328,(R Z5808 u102 102),Z2328,Z2328⟩,⟨(R u127 Z3259 127),(R (R Z6763 u82 82) u122 122),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4538,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1624,(R (R Z5156 u36 36) u100 100),Z1624,Z1624⟩,⟨(R u49 Z2518 49),Z6039,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3495,Z7001,Z3495,Z3495⟩⟩,⟨⟨(R u79 Z745 79),Z4714,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1933,Z5503,Z1933,Z1933⟩,⟨(R u113 Z2739 113),(R Z6219 u82 82),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3696,(R (R Z7211 u82 82) u88 88),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4020,(R Z7528 u88 88),(R u84 Z179 84)⟩,⟨Z1154,Z4879,Z1154,Z1154⟩,⟨(R u44 Z2149 44),Z5751,(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨Z3115,Z6559,Z3115,Z3115⟩⟩,⟨⟨Z390,(R Z4334 u102 102),Z7733,Z390⟩,⟨(R (R Z1416 u20 20) u26 26),(R (R (R Z5020 u36 36) u76 76) u100 100),(R (R Z1416 u20 20) u26 26),(R (R Z1416 u20 20) u26 26)⟩,⟨Z2358,Z5831,Z2358,Z2358⟩,⟨(R u127 Z3292 127),(R (R Z6838 u94 94) u122 122),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4572 u36 36) u100 100),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5190,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2540 113),Z6078,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3560,(R Z7046 u82 82),Z3560,Z3560⟩⟩,⟨⟨(R u15 Z766 15),(R Z4743 u76 76),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2010,(R (R Z5613 u36 36) u100 100),Z2010,Z2010⟩,⟨(R u127 Z2837 127),Z6278,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3739,(R (R Z7244 u82 82) u94 94),Z3739,Z3739⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3758,(R (R Z7256 u82 82) u122 122),(R u1 Z5 1)⟩,⟨(R u79 Z788 79),(R Z4748 u76 76),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z2025,(R Z5619 u102 102),Z2025,Z2025⟩,⟨(R u127 Z2849 127),(R Z6295 u88 88),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u1 Z213 1),Z4032,(R Z7542 u88 88),(R u1 Z213 1)⟩,⟨(R Z1176 u88 88),Z4886,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2154,(R (R (R Z5756 u36 36) u100 100) u102 102),Z2154,Z2154⟩,⟨(R Z3122 u108 108),Z6586,(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨Z401,Z4352,Z7745,Z401⟩,⟨(R u84 Z1425 84),(R (R Z5027 u76 76) u102 102),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2365,Z5843,Z2365,Z2365⟩,⟨(R u127 Z3297 127),(R Z6862 u122 122),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4584 u36 36) u100 100),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1734 u36 36),Z5439,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u49 Z2549 49),Z6091,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3579,(R (R Z7084 u88 88) u94 94),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3829,(R Z7346 u94 94),(R u65 Z30 65)⟩,⟨Z917,Z4809,Z917,Z917⟩,⟨(R Z2052 u36 36),(R (R Z5667 u36 36) u100 100),(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨Z2912,(R Z6374 u88 88),Z2912,Z2912⟩⟩,⟨⟨Z262,(R Z4072 u76 76),(R Z7633 u94 94),Z262⟩,⟨(R Z1259 u26 26),(R (R (R Z4911 u36 36) u76 76) u100 100),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2229,(R (R Z5772 u36 36) u100 100),Z2229,Z2229⟩,⟨Z3175,Z6658,Z3175,Z3175⟩⟩,⟨⟨(R u65 Z437 65),Z4454,(R Z7839 u122 122),(R u65 Z437 65)⟩,⟨Z1490,(R Z5093 u102 102),Z1490,Z1490⟩,⟨(R Z2396 u102 102),Z5957,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3359,Z6925,Z3359,Z3359⟩⟩,⟨⟨Z693,Z4636,Z693,Z693⟩,⟨Z1809,Z5461,Z1809,Z1809⟩,⟨(R u113 Z2634 113),Z6143,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3620,(R Z7121 u94 94),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3878,Z7446,(R u65 Z63 65)⟩,⟨(R u84 Z1006 84),Z4847,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z2107,(R (R Z5712 u36 36) u100 100),Z2107,Z2107⟩,⟨(R Z2989 u26 26),Z6454,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u15 Z318 15),(R Z4106 u76 76),Z7664,(R u15 Z318 15)⟩,⟨(R (R (R u90 (R Z1339 u82 82) 90) u94 94) u122 122),(R Z4965 u76 76),(R (R (R u90 (R Z1339 u82 82) 90) u94 94) u122 122),(R (R (R u90 (R Z1339 u82 82) 90) u94 94) u122 122)⟩,⟨(R u44 Z2258 44),(R Z5790 u102 102),(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨(R u63 Z3247 63),Z6739,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u90 Z491 90),Z4498,(R u90 Z491 90),(R u90 Z491 90)⟩,⟨Z1553,Z5144,Z1553,Z1553⟩,⟨Z2494,Z6006,Z2494,Z2494⟩,⟨Z3456,(R Z6982 u94 94),Z3456,Z3456⟩⟩,⟨⟨(R Z723 u94 94),Z4686,(R Z723 u94 94),(R Z723 u94 94)⟩,⟨Z1917,(R Z5480 u102 102),Z1917,Z1917⟩,⟨(R u84 Z2688 84),(R Z6194 u82 82),(R u84 Z2688 84),(R u84 Z2688 84)⟩,⟨Z3671,(R Z7171 u122 122),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4001,(R (R Z7513 u88 88) u94 94),(R u65 Z128 65)⟩,⟨Z1063,(R (R Z4864 u36 36) u100 100),Z1063,Z1063⟩,⟨Z2136,Z5735,Z2136,Z2136⟩,⟨Z3068,(R (R Z6531 u94 94) u122 122),Z3068,Z3068⟩⟩,⟨⟨Z365,Z4164,(R Z7705 u94 94),Z365⟩,⟨Z1382,(R Z5009 u76 76),Z1382,Z1382⟩,⟨Z2343,(R Z5814 u102 102),Z2343,Z2343⟩,⟨(R u63 Z3265 63),(R Z6799 u88 88),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z557 79),Z4549,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R (R Z1654 u88 88) u94 94),(R Z5161 u102 102),(R (R Z1654 u88 88) u94 94),(R (R Z1654 u88 88) u94 94)⟩,⟨(R u113 Z2528 113),Z6050,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3517,Z7013,Z3517,Z3517⟩⟩,⟨⟨(R u79 Z752 79),Z4724,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1948 u54 54),Z5508,(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨(R u118 (R u86 Z2792 86) 118),Z6234,(R u118 (R u86 Z2792 86) 118),(R u118 (R u86 Z2792 86) 118)⟩,⟨Z3704,(R (R Z7227 u82 82) u94 94),Z3704,Z3704⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3762,(R Z7275 u82 82),(R u1 Z18 1)⟩,⟨(R Z810 u76 76),Z4756,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z2030,(R Z5624 u102 102),Z2030,Z2030⟩,⟨Z2859,Z6323,Z2859,Z2859⟩⟩,⟨⟨(R u65 Z227 65),Z4040,(R Z7548 u88 88),(R u65 Z227 65)⟩,⟨Z1181,Z4893,Z1181,Z1181⟩,⟨Z2169,(R (R (R Z5760 u36 36) u100 100) u102 102),Z2169,Z2169⟩,⟨(R u63 Z3127 63),Z6602,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R Z405 u88 88),Z4364,Z7751,(R Z405 u88 88)⟩,⟨(R u90 Z1433 90),(R Z5033 u76 76),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2371,Z5858,Z2371,Z2371⟩,⟨Z3316,(R Z6887 u88 88),Z3316,Z3316⟩⟩,⟨⟨(R u79 Z659 79),(R Z4594 u102 102),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R (R Z1759 u100 100) u102 102),(R Z5445 u102 102),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u113 Z2570 113),(R Z6103 u82 82),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3593,(R Z7091 u88 88),Z3593,Z3593⟩⟩⟩,⟨⟨⟨Z35,Z3842,Z7363,Z35⟩,⟨(R Z939 u20 20),Z4827,(R Z939 u20 20),(R Z939 u20 20)⟩,⟨Z2066,(R (R Z5671 u36 36) u100 100),Z2066,Z2066⟩,⟨(R u49 Z2932 49),(R Z6386 u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u86 Z276 86),(R Z4080 u76 76),Z7643,(R u86 Z276 86)⟩,⟨(R u90 Z1265 90),(R Z4920 u76 76),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R Z2237 u108 108),(R (R Z5776 u36 36) u100 100),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R Z3199 u54 54),(R Z6671 u122 122),(R Z3199 u54 54),(R Z3199 u54 54)⟩⟩,⟨⟨(R u65 Z447 65),Z4464,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1495 u94 94),Z5101,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2401,(R Z5962 u82 82),Z2401,Z2401⟩,⟨Z3395,(R Z6951 u88 88),Z3395,Z3395⟩⟩,⟨⟨Z697,Z4646,Z697,Z697⟩,⟨(R Z1815 u100 100),(R (R Z5465 u36 36) u100 100),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2647,Z6158,Z2647,Z2647⟩,⟨Z3637,Z7131,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3882,(R Z7473 u122 122),(R u65 Z70 65)⟩,⟨(R (R u84 (R Z1019 u82 82) 84) u88 88),Z4851,(R (R u84 (R Z1019 u82 82) 84) u88 88),(R (R u84 (R Z1019 u82 82) 84) u88 88)⟩,⟨Z2112,(R (R Z5716 u36 36) u100 100),Z2112,Z2112⟩,⟨(R u63 Z3024 63),Z6467,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4114 u76 76),(R Z7672 u122 122),(R u79 Z334 79)⟩,⟨Z1350,(R Z4991 u76 76),Z1350,Z1350⟩,⟨(R u44 (R Z2266 u36 36) 44),(R Z5796 u102 102),(R u44 (R Z2266 u36 36) 44),(R u44 (R Z2266 u36 36) 44)⟩,⟨(R u127 Z3251 127),(R Z6747 u122 122),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u90 Z504 90),Z4508,(R u90 Z504 90),(R u90 Z504 90)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5149 u36 36) u100 100),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R Z2503 u108 108),(R Z6026 u122 122),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3463,(R Z6986 u94 94),Z3463,Z3463⟩⟩,⟨⟨(R u15 Z732 15),Z4698,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1922 u102 102),Z5487,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u49 Z2718 49),(R Z6202 u82 82),(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3680,(R Z7192 u82 82),Z3680,Z3680⟩⟩⟩,⟨⟨⟨Z141,Z4006,(R (R Z7519 u88 88) u94 94),Z141⟩,⟨Z1129,(R Z4868 u102 102),Z1129,Z1129⟩,⟨(R u44 Z2140 44),Z5741,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨Z3082,Z6542,Z3082,Z3082⟩⟩,⟨⟨Z374,Z4176,(R (R Z7711 u94 94) u122 122),Z374⟩,⟨Z1392,(R (R (R Z5013 u36 36) u76 76) u100 100),Z1392,Z1392⟩,⟨Z2348,Z5818,Z2348,Z2348⟩,⟨(R u63 Z3269 63),Z6819,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u44 Z581 44),(R (R (R Z4554 u36 36) u100 100) u102 102),(R u44 Z581 44),(R u44 Z581 44)⟩,⟨Z1659,Z5167,Z1659,Z1659⟩,⟨(R u113 Z2532 113),Z6063,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3540,(R Z7021 u122 122),Z3540,Z3540⟩⟩,⟨⟨(R u15 Z759 15),(R Z4733 u76 76),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1998,(R Z5599 u102 102),Z1998,Z1998⟩,⟨Z2806,(R Z6250 u94 94),Z2806,Z2806⟩,⟨Z3729,(R Z7235 u82 82),Z3729,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3771,(R (R Z7309 u88 88) u94 94),(R u65 Z22 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4766,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2038,(R (R Z5653 u36 36) u100 100),Z2038,Z2038⟩,⟨(R Z2881 u54 54),(R Z6354 u88 88),(R Z2881 u54 54),(R Z2881 u54 54)⟩⟩,⟨⟨(R u65 Z238 65),Z4046,(R Z7561 u88 88),(R u65 Z238 65)⟩,⟨Z1202,Z4898,Z1202,Z1202⟩,⟨(R Z2184 u108 108),(R (R Z5764 u36 36) u100 100),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u127 Z3152 127),(R Z6627 u122 122),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u1 Z414 1),Z4424,(R Z7765 u122 122),(R u1 Z414 1)⟩,⟨Z1454,(R Z5045 u76 76),Z1454,Z1454⟩,⟨Z2380,Z5869,Z2380,Z2380⟩,⟨Z3323,(R (R Z6903 u82 82) u88 88),Z3323,Z3323⟩⟩,⟨⟨Z676,(R Z4606 u102 102),Z676,Z676⟩,⟨Z1765,Z5451,Z1765,Z1765⟩,⟨(R u49 Z2598 49),(R Z6115 u88 88),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3604,Z7109,Z3604,Z3604⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3849,(R (R Z7400 u88 88) u94 94),(R u1 Z39 1)⟩,⟨(R u84 Z949 84),Z4834,(R u84 Z949 84),(R u84 Z949 84)⟩,⟨(R (R Z2079 u100 100) u102 102),Z5692,(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨(R u113 Z2956 113),(R (R Z6398 u88 88) u122 122),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u86 Z290 86),(R (R Z4086 u76 76) u102 102),Z7648,(R u86 Z290 86)⟩,⟨Z1273,(R (R Z4957 u76 76) u102 102),Z1273,Z1273⟩,⟨(R u44 Z2243 44),(R (R Z5781 u36 36) u100 100),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R Z3203 u54 54),(R Z6707 u122 122),(R Z3203 u54 54),(R Z3203 u54 54)⟩⟩,⟨⟨Z459,(R (R Z4476 u36 36) u100 100),Z459,Z459⟩,⟨Z1503,(R (R Z5128 u36 36) u100 100),Z1503,Z1503⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z5975 u88 88),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3417,(R (R Z6958 u88 88) u122 122),Z3417,Z3417⟩⟩,⟨⟨Z708,Z4660,Z708,Z708⟩,⟨Z1874,(R (R Z5469 u36 36) u100 100),Z1874,Z1874⟩,⟨(R (R Z2671 u20 20) u36 36),(R Z6174 u82 82),(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,⟨Z3644,(R Z7144 u122 122),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z3974 u76 76),(R Z7502 u88 88),(R u1 Z92 1)⟩,⟨(R Z1044 u22 22),Z4855,(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2121,(R Z5722 u102 102),Z2121,Z2121⟩,⟨(R u127 Z3049 127),Z6483,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z343 79),Z4138,(R Z7689 u94 94),(R u79 Z343 79)⟩,⟨Z1363,(R Z5001 u76 76),Z1363,Z1363⟩,⟨Z2319,(R Z5805 u102 102),Z2319,Z2319⟩,⟨(R u127 Z3256 127),(R Z6755 u82 82),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4515 u36 36) u100 100),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5153 u36 36) u100 100),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2510 49),(R Z6034 u82 82),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3489,Z6994,Z3489,Z3489⟩⟩,⟨⟨(R u79 Z742 79),Z4708,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1928,Z5496,Z1928,Z1928⟩,⟨(R u118 (R u113 Z2732 113) 118),(R Z6210 u82 82),(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩,⟨Z3688,(R (R Z7205 u82 82) u88 88),Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),(R Z4014 u102 102),(R Z7524 u88 88),(R (R Z166 u20 20) u36 36)⟩,⟨Z1141,(R Z4875 u102 102),Z1141,Z1141⟩,⟨Z2146,Z5748,Z2146,Z2146⟩,⟨(R u44 Z3088 44),Z6554,(R u44 Z3088 44),(R u44 Z3088 44)⟩⟩,⟨⟨Z380,Z4186,(R Z7727 u94 94),Z380⟩,⟨Z1401,(R (R (R Z5017 u36 36) u76 76) u100 100),Z1401,Z1401⟩,⟨Z2354,Z5826,Z2354,Z2354⟩,⟨(R u63 Z3273 63),(R Z6829 u94 94),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z618,(R (R Z4564 u36 36) u100 100),Z618,Z618⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5187,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2536 113),Z6071,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3553,(R Z7041 u82 82),Z3553,Z3553⟩⟩,⟨⟨(R u15 Z763 15),(R Z4740 u76 76),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2006,(R (R (R Z5608 u36 36) u100 100) u102 102),Z2006,Z2006⟩,⟨(R u63 Z2821 63),Z6262,(R u63 Z2821 63),(R u63 Z2821 63)⟩,⟨Z3735,(R (R Z7240 u82 82) u94 94),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3799,(R Z7317 u88 88),(R u65 Z26 65)⟩,⟨(R (R (R Z885 u20 20) u22 22) u26 26),(R (R Z4803 u36 36) u100 100),(R (R (R Z885 u20 20) u22 22) u26 26),(R (R (R Z885 u20 20) u22 22) u26 26)⟩,⟨Z2045,Z5661,Z2045,Z2045⟩,⟨(R u118 Z2896 118),(R Z6363 u88 88),(R u118 Z2896 118),(R u118 Z2896 118)⟩⟩,⟨⟨Z249,(R Z4052 u76 76),(R Z7581 u94 94),Z249⟩,⟨(R (R Z1208 u20 20) u22 22),Z4903,(R (R Z1208 u20 20) u22 22),(R (R Z1208 u20 20) u22 22)⟩,⟨(R (R Z2188 u108 108) u122 122),(R (R Z5768 u36 36) u100 100),(R (R Z2188 u108 108) u122 122),(R (R Z2188 u108 108) u122 122)⟩,⟨(R u127 Z3163 127),Z6639,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u1 Z423 1),(R Z4434 u102 102),(R Z7802 u122 122),(R u1 Z423 1)⟩,⟨Z1468,(R Z5055 u76 76),Z1468,Z1468⟩,⟨Z2387,Z5919,Z2387,Z2387⟩,⟨Z3327,(R Z6909 u82 82),Z3327,Z3327⟩⟩,⟨⟨Z689,(R Z4616 u102 102),Z689,Z689⟩,⟨(R Z1788 u36 36),(R Z5455 u102 102),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2623 113),Z6134,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3616,Z7114,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3868,(R Z7434 u94 94),(R u1 Z43 1)⟩,⟨(R u84 Z953 84),(R (R Z4839 u36 36) u100 100),(R u84 Z953 84),(R u84 Z953 84)⟩,⟨Z2083,(R (R (R Z5708 u36 36) u100 100) u102 102),Z2083,Z2083⟩,⟨Z2976,Z6423,Z2976,Z2976⟩⟩,⟨⟨(R u15 Z305 15),(R Z4096 u76 76),Z7656,(R u15 Z305 15)⟩,⟨(R u90 Z1317 90),(R Z4961 u76 76),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R u44 Z2249 44),(R (R Z5785 u36 36) u100 100),(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R u63 Z3232 63),Z6732,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R Z482 u26 26),Z4484,(R Z482 u26 26),(R Z482 u26 26)⟩,⟨(R (R Z1521 u22 22) u26 26),Z5136,(R (R Z1521 u22 22) u26 26),(R (R Z1521 u22 22) u26 26)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5994,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3451,Z6974,Z3451,Z3451⟩⟩,⟨⟨(R Z718 u94 94),Z4676,(R Z718 u94 94),(R Z718 u94 94)⟩,⟨Z1897,(R Z5473 u102 102),Z1897,Z1897⟩,⟨(R u84 Z2680 84),(R Z6186 u82 82),(R u84 Z2680 84),(R u84 Z2680 84)⟩,⟨Z3651,(R Z7157 u122 122),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3990,(R Z7508 u88 88),(R u65 Z117 65)⟩,⟨(R u86 Z1052 86),(R (R Z4860 u36 36) u100 100),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2131,Z5728,Z2131,Z2131⟩,⟨(R u127 Z3057 127),(R Z6495 u94 94),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z353,(R (R Z4152 u36 36) u100 100),(R Z7694 u94 94),Z353⟩,⟨Z1369,(R Z5005 u76 76),Z1369,Z1369⟩,⟨Z2329,(R Z5810 u102 102),Z2329,Z2329⟩,⟨(R u127 Z3260 127),(R Z6778 u122 122),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4540,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1629,(R Z5157 u102 102),Z1629,Z1629⟩,⟨(R u49 Z2524 49),Z6042,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3496,Z7002,Z3496,Z3496⟩⟩,⟨⟨(R u79 Z747 79),Z4716,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1935,Z5504,Z1935,Z1935⟩,⟨(R u113 Z2743 113),(R Z6222 u82 82),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3697,(R (R Z7212 u82 82) u88 88),Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z4022,(R (R Z7530 u88 88) u122 122),(R (R Z189 u76 76) u100 100)⟩,⟨Z1155,Z4881,Z1155,Z1155⟩,⟨(R u44 Z2150 44),Z5752,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R (R Z3118 u108 108) u122 122),(R Z6566 u122 122),(R (R Z3118 u108 108) u122 122),(R (R Z3118 u108 108) u122 122)⟩⟩,⟨⟨Z392,(R Z4336 u102 102),Z7734,Z392⟩,⟨(R (R Z1418 u20 20) u26 26),(R (R Z5021 u76 76) u102 102),(R (R Z1418 u20 20) u26 26),(R (R Z1418 u20 20) u26 26)⟩,⟨Z2359,Z5833,Z2359,Z2359⟩,⟨(R u127 Z3293 127),Z6841,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4574 u36 36) u100 100),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5192,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2541,Z6079,Z2541,Z2541⟩,⟨Z3561,(R (R Z7052 u82 82) u122 122),Z3561,Z3561⟩⟩,⟨⟨(R u15 Z767 15),(R Z4744 u76 76),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2015,(R (R Z5614 u36 36) u100 100),Z2015,Z2015⟩,⟨(R u127 Z2840 127),Z6282,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3741,(R (R Z7245 u82 82) u94 94),Z3741,Z3741⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3759,(R Z7265 u82 82),(R u1 Z9 1)⟩,⟨(R u79 Z792 79),(R Z4749 u76 76),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z2027,(R Z5620 u102 102),Z2027,Z2027⟩,⟨(R u127 Z2850 127),Z6310,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u65 Z221 65),Z4034,(R Z7543 u88 88),(R u65 Z221 65)⟩,⟨(R Z1177 u88 88),Z4890,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2155,(R (R (R Z5757 u36 36) u100 100) u102 102),Z2155,Z2155⟩,⟨(R (R Z3123 u108 108) u122 122),Z6590,(R (R Z3123 u108 108) u122 122),(R (R Z3123 u108 108) u122 122)⟩⟩,⟨⟨(R Z402 u88 88),Z4354,(R Z7747 u122 122),(R Z402 u88 88)⟩,⟨Z1427,(R (R Z5028 u76 76) u102 102),Z1427,Z1427⟩,⟨Z2366,Z5847,Z2366,Z2366⟩,⟨(R u127 Z3298 127),Z6865,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4586 u36 36) u100 100),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1735 u36 36),Z5442,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u49 Z2550 49),(R Z6098 u122 122),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3585,(R Z7085 u88 88),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3830,(R Z7349 u94 94),(R u65 Z31 65)⟩,⟨Z934,Z4811,Z934,Z934⟩,⟨(R Z2055 u36 36),(R (R Z5668 u36 36) u100 100),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u49 Z2920 49),(R Z6375 u88 88),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R Z268 u22 22),(R Z4074 u76 76),(R Z7635 u94 94),(R Z268 u22 22)⟩,⟨(R Z1260 u26 26),(R (R Z4912 u76 76) u102 102),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2230,(R (R Z5773 u36 36) u100 100),Z2230,Z2230⟩,⟨Z3177,Z6662,Z3177,Z3177⟩⟩,⟨⟨(R u65 Z440 65),Z4456,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1491,Z5098,Z1491,Z1491⟩,⟨(R Z2398 u102 102),Z5958,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨Z3375,(R Z6947 u88 88),Z3375,Z3375⟩⟩,⟨⟨Z694,Z4638,Z694,Z694⟩,⟨(R Z1812 u100 100),Z5462,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2635 113),Z6146,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3632,(R (R Z7127 u94 94) u122 122),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3879,Z7450,(R u65 Z65 65)⟩,⟨(R u84 Z1016 84),Z4848,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z2108,(R (R Z5713 u36 36) u100 100),Z2108,Z2108⟩,⟨(R Z2990 u26 26),Z6455,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4108 u76 76),(R Z7666 u122 122),(R u15 Z320 15)⟩,⟨(R (R (R u90 (R Z1340 u82 82) 90) u94 94) u122 122),(R (R (R Z4981 u36 36) u76 76) u100 100),(R (R (R u90 (R Z1340 u82 82) 90) u94 94) u122 122),(R (R (R u90 (R Z1340 u82 82) 90) u94 94) u122 122)⟩,⟨(R u44 Z2261 44),(R Z5791 u102 102),(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨(R u127 Z3248 127),Z6740,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z492,Z4500,Z492,Z492⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5145,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2495,Z6007,Z2495,Z2495⟩,⟨Z3458,(R Z6983 u94 94),Z3458,Z3458⟩⟩,⟨⟨(R u15 Z726 15),Z4688,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1918 u102 102),Z5483,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u84 Z2691 84),(R Z6195 u82 82),(R u84 Z2691 84),(R u84 Z2691 84)⟩,⟨Z3672,(R (R Z7174 u82 82) u88 88),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4002,(R (R Z7514 u88 88) u94 94),(R u65 Z129 65)⟩,⟨Z1075,(R (R Z4865 u36 36) u100 100),Z1075,Z1075⟩,⟨(R u44 Z2137 44),Z5736,(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨Z3071,Z6534,Z3071,Z3071⟩⟩,⟨⟨Z366,Z4168,(R Z7706 u94 94),Z366⟩,⟨Z1388,(R Z5010 u76 76),Z1388,Z1388⟩,⟨Z2344,(R Z5815 u102 102),Z2344,Z2344⟩,⟨(R u63 Z3266 63),(R Z6802 u88 88),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R Z562 u76 76),Z4550,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R Z1655 u94 94),(R Z5162 u102 102),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u113 Z2529 113),Z6054,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3521,Z7016,Z3521,Z3521⟩⟩,⟨⟨(R u79 Z754 79),Z4728,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1950 u54 54),(R Z5589 u102 102),(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨(R u118 (R u86 Z2794 86) 118),(R Z6238 u88 88),(R u118 (R u86 Z2794 86) 118),(R u118 (R u86 Z2794 86) 118)⟩,⟨Z3706,(R Z7228 u82 82),Z3706,Z3706⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3763,(R (R Z7277 u82 82) u122 122),(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4757,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2032,Z5635,Z2032,Z2032⟩,⟨Z2866,Z6338,Z2866,Z2866⟩⟩,⟨⟨(R u65 Z232 65),Z4042,(R Z7549 u88 88),(R u65 Z232 65)⟩,⟨Z1190,Z4894,Z1190,Z1190⟩,⟨Z2171,(R (R Z5761 u36 36) u100 100),Z2171,Z2171⟩,⟨(R u63 Z3128 63),Z6603,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z406,Z4366,(R Z7753 u122 122),Z406⟩,⟨(R u90 (R u84 Z1435 84) 90),(R Z5039 u76 76),(R u90 (R u84 Z1435 84) 90),(R u90 (R u84 Z1435 84) 90)⟩,⟨Z2375,Z5859,Z2375,Z2375⟩,⟨Z3317,Z6889,Z3317,Z3317⟩⟩,⟨⟨(R u79 Z660 79),(R Z4596 u102 102),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R (R Z1760 u100 100) u102 102),Z5446,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u118 (R u113 Z2573 113) 118),Z6106,(R u118 (R u113 Z2573 113) 118),(R u118 (R u113 Z2573 113) 118)⟩,⟨Z3595,(R Z7092 u88 88),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3843,Z7370,(R u1 Z36 1)⟩,⟨(R Z940 u20 20),(R (R Z4828 u36 36) u100 100),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2076,(R Z5674 u102 102),Z2076,Z2076⟩,⟨(R u113 Z2952 113),(R Z6387 u88 88),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u86 Z281 86),(R (R (R Z4082 u36 36) u76 76) u100 100),Z7644,(R u86 Z281 86)⟩,⟨(R u90 Z1267 90),(R Z4954 u76 76),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R Z2238 u108 108),(R (R Z5777 u36 36) u100 100),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3200,Z6691,Z3200,Z3200⟩⟩,⟨⟨(R u65 Z449 65),Z4466,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1496 u94 94),Z5116,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z5963 u82 82),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3397,(R Z6952 u88 88),Z3397,Z3397⟩⟩,⟨⟨Z702,Z4648,Z702,Z702⟩,⟨Z1817,(R (R Z5466 u36 36) u100 100),Z1817,Z1817⟩,⟨Z2658,(R Z6166 u122 122),Z2658,Z2658⟩,⟨Z3639,Z7133,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3884,(R (R Z7490 u88 88) u94 94),(R Z87 u82 82)⟩,⟨(R (R u84 Z1021 84) u88 88),Z4852,(R (R u84 Z1021 84) u88 88),(R (R u84 Z1021 84) u88 88)⟩,⟨Z2113,(R Z5717 u102 102),Z2113,Z2113⟩,⟨(R u63 Z3025 63),Z6470,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4116 u76 76),(R Z7677 u122 122),(R u79 Z335 79)⟩,⟨Z1355,(R (R (R Z4992 u36 36) u76 76) u100 100),Z1355,Z1355⟩,⟨Z2295,(R Z5798 u102 102),Z2295,Z2295⟩,⟨(R u127 Z3252 127),(R Z6749 u82 82),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u90 Z505 90),Z4510,(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5150 u36 36) u100 100),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2504,(R Z6027 u122 122),Z2504,Z2504⟩,⟨Z3465,(R Z6989 u94 94),Z3465,Z3465⟩⟩,⟨⟨(R u15 Z734 15),Z4700,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1923,Z5491,Z1923,Z1923⟩,⟨(R u49 Z2719 49),(R Z6203 u82 82),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3682,(R Z7195 u82 82),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4008,(R (R (R Z7521 u88 88) u94 94) u122 122),(R Z162 u20 20)⟩,⟨Z1130,(R Z4872 u102 102),Z1130,Z1130⟩,⟨Z2143,Z5743,Z2143,Z2143⟩,⟨(R u44 Z3085 44),Z6543,(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨Z375,Z4178,(R Z7714 u94 94),Z375⟩,⟨Z1393,(R (R (R Z5014 u36 36) u76 76) u100 100),Z1393,Z1393⟩,⟨Z2350,Z5821,Z2350,Z2350⟩,⟨(R u63 Z3270 63),Z6822,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u44 Z583 44),(R (R (R Z4555 u36 36) u100 100) u102 102),(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5177,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2533 113),Z6066,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3543,(R Z7026 u122 122),Z3543,Z3543⟩⟩,⟨⟨(R u15 Z760 15),(R Z4736 u76 76),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2001,Z5604,Z2001,Z2001⟩,⟨(R u63 Z2808 63),(R Z6252 u94 94),(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3730,(R (R Z7237 u82 82) u122 122),Z3730,Z3730⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3774,(R Z7310 u88 88),(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4767,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2039,Z5656,Z2039,Z2039⟩,⟨(R Z2883 u54 54),(R (R Z6358 u88 88) u94 94),(R Z2883 u54 54),(R Z2883 u54 54)⟩⟩,⟨⟨(R u65 Z239 65),Z4047,(R (R Z7563 u88 88) u122 122),(R u65 Z239 65)⟩,⟨(R (R Z1203 u20 20) u22 22),Z4899,(R (R Z1203 u20 20) u22 22),(R (R Z1203 u20 20) u22 22)⟩,⟨(R (R Z2185 u108 108) u122 122),(R (R Z5765 u36 36) u100 100),(R (R Z2185 u108 108) u122 122),(R (R Z2185 u108 108) u122 122)⟩,⟨(R u127 Z3153 127),Z6630,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u1 Z415 1),Z4426,(R Z7767 u122 122),(R u1 Z415 1)⟩,⟨Z1456,(R Z5051 u76 76),Z1456,Z1456⟩,⟨Z2381,Z5883,Z2381,Z2381⟩,⟨Z3324,(R Z6905 u82 82),Z3324,Z3324⟩⟩,⟨⟨Z679,(R Z4608 u102 102),Z679,Z679⟩,⟨Z1785,Z5452,Z1785,Z1785⟩,⟨(R u49 Z2610 49),Z6122,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3613,Z7110,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3854,(R Z7404 u88 88),(R u1 Z40 1)⟩,⟨(R u84 Z950 84),Z4836,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R Z2080 u102 102),Z5694,(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨(R u113 Z2958 113),(R (R Z6399 u88 88) u122 122),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R Z295 u102 102),(R (R Z4087 u76 76) u102 102),Z7649,(R Z295 u102 102)⟩,⟨Z1277,(R Z4958 u76 76),Z1277,Z1277⟩,⟨(R u44 Z2245 44),(R (R Z5782 u36 36) u100 100),(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R u118 Z3211 118),(R Z6720 u94 94),(R u118 Z3211 118),(R u118 Z3211 118)⟩⟩,⟨⟨Z470,(R Z4478 u102 102),Z470,Z470⟩,⟨Z1504,(R Z5129 u102 102),Z1504,Z1504⟩,⟨(R u127 (R u79 Z2437 79) 127),Z5978,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3418,(R Z6971 u94 94),Z3418,Z3418⟩⟩,⟨⟨Z710,Z4662,Z710,Z710⟩,⟨Z1880,(R (R Z5470 u36 36) u100 100),Z1880,Z1880⟩,⟨(R (R Z2672 u20 20) u36 36),(R (R Z6178 u82 82) u88 88),(R (R Z2672 u20 20) u36 36),(R (R Z2672 u20 20) u36 36)⟩,⟨Z3645,Z7146,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z3976 u76 76),(R Z7503 u88 88),(R u1 Z104 1)⟩,⟨(R Z1046 u22 22),Z4857,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2125,(R Z5723 u102 102),Z2125,Z2125⟩,⟨(R u127 Z3050 127),(R Z6490 u122 122),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z344 79),Z4142,(R Z7690 u94 94),(R u79 Z344 79)⟩,⟨Z1364,(R (R (R Z5002 u36 36) u76 76) u100 100),Z1364,Z1364⟩,⟨Z2326,(R Z5806 u102 102),Z2326,Z2326⟩,⟨(R u127 Z3257 127),(R Z6757 u82 82),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4516 u36 36) u100 100),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1606,(R (R Z5154 u36 36) u100 100),Z1606,Z1606⟩,⟨(R u49 Z2511 49),(R Z6035 u82 82),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3491,Z6997,Z3491,Z3491⟩⟩,⟨⟨(R u79 Z743 79),Z4710,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1929,Z5497,Z1929,Z1929⟩,⟨(R u118 (R u113 Z2733 113) 118),(R Z6211 u82 82),(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩,⟨Z3690,(R (R Z7206 u82 82) u88 88),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R (R Z167 u20 20) u36 36),(R Z4016 u102 102),(R Z7525 u88 88),(R (R Z167 u20 20) u36 36)⟩,⟨Z1142,Z4877,Z1142,Z1142⟩,⟨(R u44 Z2147 44),Z5749,(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R u44 Z3091 44),Z6555,(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨Z383,(R (R Z4330 u36 36) u100 100),(R (R Z7729 u94 94) u122 122),Z383⟩,⟨Z1404,(R (R (R Z5018 u36 36) u76 76) u100 100),Z1404,Z1404⟩,⟨Z2356,Z5827,Z2356,Z2356⟩,⟨(R u63 Z3274 63),(R Z6832 u94 94),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u15 Z619 15),(R (R Z4568 u36 36) u100 100),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5188,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2537 113),Z6074,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3555,(R Z7043 u82 82),Z3555,Z3555⟩⟩,⟨⟨(R u15 Z764 15),(R (R (R Z4741 u36 36) u76 76) u100 100),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z2007,(R (R Z5610 u36 36) u100 100),Z2007,Z2007⟩,⟨(R u63 Z2826 63),Z6266,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3737,(R (R Z7241 u82 82) u94 94),Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3800,(R Z7321 u94 94),(R u65 Z27 65)⟩,⟨(R (R (R Z886 u20 20) u22 22) u26 26),(R Z4804 u102 102),(R (R (R Z886 u20 20) u22 22) u26 26),(R (R (R Z886 u20 20) u22 22) u26 26)⟩,⟨Z2046,(R (R (R Z5663 u36 36) u100 100) u102 102),Z2046,Z2046⟩,⟨(R u118 Z2897 118),(R Z6366 u88 88),(R u118 Z2897 118),(R u118 Z2897 118)⟩⟩,⟨⟨Z251,(R Z4062 u76 76),Z7590,Z251⟩,⟨Z1235,(R Z4906 u76 76),Z1235,Z1235⟩,⟨Z2189,(R (R Z5769 u36 36) u100 100),Z2189,Z2189⟩,⟨(R u127 Z3164 127),Z6643,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u1 Z424 1),(R Z4436 u102 102),(R Z7807 u122 122),(R u1 Z424 1)⟩,⟨Z1469,Z5090,Z1469,Z1469⟩,⟨Z2390,(R Z5951 u122 122),Z2390,Z2390⟩,⟨Z3352,(R Z6910 u82 82),Z3352,Z3352⟩⟩,⟨⟨Z690,(R Z4620 u102 102),Z690,Z690⟩,⟨(R Z1789 u36 36),Z5457,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2624 113),Z6138,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3617,Z7115,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3873,(R Z7437 u94 94),(R u1 Z44 1)⟩,⟨Z969,(R Z4840 u102 102),Z969,Z969⟩,⟨Z2084,(R (R Z5709 u36 36) u100 100),Z2084,Z2084⟩,⟨Z2977,Z6438,Z2977,Z2977⟩⟩,⟨⟨(R u15 Z308 15),(R Z4098 u76 76),(R Z7659 u122 122),(R u15 Z308 15)⟩,⟨(R (R u90 (R Z1335 u82 82) 90) u94 94),(R Z4962 u76 76),(R (R u90 (R Z1335 u82 82) 90) u94 94),(R (R u90 (R Z1335 u82 82) 90) u94 94)⟩,⟨(R u44 Z2252 44),(R (R Z5786 u36 36) u100 100),(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨(R u63 Z3235 63),(R Z6734 u88 88),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R Z483 u26 26),Z4486,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R (R Z1522 u22 22) u26 26),Z5137,(R (R Z1522 u22 22) u26 26),(R (R Z1522 u22 22) u26 26)⟩,⟨Z2454,Z5999,Z2454,Z2454⟩,⟨Z3452,Z6975,Z3452,Z3452⟩⟩,⟨⟨(R Z720 u94 94),Z4678,(R Z720 u94 94),(R Z720 u94 94)⟩,⟨Z1911,(R Z5477 u102 102),Z1911,Z1911⟩,⟨(R u84 Z2682 84),(R Z6187 u82 82),(R u84 Z2682 84),(R u84 Z2682 84)⟩,⟨Z3661,Z7159,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3992,(R Z7509 u88 88),(R u65 Z118 65)⟩,⟨(R u86 Z1053 86),(R (R Z4861 u36 36) u100 100),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2133,Z5730,Z2133,Z2133⟩,⟨(R u127 Z3061 127),(R Z6498 u94 94),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z356,(R Z4154 u102 102),(R (R Z7696 u94 94) u122 122),Z356⟩,⟨Z1371,(R Z5006 u76 76),Z1371,Z1371⟩,⟨Z2330,(R Z5811 u102 102),Z2330,Z2330⟩,⟨(R u127 Z3261 127),(R Z6794 u88 88),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4542,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1630,(R Z5158 u102 102),Z1630,Z1630⟩,⟨(R u113 Z2525 113),Z6043,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3498,Z7009,Z3498,Z3498⟩⟩,⟨⟨(R u79 Z748 79),Z4718,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1937,Z5505,Z1937,Z1937⟩,⟨(R u113 Z2745 113),(R Z6223 u82 82),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3699,(R (R (R Z7214 u82 82) u88 88) u122 122),Z3699,Z3699⟩⟩⟩,⟨⟨⟨Z194,Z4024,(R Z7535 u88 88),Z194⟩,⟨Z1167,Z4882,Z1167,Z1167⟩,⟨(R u44 Z2151 44),(R (R (R Z5753 u36 36) u100 100) u102 102),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R Z3119 u122 122),(R Z6567 u122 122),(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨Z394,Z4338,Z7741,Z394⟩,⟨(R u90 Z1421 90),(R (R Z5023 u76 76) u102 102),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2362,Z5835,Z2362,Z2362⟩,⟨(R u127 Z3294 127),Z6845,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4576 u36 36) u100 100),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1712,Z5432,Z1712,Z1712⟩,⟨(R u49 Z2543 49),Z6086,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3572,(R Z7067 u122 122),Z3572,Z3572⟩⟩,⟨⟨(R u15 Z768 15),(R Z4745 u76 76),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2016,(R (R Z5615 u36 36) u100 100),Z2016,Z2016⟩,⟨(R u127 Z2841 127),(R Z6290 u122 122),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3747,(R Z7249 u82 82),Z3747,Z3747⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3760,(R Z7272 u82 82),(R u1 Z12 1)⟩,⟨(R u79 Z793 79),(R Z4750 u76 76),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2028,(R Z5621 u102 102),Z2028,Z2028⟩,⟨(R u127 Z2852 127),Z6311,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u65 Z225 65),Z4036,(R (R Z7545 u88 88) u122 122),(R u65 Z225 65)⟩,⟨(R Z1179 u88 88),Z4891,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2156,(R (R (R Z5758 u36 36) u100 100) u102 102),Z2156,Z2156⟩,⟨Z3124,(R Z6598 u122 122),Z3124,Z3124⟩⟩,⟨⟨(R Z403 u88 88),Z4356,Z7748,(R Z403 u88 88)⟩,⟨(R u84 Z1429 84),(R Z5031 u76 76),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2367,Z5850,Z2367,Z2367⟩,⟨(R u127 Z3299 127),(R Z6873 u122 122),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4588 u36 36) u100 100),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1736 u36 36),Z5443,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u49 Z2551 49),(R Z6099 u122 122),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3589,(R Z7088 u88 88),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3831,Z7354,(R u65 Z32 65)⟩,⟨Z935,Z4812,Z935,Z935⟩,⟨Z2064,(R (R Z5669 u36 36) u100 100),Z2064,Z2064⟩,⟨(R u49 Z2921 49),(R Z6378 u88 88),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R Z270 u22 22),(R Z4076 u76 76),(R Z7636 u94 94),(R Z270 u22 22)⟩,⟨(R u90 Z1262 90),(R Z4917 u76 76),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2235,(R (R Z5774 u36 36) u100 100),Z2235,Z2235⟩,⟨Z3183,Z6663,Z3183,Z3183⟩⟩,⟨⟨(R u65 Z441 65),Z4458,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1492,Z5099,Z1492,Z1492⟩,⟨(R Z2399 u102 102),Z5959,(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨Z3378,(R (R Z6948 u88 88) u94 94),Z3378,Z3378⟩⟩,⟨⟨Z695,Z4640,Z695,Z695⟩,⟨(R Z1813 u100 100),Z5463,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2636 113),Z6147,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3633,Z7129,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3880,(R Z7452 u122 122),(R u65 Z66 65)⟩,⟨(R (R u84 (R Z1017 u82 82) 84) u88 88),(R (R Z4849 u36 36) u100 100),(R (R u84 (R Z1017 u82 82) 84) u88 88),(R (R u84 (R Z1017 u82 82) 84) u88 88)⟩,⟨Z2109,(R (R Z5714 u36 36) u100 100),Z2109,Z2109⟩,⟨(R Z2991 u26 26),Z6458,(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4110 u76 76),Z7669,(R u79 Z328 79)⟩,⟨Z1341,(R (R Z4982 u76 76) u102 102),Z1341,Z1341⟩,⟨(R u44 (R Z2263 u36 36) 44),(R Z5794 u102 102),(R u44 (R Z2263 u36 36) 44),(R u44 (R Z2263 u36 36) 44)⟩,⟨(R u127 Z3249 127),Z6741,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u90 Z495 90),Z4502,(R u90 Z495 90),(R u90 Z495 90)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5146,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R Z2501 u108 108),Z6015,(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3460,(R Z6984 u94 94),Z3460,Z3460⟩⟩,⟨⟨(R u15 Z728 15),Z4692,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1919 u102 102),Z5484,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R Z2694 u100 100),(R Z6198 u82 82),(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3674,(R (R Z7177 u82 82) u94 94),Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4003,(R (R Z7515 u88 88) u94 94),(R u65 Z130 65)⟩,⟨(R u118 (R u86 Z1112 86) 118),(R (R Z4866 u36 36) u100 100),(R u118 (R u86 Z1112 86) 118),(R u118 (R u86 Z1112 86) 118)⟩,⟨(R u44 Z2138 44),Z5739,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨Z3073,Z6538,Z3073,Z3073⟩⟩,⟨⟨Z369,Z4170,(R Z7708 u94 94),Z369⟩,⟨Z1389,(R Z5011 u76 76),Z1389,Z1389⟩,⟨Z2345,(R Z5816 u102 102),Z2345,Z2345⟩,⟨(R u63 Z3267 63),(R (R Z6805 u88 88) u122 122),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z579,Z4551,Z579,Z579⟩,⟨(R (R Z1656 u88 88) u94 94),(R Z5163 u102 102),(R (R Z1656 u88 88) u94 94),(R (R Z1656 u88 88) u94 94)⟩,⟨(R u113 Z2530 113),(R Z6059 u94 94),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3524,Z7018,Z3524,Z3524⟩⟩,⟨⟨(R u79 Z757 79),Z4730,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1977,Z5595,Z1977,Z1977⟩,⟨(R u118 (R u86 Z2797 86) 118),Z6242,(R u118 (R u86 Z2797 86) 118),(R u118 (R u86 Z2797 86) 118)⟩,⟨Z3725,(R Z7231 u82 82),Z3725,Z3725⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3764,(R (R Z7291 u82 82) u122 122),(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z4758 u36 36) u100 100),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2033,Z5649,Z2033,Z2033⟩,⟨Z2878,(R Z6347 u122 122),Z2878,Z2878⟩⟩,⟨⟨(R u65 Z233 65),Z4044,(R (R Z7551 u88 88) u122 122),(R u65 Z233 65)⟩,⟨Z1191,Z4896,Z1191,Z1191⟩,⟨Z2180,(R (R Z5762 u36 36) u100 100),Z2180,Z2180⟩,⟨(R u63 Z3140 63),Z6618,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u1 Z408 1),Z4368,Z7755,(R u1 Z408 1)⟩,⟨Z1447,(R Z5043 u76 76),Z1447,Z1447⟩,⟨Z2377,Z5860,Z2377,Z2377⟩,⟨Z3318,Z6894,Z3318,Z3318⟩⟩,⟨⟨Z669,(R Z4600 u102 102),Z669,Z669⟩,⟨(R (R Z1761 u100 100) u102 102),Z5447,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨Z2594,Z6110,Z2594,Z2594⟩,⟨Z3596,(R (R Z7094 u88 88) u122 122),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3847,Z7379,(R u1 Z37 1)⟩,⟨(R Z941 u20 20),(R Z4829 u102 102),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R (R Z2077 u100 100) u102 102),(R Z5676 u102 102),(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,⟨(R u113 Z2953 113),(R Z6390 u88 88),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u86 Z285 86),(R (R (R Z4084 u36 36) u76 76) u100 100),Z7645,(R u86 Z285 86)⟩,⟨(R u90 Z1268 90),(R Z4955 u76 76),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R Z2240 u108 108),(R (R Z5779 u36 36) u100 100),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R Z3201 u54 54),(R Z6699 u122 122),(R Z3201 u54 54),(R Z3201 u54 54)⟩⟩,⟨⟨(R u65 Z450 65),Z4468,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1497 u94 94),(R Z5118 u102 102),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5966,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3399,(R Z6955 u88 88),Z3399,Z3399⟩⟩,⟨⟨Z704,Z4652,Z704,Z704⟩,⟨Z1871,(R (R Z5467 u36 36) u100 100),Z1871,Z1871⟩,⟨(R Z2669 u20 20),(R Z6167 u122 122),(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3641,Z7134,Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z88,Z3885,(R Z7494 u88 88),Z88⟩,⟨(R (R u84 (R Z1022 u82 82) 84) u88 88),Z4853,(R (R u84 (R Z1022 u82 82) 84) u88 88),(R (R u84 (R Z1022 u82 82) 84) u88 88)⟩,⟨Z2115,(R Z5719 u102 102),Z2115,Z2115⟩,⟨(R u63 Z3037 63),Z6478,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4118 u76 76),Z7682,(R u79 Z340 79)⟩,⟨Z1356,(R (R Z4993 u76 76) u102 102),Z1356,Z1356⟩,⟨Z2317,(R Z5801 u102 102),Z2317,Z2317⟩,⟨(R u127 Z3253 127),(R (R Z6750 u82 82) u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R Z507 u76 76),Z4512,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5151 u36 36) u100 100),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R Z2505 u108 108),Z6030,(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨Z3467,(R (R Z6991 u94 94) u122 122),Z3467,Z3467⟩⟩,⟨⟨(R u15 Z738 15),Z4704,(R u15 Z738 15),(R u15 Z738 15)⟩,⟨Z1925,Z5492,Z1925,Z1925⟩,⟨(R u118 (R u113 Z2727 113) 118),(R Z6206 u82 82),(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩,⟨Z3684,(R (R Z7203 u82 82) u88 88),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R (R Z4010 u36 36) u100 100),(R Z7522 u88 88),(R (R Z164 u20 20) u36 36)⟩,⟨Z1133,(R Z4873 u102 102),Z1133,Z1133⟩,⟨Z2144,Z5745,Z2144,Z2144⟩,⟨Z3086,Z6546,Z3086,Z3086⟩⟩,⟨⟨Z377,Z4182,(R Z7715 u94 94),Z377⟩,⟨Z1394,(R (R (R Z5015 u36 36) u76 76) u100 100),Z1394,Z1394⟩,⟨Z2351,Z5823,Z2351,Z2351⟩,⟨(R u63 Z3271 63),Z6825,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u44 Z585 44),(R (R (R Z4556 u36 36) u100 100) u102 102),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5179,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2534 113),Z6067,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3547,(R Z7038 u82 82),Z3547,Z3547⟩⟩,⟨⟨(R u15 Z761 15),(R Z4738 u76 76),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2002,Z5606,Z2002,Z2002⟩,⟨(R u63 Z2814 63),Z6254,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3732,(R (R Z7238 u82 82) u94 94),Z3732,Z3732⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3793,(R Z7311 u88 88),(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4801,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2040,Z5659,Z2040,Z2040⟩,⟨(R u118 Z2886 118),(R (R Z6359 u88 88) u94 94),(R u118 Z2886 118),(R u118 Z2886 118)⟩⟩,⟨⟨Z244,Z4048,(R (R Z7565 u88 88) u122 122),Z244⟩,⟨(R (R Z1204 u20 20) u22 22),Z4900,(R (R Z1204 u20 20) u22 22),(R (R Z1204 u20 20) u22 22)⟩,⟨(R (R Z2186 u108 108) u122 122),(R (R Z5766 u36 36) u100 100),(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,⟨(R u127 Z3154 127),Z6631,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u1 Z420 1),Z4428,Z7799,(R u1 Z420 1)⟩,⟨Z1464,(R Z5052 u76 76),Z1464,Z1464⟩,⟨Z2384,(R Z5887 u82 82),Z2384,Z2384⟩,⟨Z3325,(R (R Z6906 u82 82) u94 94),Z3325,Z3325⟩⟩,⟨⟨Z685,(R Z4610 u102 102),Z685,Z685⟩,⟨(R Z1786 u36 36),Z5453,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2621 113),Z6130,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3614,Z7111,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3861,(R Z7412 u94 94),(R u1 Z41 1)⟩,⟨(R u84 Z951 84),Z4837,(R u84 Z951 84),(R u84 Z951 84)⟩,⟨(R Z2081 u100 100),Z5704,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R Z2961 u122 122),Z6410,(R Z2961 u122 122),(R Z2961 u122 122)⟩⟩,⟨⟨Z300,(R (R Z4088 u76 76) u102 102),(R Z7651 u122 122),Z300⟩,⟨Z1280,(R Z4959 u76 76),Z1280,Z1280⟩,⟨(R u44 Z2246 44),(R (R Z5783 u36 36) u100 100),(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R u118 Z3217 118),Z6727,(R u118 Z3217 118),(R u118 Z3217 118)⟩⟩,⟨⟨Z472,(R Z4480 u102 102),Z472,Z472⟩,⟨Z1510,Z5131,Z1510,Z1510⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5982,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3420,Z6972,Z3420,Z3420⟩⟩,⟨⟨Z712,Z4668,Z712,Z712⟩,⟨Z1893,(R (R Z5471 u36 36) u100 100),Z1893,Z1893⟩,⟨(R (R Z2673 u20 20) u36 36),(R (R Z6179 u82 82) u88 88),(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩,⟨Z3647,(R Z7151 u122 122),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3978,(R Z7504 u88 88),(R u65 Z115 65)⟩,⟨(R Z1048 u22 22),Z4858,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2128,(R Z5724 u102 102),Z2128,Z2128⟩,⟨(R u127 Z3051 127),(R Z6491 u122 122),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z346 79),Z4146,(R Z7691 u94 94),(R u79 Z346 79)⟩,⟨Z1366,(R (R Z5003 u76 76) u102 102),Z1366,Z1366⟩,⟨Z2327,(R Z5807 u102 102),Z2327,Z2327⟩,⟨(R u127 Z3258 127),(R Z6761 u82 82),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z529 15),(R Z4518 u102 102),(R u15 Z529 15),(R u15 Z529 15)⟩,⟨Z1617,(R (R Z5155 u36 36) u100 100),Z1617,Z1617⟩,⟨(R u49 Z2515 49),Z6038,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3493,Z6998,Z3493,Z3493⟩⟩,⟨⟨(R u79 Z744 79),Z4712,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1931,Z5499,Z1931,Z1931⟩,⟨(R u113 Z2738 113),(R Z6218 u82 82),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3691,(R (R Z7208 u82 82) u88 88),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u84 Z173 84),Z4018,(R Z7527 u88 88),(R u84 Z173 84)⟩,⟨Z1153,Z4878,Z1153,Z1153⟩,⟨(R u44 Z2148 44),Z5750,(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨Z3106,Z6558,Z3106,Z3106⟩⟩,⟨⟨Z386,(R (R Z4332 u36 36) u100 100),(R (R Z7731 u94 94) u122 122),Z386⟩,⟨Z1413,(R (R (R Z5019 u36 36) u76 76) u100 100),Z1413,Z1413⟩,⟨Z2357,Z5830,Z2357,Z2357⟩,⟨(R u127 Z3291 127),(R Z6835 u94 94),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4570 u36 36) u100 100),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5189,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2538 113),Z6075,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3557,(R Z7045 u82 82),Z3557,Z3557⟩⟩,⟨⟨(R u15 Z765 15),(R (R Z4742 u76 76) u102 102),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2009,(R (R Z5611 u36 36) u100 100),Z2009,Z2009⟩,⟨(R u127 Z2834 127),Z6270,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3738,(R (R Z7242 u82 82) u94 94),Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3823,Z7336,(R u65 Z28 65)⟩,⟨(R (R Z887 u20 20) u22 22),Z4806,(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨Z2050,(R (R Z5664 u36 36) u100 100),Z2050,Z2050⟩,⟨(R u118 Z2899 118),(R Z6367 u88 88),(R u118 Z2899 118),(R u118 Z2899 118)⟩⟩,⟨⟨Z256,(R Z4064 u76 76),(R Z7596 u122 122),Z256⟩,⟨Z1247,(R Z4909 u76 76),Z1247,Z1247⟩,⟨(R u44 Z2191 44),(R (R Z5770 u36 36) u100 100),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u127 Z3165 127),(R Z6650 u122 122),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u1 Z426 1),Z4438,Z7827,(R u1 Z426 1)⟩,⟨Z1470,Z5091,Z1470,Z1470⟩,⟨Z2393,Z5954,Z2393,Z2393⟩,⟨Z3355,(R Z6914 u82 82),Z3355,Z3355⟩⟩,⟨⟨Z691,Z4628,Z691,Z691⟩,⟨Z1791,Z5458,Z1791,Z1791⟩,⟨(R u113 Z2632 113),Z6139,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3618,(R Z7117 u122 122),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3874,(R Z7440 u94 94),(R u1 Z45 1)⟩,⟨(R u84 Z1004 84),Z4841,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z2104,(R (R Z5710 u36 36) u100 100),Z2104,Z2104⟩,⟨(R Z2987 u26 26),(R Z6446 u122 122),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4100 u76 76),Z7660,(R u15 Z309 15)⟩,⟨(R (R (R u90 (R Z1336 u82 82) 90) u94 94) u122 122),(R Z4963 u76 76),(R (R (R u90 (R Z1336 u82 82) 90) u94 94) u122 122),(R (R (R u90 (R Z1336 u82 82) 90) u94 94) u122 122)⟩,⟨(R u44 Z2254 44),(R (R Z5787 u36 36) u100 100),(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨(R u63 Z3238 63),Z6735,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R Z484 u26 26),Z4494,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R (R Z1525 u22 22) u26 26),(R (R Z5138 u36 36) u100 100),(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨(R u44 Z2465 44),Z6002,(R u44 Z2465 44),(R u44 Z2465 44)⟩,⟨Z3454,Z6978,Z3454,Z3454⟩⟩,⟨⟨(R Z721 u94 94),Z4680,(R Z721 u94 94),(R Z721 u94 94)⟩,⟨Z1912,(R Z5478 u102 102),Z1912,Z1912⟩,⟨Z2684,(R (R Z6190 u82 82) u94 94),Z2684,Z2684⟩,⟨Z3665,(R Z7162 u122 122),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3998,(R (R Z7511 u88 88) u122 122),(R u65 Z126 65)⟩,⟨(R u86 Z1057 86),(R (R Z4862 u36 36) u100 100),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2134,Z5731,Z2134,Z2134⟩,⟨(R u127 Z3062 127),(R Z6507 u94 94),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z359,(R Z4156 u102 102),(R Z7697 u94 94),Z359⟩,⟨Z1375,(R Z5007 u76 76),Z1375,Z1375⟩,⟨Z2338,(R Z5812 u102 102),Z2338,Z2338⟩,⟨(R u127 Z3263 127),(R (R Z6795 u88 88) u94 94),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4546,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1631,(R Z5159 u102 102),Z1631,Z1631⟩,⟨(R u113 Z2526 113),(R Z6046 u88 88),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3500,Z7010,Z3500,Z3500⟩⟩,⟨⟨(R u79 Z749 79),Z4720,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1939,Z5506,Z1939,Z1939⟩,⟨(R u118 (R u86 Z2783 86) 118),(R (R Z6230 u82 82) u122 122),(R u118 (R u86 Z2783 86) 118),(R u118 (R u86 Z2783 86) 118)⟩,⟨Z3701,(R (R Z7216 u82 82) u94 94),Z3701,Z3701⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4028,(R Z7536 u88 88),(R u1 Z200 1)⟩,⟨Z1168,Z4883,Z1168,Z1168⟩,⟨(R u44 Z2152 44),(R (R (R Z5754 u36 36) u100 100) u102 102),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R (R Z3120 u108 108) u122 122),Z6570,(R (R Z3120 u108 108) u122 122),(R (R Z3120 u108 108) u122 122)⟩⟩,⟨⟨Z397,Z4340,Z7742,Z397⟩,⟨(R u90 (R u84 Z1422 84) 90),(R (R Z5025 u76 76) u102 102),(R u90 (R u84 Z1422 84) 90),(R u90 (R u84 Z1422 84) 90)⟩,⟨Z2363,Z5836,Z2363,Z2363⟩,⟨(R u127 Z3295 127),(R Z6847 u122 122),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4578 u36 36) u100 100),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1729,(R (R Z5433 u36 36) u100 100),Z1729,Z1729⟩,⟨(R u49 Z2544 49),Z6087,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3575,Z7072,Z3575,Z3575⟩⟩,⟨⟨(R u79 Z786 79),(R Z4746 u76 76),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2019,(R (R Z5616 u36 36) u100 100),Z2019,Z2019⟩,⟨(R u127 Z2846 127),(R Z6291 u122 122),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3749,(R Z7250 u82 82),Z3749,Z3749⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31193 ok31193)
