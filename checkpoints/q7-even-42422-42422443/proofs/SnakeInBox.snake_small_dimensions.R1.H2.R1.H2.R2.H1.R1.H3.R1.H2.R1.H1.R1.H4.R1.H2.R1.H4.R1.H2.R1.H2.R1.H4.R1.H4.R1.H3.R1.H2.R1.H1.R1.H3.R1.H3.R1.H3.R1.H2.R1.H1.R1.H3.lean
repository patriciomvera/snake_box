import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1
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
private def s25894 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 13087014988) (lf 57349) (lf 57349)) (node (lf 10994736881380318601250) (lf 860285396503117862) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 68725718605901) (lf 846758097833033748) (lf 68725718605901) (lf 68725718605901)) (node (lf 9445872513899808129212) (lf 1062970471492714588) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1155085) (lf 13825064984) (lf 1155085) (lf 1155085)) (node (lf 11437512784544503480342) (lf 1098992666073096272) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1892455) (lf 8707664933691781955620) (lf 1892455) (lf 1892455)) (lf 3408159)) (node (node (lf 10537312403) (lf 14630469696) (lf 10537312403) (lf 10537312403)) (node (lf 5436399625) (lf 1044932977064558600) (lf 5436399625) (lf 5436399625)) (node (lf 7584210991) (lf 1044942877098836010) (lf 7584210991) (lf 7584210991)) (lf 3293523)) (node (node (lf 270359) (lf 127556167467103) (lf 270359) (lf 270359)) (node (lf 62128917192721) (lf 990868890009862156) (lf 62128917192721) (lf 62128917192721)) (node (lf 1675407239156768868) (lf 8117477217419641045042) (lf 1675407239156768868) (lf 1675407239156768868)) (lf 1080953530431176720))) (node (node (node (lf 1204363) (lf 131954482544752) (lf 1204363) (lf 1204363)) (node (lf 61026049777679) (lf 13154902064) (lf 61026049777679) (lf 61026049777679)) (node (lf 794719) (lf 882808890990231572) (lf 794719) (lf 794719)) (node (lf 2056431) (lf 9002956974950468698186) (lf 2056431) (lf 2056431))) (node (node (lf 1171471) (lf 95667980976156) (lf 1171471) (lf 1171471)) (node (lf 9224227823600260169882) (lf 76969035268104) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 9076870068535266164902) (lf 1098986072224727076) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3244331)) (node (node (lf 1261025489527685128) (lf 14630715482) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 1053962173398212802) (lf 945866977925742600) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 62129856946225) (lf 1044938474622779440) (lf 62129856946225) (lf 62129856946225)) (lf 3539297)) (node (node (lf 1564823) (lf 738667311078342668) (lf 1564823) (lf 1564823)) (node (lf 1728659) (lf 909834886264209420) (lf 1728659) (lf 1728659)) (node (lf 13872528070710259515496) (lf 909834889485434940) (lf 13872528070710259515496) (lf 13872528070710259515496)) (lf 981891931620196380))) (node (node (node (lf 13221798021) (lf 9664299024) (lf 13221798021) (lf 13221798021)) (node (lf 1369129474381430800) (lf 108864806051910) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 1925349) (lf 9002902902068126203924) (lf 1925349) (lf 1925349)) (node (lf 17249050865) (lf 8707854110164899299410) (lf 17249050865) (lf 17249050865))) (node (node (lf 44533509398541) (lf 981870487116922908) (lf 44533509398541) (lf 44533509398541)) (node (lf 532543) (lf 936830091722391560) (lf 532543) (lf 532543)) (node (lf 16846266603) (lf 8560280132286187012132) (lf 16846266603) (lf 16846266603)) (lf 3522871)) (node (node (lf 12550627467) (lf 981886979791339578) (lf 12550627467) (lf 12550627467)) (node (lf 100949364644900102929465358) (lf 6051198665889813790732) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 141303419347153) (lf 936859778536783920) (lf 141303419347153) (lf 141303419347153)) (lf 3178869)) (node (node (lf 303139) (lf 105013292957716) (lf 303139) (lf 303139)) (node (lf 1613973) (lf 9002947933666353479692) (lf 1613973) (lf 1613973)) (node (lf 16846315739) (lf 8117513251714218213436) (lf 16846315739) (lf 16846315739)) (lf 13825761358))) (node (node (node (lf 9739988966106397196292) (lf 927820694518611984) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 12685041813) (lf 945864779774967878) (lf 12685041813) (lf 12685041813)) (node (lf 7852597349) (lf 9003001981259928535060) (lf 7852597349) (lf 7852597349)) (lf 3293453)) (node (node (lf 5570224147) (lf 622646) (lf 5570224147) (lf 5570224147)) (node (lf 680003) (lf 107763279904776) (lf 680003) (lf 680003)) (node (lf 13429734148749317144652) (lf 990899681301856294) (lf 13429734148749317144652) (lf 13429734148749317144652)) (lf 3260743)) (node (node (lf 121506572230797) (lf 131949449314380) (lf 121506572230797) (lf 121506572230797)) (node (lf 5436465229) (lf 7748371178268217606156) (lf 5436465229) (lf 5436465229)) (node (lf 16846332147) (lf 1098999263142838320) (lf 16846332147) (lf 16846332147)) (lf 3416479)) (node (node (lf 1368103) (lf 860278799299035172) (lf 1368103) (lf 1368103)) (node (lf 104576584825608357357961242) (lf 8117306064141126238228) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 114852675792889672658288700) (lf 936859786321461322) (lf 114852675792889672658288700) (lf 114852675792889672658288700)) (lf 10939269174)))) (node (node (node (node (lf 155655) (lf 113262784675918) (lf 155655) (lf 155655)) (node (lf 129205167055019) (lf 945860936248999974) (lf 129205167055019) (lf 129205167055019)) (node (lf 53332555702301) (lf 936830091722620948) (lf 53332555702301) (lf 53332555702301)) (node (lf 1056863) (lf 1099008064604766316) (lf 1056863) (lf 1056863))) (node (node (lf 81000833945388945089052676) (lf 983064) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 32439015923739) (lf 1098993770618060882) (lf 32439015923739) (lf 32439015923739)) (node (lf 7047274535) (lf 7674692301558441803812) (lf 7047274535) (lf 7047274535)) (lf 3178789)) (node (node (lf 10537312389) (lf 16912449600) (lf 10537312389) (lf 10537312389)) (node (lf 1663051) (lf 936852081955274760) (lf 1663051) (lf 1663051)) (node (lf 16175194347) (lf 8560199070791429079082) (lf 16175194347) (lf 16175194347)) (lf 3490139)) (node (node (lf 188431) (lf 90166329114632) (lf 188431) (lf 188431)) (node (lf 14027440272) (lf 882803392895139852) (lf 14027440272) (lf 14027440272)) (node (lf 16980549861) (lf 9002947954557074407474) (lf 16980549861) (lf 16980549861)) (lf 1597464))) (node (node (node (lf 7158066364012550996100) (lf 79169132363792) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 131403384971431) (lf 115455096930352) (lf 131403384971431) (lf 131403384971431)) (node (lf 12986944728738600452128) (lf 7748479269057321205780) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 1958079) (lf 9003056054142271029322) (lf 1958079) (lf 1958079))) (node (node (lf 9731956875) (lf 10469605404) (lf 9731956875) (lf 9731956875)) (node (lf 68723570860061) (lf 945832893064773640) (lf 68723570860061) (lf 68723570860061)) (node (lf 8121032807) (lf 8117477209723059650596) (lf 8121032807) (lf 8121032807)) (lf 3522863)) (node (node (lf 6107144219) (lf 16912449632) (lf 6107144219) (lf 6107144219)) (node (lf 51132727140427) (lf 1098989367538040840) (lf 51132727140427) (lf 51132727140427)) (node (lf 70926084186161) (lf 111063828348976) (lf 70926084186161) (lf 70926084186161)) (lf 3342691)) (node (node (lf 2214830105) (lf 107764958461964) (lf 2214830105) (lf 2214830105)) (node (lf 16309248211) (lf 1044942875085570060) (lf 16309248211) (lf 16309248211)) (node (lf 1693423836756623464) (lf 1044942878306795580) (lf 1693423836756623464) (lf 1693423836756623464)) (lf 1135014318951071772))) (node (node (node (lf 4764803079) (lf 131951059927056) (lf 4764803079) (lf 4764803079)) (node (lf 1466419) (lf 114362363404368) (lf 1466419) (lf 1466419)) (node (lf 1925351) (lf 8707773011286746021908) (lf 1925351) (lf 1925351)) (node (lf 3195139) (lf 9003074072938827055186) (lf 3195139) (lf 3195139))) (node (node (lf 114908697059469) (lf 11677384750) (lf 114908697059469) (lf 114908697059469)) (node (lf 1564859) (lf 1062930883167813640) (lf 1564859) (lf 1564859)) (node (lf 16040943787) (lf 9003056033251550101540) (lf 16040943787) (lf 16040943787)) (lf 3244349)) (node (node (lf 33537051025429) (lf 119853210615872) (lf 33537051025429) (lf 33537051025429)) (node (lf 114912858300559) (lf 882786900220477452) (lf 114912858300559) (lf 114912858300559)) (node (lf 1085498367919587536) (lf 1098989367538040880) (lf 1085498367919587536) (lf 1085498367919587536)) (lf 3342709)) (node (node (lf 1351843) (lf 891794096455729172) (lf 1351843) (lf 1351843)) (node (lf 16443285653) (lf 9002956940865608237068) (lf 16443285653) (lf 16443285653)) (node (lf 16846119099) (lf 8707854098070271393852) (lf 16846119099) (lf 16846119099)) (lf 786467))) (node (node (node (lf 5033287691) (lf 79172891050000) (lf 5033287691) (lf 5033287691)) (node (lf 1548437) (lf 945866978798223434) (lf 1548437) (lf 1548437)) (node (lf 7852564517) (lf 882796797435887652) (lf 7852564517) (lf 7852564517)) (lf 3490065)) (node (node (lf 10403094675) (lf 16107044918) (lf 10403094675) (lf 10403094675)) (node (lf 1728707) (lf 1044928579017981960) (lf 1728707) (lf 1728707)) (node (lf 139104396091627) (lf 9003074048749571244070) (lf 139104396091627) (lf 139104396091627)) (lf 3162443)) (node (node (lf 121506840682637) (lf 1080977167783559246) (lf 121506840682637) (lf 121506840682637)) (node (lf 5436465169) (lf 9002749775282748817420) (lf 5436465169) (lf 5436465169)) (node (lf 16577880243) (lf 882808893003497522) (lf 16577880243) (lf 16577880243)) (lf 3408255)) (node (node (lf 10847144912192639614982) (lf 107763146154020) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 138003542139083) (lf 882796796362145812) (lf 138003542139083) (lf 138003542139083)) (node (lf 139105067180253) (lf 1062960575888064586) (lf 139105067180253) (lf 139105067180253)) (lf 10939531318)))) (node (node (node (node (lf 1106053) (lf 119859854442586) (lf 1106053) (lf 1106053)) (node (lf 1053944578863022218) (lf 1062954526560845862) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 12839366271999406604316) (lf 1062930883168043028) (lf 12839366271999406604316) (lf 12839366271999406604316)) (node (lf 974959) (lf 8707809067571555745862) (lf 974959) (lf 974959))) (node (node (lf 9887797112474236461060) (lf 8053587992) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 138001394393259) (lf 1098999263142838335) (lf 138001394393259) (lf 138001394393259)) (node (lf 16577798375) (lf 9002857874867945439268) (lf 16577798375) (lf 16577798375)) (lf 3309861)) (node (node (lf 1677910035) (lf 16107044940) (lf 1677910035) (lf 1677910035)) (node (lf 99740291233317385855918146) (lf 111063828348936) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 16040943823) (lf 9003056036550084984874) (lf 16040943823) (lf 16040943823)) (lf 3293533)) (node (node (lf 1319067) (lf 13154902024) (lf 1319067) (lf 1319067)) (node (lf 16107839632) (lf 882808890453360652) (lf 16107839632) (lf 16107839632)) (node (lf 2023543) (lf 9002956961756329164850) (lf 2023543) (lf 2023543)) (lf 13086851096))) (node (node (node (lf 2483101701) (lf 702640711002193936) (lf 2483101701) (lf 2483101701)) (node (lf 1071961176664260774) (lf 107764958773298) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 843877) (lf 891820488291565588) (lf 843877) (lf 843877)) (node (lf 8658067553) (lf 8707809073069113884752) (lf 8658067553) (lf 8658067553))) (node (node (lf 11745222795) (lf 10469965852) (lf 11745222795) (lf 11745222795)) (node (lf 1423205656064114716) (lf 1098955282677071880) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 16175145189) (lf 7748569349845961801764) (lf 16175145189) (lf 16175145189)) (lf 3326257)) (node (node (lf 6107389979) (lf 927837187193028654) (lf 6107389979) (lf 6107389979)) (node (lf 51132458688525) (lf 1062963868517138440) (lf 51132458688525) (lf 51132458688525)) (node (lf 111225898279995991999184976) (lf 127556503011376) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (lf 3309933)) (node (node (lf 2214797329) (lf 936825694683004940) (lf 2214797329) (lf 2214797329)) (node (lf 1728661) (lf 7674755338759085572108) (lf 1728661) (lf 1728661)) (node (lf 8389615723) (lf 8560181066288524214332) (lf 8389615723) (lf 8389615723)) (lf 1597494))) (node (node (node (lf 11208417415) (lf 79169937997840) (lf 11208417415) (lf 11208417415)) (node (lf 16308986035) (lf 120959433171036) (lf 16308986035) (lf 16308986035)) (node (lf 1990891) (lf 8707800032884510294036) (lf 1990891) (lf 1990891)) (node (lf 3285391) (lf 9003074085033454960744) (lf 3285391) (lf 3285391))) (node (node (lf 114358941237388) (lf 113261375242286) (lf 114358941237388) (lf 114358941237388)) (node (lf 11806208975238779502624) (lf 801730896981164040) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 9224444023324234301610) (lf 882803394639970342) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3408193)) (node (node (lf 51129237020685) (lf 131949449314368) (lf 51129237020685) (lf 51129237020685)) (node (lf 113813078204559) (lf 8559955859918876213260) (lf 113813078204559) (lf 113813078204559)) (node (lf 1990771) (lf 1062963868517138480) (lf 1990771) (lf 1990771)) (lf 3424633)) (node (node (lf 1351717) (lf 945837291984273428) (lf 1351717) (lf 1351717)) (node (lf 1728663) (lf 9003056020057410568204) (lf 1728663) (lf 1728663)) (node (lf 68727732019261) (lf 9003074060844199149628) (lf 68727732019261) (lf 68727732019261)) (lf 16107462768))) (node (node (node (lf 11476770955) (lf 85767007469592) (lf 11476770955) (lf 11476770955)) (node (lf 2007189) (lf 945870276460675135) (lf 2007189) (lf 2007189)) (node (lf 15638241445) (lf 891802890870849572) (lf 15638241445) (lf 15638241445)) (lf 3326229)) (node (node (lf 7748434236364146507923) (lf 12482871354) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 6912860231) (lf 114354578391048) (lf 6912860231) (lf 6912860231)) (node (lf 131957302051044) (lf 9002812842170206535722) (lf 131957302051044) (lf 131957302051044)) (lf 3359055)) (node (node (lf 121508719730837) (lf 119854821277786) (lf 121508719730837) (lf 121508719730837)) (node (lf 6510223437) (lf 882798994848563212) (lf 6510223437) (lf 6510223437)) (node (lf 9224480056519836713138) (lf 936856486578618418) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 107212852977692)) (node (node (lf 1035923583015338118) (lf 936838888822538276) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 990912328639266970) (lf 6567806583544469602324) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 141304224653533) (lf 1044949475913433168) (lf 141304224653533) (lf 141304224653533)) (lf 1080966176089964602)))) (node (node (node (node (lf 1597573) (lf 131952334995552) (lf 1597573) (lf 1597573)) (node (lf 61026184060971) (lf 936842187357421610) (lf 61026184060971) (lf 61026184060971)) (node (lf 14832853149) (lf 7748434233061047418900) (lf 14832853149) (lf 14832853149)) (node (lf 2105591) (lf 8560226109981379395658) (lf 2105591) (lf 2105591))) (node (node (lf 79174300680324) (lf 138546787221528) (lf 79174300680324) (lf 79174300680324)) (node (lf 7010609527555859234970) (lf 1099008064269221996) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 16040911015) (lf 945863684893851684) (lf 16040911015) (lf 16040911015)) (lf 3227943)) (node (node (lf 1237127) (lf 131955220676686) (lf 1237127) (lf 1237127)) (node (lf 99740291233317385788735498) (lf 127556503011336) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040714415) (lf 1098976173398310960) (lf 16040714415) (lf 16040714415)) (lf 3440993)) (node (node (lf 1269911) (lf 120952655151112) (lf 1269911) (lf 1269911)) (node (lf 1522279351784587282) (lf 8560136003903971360780) (lf 1522279351784587282) (lf 1522279351784587282)) (node (lf 2023667) (lf 8707908135768241799218) (lf 2023667) (lf 2023667)) (lf 10940022812))) (node (node (node (lf 10000375941) (lf 95667175669776) (lf 10000375941) (lf 10000375941)) (node (lf 35737416622097) (lf 107764958855228) (lf 35737416622097) (lf 35737416622097)) (node (lf 942183) (lf 990899680093896724) (lf 942183) (lf 942183)) (node (lf 8658034753) (lf 9003002014245277368400) (lf 8658034753) (lf 8658034753))) (node (node (lf 13892968591) (lf 85768349941788) (lf 13892968591) (lf 13892968591)) (node (lf 139100906021021) (lf 801722100888010760) (lf 139100906021021) (lf 139100906021021)) (node (lf 7315742763) (lf 8117513238520078680100) (lf 7315742763) (lf 7315742763)) (lf 3326259)) (node (node (lf 12550643867) (lf 6442975286) (lf 12550643867) (lf 12550643867)) (node (lf 59928820162573) (lf 1062970465587003400) (lf 59928820162573) (lf 59928820162573)) (node (lf 132507192107217) (lf 945864778902454320) (lf 132507192107217) (lf 132507192107217)) (lf 3457393)) (node (node (lf 6509830161) (lf 1062926485121916940) (lf 6509830161) (lf 6509830161)) (node (lf 1810629) (lf 7748569336651822268428) (lf 1810629) (lf 1810629)) (node (lf 16980599027) (lf 8117504244514963456060) (lf 16980599027) (lf 16980599027)) (lf 548928))) (node (node (node (lf 1140924423) (lf 79171280273424) (lf 1140924423) (lf 1140924423)) (node (lf 1466533) (lf 129755526979692) (lf 1466533) (lf 1466533)) (node (lf 1990819) (lf 8707809040083765051412) (lf 1990819) (lf 1990819)) (lf 3326217)) (node (node (lf 1204243) (lf 11677925422) (lf 1204243) (lf 1204243)) (node (lf 11806492703664705503264) (lf 990882084149297160) (lf 11806492703664705503264) (lf 11806492703664705503264)) (node (lf 68727060930637) (lf 891820489499525158) (lf 68727060930637) (lf 68727060930637)) (lf 3522881)) (node (node (lf 85837127663781805736280076) (lf 1135026961187029068) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1071971074416656526) (lf 6936714439023520940044) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 7852679219) (lf 1062964968028782640) (lf 7852679219) (lf 7852679219)) (lf 3539321)) (node (node (lf 1315106069256880132) (lf 1062954525352886292) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 135254024700054) (lf 882795696850501652) (lf 135254024700054) (lf 135254024700054)) (node (lf 68727329235005) (lf 990900782826750022) (lf 68727329235005) (lf 68727329235005)) (lf 983107))) (node (node (node (lf 11476885643) (lf 442392) (lf 11476885643) (lf 11476885643)) (node (lf 65424633258023) (lf 990906273606893648) (lf 65424633258023) (lf 65424633258023)) (node (lf 16443547845) (lf 990882084149395492) (lf 16443547845) (lf 16443547845)) (lf 3391773)) (node (node (lf 1243008891927830546) (lf 12483231802) (lf 1243008891927830546) (lf 1243008891927830546)) (node (lf 13893165191) (lf 129749620228104) (lf 13893165191) (lf 13893165191)) (node (lf 1957999) (lf 909834888277475370) (lf 1957999) (lf 1957999)) (lf 3162451)) (node (node (lf 8117414157133615939732) (lf 105012756471820) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 53331750395921) (lf 891789696731316236) (lf 53331750395921) (lf 53331750395921)) (node (lf 13724936103172250681444) (lf 1062957276145221682) (lf 13724936103172250681444) (lf 13724936103172250681444)) (lf 13087408144)) (node (node (lf 1908901) (lf 1062939679261450276) (lf 1908901) (lf 1908901)) (node (lf 1810525) (lf 8117333085738890510356) (lf 1810525) (lf 1810525)) (node (lf 139104127525053) (lf 1044950575425060946) (lf 139104127525053) (lf 139104127525053)) (lf 10939727936))))) (node (node (node (node (node (lf 90117) (lf 13087211596) (lf 90117) (lf 90117)) (node (lf 10994736874783047434250) (lf 860290894061338662) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 51133398229021) (lf 107762072027156) (lf 51133398229021) (lf 51133398229021)) (node (lf 9335178535360133824700) (lf 1098999268511744092) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 42333143932939) (lf 14630469656) (lf 42333143932939) (lf 42333143932939)) (node (lf 1531963) (lf 990907373118521426) (lf 1531963) (lf 1531963)) (node (lf 7449944167) (lf 9002812838871671652388) (lf 7449944167) (lf 7449944167)) (lf 3440927)) (node (node (lf 10537312403) (lf 786496) (lf 10537312403) (lf 10537312403)) (node (lf 7047012361) (lf 1098976173398310920) (lf 7047012361) (lf 7047012361)) (node (lf 7449960495) (lf 1062957275608350762) (lf 7449960495) (lf 7449960495)) (lf 3342675)) (node (node (lf 778273) (lf 76972189384712) (lf 778273) (lf 778273)) (node (lf 101553901350691461298487312) (lf 1044912086343614476) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 16980549875) (lf 9002920932959310135346) (lf 16980549875) (lf 16980549875)) (lf 107212048367632))) (node (node (node (lf 1335435) (lf 138551552344184) (lf 1335435) (lf 1335435)) (node (lf 91277957943850287122169894) (lf 13154115632) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 778331) (lf 7305757411287486660628) (lf 778331) (lf 778331)) (node (lf 2056383) (lf 8560280153176907939914) (lf 2056383) (lf 2056383))) (node (node (lf 3154255887) (lf 10469425180) (lf 3154255887) (lf 3154255887)) (node (lf 1548349) (lf 846753699786227720) (lf 1548349) (lf 1548349)) (node (lf 1908841) (lf 8707755005684329529380) (lf 1908841) (lf 1908841)) (lf 3309867)) (node (node (lf 1269787) (lf 138553095848026) (lf 1269787) (lf 1269787)) (node (lf 981897982089117834) (lf 990902974870536200) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 70926084186217) (lf 1062952873400696880) (lf 70926084186217) (lf 70926084186217)) (lf 3162467)) (node (node (lf 1564815) (lf 860278797688422412) (lf 1564815) (lf 1564815)) (node (lf 16309248211) (lf 936856484028481548) (lf 16309248211) (lf 16309248211)) (node (lf 13872528070710259515496) (lf 936856487249707068) (lf 13872528070710259515496) (lf 13872528070710259515496)) (lf 89620667432988))) (node (node (node (lf 882795696851353733) (lf 113259361976336) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 1369155863667154990) (lf 108864805265478) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 1990885) (lf 7748542319452104507412) (lf 1990885) (lf 1990885)) (node (lf 17249042672) (lf 9003002015344788996178) (lf 17249042672) (lf 17249042672))) (node (node (lf 44533509398537) (lf 9298140883638609985564) (lf 44533509398537) (lf 44533509398537)) (node (lf 516155) (lf 945837291111350280) (lf 516155) (lf 516155)) (node (lf 15906726091) (lf 8707854084876131860516) (lf 15906726091) (lf 15906726091)) (lf 3359035)) (node (node (lf 14698111115) (lf 8855419042361449857082) (lf 14698111115) (lf 14698111115)) (node (lf 100949364644900102929432590) (lf 666609713886167052) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 141303419314385) (lf 945866977925742640) (lf 141303419314385) (lf 141303419314385)) (lf 3228021)) (node (node (lf 319523) (lf 81370236190740) (lf 319523) (lf 319523)) (node (lf 2007189) (lf 8117513225325939146764) (lf 2007189) (lf 2007189)) (node (lf 16846315707) (lf 8707809062073997606972) (lf 16846315707) (lf 16846315707)) (lf 13826023502))) (node (node (node (lf 1138699) (lf 981863890047156240) (lf 1138699) (lf 1138699)) (node (lf 16443220147) (lf 990900776048754758) (lf 16443220147) (lf 16443220147)) (node (lf 7047258149) (lf 8707908119275567382548) (lf 7047258149) (lf 7047258149)) (lf 3326221)) (node (node (lf 5570256915) (lf 13825065014) (lf 5570256915) (lf 5570256915)) (node (lf 1614019) (lf 1062940778772611080) (lf 1614019) (lf 1614019)) (node (lf 13429788193594314408012) (lf 1062957275339915302) (lf 13429788193594314408012) (lf 13429788193594314408012)) (lf 3293511)) (node (node (lf 121508719730843) (lf 1135039055815114828) (lf 121508719730843) (lf 121508719730843)) (node (lf 53331750412365) (lf 8117306059743079727116) (lf 53331750412365) (lf 53331750412365)) (node (lf 16443662547) (lf 1062977062656868400) (lf 16443662547) (lf 16443662547)) (lf 3539325)) (node (node (lf 56628540203047) (lf 105014366699556) (lf 56628540203047) (lf 56628540203047)) (node (lf 104576584825608357357895706) (lf 8560027921910960783380) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 114852675792889672121417788) (lf 945866985576218698) (lf 114852675792889672121417788) (lf 114852675792889672121417788)) (lf 13086851126)))) (node (node (node (node (lf 155659) (lf 1080977171206242382) (lf 155659) (lf 155659)) (node (lf 837765199679471754) (lf 945847187588923430) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 68725987057693) (lf 945837291111579668) (lf 68725987057693) (lf 68725987057693)) (node (lf 1007735) (lf 8707773038774536716358) (lf 1007735) (lf 1007735))) (node (node (lf 9887797105876965343236) (lf 16912449560) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 67623924949035) (lf 1098993765584724050) (lf 67623924949035) (lf 67623924949035)) (node (lf 7986798663) (lf 8117414159328276348964) (lf 7986798663) (lf 7986798663)) (lf 3195173)) (node (node (lf 1286293) (lf 13825065036) (lf 1286293) (lf 1286293)) (node (lf 50033081294923) (lf 990895278289027080) (lf 50033081294923) (lf 50033081294923)) (node (lf 16175194343) (lf 8560226092389193351210) (lf 16175194343) (lf 16175194343)) (lf 3178845)) (node (node (lf 516119) (lf 91265840758792) (lf 516119) (lf 516119)) (node (lf 131955422773392) (lf 7748434228663000907788) (lf 131955422773392) (lf 131955422773392)) (node (lf 16980549861) (lf 8117513246216660074546) (lf 16980549861) (lf 16980549861)) (lf 13086670872))) (node (node (node (lf 1089541) (lf 79169937670160) (lf 1089541) (lf 1089541)) (node (lf 131403384971407) (lf 127550328922160) (lf 131403384971407) (lf 131403384971407)) (node (lf 12987084341976450695200) (lf 8117414150532183326740) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 1153058960071049406) (lf 9003074068540780544074) (lf 1153058960071049406) (lf 1153058960071049406))) (node (node (lf 9731956871) (lf 113260167282716) (lf 9731956871) (lf 9731956871)) (node (lf 68723839311901) (lf 990868890009567240) (lf 68723839311901) (lf 68723839311901)) (node (lf 8121032805) (lf 8560199067492894195748) (lf 8121032805) (lf 8121032805)) (lf 3178801)) (node (node (lf 6107127827) (lf 16107110512) (lf 6107127827) (lf 6107127827)) (node (lf 59928820162635) (lf 945870276460675080) (lf 59928820162635) (lf 59928820162635)) (node (lf 62129722499121) (lf 114362363281456) (lf 62129722499121) (lf 62129722499121)) (lf 3178861)) (node (node (lf 2214830097) (lf 107761535541260) (lf 2214830097) (lf 2214830097)) (node (lf 1810643) (lf 1062957273595084812) (lf 1810643) (lf 1810643)) (node (lf 1693423836756607080) (lf 1062957276816310332) (lf 1693423836756607080) (lf 1693423836756607080)) (lf 11678277678))) (node (node (node (lf 4765048839) (lf 9664659472) (lf 4765048839) (lf 4765048839)) (node (lf 11289920813158002606098) (lf 115461875818578) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1990887) (lf 9002920916466635718676) (lf 1990887) (lf 1990887)) (node (lf 3219847) (lf 8707908158857985982556) (lf 3219847) (lf 3219847))) (node (node (lf 114909770817677) (lf 102266258800686) (lf 114909770817677) (lf 114909770817677)) (node (lf 1564847) (lf 1098959680723648520) (lf 1564847) (lf 1564847)) (node (lf 16846250187) (lf 9003074047650059616292) (lf 16846250187) (lf 16846250187)) (lf 3277117)) (node (node (lf 33537051025421) (lf 131948912312384) (lf 33537051025421) (lf 33537051025421)) (node (lf 131405666967751) (lf 7453151215494289850380) (lf 131405666967751) (lf 131405666967751)) (node (lf 1153054011731837136) (lf 945870276460675120) (lf 1153054011731837136) (lf 1153054011731837136)) (lf 3252619)) (node (node (lf 1368227) (lf 909808494965243924) (lf 1368227) (lf 1368227)) (node (lf 1098999269451923604) (lf 8560280119092047478796) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 9298289549712696230074) (lf 9003002003250161090620) (lf 9298289549712696230074) (lf 9298289549712696230074)) (lf 1335392))) (node (node (node (lf 5033517067) (lf 1134986279256850448) (lf 5033517067) (lf 5033517067)) (node (lf 2007229) (lf 990902975072010314) (lf 2007229) (lf 2007229)) (node (lf 15906709733) (lf 882798996459175972) (lf 15906709733) (lf 15906709733)) (lf 3178773)) (node (node (lf 12013723795) (lf 983094) (lf 12013723795) (lf 12013723795)) (node (lf 15369543813) (lf 1062942977795899400) (lf 15369543813) (lf 15369543813)) (node (lf 139104396091621) (lf 107763548422186) (lf 139104396091621) (lf 139104396091621)) (lf 3244363)) (node (node (lf 121508719763613) (lf 113257751511118) (lf 121508719763613) (lf 121508719763613)) (node (lf 62128917192783) (lf 882796795825274892) (lf 62128917192783) (lf 62128917192783)) (node (lf 16846315731) (lf 9002857882564526833714) (lf 16846315731) (lf 16846315731)) (lf 3441023)) (node (node (lf 11745419399) (lf 891802892548751396) (lf 11745419399) (lf 11745419399)) (node (lf 121510733373595) (lf 8117315071340380995604) (lf 121510733373595) (lf 121510733373595)) (node (lf 139105067180221) (lf 1098989372907094090) (lf 139105067180221) (lf 139105067180221)) (lf 13087211574)))) (node (node (node (node (lf 1138821) (lf 119859854639194) (lf 1138821) (lf 1138821)) (node (lf 8633913991695749628042) (lf 1098983323579875366) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 12839492374438441861148) (lf 1098959680723877908) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 974943) (lf 8560280150977884684358) (lf 974943) (lf 974943))) (node (node (lf 86321394720907) (lf 113254932774936) (lf 86321394720907) (lf 86321394720907)) (node (lf 102816351084699) (lf 1098999263142862940) (lf 102816351084699) (lf 102816351084699)) (node (lf 15638257863) (lf 891820489365307428) (lf 15638257863) (lf 15638257863)) (lf 3326245)) (node (node (lf 1677910023) (lf 983116) (lf 1677910023) (lf 1677910023)) (node (lf 99739700883462732043010058) (lf 114362363281416) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16040943791) (lf 9003074050948594499626) (lf 16040943791) (lf 16040943791)) (lf 3318163)) (node (node (lf 1319063) (lf 13154115592) (lf 1319063) (lf 1319063)) (node (lf 1728595) (lf 7674692288364302270476) (lf 1728595) (lf 1728595)) (node (lf 8121147507) (lf 8560280139982768406578) (lf 8121147507) (lf 8121147507)) (lf 119859854393368))) (node (node (node (lf 1409392645) (lf 702640711807500304) (lf 1409392645) (lf 1409392645)) (node (lf 1071961176664260750) (lf 107764085678130) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 876645) (lf 909834886801080340) (lf 876645) (lf 876645)) (node (lf 8658067521) (lf 9002956978249003581520) (lf 8658067521) (lf 8658067521))) (node (node (lf 13892706443) (lf 138548935098396) (lf 13892706443) (lf 13892706443)) (node (lf 1423205656265465884) (lf 738671705165299720) (lf 1423205656265465884) (lf 1423205656265465884)) (node (lf 131957033582820) (lf 8117504231320823922724) (lf 131957033582820) (lf 131957033582820)) (lf 3162419)) (node (node (lf 85232590957988797898440714) (lf 1135002771931267118) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 59928551710733) (lf 990907372917112840) (lf 59928551710733) (lf 59928551710733)) (node (lf 111225898279995991998988336) (lf 129755526299696) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (lf 3342701)) (node (node (lf 4362346521) (lf 945832893937762316) (lf 4362346521) (lf 4362346521)) (node (lf 14832787653) (lf 7748542315054057996300) (lf 14832787653) (lf 14832787653)) (node (lf 8389615707) (lf 7748542341442337062972) (lf 8389615707) (lf 8389615707)) (lf 12483584058))) (node (node (node (lf 13355901063) (lf 79171280175120) (lf 13355901063) (lf 13355901063)) (node (lf 16308920467) (lf 127556503011391) (lf 16308920467) (lf 16308920467)) (node (lf 1925315) (lf 9002947938064399990804) (lf 1925315) (lf 1925315)) (lf 3293443)) (node (node (lf 936836693155233932) (lf 119858445107246) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 11806492703664705601584) (lf 107763145670664) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 1941613) (lf 9002812839971183280166) (lf 1941613) (lf 1941613)) (lf 3440961)) (node (node (lf 51131384569877) (lf 1135039055815114816) (lf 51131384569877) (lf 51131384569877)) (node (lf 131405532717199) (lf 8707529812508821061644) (lf 131405532717199) (lf 131405532717199)) (node (lf 7986913395) (lf 1098992666072973360) (lf 7986913395) (lf 7986913395)) (lf 3449251)) (node (node (lf 160531180961796) (lf 990873288056496148) (lf 160531180961796) (lf 160531180961796)) (node (lf 2023623) (lf 9003074034455920082956) (lf 2023623) (lf 2023623)) (node (lf 70926889558077) (lf 909835989533933638) (lf 70926889558077) (lf 70926889558077)) (lf 16107724912))) (node (node (node (lf 13624254603) (lf 85768349646872) (lf 13624254603) (lf 13624254603)) (node (lf 16443220133) (lf 945870283775557712) (lf 16443220133) (lf 16443220133)) (node (lf 16443613413) (lf 909817289648767012) (lf 16443613413) (lf 16443613413)) (lf 3424537)) (node (node (lf 1220629) (lf 113262180548666) (lf 1220629) (lf 1220629)) (node (lf 5302181895) (lf 115454224236552) (lf 5302181895) (lf 5302181895)) (node (lf 138554573168874) (lf 882808892466626602) (lf 138554573168874) (lf 138554573168874)) (lf 3408207)) (node (node (lf 121508719730829) (lf 1135026961187078234) (lf 121508719730829) (lf 121508719730829)) (node (lf 7583965261) (lf 9002776796880513089548) (lf 7583965261) (lf 7583965261)) (node (lf 2007157) (lf 945863685833375794) (lf 2007157) (lf 2007157)) (lf 13086670883)) (node (node (lf 1368229) (lf 945846088077295652) (lf 1368229) (lf 1368229)) (node (lf 1126020867820241050) (lf 6936741465019331723284) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 141304224653501) (lf 1062963874422947920) (lf 141304224653501) (lf 141304224653501)) (lf 1135014320964337722)))) (node (node (node (node (lf 1138823) (lf 10939727968) (lf 1138823) (lf 1138823)) (node (lf 26941189316623) (lf 1044928579018416170) (lf 26941189316623) (lf 26941189316623)) (node (lf 139103053766813) (lf 8117369114535909539860) (lf 139103053766813) (lf 139103053766813)) (node (lf 2105583) (lf 9002947967751213940810) (lf 2105583) (lf 2105583))) (node (node (lf 85771571798154) (lf 113256140750872) (lf 85771571798154) (lf 85771571798154)) (node (lf 9224227824150620029098) (lf 1099008059235991647) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 16577781959) (lf 990899681167638564) (lf 16577781959) (lf 16577781959)) (lf 3309863)) (node (node (lf 13745439023113) (lf 13825409102) (lf 13745439023113) (lf 13745439023113)) (node (lf 129207314800843) (lf 129755526299656) (lf 129207314800843) (lf 129207314800843)) (node (lf 8855513644349823500462) (lf 107764756480048) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3473761)) (node (node (lf 1269903) (lf 129749620613128) (lf 1269903) (lf 1269903)) (node (lf 12470512453668770955282) (lf 8707709956493916209164) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 2023655) (lf 9003056040948131495986) (lf 2023655) (lf 2023655)) (lf 13087506460))) (node (node (node (lf 11074117765) (lf 9664118800) (lf 11074117765) (lf 11074117765)) (node (lf 62126769446959) (lf 107764756766780) (lf 62126769446959) (lf 62126769446959)) (node (lf 942187) (lf 1044942875622440980) (lf 942187) (lf 942187)) (node (lf 8657969249) (lf 8707908152260916215888) (lf 8657969249) (lf 8657969249))) (node (node (lf 1187857) (lf 1134992876326354972) (lf 1187857) (lf 1187857)) (node (lf 16980091037) (lf 846758097832804360) (lf 16980091037) (lf 16980091037)) (node (lf 7449960491) (lf 8560235096289913225252) (lf 7449960491) (lf 7449960491)) (lf 3359031)) (node (node (lf 14698127515) (lf 138546787221558) (lf 14698127515) (lf 14698127515)) (node (lf 59929625468941) (lf 1098999263142838280) (lf 59929625468941) (lf 59929625468941)) (node (lf 132507192074449) (lf 990900775847247920) (lf 132507192074449) (lf 132507192074449)) (lf 3482023)) (node (node (lf 6510092321) (lf 1098955282677751820) (lf 6510092321) (lf 6510092321)) (node (lf 2007261) (lf 8117504218126684389388) (lf 2007261) (lf 2007261)) (node (lf 16980599019) (lf 8560226102284798001212) (lf 16980599019) (lf 16980599019)) (lf 1597504))) (node (node (node (lf 1677795335) (lf 1080943082922934288) (lf 1677795335) (lf 1677795335)) (node (lf 1466517) (lf 129755526299743) (lf 1466517) (lf 1466517)) (node (lf 8929278100447367282850) (lf 9002956945263654748180) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3178765)) (node (node (lf 1812111379) (lf 138550143057966) (lf 1812111379) (lf 1812111379)) (node (lf 1597507) (lf 1044925280483049480) (lf 1597507) (lf 1597507)) (node (lf 68726792429645) (lf 909834888009039910) (lf 68726792429645) (lf 68726792429645)) (lf 3547567)) (node (node (lf 86322065875085) (lf 131948912312396) (lf 86322065875085) (lf 86322065875085)) (node (lf 1071971074416623758) (lf 882795696313630732) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 7986896979) (lf 1098993765584617520) (lf 7986896979) (lf 7986896979)) (lf 3187075)) (node (node (lf 1315106069256880132) (lf 1062930883168428052) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 1794139) (lf 7453223277486374420500) (lf 1794139) (lf 1794139)) (node (lf 68726792364093) (lf 1044943978355294278) (lf 68726792364093) (lf 68726792364093)) (lf 1597560))) (node (node (node (lf 13624369291) (lf 12482723864) (lf 13624369291) (lf 13624369291)) (node (lf 11437260579116744491030) (lf 1062963874087403600) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 16443547813) (lf 1062939679261065252) (lf 16443547813) (lf 16443547813)) (lf 3490077)) (node (node (lf 1243006692703223812) (lf 138550948364346) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 15503777927) (lf 134148203610120) (lf 15503777927) (lf 15503777927)) (node (lf 7584211051) (lf 936856486041747498) (lf 7584211051) (lf 7584211051)) (lf 3195219)) (node (node (lf 8117414157133615939724) (lf 105014501302310) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 7584096337) (lf 909804095509233676) (lf 7584096337) (lf 7584096337)) (node (lf 1675407239156768882) (lf 1098986073164251186) (lf 1675407239156768882) (lf 1675407239156768882)) (lf 107212047826960)) (node (node (lf 15570616484) (lf 1098968476817285156) (lf 15570616484) (lf 15570616484)) (node (lf 53332555817037) (lf 8560054943508725055508) (lf 53332555817037) (lf 53332555817037)) (node (lf 9445872513900345131228) (lf 1062964973934575698) (lf 9445872513900345131228) (lf 9445872513900345131228)) (lf 113262784528460))))) (node (node (node (node (node (lf 155653) (lf 138551552344140) (lf 155653) (lf 155653)) (node (lf 10994736881380117200906) (lf 107764958674982) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 68725718605853) (lf 891794094777827348) (lf 68725718605853) (lf 68725718605853)) (node (lf 9445872510601273245884) (lf 1062977068562481256) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 42333143965709) (lf 786456) (lf 42333143965709) (lf 42333143965709)) (node (lf 33539064487979) (lf 1044950569250971730) (lf 33539064487979) (lf 33539064487979)) (node (lf 7986815079) (lf 882808892063973412) (lf 7986815079) (lf 7986815079)) (lf 3490079)) (node (node (lf 1220755) (lf 16107044928) (lf 1220755) (lf 1220755)) (node (lf 7047094281) (lf 107764756480008) (lf 7047094281) (lf 7047094281)) (node (lf 7449927727) (lf 1098986072627380266) (lf 7449927727) (lf 7449927727)) (lf 3359067)) (node (node (lf 221207) (lf 81368088477704) (lf 221207) (lf 221207)) (node (lf 132505178595473) (lf 1062926485121531916) (lf 132505178595473) (lf 132505178595473)) (node (lf 16980549875) (lf 7748569357542543196210) (lf 16980549875) (lf 16980549875)) (lf 107212852920344))) (node (node (node (lf 1597579) (lf 702640708586242064) (lf 1597579) (lf 1597579)) (node (lf 91277957943849737030778894) (lf 114355585286192) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 778319) (lf 7453331363877431509012) (lf 778319) (lf 778319)) (node (lf 2023663) (lf 9003002010946742485066) (lf 2023663) (lf 2023663))) (node (node (lf 5301739535) (lf 102265050841116) (lf 5301739535) (lf 5301739535)) (node (lf 35738222026781) (lf 107761534861320) (lf 35738222026781) (lf 35738222026781)) (node (lf 66528037642343) (lf 7674755351953225105444) (lf 66528037642343) (lf 66528037642343)) (lf 3326251)) (node (node (lf 1946378259) (lf 16107044960) (lf 1946378259) (lf 1946378259)) (node (lf 1053955576127045770) (lf 1044946171204288520) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 62129722695761) (lf 1098981670956531760) (lf 62129722695761) (lf 62129722695761)) (lf 3260771)) (node (node (lf 855771900466610318) (lf 765688908842614796) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 14698569875) (lf 945863683283238924) (lf 14698569875) (lf 14698569875)) (node (lf 1693423836756623476) (lf 945863686504464444) (lf 1693423836756623476) (lf 1693423836756623476)) (lf 107212853477404))) (node (node (node (lf 1006706695) (lf 119856431841296) (lf 1006706695) (lf 1006706695)) (node (lf 1369155862660497424) (lf 111063829307466) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 1876163) (lf 8117477200926966628372) (lf 1876163) (lf 1876163)) (node (lf 3162371) (lf 8707908153360427843666) (lf 3162371) (lf 3162371))) (node (node (lf 82209907356971112272592904) (lf 1134992876326617116) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 516151) (lf 990873288056143880) (lf 516151) (lf 516151)) (node (lf 15906726059) (lf 9003001990056021557284) (lf 15906726059) (lf 15906726059)) (lf 3391803)) (node (node (lf 14698373275) (lf 1135009369001033786) (lf 14698373275) (lf 14698373275)) (node (lf 114912858300615) (lf 6567707499954620760076) (lf 114912858300615) (lf 114912858300615)) (node (lf 9445818464107210014928) (lf 990902974870536240) (lf 9445818464107210014928) (lf 9445818464107210014928)) (lf 3277173)) (node (node (lf 352291) (lf 107764958527508) (lf 352291) (lf 352291)) (node (lf 16443482309) (lf 8560235083095773691916) (lf 16443482309) (lf 16443482309)) (node (lf 16846250203) (lf 9002956967253887303740) (lf 16846250203) (lf 16846250203)) (lf 14631067738))) (node (node (node (lf 2885787659) (lf 9298140877041540218896) (lf 2885787659) (lf 2885787659)) (node (lf 16443138197) (lf 1098987168514957382) (lf 16443138197) (lf 16443138197)) (node (lf 7852630117) (lf 9003056024455457079316) (lf 7852630117) (lf 7852630117)) (lf 3440913)) (node (node (lf 5570453523) (lf 14630469686) (lf 5570453523) (lf 5570453523)) (node (lf 1630403) (lf 107763548373000) (lf 1630403) (lf 1630403)) (node (lf 13429788191944845590604) (lf 1098986072358944806) (lf 13429788191944845590604) (lf 13429788191944845590604)) (lf 3342663)) (node (node (lf 121506840682645) (lf 138546787582028) (lf 121506840682645) (lf 121506840682645)) (node (lf 6510223439) (lf 8560027917512914272268) (lf 6510223439) (lf 6510223439)) (node (lf 16443662515) (lf 1099005860212703280) (lf 16443662515) (lf 16443662515)) (lf 3359103)) (node (node (lf 10846928735012479320070) (lf 90166329212964) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 104576584825607806998102042) (lf 8707601874500905631764) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 114852675792886373586534460) (lf 990902981850005578) (lf 114852675792886373586534460) (lf 114852675792886373586534460)) (lf 113262784528438)))) (node (node (node (node (lf 548875) (lf 113262784872526) (lf 548875) (lf 548875)) (node (lf 1053944579064422562) (lf 990896932522786854) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 68725718491165) (lf 990873288056373268) (lf 68725718491165) (lf 68725718491165)) (node (lf 1007727) (lf 7748569368537659473990) (lf 1007727) (lf 1007727))) (node (node (lf 9887797112474236461066) (lf 102258876825624) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 94905178124558541550665754) (lf 1044956066809110620) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6912794663) (lf 8560136017098110894116) (lf 6912794663) (lf 6912794663)) (lf 3227941)) (node (node (lf 1220741) (lf 14630469708) (lf 1220741) (lf 1220741)) (node (lf 43435877294091) (lf 1044938474622779400) (lf 43435877294091) (lf 43435877294091)) (node (lf 16175194319) (lf 8560280135584721895466) (lf 16175194319) (lf 16175194319)) (lf 3244381)) (node (node (lf 778263) (lf 93464864047112) (lf 778263) (lf 778263)) (node (lf 131955422773392) (lf 8117369110137863028748) (lf 131955422773392) (lf 131955422773392)) (node (lf 2072821) (lf 8560235103986494619698) (lf 2072821) (lf 2072821)) (lf 10939269144))) (node (node (node (lf 872488965) (lf 79171279847440) (lf 872488965) (lf 872488965)) (node (lf 131403384938639) (lf 134153237332016) (lf 131403384938639) (lf 131403384938639)) (node (lf 106390194929471084095471648) (lf 8560136008302017871892) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 2105473) (lf 8117513262709334491216) (lf 2105473) (lf 2105473))) (node (node (lf 11745239183) (lf 10469769244) (lf 11745239183) (lf 11745239183)) (node (lf 1423172670715281436) (lf 1044912086343319560) (lf 1423172670715281436) (lf 1423172670715281436)) (node (lf 8121098345) (lf 8707773020082839044132) (lf 8121098345) (lf 8121098345)) (lf 3211569)) (node (node (lf 3959644171) (lf 138554572243056) (lf 3959644171) (lf 3959644171)) (node (lf 44535388921869) (lf 990906273405468680) (lf 44535388921869) (lf 44535388921869)) (node (lf 70926084153393) (lf 115461874925616) (lf 70926084153393) (lf 70926084153393)) (lf 3244397)) (node (node (lf 4362346525) (lf 891789698409218060) (lf 4362346525) (lf 4362346525)) (node (lf 1728709) (lf 1098986070614114316) (lf 1728709) (lf 1728709)) (node (lf 2056315) (lf 1098986073835339836) (lf 2056315) (lf 2056315)) (lf 13087653934))) (node (node (node (lf 11208351879) (lf 138548129792016) (lf 11208351879) (lf 11208351879)) (node (lf 11289920815357025861650) (lf 115461875032146) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1892547) (lf 7748569341049868779540) (lf 1892547) (lf 1892547)) (node (lf 3227907) (lf 9003056064037875679324) (lf 3227907) (lf 3227907))) (node (node (lf 87970662170764) (lf 11677466670) (lf 87970662170764) (lf 87970662170764)) (node (lf 35738221944865) (lf 747687700647411720) (lf 35738221944865) (lf 35738221944865)) (node (lf 16846250155) (lf 882798996593393702) (lf 16846250155) (lf 16846250155)) (lf 3350935)) (node (node (lf 33537319477261) (lf 8053850176) (lf 33537319477261) (lf 33537319477261)) (node (lf 114912858267791) (lf 7674512144379207122956) (lf 114912858267791) (lf 114912858267791)) (node (lf 1153054011731804368) (lf 990906273405468720) (lf 1153054011731804368) (lf 1153054011731804368)) (lf 3375481)) (node (node (lf 1400995) (lf 936853735786283028) (lf 1400995) (lf 1400995)) (node (lf 1728711) (lf 9003001976861882023948) (lf 1728711) (lf 1728711)) (node (lf 2072701) (lf 8707908141265799938108) (lf 2072701) (lf 2072701)) (lf 786499))) (node (node (node (lf 9597722763) (lf 10469212184) (lf 9597722763) (lf 9597722763)) (node (lf 1351829) (lf 1044946171204460618) (lf 1351829) (lf 1351829)) (node (lf 16443580645) (lf 8707628904894762926116) (lf 16443580645) (lf 16443580645)) (lf 3277077)) (node (node (lf 12013756563) (lf 16912449590) (lf 12013756563) (lf 12013756563)) (node (lf 125357547602052) (lf 103358119936008) (lf 125357547602052) (lf 125357547602052)) (node (lf 1135039063399416036) (lf 936842186350526506) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3260747)) (node (node (lf 103914386137229) (lf 1135020364117311566) (lf 103914386137229) (lf 103914386137229)) (node (lf 53331750412305) (lf 8117315066942334484492) (lf 53331750412305) (lf 53331750412305)) (node (lf 16846315699) (lf 891820490304831538) (lf 16846315699) (lf 16846315699)) (lf 3506559)) (node (node (lf 15503581351) (lf 909817291058266148) (lf 15503581351) (lf 15503581351)) (node (lf 138003407855819) (lf 9002758786880050085908) (lf 138003407855819) (lf 138003407855819)) (node (lf 139105067049149) (lf 945870284111102032) (lf 139105067049149) (lf 139105067049149)) (lf 138551552344118)))) (node (node (node (node (lf 1204357) (lf 1135026965952036954) (lf 1204357) (lf 1204357)) (node (lf 1433647) (lf 107764958707754) (lf 1433647) (lf 1433647)) (node (lf 12839492374438441746460) (lf 882803393432010772) (lf 12839492374438441746460) (lf 12839492374438441746460)) (node (lf 115457138689183988937637950) (lf 8707908146763358076998) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 86321394720901) (lf 119852807847960) (lf 86321394720901) (lf 86321394720901)) (node (lf 138001260109995) (lf 1062977062656868447) (lf 138001260109995) (lf 138001260109995)) (node (lf 15638257831) (lf 909834887874822180) (lf 15638257831) (lf 15638257831)) (lf 3162407)) (node (node (lf 3691192343) (lf 16912449612) (lf 3691192343) (lf 3691192343)) (node (lf 99740291179273090748661770) (lf 115461874925576) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16040911055) (lf 107764085309488) (lf 16040911055) (lf 16040911055)) (lf 3375457)) (node (node (lf 1319055) (lf 111057050353672) (lf 1319055) (lf 1319055)) (node (lf 1522279352254488642) (lf 7748479264659274694668) (lf 1522279352254488642) (lf 1522279352254488642)) (node (lf 8121147495) (lf 8707854092572713254962) (lf 8121147495) (lf 8121147495)) (lf 10939531288))) (node (node (node (lf 2483134469) (lf 702640713149677584) (lf 2483134469) (lf 2483134469)) (node (lf 1071961176664227982) (lf 936846585403932722) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 942181) (lf 936856484565352468) (lf 942181) (lf 942181)) (node (lf 8658034801) (lf 8560280156475442823248) (lf 8658034801) (lf 8658034801))) (node (node (lf 11745222791) (lf 837755299040804892) (lf 11745222791) (lf 11745222791)) (node (lf 12685107357) (lf 765693303332175880) (lf 12685107357) (lf 12685107357)) (node (lf 1925227) (lf 8707800041680603316260) (lf 1925227) (lf 1925227)) (lf 3195187)) (node (node (lf 10537361555) (lf 102258876825654) (lf 10537361555) (lf 10537361555)) (node (lf 59929625501773) (lf 1062964968028782600) (lf 59929625501773) (lf 59929625501773)) (node (lf 111225898279995991730552880) (lf 134153572876336) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (lf 3285391)) (node (node (lf 6509830169) (lf 990868890211549196) (lf 6509830169) (lf 6509830169)) (node (lf 16443482323) (lf 8560199054298754662412) (lf 16443482323) (lf 16443482323)) (node (lf 8389615675) (lf 9002920938456868274236) (lf 8389615675) (lf 8389615675)) (lf 13087752250))) (node (node (node (lf 13356032135) (lf 927820693310636048) (lf 13356032135) (lf 13356032135)) (node (lf 1089973376418857106) (lf 127556503724136) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1925283) (lf 8117513229723985657876) (lf 1925283) (lf 1925283)) (lf 3211529)) (node (node (lf 114359947894926) (lf 11677728814) (lf 114359947894926) (lf 114359947894926)) (node (lf 11806492703664705601568) (lf 909817289648668680) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 62129722712141) (lf 882808892198191142) (lf 62129722712141) (lf 62129722712141)) (lf 3473729)) (node (node (lf 51131384569869) (lf 113256140750924) (lf 51131384569869) (lf 51131384569869)) (node (lf 1071971074416656582) (lf 9002677717688710758412) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 8255348851) (lf 990907372917112880) (lf 8255348851) (lf 8255348851)) (lf 3473785)) (node (node (lf 160535408844834) (lf 990873288258060308) (lf 160535408844834) (lf 160535408844834)) (node (lf 1630359) (lf 738671705970737172) (lf 1630359) (lf 1630359)) (node (lf 68727329366109) (lf 936857587298205766) (lf 68727329366109) (lf 68727329366109)) (lf 983075))) (node (node (node (lf 11476787339) (lf 1134992876326060056) (lf 11476787339) (lf 11476787339)) (node (lf 1098981675118133396) (lf 945870277333106768) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 15906676933) (lf 936838887815643172) (lf 15906676933) (lf 15906676933)) (lf 3490073)) (node (node (lf 15944596496403) (lf 12483035194) (lf 15944596496403) (lf 15944596496403)) (node (lf 12027736546106338197510) (lf 120952453464072) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 138554371817700) (lf 8117414162626811232298) (lf 138554371817700) (lf 138554371817700)) (lf 3490127)) (node (node (lf 6936696433977169445004) (lf 131949449314400) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 5436448785) (lf 846753699786522636) (lf 5436448785) (lf 5436448785)) (node (lf 68727597867123) (lf 990899682107162674) (lf 68727597867123) (lf 68727597867123)) (lf 13087211555)) (node (node (lf 15637733541) (lf 990882084351082532) (lf 15637733541) (lf 15637733541)) (node (lf 1126020867820175514) (lf 882798995385434132) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 141304224522429) (lf 1098992671441977424) (lf 141304224522429) (lf 141304224522429)) (lf 10939531328)))) (node (node (node (node (lf 1204359) (lf 138549404860512) (lf 1204359) (lf 1204359)) (node (lf 61026184060967) (lf 1098971775352168490) (lf 61026184060967) (lf 61026184060967)) (node (lf 16980353181) (lf 8560090972305744085012) (lf 16980353181) (lf 16980353181)) (node (lf 2105535) (lf 8117513259410799607882) (lf 2105535) (lf 2105535))) (node (node (lf 85771370446980) (lf 119853210615832) (lf 85771370446980) (lf 85771370446980)) (node (lf 9224227824150620029082) (lf 666609712007053320) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 16577781927) (lf 1044942876696182820) (lf 16577781927) (lf 16577781927)) (lf 3162411)) (node (node (lf 18143619751945) (lf 138552290541646) (lf 18143619751945) (lf 18143619751945)) (node (lf 120410416439435) (lf 134153572876296) (lf 120410416439435) (lf 120410416439435)) (node (lf 1974385) (lf 936852081955274800) (lf 1974385) (lf 1974385)) (lf 3490145)) (node (node (lf 1564827) (lf 134148203995144) (lf 1564827) (lf 1564827)) (node (lf 1794259) (lf 9002857861673805905932) (lf 1794259) (lf 1794259)) (node (lf 66528440393833) (lf 9003074055346641010738) (lf 66528440393833) (lf 66528440393833)) (lf 107212853133340))) (node (node (node (lf 13221601413) (lf 102264245534736) (lf 13221601413) (lf 13221601413)) (node (lf 62125695688721) (lf 936852082962071612) (lf 62125695688721) (lf 62125695688721)) (node (lf 106994141370981130044981282) (lf 1062957274131955732) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8657969217) (lf 9003074071839315427408) (lf 8657969217) (lf 8657969217))) (node (node (lf 26939175837705) (lf 85768350040092) (lf 26939175837705) (lf 26939175837705)) (node (lf 138551150198940) (lf 107762071797768) (lf 138551150198940) (lf 138551150198940)) (node (lf 7181262891) (lf 8707809048879858073636) (lf 7181262891) (lf 7181262891)) (lf 3424567)) (node (node (lf 12550627475) (lf 119853210615862) (lf 12550627475) (lf 12550627475)) (node (lf 1695823) (lf 1062977062656868360) (lf 1695823) (lf 1695823)) (node (lf 141303419347177) (lf 1062958370958917680) (lf 141303419347177) (lf 141303419347177)) (lf 3506545)) (node (node (lf 10805813393) (lf 738671709124853780) (lf 10805813393) (lf 10805813393)) (node (lf 1810581) (lf 8560226075896518934540) (lf 1810581) (lf 1810581)) (node (lf 16980599003) (lf 8707800054874742849596) (lf 16980599003) (lf 16980599003)) (lf 1335372))) (node (node (node (lf 1677795333) (lf 79172890886160) (lf 1677795333) (lf 1677795333)) (node (lf 2007219) (lf 134153573490804) (lf 2007219) (lf 2007219)) (node (lf 1876069) (lf 8560280123490093989908) (lf 1876069) (lf 1876069)) (lf 3244301)) (node (node (lf 3422724115) (lf 12482723894) (lf 3422724115) (lf 3422724115)) (node (lf 581699) (lf 1062939679260966920) (lf 581699) (lf 581699)) (node (lf 110016824881924623630630988) (lf 936856485773312038) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (lf 3162439)) (node (node (lf 121506572230805) (lf 8053850188) (lf 121506572230805) (lf 121506572230805)) (node (lf 1071970524325265550) (lf 7453223273088327909388) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 7718199347) (lf 1044956066809086000) (lf 7718199347) (lf 7718199347)) (lf 3219847)) (node (node (lf 1351813) (lf 1098983322371915796) (lf 1351813) (lf 1351813)) (node (lf 51133398278219) (lf 7674584206371291693076) (lf 51133398278219) (lf 51133398278219)) (node (lf 114852675792889672658419804) (lf 1062958376864809030) (lf 114852675792889672658419804) (lf 114852675792889672658419804)) (lf 16912769148))) (node (node (node (lf 13624500363) (lf 524312) (lf 13624500363) (lf 13624500363)) (node (lf 11437512784544503578662) (lf 1062963868517261392) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 15369543845) (lf 1098968476816900132) (lf 15369543845) (lf 15369543845)) (lf 3522845)) (node (node (lf 1243008891726479364) (lf 622656) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 1035941177349128326) (lf 107764085309448) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7584211047) (lf 945863685296504874) (lf 7584211047) (lf 7584211047)) (lf 3227987)) (node (node (lf 8117414155484147122316) (lf 13154902111) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 6510223377) (lf 936825693676109836) (lf 6510223377) (lf 6510223377)) (node (lf 1675405039932162148) (lf 8117459203021131530290) (lf 1675405039932162148) (lf 1675405039932162148)) (lf 927831143100301328)) (node (node (lf 1400875) (lf 860280998456541222) (lf 1400875) (lf 1400875)) (node (lf 68725987057755) (lf 9002776801278559600660) (lf 68725987057755) (lf 68725987057755)) (node (lf 9445872513900345131196) (lf 1098993770953605202) (lf 9445872513900345131196) (lf 9445872513900345131196)) (lf 119859854393420))))) (node (node (node (node (node (lf 90119) (lf 113260637192270) (lf 90119) (lf 90119)) (node (lf 102816082649227) (lf 107763280371750) (lf 102816082649227) (lf 102816082649227)) (node (lf 68725987057741) (lf 909808493555744788) (lf 68725987057741) (lf 68725987057741)) (node (lf 1056887) (lf 1099005865581510760) (lf 1056887) (lf 1056887))) (node (node (lf 9887580933094851559428) (lf 16107044888) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 67624059232307) (lf 1062964968028889170) (lf 67624059232307) (lf 67624059232307)) (node (lf 7047274567) (lf 7453331372673524531236) (lf 7047274567) (lf 7047274567)) (lf 3522847)) (node (node (lf 10537312389) (lf 983104) (lf 10537312389) (lf 10537312389)) (node (lf 180326886932550) (lf 891816085010481160) (lf 180326886932550) (lf 180326886932550)) (node (lf 7449731119) (lf 8707755008982864412714) (lf 7449731119) (lf 7449731119)) (lf 3391835)) (node (node (lf 221199) (lf 81370235961352) (lf 221199) (lf 221199)) (node (lf 16107839694) (lf 1098955282677366796) (lf 16107839694) (lf 16107839694)) (node (lf 2007283) (lf 8117504239017405317170) (lf 2007283) (lf 2007283)) (lf 1335320))) (node (node (node (lf 1597587) (lf 9663873040) (lf 1597587) (lf 1597587)) (node (lf 96218744414351) (lf 115461539381296) (lf 96218744414351) (lf 96218744414351)) (node (lf 12987084341976450695248) (lf 7674692292762348781588) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 2023615) (lf 8707908148962381332554) (lf 2023615) (lf 2023615))) (node (node (lf 5301985295) (lf 10469507100) (lf 5301985295) (lf 5301985295)) (node (lf 68723839311931) (lf 936825693675814920) (lf 68723839311931) (lf 68723839311931)) (node (lf 7584161895) (lf 7748542328248197529636) (lf 7584161895) (lf 7584161895)) (lf 3359023)) (node (node (lf 3959660571) (lf 983136) (lf 3959660571) (lf 3959660571)) (node (lf 1053962173196812426) (lf 1062960569982205960) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 62129722695729) (lf 108864805060656) (lf 62129722695729) (lf 62129722695729)) (lf 3309923)) (node (node (lf 1318945) (lf 107761535279116) (lf 1318945) (lf 1318945)) (node (lf 16309182611) (lf 990899679557025804) (lf 16309182611) (lf 16309182611)) (node (lf 1693419988264583272) (lf 990899682778251324) (lf 1693419988264583272) (lf 1693419988264583272)) (lf 107212853674012))) (node (node (node (lf 2617319431) (lf 9664462864) (lf 2617319431) (lf 2617319431)) (node (lf 1369155863667154960) (lf 111063828521034) (lf 1369155863667154960) (lf 1369155863667154960)) (node (lf 1876131) (lf 8560199058696801173524) (lf 1876131) (lf 1876131)) (node (lf 3187075) (lf 9003056058540317540434) (lf 3187075) (lf 3187075))) (node (node (lf 82209907429036952849072136) (lf 1080949680529866780) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 516143) (lf 1044916484389896200) (lf 516143) (lf 516143)) (node (lf 16040943819) (lf 8707908128071660404772) (lf 16040943819) (lf 16040943819)) (lf 3178813)) (node (node (lf 1286173) (lf 138546787221568) (lf 1286173) (lf 1286173)) (node (lf 131405666967755) (lf 6936642381429482881036) (lf 131405666967755) (lf 131405666967755)) (node (lf 1153054011731837160) (lf 1062960569982206000) (lf 1153054011731837160) (lf 1153054011731837160)) (lf 3309941)) (node (node (lf 417827) (lf 107762072412180) (lf 417827) (lf 417827)) (node (lf 14832672917) (lf 8707809035685718540300) (lf 14832672917) (lf 14832672917)) (node (lf 16846250171) (lf 8560280145480326545468) (lf 16846250171) (lf 16846250171)) (lf 14631329882))) (node (node (node (lf 5033271307) (lf 1080943082923098128) (lf 5033271307) (lf 5033271307)) (node (lf 1548453) (lf 936859779543466058) (lf 1548453) (lf 1548453)) (node (lf 7315693605) (lf 9003074038853966594068) (lf 7315693605) (lf 7315693605)) (lf 3457297)) (node (node (lf 10134659219) (lf 786486) (lf 10134659219) (lf 10134659219)) (node (lf 1663171) (lf 936842186350477320) (lf 1663171) (lf 1663171)) (node (lf 13429788193594314358860) (lf 7748569350945473429542) (lf 13429788193594314358860) (lf 13429788193594314358860)) (lf 3424585)) (node (node (lf 103914654638221) (lf 981897974907617358) (lf 103914654638221) (lf 103914654638221)) (node (lf 7583965263) (lf 8707601870102859120652) (lf 7583965263) (lf 7583965263)) (node (lf 16577880275) (lf 1099008059235991600) (lf 16577880275) (lf 16577880275)) (lf 3383707)) (node (node (lf 10847144907794593103878) (lf 107764958658596) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 121510733439179) (lf 9002749779680795328532) (lf 121510733439179) (lf 121510733439179)) (node (lf 139105067245805) (lf 1044946177378549834) (lf 139105067245805) (lf 139105067245805)) (lf 119859854393398)))) (node (node (node (node (lf 77978150488493595035746308) (lf 119857706958938) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1053937981793255562) (lf 1044940128051331110) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 12839492374438441861196) (lf 1044916484390125588) (lf 12839492374438441861196) (lf 12839492374438441861196)) (node (lf 1007711) (lf 8707800060372300988486) (lf 1007711) (lf 1007711))) (node (node (lf 9887797112474035109892) (lf 6442975256) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 103916399648939) (lf 1062970465587028060) (lf 103916399648939) (lf 103916399648939)) (node (lf 16040927463) (lf 8707709969688055742500) (lf 16040927463) (lf 16040927463)) (lf 3260709)) (node (node (lf 1237015) (lf 786508) (lf 1237015) (lf 1237015)) (node (lf 58829979623499) (lf 108864805060616) (lf 58829979623499) (lf 58829979623499)) (node (lf 16175194287) (lf 8707908131370195288106) (lf 16175194287) (lf 16175194287)) (lf 3277149)) (node (node (lf 86441664369572614215221262) (lf 6375735304) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 131955422773392) (lf 9002812825677532119052) (lf 131955422773392) (lf 131955422773392)) (node (lf 2007269) (lf 8707809056576439468082) (lf 2007269) (lf 2007269)) (lf 10939367448))) (node (node (node (lf 1409359877) (lf 85771570872336) (lf 1409359877) (lf 1409359877)) (node (lf 855780147877691534) (lf 134148203995184) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 12987084341976450596896) (lf 8707709960891962720276) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 8658067577) (lf 8560235120479169036368) (lf 8658067577) (lf 8658067577))) (node (node (lf 13892722831) (lf 131951865233436) (lf 13892722831) (lf 13892722831)) (node (lf 1423205656265465914) (lf 1062926485121237000) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 16175145191) (lf 9002920925262728740900) (lf 16175145191) (lf 16175145191)) (lf 3244337)) (node (node (lf 6107127819) (lf 16912449656) (lf 6107127819) (lf 6107127819)) (node (lf 59929625469003) (lf 1044949469739221000) (lf 59929625469003) (lf 59929625469003)) (node (lf 62129454063665) (lf 120959433146416) (lf 62129454063665) (lf 62129454063665)) (lf 3260781)) (node (node (lf 6509830173) (lf 909804096918732812) (lf 6509830173) (lf 6509830173)) (node (lf 2007251) (lf 9002902897670079692812) (lf 2007251) (lf 2007251)) (node (lf 8389615731) (lf 7674737350748855124028) (lf 8389615731) (lf 8389615731)) (lf 1335350))) (node (node (node (lf 13355835527) (lf 79171280093200) (lf 13355835527) (lf 13355835527)) (node (lf 12550824083) (lf 120959433957468) (lf 12550824083) (lf 12550824083)) (node (lf 1892515) (lf 8117504222524730900500) (lf 1892515) (lf 1892515)) (node (lf 3260675) (lf 9003074078436385194076) (lf 3260675) (lf 3260675))) (node (node (lf 936836693155233932) (lf 11677564974) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 70922862567473) (lf 90163174998024) (lf 70922862567473) (lf 70922862567473)) (node (lf 15772246187) (lf 936839987327270950) (lf 15772246187) (lf 15772246187)) (lf 3375425)) (node (node (lf 33537050976269) (lf 138546787385408) (lf 33537050976269) (lf 33537050976269)) (node (lf 131405532717255) (lf 8117234002149041668108) (lf 131405532717255) (lf 131405532717255)) (node (lf 1153054011597586640) (lf 1044949469739221040) (lf 1153054011597586640) (lf 1153054011597586640)) (lf 3408249)) (node (node (lf 1466531) (lf 936830092729516052) (lf 1466531) (lf 1466531)) (node (lf 2023635) (lf 8707908114877520871436) (lf 2023635) (lf 2023635)) (node (lf 68727732084797) (lf 9003056046445689634876) (lf 68727732084797) (lf 68727732084797)) (lf 1597536))) (node (node (node (lf 10403029131) (lf 85766202163224) (lf 10403029131) (lf 10403029131)) (node (lf 2007205) (lf 1098989367538212938) (lf 2007205) (lf 2007205)) (node (lf 15638241477) (lf 107763145768996) (lf 15638241477) (lf 15638241477)) (lf 3293461)) (node (node (lf 14161436819) (lf 12482773050) (lf 14161436819) (lf 14161436819)) (node (lf 1630279) (lf 13153730568) (lf 1630279) (lf 1630279)) (node (lf 1135039063399416036) (lf 882803394908405802) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3342667)) (node (node (lf 121506572181645) (lf 1080983764853325914) (lf 121506572181645) (lf 121506572181645)) (node (lf 62127843434513) (lf 9002758782482003574796) (lf 62127843434513) (lf 62127843434513)) (node (lf 16309182643) (lf 909834888814346290) (lf 16309182643) (lf 16309182643)) (lf 3539327)) (node (node (lf 15503515783) (lf 936853736860024868) (lf 15503515783) (lf 15503515783)) (node (lf 1126020867820241098) (lf 765693303735009300) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 141304224719085) (lf 990906280384888912) (lf 141304224719085) (lf 141304224719085)) (lf 102265520914490)))) (node (node (node (node (lf 1335429) (lf 131948912312355) (lf 1335429) (lf 1335429)) (node (lf 26941189349415) (lf 107763548807210) (lf 26941189349415) (lf 26941189349415)) (node (lf 16980353243) (lf 7453286327881157722132) (lf 16980353243) (lf 16980353243)) (node (lf 2105595) (lf 9003074066341757288518) (lf 2105595) (lf 2105595))) (node (node (lf 702640716170477700) (lf 6443073560) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 138001260109979) (lf 1099005860212703327) (lf 138001260109979) (lf 138001260109979)) (node (lf 16040911047) (lf 936856485639094308) (lf 16040911047) (lf 16040911047)) (lf 3211559)) (node (node (lf 1237139) (lf 13825212494) (lf 1237139) (lf 1237139)) (node (lf 99740291233316286277107722) (lf 120959433146376) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16040911023) (lf 936846584397054000) (lf 16040911023) (lf 16040911023)) (lf 3408225)) (node (node (lf 1564833) (lf 115455096930312) (lf 1564833) (lf 1564833)) (node (lf 1522266157645053970) (lf 8117414146134136815628) (lf 1522266157645053970) (lf 1522266157645053970)) (node (lf 8121147447) (lf 9003001997752602951730) (lf 8121147447) (lf 8121147447)) (lf 138551552344088))) (node (node (node (lf 2483200005) (lf 9297861653864642740240) (lf 2483200005) (lf 2483200005)) (node (lf 8781505959233624260750) (lf 1098983324385181746) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 876647) (lf 945863683820109844) (lf 876647) (lf 876647)) (node (lf 8658034785) (lf 8707854109065387671632) (lf 8658034785) (lf 8658034785))) (node (node (lf 13892706439) (lf 85767007764508) (lf 13892706439) (lf 13892706439)) (node (lf 16980091067) (lf 81367081844744) (lf 16980091067) (lf 16980091067)) (node (lf 7315742795) (lf 9002947946860493013028) (lf 7315742795) (lf 7315742795)) (lf 3227955)) (node (node (lf 10537361547) (lf 981886979388424246) (lf 10537361547) (lf 10537361547)) (node (lf 51132727140365) (lf 1044956066809085960) (lf 51132727140365) (lf 51132727140365)) (node (lf 132507192107241) (lf 936857579513495600) (lf 132507192107241) (lf 132507192107241)) (lf 3441009)) (node (node (lf 4362346513) (lf 1044912086343999500) (lf 4362346513) (lf 4362346513)) (node (lf 14161584277) (lf 9002920912068589207564) (lf 14161584277) (lf 14161584277)) (node (lf 8255135803) (lf 7748569363040101335100) (lf 8255135803) (lf 8255135803)) (lf 1335360))) (node (node (node (lf 891803995751956615) (lf 981863889644388368) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 1548467) (lf 127556503011423) (lf 1548467) (lf 1548467)) (node (lf 1990851) (lf 8560235087493820203028) (lf 1990851) (lf 1990851)) (lf 3293449)) (node (node (lf 114359947894924) (lf 131953073193006) (lf 114359947894924) (lf 114359947894924)) (node (lf 96718788228421268288176160) (lf 936838887815544840) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 68726792478797) (lf 8117414160427787976742) (lf 68726792478797) (lf 68726792478797)) (lf 3506497)) (node (node (lf 85837127663781805736280084) (lf 119853210615884) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 936862535504150670) (lf 738667307924226060) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 7852679251) (lf 1044950569250865200) (lf 7852679251) (lf 7852679251)) (lf 3506553)) (node (node (lf 1315106069256880132) (lf 1044916484390510612) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 2023575) (lf 6936714443421567451156) (lf 2023575) (lf 2023575)) (node (lf 68727329366077) (lf 945864786552963142) (lf 68727329366077) (lf 68727329366077)) (lf 1335416))) (node (node (node (lf 13624270987) (lf 11677319192) (lf 13624270987) (lf 13624270987)) (node (lf 30239992635415) (lf 990906280049344592) (lf 30239992635415) (lf 30239992635415)) (node (lf 15906676901) (lf 945846087204601892) (lf 15906676901) (lf 15906676901)) (lf 3244315)) (node (node (lf 10182728842672787832836) (lf 131953878499386) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 15503843527) (lf 127550328537096) (lf 15503843527) (lf 15503843527)) (node (lf 138554573168868) (lf 891820489767960618) (lf 138554573168868) (lf 138554573168868)) (lf 3211601)) (node (node (lf 8117288054694580748428) (lf 1135039055815114848) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 62128917192781) (lf 107761535156236) (lf 62128917192781) (lf 62128917192781)) (node (lf 68727597867109) (lf 1044942877635706930) (lf 68727597867109) (lf 68727597867109)) (lf 10939924496)) (node (node (lf 1908903) (lf 1044925280483532836) (lf 1908903) (lf 1908903)) (node (lf 1126020317460381850) (lf 7453250299084138692628) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 139104664527037) (lf 990907379896516690) (lf 139104664527037) (lf 139104664527037)) (lf 131952334995520)))) (node (node (node (node (lf 1597575) (lf 138551552344160) (lf 1597575) (lf 1597575)) (node (lf 25841409253391) (lf 105015306240048) (lf 25841409253391) (lf 25841409253391)) (node (lf 138553297944732) (lf 9002812830075578630164) (lf 138553297944732) (lf 138553297944732)) (node (lf 2056439) (lf 8560235117180634153034) (lf 2056439) (lf 2056439))) (node (node (lf 85771571798148) (lf 138546787385368) (lf 85771571798148) (lf 85771571798148)) (node (lf 9224227824150619963546) (lf 738667307118723080) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 15503777959) (lf 1062957275205697572) (lf 15503777959) (lf 15503777959)) (lf 3195179)) (node (node (lf 1261025489527685140) (lf 14630518874) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 129206509461643) (lf 1062958370958917640) (lf 129206509461643) (lf 129206509461643)) (node (lf 62129856946281) (lf 990895278289027120) (lf 62129856946281) (lf 62129856946281)) (lf 3514795)) (node (node (lf 1237135) (lf 666609717040283660) (lf 1237135) (lf 1237135)) (node (lf 1990867) (lf 891820487754694668) (lf 1990867) (lf 1990867)) (node (lf 70926621122665) (lf 891820490975920188) (lf 70926621122665) (lf 70926621122665)) (lf 878304192388087836))) (node (node (node (lf 13221666949) (lf 9664200720) (lf 13221666949) (lf 13221666949)) (node (lf 62126769446929) (lf 1098981670956818492) (lf 62126769446929) (lf 62126769446929)) (node (lf 1892581) (lf 1098986071150985236) (lf 1892581) (lf 1892581)) (node (lf 8657838145) (lf 8560280157574954451026) (lf 8657838145) (lf 8657838145))) (node (node (lf 44531361882121) (lf 1134992876326453276) (lf 44531361882121) (lf 44531361882121)) (node (lf 1564735) (lf 909808493555515400) (lf 1564735) (lf 1564735)) (node (lf 16040960235) (lf 9002956954059747770404) (lf 16040960235) (lf 16040960235)) (lf 3506487)) (node (node (lf 14698111123) (lf 102261024358458) (lf 14698111123) (lf 14698111123)) (node (lf 100948774286038799349235726) (lf 1099008059235991560) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 132507057856721) (lf 1098987168514752560) (lf 132507057856721) (lf 132507057856721)) (lf 3539313)) (node (node (lf 10805805200) (lf 860278798225293332) (lf 10805805200) (lf 10805805200)) (node (lf 2007237) (lf 8707800028486463782924) (lf 2007237) (lf 2007237)) (node (lf 16980598971) (lf 9002947960054632546364) (lf 16980598971) (lf 16980598971)) (lf 1597516))) (node (node (node (lf 1677860873) (lf 1134986279256686608) (lf 1677860873) (lf 1677860873)) (node (lf 12685041829) (lf 134153572876383) (lf 12685041829) (lf 12685041829)) (node (lf 7315726437) (lf 8707854076080038838292) (lf 7315726437) (lf 7315726437)) (lf 3260685)) (node (node (lf 5570207763) (lf 524342) (lf 5570207763) (lf 5570207763)) (node (lf 614467) (lf 1098968476816801800) (lf 614467) (lf 614467)) (node (lf 13429788193594314408036) (lf 945863685028069414) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3211591)) (node (node (lf 103914386186381) (lf 138546787385420) (lf 103914386186381) (lf 103914386186381)) (node (lf 1712209) (lf 7674584201973245181964) (lf 1712209) (lf 1712209)) (node (lf 16577896691) (lf 1062970465587003440) (lf 16577896691) (lf 16577896691)) (lf 3391869)) (node (node (lf 1876133) (lf 1098959680724262932) (lf 1876133) (lf 1876133)) (node (lf 104575551798932480008470554) (lf 7748371182666264117268) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 114852675792889672658419772) (lf 1098987173883838534) (lf 114852675792889672658419772) (lf 114852675792889672658419772)) (lf 16913031292))) (node (node (node (lf 7453250302387237781643) (lf 622616) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11437512784544503578646) (lf 1098992671106433104) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 9003074085041038983332) (lf 8117369123332002562084) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3359007)) (node (node (lf 1243008891927830532) (lf 13825065024) (lf 1243008891927830532) (lf 1243008891927830532)) (node (lf 7047094343) (lf 990889780730806280) (lf 7047094343) (lf 7047094343)) (node (lf 7584211023) (lf 990899681570291754) (lf 7584211023) (lf 7584211023)) (lf 3277139)) (node (node (lf 8117414157133615890572) (lf 120959097626716) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 7583965201) (lf 945832893065068556) (lf 7583965201) (lf 7583965201)) (node (lf 1675407238955417700) (lf 9002902918560800620594) (lf 1675407238955417700) (lf 1675407238955417700)) (lf 89619862126608)) (node (node (lf 10994520702000933650442) (lf 105014500917286) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 53332555816989) (lf 801722100888240148) (lf 53332555816989) (lf 53332555816989)) (node (lf 9445872513900345000124) (lf 1044956072983199836) (lf 9445872513900345000124) (lf 9445872513900345000124)) (lf 10939531340))))))
set_option maxRecDepth 524288 in
private def p25894 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x196235cc6cd0d71003e389800e8e231c4c38846618e261982380c7130e011ce639d87388dcf1d4c37347458ec21d7a383c7610e0d1b163b086c48e471d9c39146538ece194a382c7670e091bc63b386f08d871d9c36146bb8ece1aea39ac7350e891c3e39a870e8d971cd436541338e9604ca386c74b0e191bae3a586ea8d931d2c36446af8e961aba32ec74b0cb91bde3ae86f68d5b1d7435646878eb61a1a322c75b0c891be63ad86f88c2b1dbc30a47298ed21852393c76d0c291c963b586148e471d9430a443d8e4a10f2343c72308791a16394843c8d071c9c21e418f8d0a063a33fc687031d19de341818e8ca719fc0c741338cee04ca007c653001d193e327800e8c9b193400746498c92003a322c645001d076e0e0846503b50a36161828c87cb108c1f243e188460f8219fc425067d0d0e212834286270b7c189431785be0c5a188c2df06210e6e170839a9e77108421544278842109a214c42108513c8e0dd8f229e3b0b2478e4cd7839a335a787c2c91e1d3b1631f8ec49df712f477d4edf85ce3b7a770c2e71dc13b3e1738ece9e73119c7544ec185863b0276bc2e71dad05fe171817e9d170b2c7454f37807a39ca074c2c901d13a1623e8e849cd7106c7354e7b88e239ea118c2cb046108de165823684170734105420f839a083a106c1cd04190c8e173832286430b9c19042a185920a8214dc2c905350a66164829883e3072c0f84211839a084212ac1cf04a9084e0e6821285fb0b9417e432585ce0c92193c2e7064d3c260e68f089e6b00f473c4f33823e3cc638c86738ea619ca340c681031d1af63a986bc9e5f01340d24f2d8a1e151a795c66f0e8d3ca627484eb08b508b6315822d03493c9e0e785bf0b720952792c0b5016200a2791c4210c7e10aa68fcc0d1a3e053c5c04f218b7a106c2ff4f1f859602b47454157835a0a9409381568cfb1b6c33e4f1583763c5278ec5bf053510be210842e9e37142c284845a9e33168478bc7190ea31d4c3a84a9d9e2e3c640a9815515393c66562814f15553c5e55d8aa302a22c2a5f5cbeb11613c56210863f08563b1c16b4cd785ce133c22d4beb920e0a9447c4b6d97d62db40a78cd6853b0b2414e46a58d9a1a92789c2550052081c0a0829e9e23127424c862a8497071c1254f0f8b7e0a7232bc7130cad3c36172849305f90a7e164829e9e170b242df829e9e13133c03e8210846b0b2c11a41ff838a01940ff4f0784623c1628b851308b53c0e0e2806504093c065d38bab065e2e8277fc337065a379277ec3311c013bee0e2806b04091bfe06f80371d363a5407d466f8e2619ba0ecc1c10dfe1cd434781d88ce31b343384ef98c660b5277bc4651deb00c40eb4ef380ca3aba778c4650bae1392777c4671ddb12e40e280651d52080c775c69d0d113ba6359866a9dcf01ac10146b38eb61aca06bc90f09b224a2068c0d7032a0342772cee508d2119c7044ee5993e11946504ee39be611946fa427f858a09fa762c2c11d893b8603983229dbf04ec09b83229dbb13dc014813503491a9e3b386a69db71c5c33cc7610cf116ee2dd85b908b53b66454809f87fe243204dc09b0026027a76bc07306493b466f98ed11bc13b562de841b0c013b4e09483e29da30ccc5d14e8181723a02767c073064d3b362e083a307e53b2e6f9833b17453b2621081bb1d8a10b4763c6d70e3b1c7c38e4ec583760b62761c03901ce00a2760c5b702620a3275fc2c90b8e142431542ed85921724315417f807e0bb20bec17d032205fa32ac68b0eba195275ec1c10d12076275dc5bf0c553ae60b9809c9d6f19042fd4eb58e5a1a32759c44508820c9a758c5d506761392757c02d067202fc0454ead8bf213ca755c5d50afd3aa60e0803503b53a9e25b84e09d4b1a54395472d8e961cb2751c5d70afd3a8628e838a8dd31ba43ad86889d3f14f429b862a9d3b037c07e4e9b88d2076a74cc1af031e10ac33f87670e293a5e07e8e958d1e19b639a866c9d270484748c5a91d1f19d438f87569d1b14342a54e8b8a1e08d2743c2c5022a165c14085a90a9f1aec3b3874c89cf0b9c74344e389ce10cc27145498a92186c2a74e89896e0cbc2724e87899e01f419240e98b8e0a6a073c0e901ce0692742c46f08ea331a741c6b30eb61d02740c51906b139fe1658519046908ce16582328c0b14641ae46038c06185c30246e38d361c4c37146dd8eb61ba2323c6470db91a763ad869c99f30cbc69746df897212dc67c46518ca21bfa325c64b0dbd1ad6171847d05d91a5e34b875d0d6939f63ae86969cf711b42378ca09cf30b8c23782ec845f0b2c1174e6f806200b40158e6f1ce62d6a73bc6970eba1a7a73acbd904d23212737ce6f16b611bc5b246958eb61a52739c2e305d939c635b86a18e961a82737c47108fa2ea2736c71b0ccf1cec33344f7822e046401444f389ee110427943a5815e02ac01483a507e60fc426583249cd716f4734c13b07e5399e0518239018d39962a5846b0a990b5e16082d69cc7064c0cc817a9cc306540cd817a83af07040eb4e5f8c3a185c09c829c9a47348c29585251a41348e691852f1b99396e72d8e5d86e60dec1b389549cb739644ad837d10b539661b8837506c2218272bc04d00a2069272ace551cae00b40188b409caf39545598035153939560178033006e2a7a729c1bb05a9) (q (ReplayFast.packedGroup 6 0x229a15fc2bf2012280215fc2bf04ba284a15fc2a30d8227842e98a0f08c6088c01b81d70d1e1cd4348866f01e60b242b9900f04ea40545048e9d0afe0ab615488ee84471b044f085d3141e118c4bd82c9057e0b2c4df826904e2096c5018a131402075434786cb120e16742cf82ad050e0a144fe90090d52233410689a31422400c25a822307910ab61648935111a0ab47e881150352405e35f8675023d174e36089e10ba611a450283bf142540360a382c902a60af450150078576229a2e9c5d314261b044f0900d006e075c348866f0dfe03f41dd900d141a054480389a2a01f15648078a008dff037c06e8a09202a28022e9c6c113c2403401b81d70d1e1cd4348866f0d121acc2e98a0101ba1564125857f0d82278401b84a30afa03ec3178e868ba71b044f0900d006e075c34787350d2219bc25182c904ae403c80a8a0314123a7437f857f0afa174c1548e8712694056164901381de15bc12a50118b9a0af2807c2c90aa2155c12a80ef141140364df83c114093fd639684de8d530b2447790051fe90f2636089e11e721a34396846709be175c1e48a128447140411186a90c29402e1c280d4a0130b2447789ff1fe9401e79a8a0493ff0b241658ffe8d8327fc12c8a0104ce280c13782c90346065c16581f9200640144fe828511ba232c43d88f911de08e40d98fd1107a1b0431c80d50e420d7c21788f4a00b0b241658f70a007283c5098a030c4618a430e8547142217f429385d71259400622f852709c1197632e868c87930f245024fff80e2082a7fec03701f63a5674a81d69ff7157407283989ff3075c2be8ff78e6a1a3a7fac28513f93fce2ac857c9fe30e1474c4fef858616d43914fed8d761b3a7f5c1cd039608c22b4c56d0ad1178e2da85e29fd300dc0e94fe788f23cda7f2c4c509d93df60538f7c887b194421e4fe38c3218942a34fe1828a17241f94fad8c623eb27efc0a9015600a2334c66905b13f7631f8fdb83720df421741598816056233ec40d0cf93f66124857304e919f6154867c9faf10bc7e886c10e413b0e03881cd1d853f56038809c81af035c4924edb835e04a41ff8edb1e753f4e4748fd1822a165c1404fcf910a249447384ad1d0d3f360da81209f9704547e24ed99e021d746f248c389b224ba43aced9080e10241fd88c290e321d4203840b10e121d644c840910e93f261e883ca9f8f0d741c34fc58c6e3dae0da8f6a9f87004400d809c9f830b2409c81a49ccb04e414f45c78c2e170c2e38e6508b53efe02f8f8a9f23083c2888f909f7b146405c835a9f7701c47dcc4c5041d3e2615c8f889f6f0e2c7d2c5191f493ed602f81209f6713341084fb182423ebe33a86be9f5b3cec76985e09f571b0430a4ee78c623b9a7d4cf2504693e9e17482e707e13e9605c82349f4704e40bc4fa18312031a7cfce811e123be27cec3f51f37066c1ac467d824e16d433e81589d57011c2448eaa9f33066c1fa4ef981723be27cbc00f0d453dee1648f7a9f2b3b4c79d4f93833603527c8c4cf06b13d1e0dd8f4683fb04e40fe829e9f1f1c1c38b4f8d85ae056476ec67b0dad04de04a8edc826b04d409b80289f17045409046f38e0e1bca7c4c1391e153e1e09a810302f13e1630c861f0c013e0e33187329f0316643154f7f86163df628383409ef7170c14e85698ad218aa7bccd2f066234a27bbc5c7053d3dd63228ebc9ee7188414f4f71898a08327b7c1bb0c7e10ba368c7450da13db60dc805f1ed710bc79881209ed308bc11a8513042119e609381590cf21c5c2144f678b6e0c2c1f14f0785aa3c1c0904f65814e0d0a7b1c5c907ed3d8605580d49ebf029c3294f558a0208ec7aa87638e7e14ca33ec5e30cfa1d8a7aec0af01a93b9e773842c9eb704ec1fa40cf8336033a7acc5b307c53d5e2338f391d6a1392789cf130a653d560d68f509e9b3d347a9c6d70e3a10ba7a8c63d05ad19a633486d69e9f02b41194f4d8c7e0b5a7a5c151181d3b6e76d81589e9302b477e4f478c7e0b5c7a2cec708593d0e39c85349e8301cc04e4f3f82b23b6c2164f3d8b7a0fd239fc6d90e7d3c4e39e842e9e0f19d436b473d8e3a1cf277ec50f04653be628c823287c316cc1f04ee78bc63b4e3a287169d971b5c38e8f229d931a943424eb18e461c52755c00f0d053a6e0c787269d3314341ad4e67814a031a729c50f04611dbe0e78f12874b02a41d2422d859608b23b6c4211d311dae1658f06885718dc215476988ca3aaa3b3c4691d451d962328eb08ec30b04764475f9d9637ba3aec3331df91d6e1608ef88dff070437f4753897a3b9a3a5c4231da51cee01b8e9a8e3f11a40eb471388c6075a0e9c1c103a50b6616082d8840307141004205838a0812101c1c504050c6616f83188e1306dc733442d884210b2140c2c5050107a60e181e883cf070c0f341e58386079218ac2df062909f6162827c84f70b1413d4225858e0892111c2c7044507560e081d4849b071c12646db8582394a16ac2c105a90b4e16082d285a30b04168439985c20e6217ac2dd05e90e561708394872f0b841cb43df88460f7a1f1c42307c50d0621283408cff1b6c33f46d98db61b62360c6db0d811aa636d86a8831f1c7c0c7467b8e3e19ea37ac71f0de91b3638f87088cd31c7c33446758e3e19d2358c6cd0d611a4e36686928cc71b3433146598d9a) (ReplayFast.packedGroup 6 0x19443275091836a18dc79d908f9e2e16a283fc14720fd42362ac857ea117011c322508982e617f2843c3dd0baa2562842c4b7065e0f741884a41887e2902840c4751e6d0afe33082bea0ff173420f505380821ad2816c3bb0bf93de63a885a881f703ec795cf2b0afd3d0e300826b0bf53bbe15d85fe9dd33cdc0664b2996520b6275dc73d0a692ca67a186d495b3085c0f3490d922a243c1fe890c8bcb18c42f24ab98b92051414f4ab59ef22dda559c4070b4a3c5c79d4765856e3c3a282c6411d750a36774824c819f064406740e39652038c1468041007e2acc06f85570056004c2828ad5064e0f6c1cd87030ce21d92282c041007e2acc01585048ecb3a740a88ad8851b0a3459487650e53070439449858096079a3b2c28d165211a40718557007e00ac00981d70d121be41cd83db064e2afc1ee8764851b2ca401f80df08d2155c01581d70d1e1cd42bf828d0bb21d92146c03f01be039455c82571575038e5948041007e00ac25a80e3051a037c5598abf0e3e1a2436e86c50ecb0ee4562428d9652155c020803f00560a34559846921010a361468b288e53414c2ab870307311b16033833120590a36071804100560a340e086c4851b0a3401580e300821a2439d86c595aa14168428ad8851b155c81a40e3896a155c020803f0986038c5598add01be40d4020872b0ec9038e83f8249005600fc26784c3096a155c17081c108d2421c0eb80df01c61a243478987130a2b2455a869d0d0e1cd43b38eef1e0615fc2be85050b6a18bc2ca87290d8a0a3283fc03f20fe421c07280df1571421e234802b0aae420650281d6a0ff00fc02084c3096a2acc56e907f0e5a1d963b28ad987722b6283fc0df0aae1bf41cc4b29805600fc56580df00822b7c5948b3f21023a5a594d07f165200fc56580df0026130c19383db210e1be41cb5087807e2b2c06f802b0cd6420407e507f807e2b2c015907f210b019c06f815106620f7407e866b0dba1be418b908388760e6a840c15120ff0ee459d46a980ce12dc354507d81fa197e336865ea0f741ec07e4e979d2e3ce283dc39b20f31be43355077851e084283ac5f920dd41ce0a78e9ca0e316f41f7506f898a13d2836c4c509e141ae2cd845aa0d3053c74a506789860c92832c4cf064d418e28e8390941b12dc199904d20c22834270506180ce0ccc045505f860a314a82ecfab0501416e2528578a0b3122402381e6a0af0c0c620504d80ce12dc826505583821c0c829c6930e754146751814f0e8e19bc74e4ca38606328a324ce7d0c91413e1828e3ca09b0ccc18a504b80f601f414f4a5d888210fc1a282fd00360c92527c03500622a9234cc1e7048a1abc34c49c58c720b5482185a48793279c1328a31138a293c06e826b14ba15641e44a4f938a3fa451c8a31138a037401b86910cde03f40a98a4f077609d21e4c03708d20f227c6c1ad1f190f260eb82c90d221a3c337873501fa0f242bf4e959d2a03f2824c0e50aba0e6a393ca0f0e4d411e005824ca08b130c27a50438db21d6235cc7350e5d1a1612686b90d091b1e35986c6a0630aac47d4a4b87ba0e6a132c26504b2279a2b2c69503cd099680a9031086a11a45258a5d04ca27142b28a051fd141060108015013140fe00d8098a07b051c04d456581b2159281dc0210139407e235901ea063096c80a8a4b138a00dc818903983ae40de2ab80df140940d637c83989d47155c75150338d821d22818c25d14b940be25c8764a05b0f7418b502b83aa3ad675a84e0a053196c36e8314a04f08f427050258baa3a22544c5db1119088e23384e08343088c0fb81a08acb037c164901504aa1594544502389864086235853f09e1407e29f84b29d9312f47648efa8107020c32249a385920b2c10689a30415264622484ec8343088c0d08990a03b10fc80dc44909e129562618ed69483112427a4991932229524fec065011526464c889fd0606290280cc2c90596084e267807d042528165028398a02300c4389500f8d0e403634481d4a0130044739500388920c920d0c22313fa06843138ea1875a0f62509c0df1423155c1cc4a0f884a029c0c74a0d867a02ec7504a098736281638086909407003c3484a018c4606741d683b907e527f616589e1893e26fe02a81f0934711244bdc01b03e124d62618ece911b119c0eb8eb51d11088e5028223078226fa37fc01b012d1b0634981d68d531a24348868d0dba1984396831501160dbc27045d380ce1a44330808e878b0d1427343b580ce023a111c2230dfe174c50686a90d121acc34787350d82278401b86910cde03f407d83c5111a284c12e8a010aba0ed450442238dfe1aa434486b30d1e1cd436089e1006e1a4433780fd01f60f144468a13044609ac50182a5049a0974500488d844606b4807857f0afa0aac3198a0305aa1b4c12b86bd14023f4412543c58d8227842e98a0d08d228141e28a128ba71b044f081c10ba6284c39d85d31426403c36089e108d21bfc01b86910d1e19bc39a89348ba71bfc36089e1006e1aa4348866f01fa054c2e946a98d823fa44f045d384d6280a15fc69103ad088e15f8a030d52223450686c113c2174c5078463044600dc0eb868f0e6a1a4433786ff201e24d607e857f0b9a4032446c3b914091aa61358a128793051c80842bf844603cc0cb819d05460afc0ba89a3029e))) (q (q (ReplayFast.packedGroup 6 0x18dc894c1b5085d1bfe0f8801100a244b2089c0110dfd024608981df01220a8c8948904a25b2b6c864512b81a203541ab81bd21c544a649588e9110e449631c859703660b5436986bd0ea23f440f081fb094616a27f6c363223d3dae08a8f6a9ceb39dc0f34ca386962b7e02a82fc95b701bc0af809c95a321f411d8876959b0794483469791fa14a611d88ce84973f447f682d483cb08ec46c41138122077c6518adb08de07dc64f852b0a52044c444911910fa21e411d859710ee41cc0f28cc91109079622081a7035a323443682b5216d044e1518adb08de39d4151826b04ae2b6c2378c9f0a5214ac8928adf15a22b3406e8559225208ec0d982d50da619cc09081150226092c34b81e4a253241c46f8fcb12054496294852b0546328c08e912505aa44243698751124e16a4893c59711cd449608e89072247237c2cb8cc912052f8e0178ad295b70a8c1348ca3198e2f8c2948adb111221f443c859703f607842d481818e9a1d6435d86d90502060416a4adb998e14ac2948adb03f604740f091231d0e237c88488e6a24714ac4839109124d328e2568527120e08ec46c8519094607ec56e81eb21a2328a890c63719913de616a8f790da5447e0d99108a23b06ec664511b80e208ba799cf33085d446643e823f104d445e0dd9108a22b107404d4c8d991a444e0cf80cca2230c0c6ee510f9e463b1c36d51098c7e3d4c36d50f1920e423e11f884a9d6316dc7584bbf977e02f4598423da11e08f411d883ea11f233411f88389d0b05cc04d40ef847e2132048c0ef01223a12664d08f085d11ee330906081230244236847b08f23272646c441087e18a488680cd219202b428d42cda1e22102048c6210c3617f40ef8c8d012224b42eb8cc8812314a429586210c3617f40ef8c8d1992175c48482cd012224ba87fc5970b5139ee64d832f19290246494842f0e321d442d4859711d9023604880030119332673d8cc8a1fb096c0ba4c8d83be32342378c84a1e714641c350f1847e23f2877c36d123143b609c829ca1d718d42984e8581de077c7428c9e8a63165c29885a90e6f1d4439b50e9837a0e1c06a5073815a08ba116c71b0e7214c2077c22d01dd412e0568f91837a0352116c52703be08b423c8c850b1643fa648cc9506662d6a636c33916b508b67c8891109461104310861b0bfa11fc4968c910bae31b48848caf06662da411681fa98db188465b832b067232bc5b4904b007a3b5c636910a9f233e4423c8c850b1643ba7c8c4a30c42186c2fe847f125a43bc648cc910baa0ee46454c6d8a320d4c7c840ef98da03ba640c071013131b60ef8573191e128c220858b04ba43fc640852d18da43ac0fd4c6d888207ec0f090e918da0a1447c887b11ba3f442cb86bb21e103be0ef84a301de07ea32fc8a10476229a077c1df094611fc56e8305196a323c220843f01de0a0c875825b17ca00bc8848cad045a2d9c05e814f00ce021c32d869d21fa3bec0f890ed18d908b6310803d21e6442a077c6210c3617f4251847f191e110c22090ef0a5e32d41168b67005a02f48748c6d00ca443c12a825b01de2f9465e814f20e6197c043422d894611fc221843f0c42186c312803d221e0954010801d01d603b404c81f1019608b2887c3c104e944360c8819b0199442e14f8e6502820272884c621068e412c1925107837a05d2882c3471dad3eae2da8faaa207156406e824ca2031a5482c50ff8c4243bc496825d120a0a741558139115d43f610a82290ea631b287dc259053943e607e800b011d43de05690f5837a0332841c0dd210543ce11490a4a1e31d342d250ef925a23dc1538904a1db006c10750eb8c420a6c14e822900f2083a874c22904190e960cd83a4a17300c485c502b88ce40aa74bc0351d2d1aa619586a89d930b7c76445c78c42171a834c03520d14146232905082b306bc0ac4fbf83623efa7aac63d1ea93db61be8f6ca18706bc861450585921412839c03320e5283e1638a0e9eff029c7bf4f6782623d9a215c4210855439e31b8e868ea707143a9473b83821cea36dc63f0db53fc60578ff0a1cb1f041b287caa1c700f47a050e180ca12e410150df87ce0c9a86ecf690415436e24784910c55435620c90d4a1b3165c13f50d780e201b411950d5873a39a2869c6250c4215c478d50d1892e0bf272cc04f0349215672c885510b20da44aa485586fa0d9442a486790ce0df41bd837110b5219e868886706e62162868c37f06ea256a867c1bd015606926edd0cf21a20c0c6ed50d1a19e2c4c17f8b18a19f2c3c6ed83051ba9376e6ed8df0a19b12240f350cb9bba377c2ea8dd89bb70c141808ddaa19302bc0d250c78366047a862c1cb05ca127c2dd50c387fe3cea412c1ad036e06cc41250c18e1a1bf285fcda7065e368285ec51108b51d8631f8760a17701ec1f58326a173075c32a8060a16f01c410850b58c3618842fd50b3806e4252841c5590495292e06f8a4a9d2b00dc74a4edb8c6e3b6a362c3dd21061b12775c1c10e763bac3a950b1806e075a857c1530bb24252856c72d09b942ae23e8f36a01f070425e900ea153114422184f4a14f071410b8752a14b01c410750a38216026a850c2170d31427e154824ca13b1b74826509b8b2e1c8a84cc4c504213b2e0dd863f1d960b6239ec73d0a65425e2318ea8a12b155c7958e9ca127) (ReplayFast.packedGroup 6 0x7ec0f08753120a249431f86fe8ea7134c27c8be9045a12b456645958882024423b846b03f610fc28d84730b291bfe21787190d7a3f4c4954595937e13cc1a580cb0c52188430d85950dfe17fa2cac625228604640f844d5895a08b2253c94d21d624e2116c63b045a10ba166c37706d60b3434b43478b1e11fa166c519121502461668091125624941a38910890f0914356868b03a90d1e0e8863706e224140dd842f0e321af41a384a303f607844748fd1110d0d1e31b8cc90b2e23a2166c4a706be0b3456384a7088210fc28d8347059a16541af809108ba121c6468697159a12b43a9846d08de293c0eb84d516351d4e59e8b2506662ab2243c4a7088210fc28d834706960b342ca835f0122121c852846f03ee2b845878b110ea62b922cac4a706be0b342ca8ac78a322b1c8a645958122117401881d7094e0d7c16681d1088210fc312851b067a0d2c1a3859503f611b42378ae9214a32340c98697159a13546f48bab22861d72574cae915d516560fb84a7059a110421f851b01220d7c2438c8d0d2e064c1a3834b08ba00c40eb81d10c4a2b342568b2f08f213545e78e270662450c72544d5895a18d41668697034e1a343578689017602440e0845d09aa165411d8b268b2b1ee4481859519912cbe7028b2f06762ea2666c23b11a9129e166809101a2129c1b3837b122e14645f4c8d50476240a574c1c10062075c344868d0d3a191c3968cd905ba01246888cdb15d23334035864507560ef466f80df17d1336667b8cd9214e374a593c6210c362354467824109b2445c46d82a30bf92bae6718d0715d62c9c58f8753842e261473b87529a0f00c402381d70d121a743238d071a23123417a4d079a0e429c7054ac781222b1c1664ae999ca336c8128ce0958f43cc253c48703ee128c220843f0c42129c28d90a5015e03540d38191037a2b3431a8ac70476448a571c59711bd2b1e71d88d4894f11bc22e82150a32446c8999135162600c40eb86890d2a451a243c1d1088210fc0fd8ac7042a146c852833d15c6328c88284870a4e129c5748b25097201ac58c8d110d121b7418a832f07722cda688c45d03a9129e22e803103ae1a3c34687350e5a129c68882df08ba00c40eb86890dba07440e084b900d60c541978b2f1a1201243228d0f87720f041d68c5d01be38fa684c3b91c252cbe23f83bb1bfd129e6f384791c520ee41d68e231c3e155c3b4448788ba129c5758b1f167a2c9c16e8487163611e459f83ad166a155c80744a7838211740188e8f03ae0b7c34484a71a1e385403580490c8a38141e083ad18c6037c72244a785be117425383031a0e377425e84790d0e385c1d685571c212b8e0e881fb087e26fe4df80af2256376a563c1d103f6110422e843f165e328c8828ae3214a233c7688527158e117401881d70d121a4434e866f1dda34241978d0107723432768c45d1da22bac5938b1b08f20f0459f8eeb15912b8e2209105087e328c0f0845d04522b8c2938ac70062075c34486910d1a1a74337872d1dda3424688cd0108f234441dc90251a193bb601884b90ea6080c0318de7007a0f0404e83ad188e051c74e8e1e958f2ba459287530d3a1a240eb803716320f045634ae38882441422e8ed115c62c9c3a9869d20193b4601881d70d121a74747875322913a3e71383031c152cbe220843f0c422cbc28d90a511aa02bc06a8191037a38ee45088cd0376442415182a5053e232a597c1d103f6110422e851903d608a48688b2f16612b9e0908e8f0b490b3604890c715ce0b3442485191a17235c11c890495cf0e2c04890c7059a2b9c2378919088210fc28d8091218e0b34424836922aa02f45894ae7871602448638d0b059a212448c8369088210fc28d82150122074422e81fb0452455475480bd0d122b9c34e90e09a170b34424891906d20e2c5df4bbd8c6a3a1a2b2c5650d110b3611e8519042a110422e9157177a11bc52781d70d121a74685838b059a135476884e7064a018c05882031fea08ba707c23f108116562c985950d0d342e5de846f047a14648ab838b1be52ef611e851922ae08540e8845d03f608a4707852707162ef47768d0a9c1f14640e881fb03d643441c58b31966238ec1818e0e95c72bac1148ae29feb08a467d4531895a14c270ccff50d192cbe2938b2f1a1600c40eb86890d3a1d4c76b8e18818b06e42178e6d018926162468984a18f431c48288490472235c424808122ab146448c8905110e0da405281b700be031433286731f7e23a2863c09122aa07440fd846d218d42d60b990b4a18f43c488c84ad0c6a454c2cb81150b521d5c3a687590cea1aec36c8fbf04fe20fc12481b3218e0b5407982a304e9455687881e122a9455e1bf836710854556256863522323a1c8a9c8df047e20ea8a8c1ad229f0aac3ad514d870e03424fec035057e27f28a5c035057e02328a4cd070606343a374c6e9062d451e8a4852b1636338c8a38ddca293375466e8b13228f012424681e6a28b0bf405a822ea2870eac1ec4f0783663c1a8a0c073013131b66368c9ea27f165c89051359e1a004489a513d828a0a8289dce7b193d44e682182d49d23165c7488fbea23702c488d424b8c7206cc125464d83663de2099c1330c9944de2938df2a26b0e1c04e80d0a26702b428c90e8a263165c08a8e9aa25f06cc1b29108a25b)) (q (ReplayFast.packedGroup 6 0x197c47a82a705aa1b3c8938fee824b10942a88903036618e4160892911aa1f243e684f9115a0aac16a86d30dae1b3c35e875111ce04542cb824b21b2283c7f7872303c604942d886850aee1692052c0a5059a08b466d81bd021605d48a3850d201e08b40de810b02ea0d1c166890d0c6e108427c8b250ba21ec446887b4964b18dc21087af0f6623462cb82a716491746166822d037a042c0ba91470a1a0d1c4868f1b0ba20a9c46e890b11a105d609c8174921b18dc0da890512121ee48638d0a8ba3188478d910f121a0fe42e84cdb859a08b41a38cdb0a1a341c47689091166236c48e82c5022a029c8754d078c6e108427c915505823364451879b0f3204542cb8f1b1a0e092412890d91f562292683c7990f36341c78d51558c6e06d445387b90816342a8a4cfef0d9d2436486910ea28f241449688f7054e443c89ac407122143ae485834299b7336c4824b259fde2c9232fc139056a197a85ec141041d3f5e43f840906c610b438a86f11efe3df444183091e8b105c8a34e8f833e035270bc50d121538463d887af1e35342e38c8f3a97d3102448840a5845a1de40528ad19cee209a3bcd0eb120d02961168e3b059a0d1c05288490ef21ddc2868f1b1076385c468c115036a1a5e70887190d7a1a5a1a1c637036a108470891171e661c540a48652814b08b471d8637036a0b3427c8d0b0a1a3a3c052836d1c221c6438a87510de20d0c468823911be3f2c566c30321fd23460da8e110e3219cc7df88c88f731af43db87bb11be3c6c08a8697a1b20924683465f8a12188414e829f039e094410780251e350b3611682cd15a116be46888fe82eb188415a8e6522aa05d2166c22d159a455c5f485970c6a08b428e83470c42186c0da85af22921a5c32f82cd1c221c643a882bb0b4a15cc85e4697845a16bc8a4851d068e16348a982a3056e44d40938697036a0454162863506ee10247eb911f0eda086c46645af836a10842cb8115058a18d4116862109f20b347088f331fae1c6438a81c30d7a1d447f7872321b23d142d285af0b62037411d81e30aee1ee43425157919208ec46f44ef897e13ba468c23b11a1455626490a49e2f3c5c2d351538c42186c85e5149921208ec46d513591de08ec4655133891e12ca878c23b114142f62fe8dd3897e13c25dec515217908b610a822d177a02ec12286ab0d2a143c492850f110e06d4287892b0c6e146448c821506ca23a47eb8fcb0b2e41646644bbd8a1e08b4443850f124a1464287884900be374a2e8c3a31cd109ee09c8764845b08541a38bbd045a09ec481459591ea0a9c494427b910a249c28785170966146448b8425036618f416086210c3613e44738fcf137e165c29881e10e9a1d6439184d30db20b5415185d103f624a413785fc845b18ec10a8bbd0b2a06ec57587190ea208b443c89bf111108b610a8bbd0b2a06ec57587190ea21af487885ab0c76144c28b8519068e45241169117022a26fc13d8d078c4218941cf85870ae109ee056824904a209ec6839134937f12b487f422d83762bac38c87510c42186c27c88eb137e12b411682a30b4e134c2b985d72265452688d845b095a43fc3d8459590fa43c44838519017608545de81b51c221c643a88594a1e308545de914903762bac38c87510c7643c425690ff22a5452641f911921e208545de805f1f96454a8a3c3a307dd43ee13390faa26b078483951338bfa23b2683cbeb216e43d22cac63b0482237c2ca86ab1a0e440487f512b84920a722b7c1cf05d215bc22d51238f0e1e2422d511b8fae1f6c22d51098f821f0c22d51058f961f3c22d50ef82c20272303c361122116ae0e681cb20e5169e2d586070b4d43ae425823911b138ee71d8846a14f18c485350c7880e23f2853c407084d409603a820ea01f236c48a891d06c2403a379cf670de63dfa807c62109f2189448a892f1252247431b81b5085e1c543788f7f1eca3df449182ef06120e741fb900d83320f62449c37106ca224a7cacf950bc524362e6890d1feb1004203891e9217242c48b8361121d242e1b8890a868f024425883470a9211d423b850d087e2b7a1a3c0910a1e14e425883469eb7037c74a434783be10fc7ad83469fa7328c0fd4f5b875a3d6c0fd4f69855622b27adc625194607c402883d892170d9448545e5880e06d42f2468b8d5a1a2a56fcddb15be07ea7a2c8cd223e0a8c15382ab1196228409c829d04922cbc4644eed88363d6a768c8fd0472233a747c8ff0472234273bc877047221f271dc9030472235270bc84310820d8c4234e13851e0832708c637085d382e1d583f68bcb3e542f24ddda2363da26e9c8e91ba63f2c4954dd3a1de212226ac37b09a9341e08a86351f963f3429786750eae43fa67bc1bd2191336e49688af19b3102c155910e991b10742ff4bbd859a235428c8367122d2cbe08a90d8845b12b40dd822c92c310244b04b278c7e3d1436d4b0f8c6e2c3a592c6cf0db52c3e0da8fd695d718ec2174ae98c76109a298c6350a611656481887d036a1652563c2ab11d926fe47388e306d6445a2cac87d1206237c47f89070c760dac7eb4091812226fc2ca4aad895a2ef24dfc46b08ea11dc0fd81eb0a3243441c38dda8b2b165449cc23d1a16212237fc303192516562ca80d1191a0d7c0d386ff0ea721f443b823b110d1bfe048847708d6) (ReplayFast.packedGroup 6 0x1d8602390b88cbb2bbc69883031a4d181e5828da9060a368a285c25d0bf90d2e32e81d283c700dc55e412988ce075a048c1290a1a142c04886210c3616340f185fd0bf60d2c8688fc301a214ec1338fd28697143c312914303261f2429d834a8a670cac69444999cba181c48c439f90e61ee21a5c267093207ec3cd8e111f864432094c1e3137e024456f83f906be029430d862109f218941c3839f0b1a105c1a585fd0a66450c1518761024a22b4493808102512b7e310861b1e8526fe0688081014a186c048862109f216341cf85fd0bf60a8c1fc84170a663c5449381291159250e31d8eba8cf323bc0d786788e9707240ee8028873f188430d82b70b1a17f216bc2b7053d04a60d6863905ae3e343698129024e0e7c3a889bf128514ce15182b705761ee44818907120a18d479d87150e361c1439c900711fa23bc48083770b6e3b6c29983330e951ee63ed87b892a30a9447848f791ee22ba49bc01700460272463caeb095a3aea448c4ad0a69162e234815121650f7e31e82d884fb165c13e439f8252049c49b4091873e0f7c048405d80ba048228bc63d0a650e7e25f80910a1e13c428c851703be11d42358ade812302440f1c2bb0c42186c0f14091812214dc27585390a1a22443e480d10392077404e801b21a20e7a28dc46b09e1024604882bb097e188430d84f10b163232253cf531d89024628d84bf09e202441af84d309f2231c253451b897e254427881bd1eba146a4a8c4bf09e2077c235889183f603447e1879a894f224425387db0c6e3c4c4824891912225444a681b506f618ec7894eeb8e7a10a24b0c63f1e99231e439835f09a613e4463863905b21b5c36a871d0e7214cc2178924918f13e44638eea92bb257445648f7854a23da4aec2a511e9251678e90bd1e1d231e36a873912ba251431f88c706f614ca463c961118d3bae4398eea92bb1b5c36a871d0e723c8c4a2c97512ba18f44a24eeb85b218f44954ee7854a21ea4a2c3730a6521ce3ed81b3035a21ca45ac945054e0aac45a4945928a0a944624ed9882e17ea2d8c1b90b611d767808ed90eba0cec6f445b1810a16c2768c0c31f613b06085817c964b18e45924eb19d0e3a3e0f081fa906306cc0d488309d07103442c4e6b821e0a0270bc7450bb9384631488d11e5e07c2685c5971a1536f602783d891cb165c4724d1180963442664c1b91991342e31c911c999318dc1be8cc89a0f0be402b40c58c6e017c1be8f6d0312031266dc2171dd51fee29790e68f6b055441b43658f6a0d941b887fa844b029c1124ca3896e40aa592c62f129d283e2058f94927f04e487e829c917318e416a465f917224fc154894e85870b0c32f494b9b7a149c6dd492189b23b9a486c6370c72252a472c6391ef1238e05580568c9b18e432648d7a2921d6a468c0510f351f6e0dd81af036a21ba3e7c46d22651f3623791328a3710fc28d47c983263a3a1cfc62507b20e7c1748f1a8f73223c0d488b88933123c24c81fa894f252c25684a68a37110428d47b590020d8440447ad881a10144ab479b8c52188430d86cc8e6f02bc1c3470780de01b40d2404f809e0bf236dc06f21dd1b3e264820e8d9b3c440f8415b82b60272363c1911f251b0e7e181f08d2f066c15046818812443a32fc4211d62430a2e8c2e91fc220522d8c4091e7d0f9639b85a6873f0e7c1ec43df8a1e43ca1a3c2b5068d0ea625190fe868f0944876422d845a237a1a1c49719450c2679b8dda859b3b4442042b9875215c2116c8c9047220ea052c2cd045a0d1c310861b09f2029444388770f0e1e24444888510fa143478d81bb11020ae443683430c6e1084163888b06ca10bc38a90d5110621e42d9909a85731434440887d037618dc3c387891e36188415c8fd711150ae666c887c814b0b3411683470c42186c052892b0fae1f6c4938f1b057222c41848343883a160c77743098a1a246c483892f0cbe23e4153912e85732364286891b124e241c31f81b50fae1f6c78d8621056224bc489840906c63cec38a86f11efa3dfc1848f4512410ac64938cd9120d04960c99112814b0b3411683470c42186c0528125124a240c46a87cb0f9e143431c81b31e36245c1a188ad083a160c2ff890f05460ae416a88f50dae1b3c36686c30562247c1d18e6a85630c2c09885b71d820ac41f243438a1a245c05387cb0f9e3c6c0d986390582188430d858511ce04541a185ff05460adc16a88f50dae049c5074343921e143448b84250f9e1f2c1fc8417123e04a418586810cee1c1c35e83df21b20ac61c9824921a5049605286210c36049415d81e38b1a32320bac6c7056104960da80a5059a08b41a3817503c614341a18125114622ac454811506c61a5a092c5510b1a143431b81b50b9a08b4310861b024a0a8c15285ff07f2105c79d87190e2a19cc35e87510de216c408a859721fe047c86c85a508c203741268e830afd16c646488e311c22394284c3631efd0d0e285850d0a120b048848e11022a16c478d87ab0f32439405383428b630b043d6879b0f7e029c1b1834283c70b040da8421059a08b41a388d7115e23a408a858d22a60a8c15b86db049623dc367821b024e194a0bac637036a241445387b90e3223f42048f3a824b385c88f40a5859a08b41a384f9014a249448187cb0f9e24a4286863903663c6c48b8425024a)))) (q (q (ReplayFast.packedGroup 6 0x1bdc1ac861b0c4218a428680a51e5e28aa2a7c25f218211c4212842308420d7c3418967113a25c437b8357079a153a37bc421084610944b380af10c6017c37b454f8842108c407842512ce2044304835706b20f4c3108bbd0ae224f412490ff0a9e2cba341c47104be43044ef842508421a0c4038809073a25ac2bb895507e20fbc0cc8143027e187c2e083d905f6124c014874b150a27dc015900e92ab108421290c1073a2024403825f08e20d7c1dc90ef12d2215452b84af0b821b1c1fb468386be11c412f866988421a0c1ac8355015e0b9433488978efe0dd43ff468388e2097c860861b0c4218a4286839d1e5e1a0c1f7466986aa0d641e682f703360fdc2e0c5c10b8a116a12fd0c1112e295c44b90c108e225dc860889704be0eb4542425f884a108412f90c1112e2a3419b89550846255c18d87ff13020b9c23889df217a19a244bc47108420d7c4bc895b1e6a266c44b805f01a221624adc9df05ce097c4bc8425084225542118957063629444bf8a5b0baa257c2de85fb0c82401c4ad497f92fa109421089550846255c3ff847120d525e612f847112fe0cd419b89791e6a25f452d84c3126a3a4c0398faa936b11a42ec8ade92f30b9c4d589b912f239cc2618013002e43f24bfc25f05ce11c44bf90f31e6a39cc4da8013002e0ce454784c321fb419c8358326a1e7097c5284fab879600e47d54e93879e0fb474f84f092ef3cdc4db4795815e0d6a341c3b914ad097e17390c108e2108c210835f21e6097c3ca8ecf06420c9c009802300ee39cc52b897d135612044bb835b0d06255c1b98375067225bc4318a5b037a3a7c2f4841e92ef108c210850d102f255c1b9896e8f2b097c879807b064d1bde3098183031a1824749434f8c4a0d3c1ec468387aa0d440d24669a0d62a521c1c3011485097e1f490f305ce4304238842508420ee452b897d04be3b5c40390ef135612044b483391d3e296a12fc9df07ce0fa41dc8a4d20ca1bec37b897d2182295c20b90f305ce11c4210825f0ffe0e0c52d84ed1d3e1206248859908b50e0e2108897084a120428e838300be264a240c42101ad097e4ef83e70772293483287010aae0b848608a57082e43cc238842106ea0dcc12f84b3102e13b44bb848114b6136c26b868284bf277c1f383e90772293483286f90e821c0c34983bd138e25f48608a5721e60b9c238835f0a1a43f430c853d14b63a8c51d86690926264c017879508b615c4094825f13d11e56309842110361e5432687f48cd319a48a150fd8a1a108486d862b0b320f4c22d8ff10efd43ce876831b084a108448b50ef884a10844aa50ed8846108448f50eb807a01cc04b44119f2a0544376870f0821439e26084c307dd439680889f4a18f130c22d44bd884a108c03584bd063141ae27884f50a1a19042de862b0b3241aa860c471060a264c4cdce731e6e260c07190d288e3277c238846f08ea430454a830513354306860846f075a2a1485e83b915193ece1888fb3081d430618290d308fa43041dc90c6a1a70eb44cb50c7a0ca1c0c34990bd218e0f044ea50c7806e1c4a860c3b9075a27d44f990bd866a4142859c351009d11c623889de9f2b10942118f9488e311c484dca57060a264a83cd0791d3941962ab8423072911c62388a430602264a828c4230aae103c8608394881f108c210840ea07741547e94471879a293423889e908ba264c018900f9d7a155c21186f90729401e2958a22881f175420749df94be277c803847515360cd41dc8a92a00f277c79b83b913760cdc5494ff980da01cc1ac4311884a108c25b83109f2b019c18949df94be3e544ef899d060a0c0454b8a6508de124c739803d13760f3405f8a8b1fa611bc21284210df61bdc1c1851d09653f5e0a884109fa7108c06f83969f6b0c4c7d9c6dd0e153eae085809c9f2b0f0452f4317896e0c5a7c9c5d708ca137a593c1bb164d3e4603e9064893f015424f4f8d8576180a7bcce5703e11bfe56986ff1939127e24f82fc9ebb3d74118456b88d23fe22b3c56b0ace18aa148c2911f653d9623a8e729ebb02c41084f539e1a124c02780551d153d462b0855f0c553d2e08181091e49224644886110b51062616c81890da619cc7a540c7836e031a334c19f06b5031e33480c69e9b08fc1ef4f4b83623ed27a2c4e31f0602327a1c385015e3e4279fc2b51cc9126e24d862a9e5f436c2594237839608da1f2c4ad07ca224631a88909e27112c0274991887e2642787c4cb06413c0631086170a8d231e31a837b118d129e0dd84a68ec7188430b854a8cab12bc25885ba85a718f43b182d281ff02f432a806081f303fc00280f89407280c0e94eef896e4002776c0df01ba35ca5c1c15102aa300245acf4b1705197e45a865e92a718ec31889529dd711a48594ea388ca3a8a76dc03320a1384629c8e10964b18dc59242d78b7e0b5a418c1b11061243631a890c9d77141c7b243478b860d1a72ec5bd1dd91a160e38684956718bc559494392862baa574c3291a51254647e8951115125a672e837106c225a239ec63b0e7a2ba24aec63b1dd51db609380a70ed91cfe4ae89028a2f3d4439f851691ef23dc4824e1188ea374a32ac65503a5349e2348d66991b005481d4adf8aae15fa4dfcd2b15de0c0469349199a5634c41828aee90e718948a147b98f921b1c06a90c9009d) (q (ReplayFast.packedGroup 6 0x25f6033808a815302bc054832492f31564126496f8a92029427a896b8c8215324b3d0d70139256e14290470409252684c820d00ea08d218fc31f06b12506056823491e302bc286838506b1230e26290b690c319047964083814a151a03bc69f1ad9003e0418077001e334203bc0770666020c6b783391ae21a7c6b6830315f901de041807719a207dc6bb46a389960fa4193469f868a127a03bc083001f230c60a8033067235c419d8d75066635bc0e1869f00ee0d244a4832509ce0f9c2248cef1dda35cc027806505c235b4025800f0d46250234fc08303c223c434f8cef066635bc267807d1cfe083a34fc08312b635b468a8861042e1a7c73e898492b7020c19c8d71066635bc1a288f0929301dc1a483229283218468a48f18672020c6b883331ade139c1c3838919de147405d8d15042e2184356c69f0d5a0912225c44b088612ca461c08306760ef46ba408381060cec1e083b91835226e52e83451ce60044009900305f90e4e10b864881070cec19983390726004c0418e730772230c6c3408387720cec04183bf1b2d020e19d8aff067601248298c7f0106226a1c9c3ad12920e4c19d88f0872725041c9804920a60cec1df83b91b2e020c63f439386760e4c1dc8d7c87270e4c2208e7300220cec199844905fa0d141dc8d8092ab0d1417e494986720cec1dc8d8692830cec1dc8afe87270ee419d839311370eb46c543938726037c1dc83bf20a6226a478c3b91b15230e6c08a5d1af9020e06f82e10066070439d8e9701061a2244dc3330676360463f8d971b160c9c2ab873b07b62822448c6f90735218610b90e0905b15a412a481d88e613c240dc1bd02f1205e06f9069086a41ea36ac6350da61b543a88739112119fe16281150cfd20261fd830b07c710b47c783e28b630de42d8479190122eb23c7c7910f1e00a2407c337066a2eaa404ce09067237d2400c4c3064d1ffe22a844709e91e8e30f83d88def113c22384b28da3230c4954669889211042594237839a08da324c64903cd188e05e808a811f00cc0a7808e8a17119c75a8f3888f711ec3484265859228841328a590a163c244ff89a9148a0ccc31186d10cd228e411d82cb041a12d4133902b13cd1b46510850b13fe068c0cb82cb0da2033411e46d184ca296428589ff13520b24165820d1e12291419984b50c521874482902b0a8e07e44f34669847608e447882a5054e3d12311c26514b2142c4ff89a905923c2452283330596233a285c26514422854334850b147209a42858a3904ce0f22285c2cb0592232c46686230c3a0a8c153828511b6142c518426594420b2416586d1200a285433488cb050a099451846d19472099c13483c88cd3068410b8a148c2706cc0db882c8c1f12e427245df97062d0c0a98b748863085c21845a388d240cc56f456581be155c1cd443180ca159421984310b1f39d4101456583ae153c34484370d3a080a2a7c56503ad149605c849e8707102c0d78fac869f3c6c2a6413f828604fa12fc3830a4a1084212834f04be0d7c2a783cd0776226c84d8425084610844b38fe1093e202440384930b8212cc1f983ef0d8e3d4c43089310426017c4c6898b042e263a2a7c3bf04bd0e0e210834f084a097c2b9861303060634304889b12d60efc1c18ae68a4b097c236847921350d3e12f834f0a4a153c30d86170c3210841af85a30ffe20041d7854506a60c6c17b858e8b47097c1a785250a9e186c30b85730c1e060c304842106be0efc1d783bb0a8a3f841f98e6913be0b9c18d819b08e617bc32f89b908b6206c3fa881d0f46103433445258da20d3c21184210bbe168c4b98641129214944b745a38da21bdc3ac86d90e9a1aec1a784230306063421089490b4622e22efc6d10dee0d3c12f85730c1e108c0c686090842205c32089730bbe252237bc25f0ae6184c30485a48bbf1d343a786bb0e8a177c2d1c2a305560a9c46089411cbe092486c893c8a4b097c2b9861303061824292852b0b451b46211842112e119a62f086d11171153e2c3825e8a8b0d544bb835886a71bdc1ad434f869e0eec12f434f84be108c210835f069e203c1a9854505ee161c4bf89808a8b097c2c3834f084610842a2880f10220d7c5de895506b5151612f847913350d4e12f8587069e15142108423101e20445de83528a8b108c210897912ad0d4e210834f08460d7c4ad434f86be0d3c2a783cd0cd10d3e1a7819b06a6151430f83cf07e50d3e18d825f08420d7c4dc834f0c3e18842b085bd1d26005c22387ff1ce613d44be4e9385ce097c2c7c58f08b50d3e1af839d07e606640ce834f0c560f4c1ad4897828a172414e45a385b2410c2d14545815e068c0cf835f0c563a4c17282f704be10841af88970b8211cc236854510cd3a4e1ec83ed06a9277e7498a5092fb3a4c4be89de9d270cd452d49df8c560fa4528499b88da266a4dcc51505ee0d6a4cdca5705fe290a4c0c95706e63a344b7497f85ce11cc863497984be11cc23c8a5b0656291a09fc13f005125de0cd835107ed25b676e82d492b70d644aac0af10c60dd44ab474b86aa0d5c31286f7833e0f62341c19b07ed19a61aa83570c423e622a7c3ef07e218847cd4471828a3d8a12fc25f084a10842a7868308e225b41ce841720e111c61af847104be19a4341c25f218211c4212842308420d7c4b3889d12e2) (ReplayFast.packedGroup 6 0x394c11786210d2e1fc213bc50903960734729880a846f06e411f8961054608dc3d940a18f56142440385d1103213fc21281cf039607342d58feb045e1dfc1b586210142066c15087e90fde1fd416281cf0396073411f863d036e345c6768ccf05120a2c13b82791d3517460e581cd1ca50dbe197833b17610dae3d5850906de0dac3bf436f8f5614241c0836f100d0dae1b5877c8b670a9c3d945778f320a943d94237839e073414c829b0336188411b45098172146411b450385761ffa276c4050bc112ae1bb84091e8d129e0e781cd056e3c72178c2f11fb9120e4a59072819f006406780950269115e2cb81150ce61af43a8811f165e16940798fd888a70a7414c84cd21491136057900a888b012424690a0887b34ac5748d2e885738cc2ae8d88884f177c68f43e3972636e40a88c2687c306bc0d681ab10a50e0e0a7881686cb18f4594434188d613b219fcb05060636a2187c63f094d0c2e0528f4e85e718842ff42f19cda1c22174c42f0e2a1bc428442e78c623cea172c5970b490b8e30f85fe85b737fc5d483311bcd0b56048854a8443178c7698f22830f38246f58333175904be21285dc825742fc6d541118c6a04aa013c3631835006600c812e803f02442a3401995be04442e6801906be1e2400f87b1225a1c643a886bd0c6e0b8c17282e90b2e43fc59785a509560c0c2ac857f1bae1d04012c6f91ff5007e56f80190f120d7c7e587b08033044417282e705d21d2c56f8637030e0b8c1b282210946006489687190ea243fc3f387e50fc60c2c6f040198c6e009c00f802500321e4c3c5878f07f6109c38c875121fd088617182e51bb5079e0da8f3283173cc42154187882e1e92097c457088a114c226911a825b0ad47d1412b895a3a42088cadf0fbe044466c87ba8223115c2228453089a448c3ef863105aa0b8c17282e705d206d408887a702160f2c1fc84191e76200c40987190e2a16cc33986bd0de21fac095880d025a2b9c1ae882109f202944ae412d8fd602bc7df878282570dc408a8775036a0b6c4048f7f0616061c095812f067e0d0417882f30c220a0402e8648822306d43ef863105aa0b8c17282e705d2044433987191e760fe41e5810b0f4104463ef82d5036a18c421082db05c60b9417481e707960fe479d87190e2a1d44096870513be04843ce8773021e06140c5811108321f8c3f383d90b663d641f085910e460c3c1c185a50b52120c1cc85770879079e079810b023e04543ce412d836a18c421082db05c60ba435e812d0706079c08a8597165e43fc7e8811f0b4a071c06e84610912011c079802f1d3a0f2c33583f90d2a1acc3438f3b219a088438a85031fdd079e318812d07060b8c174879d02160f2c1fc84190fc61f9c0f380df005e03f481a866a8707156c2ba85a483cf06d43188f3b0e2a1c1417282e705d2047c08781851eb20f6418586250fca017c1ae80af0ef504b635e81b505c60ba4096811f022a1e740858c36825b06d4318842105b60b8c17480f3005e0f2c1fc8f3b0e2a1c840f380db01fa19ac359812d070604c409782210ee6016c32242218b2e2cbc4bc85a4825b0b6c17382e908e210643cf87710f3a04b48458fd083cf1c141fc802f05ce0ba41f0838308e210643cf87850f3a3fbc2d48b2f0cfe3f44110848301ba01140f380fd0cde1a6a1c1c2e305ca0ba43f390ff0606375a16ac57307061e5c41181b50c6e0b541dd8a59102a0f8c79d83fb10090f8e38c875107c50b561c188230f2e15cc3d483bb05aa1eea1f1c63707c50b5631b81b505aa0f8e2d285970fd90b563ab87590e3a1b6486182d50ba20a943f9438387c60eec318857305ce0ba41c183ef10221eec3ed8f230e321c5c39087510e8a1b6439387a710260aac2f04727a29e1efa1c1c7271f4e20443c485730b5a0e0c31881b51e761c643a887c305561eea3e1c7a70f7f16943c2c5970f391c9e30f82e505d240322eec5070e4d0f8e3c28573077629643fe8a5901e618c422b8445004a114c226801905ca448c3e381b50b663cec7d6871705461d140be85dd103e02643df87d31fe206f43e1817906160d8c09183e28f0b0eec3c28a59021635f26c3ce170e2d1ff61fe84070ff935f617187c707fa30e23c2c3c31b0d0e0e1c18fad036a1e123d0cd7d0f41361e1718d87102230e26c3c2e505ce0ba46becfa707de06643d14d6d815e0d72691c63d047614d22f0c5b30c661782126c285049a39c477d4c91838200d40338f7498ff00c42338eb503ad306e1fd86f2977b10742c6860290231e8440887a89707051c20f4b6b8c6e109a40fc4d90f7d204640f83ff10291e9617382e920e11e863d08405081620423d0c7a507fa1e8257fcbcd167602f46b041938332064c0bc4ae785ca0b9c286835c95bf115c2228453089a441252ec50d06a9296609d8fa6948b37fc58b83031bb1181605c860492bb0ddc26c895c947324bc66c88b09463324464f4a219f4a434411a4a158be217a43154a09879a0f2a4f3c5eb1481178e15385e287db0fb41e544bf897e130431549df822a3f324b5c50f12d526e6782845b098a08ca4d4c6170ae1266e25f84c51e9d26361958c94863f02cc18f452f931a14bc89b498d9be214ac702498b920e423c495494b9f4a139a101cd231295001e10b84b9219a001c101498186722daa4a4c4c51291))) (q (q (ReplayFast.packedGroup 6 0x28f601d8c808beb17d43154a3582d606fa17ec49705f9289661d8abd060630c250cc211141f114412a44cb899618aa501c3a101e127c67c08cd69293252411849df898a116a4e7c0f10b651fee3fd8b0e937317ac2f9862a9363368c58283011b3d144e2898775068e08424bec09109dd25e60cb81a301a925be2c683a1020a0f2a4b6c0d503461ee24b0c61d0c52151a4aed0530c0d256679580fc92a7107440d48138272204a49fce0522222c6a2dcc4f50b72116a42bc3a107b1208e42b8b0d10462c2242bc8571b620c046dd48579042208e17f8305160d0cfe19f8d9e90430c0c6d7481f86b2127c6ed481982021df240bc4bf142a13d240ad10d220d20364068b92902701c4229820a80f701ec83348119e3a03a43e0480d818202f4584480b883e17047054809822a06e47688fd0900f2b7465a8305198d20160cd819502f1200e64b8ad3060a32720b4c16902c206920adc0cb02b51ff67a8856904e91dee0df81a482b700e43bd815b1cad1fe623a84f48fef17bc7a84099807a02622e3c0230b8d1fd60f88f7902723f0a3f9c02f215d1fc621f844912dd1fae29b8fb9098a252403c87ea8fdf29040f845c78b8e0a7a3f6c46b203612ca3f5c023095e11ac29e8f7b08b517ee2dd85fa8fd308e446447e782a21f6e3ed86908fcb17041f747e38c3218942a547db806619bc33090f8886712dc813431787b2186430f86250c4e152c79740038dba1a4c18b800303ad0afe15f84330fb51f86233846918cd1f7e2ea85a28fbb1b7437c831700160e5a15fc0c1006a0afc3e947db8182019c81487d28faf14ac65147d3806a25f2374c4b70a15050625b86e8811b00cc83e808c827b050409e80288f8f433c7e147c396ee34ac1968d288f83077c27a47bf8f7e152479a80d08f7f420406845339a5614cc69943a588320e923ddd12d1d8e3b12341cacd13bd171618d85c50d060d72103c20702823dcc11947b788ea00623d9c03302a23a723d8c3250646132c1f9477b81961dea3d7c46703a9055e0d682a512da055a3d5c05305f91ea6005800501151e9e5c18e948f4b123434343938dba19843968a0c83870b7c0e1806b07251e8601082108d8b1b7437c86c48f3f00c42d1456b806a15aa3cec46921191e660ea868f0d1a1cd4396857f08763bc23cbc5d51dd51e4e11d85168f1b217c1fe885687ff0ffc20589588eef114422184f08e0b11d427843ed802240fa1f4c3e907d916c63188f6c86c73d9c1b187050e2a429a253c2a7221d11662038b2688ab156423285d7097215fc3a0869d0d66256a1b6c25504ae2ae2050c7770046028415d879901421edc25387b3024e008c1518459088e115422791050c7e16c43de40a18fba02843c6836d0eed1e363bb8023054611642238455089e1ef4882878d0f6d1e3e19d8d328f1b0de42038f4680a7014c72c478b80fa133c1074789816e00a2240c4c308ea124c7398013064e12042e08e9f096511ee05e803108f63ce23c3ced71dc21714039803d21c6026476f841910360edc73446ad8d5a43823c2c0df07351e0e01c815a844b141c11241818c72028c2cb818082b701bc0ad449b8382280a24bc49709351b8e246804b042e0bd43718984803300644dc478180323ea22e0c0190b81120600c8480827f006409f434f80320d3a3bfc0191e9504de00c8136826b006409a4655803219523bec0191fbd1dee00c8ec28eeb006478245c78032171a3b9c0191e511dc600c8f1a8edf00643b7476b80321daa2ddc0190b750e9600c83a489ef006427b4029803200a222dc01908b51d6e2ea84e28d0b03742ac86848eaf18842a64577833a18aa110c633044106be0d7857686df0cd41b744ed855613b23a5c5011a451c9e2de8ed88e3f00d438f46138376184a38ec1b71e991c5e31f8952852301c4148431f8a220c7a12fc25f139d1c2612f8a248d2f097c524468184be29e2324c25f1469184612f8a188bcb097c4f845e384be26c22f0c25f14f9177e12f8a668bbb097c53a45d184be2a022d9c019042a028479245778c62283a1c6c6310bc90dae0da8ab285130ad449f41c5838a3b22051c63921fd008e3de838d00461f2c051837706c61f447a187c0831f003c5c44023888e008c28e81c90396113c25981fa8047028c1c681cf039a0a2478e80a1004611543d987d11e861f2c3e083250f7a397460d87c4826302bc1ac40a386d61ddc3db8577084604c40db80a101460b1c3c387d70c7216cc36b818f022a1eba2bbc2890aee19041c687c50b1a3c822d9c23905b115de37b81c9039607ea1d4d12d08ae1c621c6c1cf039a0a2478e87990f961edc2bb86810f790db611c87b686d7073c0e682891e3a1eca144c1cf039a1edc3ee836b05120aac14c81390f310dae3ee87b708b2111c22a844f22461ebc3eb8633039206cc3ad84570da50a2e12f8a3c843b165c08a82c7084604c40c791310d7e087414042898b661eda13bc32f162d08de318842e81431eac0e581cd20e602843d585090ba20e32050c7ab014208dc2d5836b04ee0db42e88780846f1eac11b85ab0eed08de11b87e10f56028411b81cd0396394c3fb863b0392072c3c687f9225a1c6413cc1fb0ea20ea211bc0a103721eac13c823f12c21eac11b8279047e073c0e68d17050a33b213cc5d10fa108de3d580a1046e073c0e581cd1fd6) (ReplayFast.packedGroup 6 0x1f1c25884af0122033c06d8937014e0a7206dc7c90d8e034415d8093012a008c014845b0202094c50140cf86e2242c3de80a79fe2195424b405d825e128c78f81f9095e12c4067835f070a150c29d867d028e017444288d511ce24a44938903122e0b1c2cb862f224a43fc0d98425014e141c15182a70e9a1d6433f88f50d761c8c0918b2f0b5a44aa02ec683036a172c0da86331e22445c7b782a30e32008c3a8805d22420ea42d3859111da176453c8f2080bb3dbc38a86f10e3219cc31982c1036a10843ea87d911d6246c489892f022a3dac0538f7d1efe101c25381e70ca6017402d830d01b604ca341c87910fa342c44440cf825e07e425180cf0cfb0e7c73a8f191dce0dc42da85cb91be44fc48345b58c66445c7b78a3905461c841d486d911464544476444d924e0e96892890285d31bcc477416d925e0a9c47c412d9d6a21f2067c0d1096202547398979095e06f43dc844d0d8e1f2486784a31e3e242c06787cb110a23544738929124e240c782862f1d0e44944df83a1042e0a8c18b87eb19f5033e06881bd089a242c2588979095e1ee436387c9219e042c06787e30ec60c5c8a190d5074204b41748f050d061ef41fd87c4819f03440de844d121612c404a8e7301aa1b1c4bc87c9219e1ffc68f8fbb02da0e942608e65019e0ba41fc8682835f1efc6ed412f825e3c7c0d781fb1b5e414c1c2835f0c822b9c00f809104b213a44a28811053b0a742da88df119a23f448388a711fe23bc1628115081218dc3b645b58c7e3dbc88b87190e2a3b4c5f586730ea21bc415288a3115623ec450429d90fa39f488b41af825e07ec3208ae7003e09b404881dd0392254c0cc819d026a3764471412f8cfa3c7c1af838503f6172c73a839f03ba2b9c12c81af12c23c04452829d102623544738929115a245c481892711ea0b1c08a81270c66165c2da812e914b06440cc87072219204e34188a511fa102445341af84b2414c26985410a721f0426280e9035e204639f833f04ca37622e5c67d0b96239c1c28f1f03f6249c2cb89290c5e235448b8507084a22140de81c912060774573826d03662054064809309ee3f0447a82a711ad172e78f867d06be0e140fd81bd20a607240ee8ae704b209bc13688150192024c40985cb1e02442c449868307f23e1c0c983cb1e0a0f3447145cba0a60d7c1c285410a7242a440888930d060fe440d8a670b951a0e0da84290e321c5433987510de23c8446d88ed121224bc48e8ebb0c661a0a790c1b508521c5437887190ea219cc3188ed3094e237c466890711f623fa769c7150de21c643a8867311f2237446588f311f71a0c75d467d9e3e034436385490eae02047dd8ed3034e06f41508023053e07ec23b803b1e8223c42a484d32152224c1a7862d035e243c49488ad0cfa23d20d7c8a51212229c47782a9035d229645289151166247447d82a51fd9229666c88a9115622941538fec9da7113406a854901a24204520804f1bb539d643e88851cea3b4a449c87d110a3ad44494f1b82a63a52174c2e910f93c66481892711ce3a5c89246018c821802788c8d511b2342c4644e979d2e240a782c093012a00a2764cec912113bfe73a887c9dcf23f448a8cd9115139860de80231dba03247304edd819a069404a81349db302ac00d80112152395c066809d0b9704ec2e54ebf8556445a449cebf11262c9a769cebf10fe0dc45934ed1835a0b62764c2ad114d3b1e45882ab125d3b0e152903091070c3c49342e990ee221443f8881110618fc0dd82e89d7f222c203887e9d6b222c153887a9d2f3da44944e93854e23d273fc101020e00a2319c6390c6624ba73ecee710d9033e0de810b019d39d644582ab10d9172e0ce85770272172a738c47509ea39cc2de8e6d8026200272cc30119252c7e09a8b1e9c3338640eb4e159202009c47e4d3b83423c4214bcdef1dfe2e9a0bcc2970349033e01180cf02f12cf614b80ed04a92cc65988d5c86530cdc1948ba096632bd41818d3a8b37166c2504b1f827a0af217fcb3105fe38541828b1e85ff0bfc1808b3c961b0af412b8b0c9ca713341064e179c2e2e4223cc4791ce5385e1998da09bb311dc829826f04da0f341e988170795204e40990dc9baf19042fe4db18bd6130427a4ab3a1ee2aca16ac64105a936be32080910a99279e0f081a103e2279c3664d9f8efa43d2693c4671a4d362e78689be9afb12bc29b853f08d6028422d84c306b22152691c115202e3f42667cccf2131347e23584f4999f0adc8374cb59f02116a651c6371e323f6a524cf5114910a8615082bc983700f41e54bb18746107a2d4c6350b51134677084d0973f12fc27845038cd242920b6c17302be05b404980950f921f1c2818029074203c413183ca94f30b243158ebf14f12e4e0828028892f190424b862a8543095c1504b83812604da594d01307952c362e4913c8b9712fc2e54b078c82151a383c7070139125e24b85990ee5007e320801e95d3065c0d180cc95cf099c0fd47578c2e1d5a56fc3d515712b36321862a8beb3c447bc45ed8bda17d2540c9a3032a2a0255cc0cb01920692559c9a3221a43d40de8a81a04a11247bc4471883e0eac2384a7d973e2ea41818aa494f3170c22d4a759f02166c22d4a67879e0f2a52cc47520dd20a60da882886c7101c1b14a498ace0f2a15cc5c10571)) (q (ReplayFast.packedGroup 6 0x238e58e83051c0d235e026835c91770ec417c83d88f1302cc3c442f38c360bca416ca4f08d2075c7fb879c8f7f03ac41642e38c320b8a2cdc2f70b35059685d87be82bb05940ae81a4916f006c40048a5829e2f2a313c6d507bd141e23484631c0d0fc62838a4f03ae118c16d413b82760fc2312c61f0c4a189c041488199162f5c0a88b5890ef247447f82a711e5204e58d833b1549204658e8ddf0606381a3d0c4cd052a1e84416480f8b820fda161c59705852036423808511591eae1558f4680eb0d343d5405380a6069403a80289007215469547ff901a03040618aa28ff32dd468e80bf15d91fae1b88375108d1d667bd87588fb342b434647d79cb22b4a3eac84106fa243a3e5c93f14fa0cec52247c58caa3ada3dfc34903491ef6484830f12511eee3188d8705cd02de08c80b68f7302f45d343a9836a0ea205bc0b71a0d1ede02f88791112239443e478f907e0c3c423477f832a1dfc0bb420b914e021441f41438f1e107c238814304151e3e2388e5301551e0680c89f08b13066c02b45838b06162422d477399ae3dec784476d9542038c579416f82de026a3b5c01907111d7e86d845a8eb33ddc22d458181d609522bdc581086a15ea1efc1b307bd1c960868b9285b30f7c16c890d12e91bd61998de28c670c3c48242978ebe203c7008339174d07be0f78633052d1bce2348e508de324a474989028d7731b464b46b98d722e9c0a98b488d7305540a78c3882d73e44740416382d6058c0d246a7806e1f7a345c4c3217504fe09f83f68d0734746a98d1719da11546a840ed82ce057c0d240eb81d603b233fc01909e5144628884f28b7700642dd84f28cfb2d2461e833318650c86263832089972ddc3c78d2e858b0b1469444c7898e132a319cba306623782196c6330cfa0cb45c2467d86720cac5bd463396fa35041998d50865b0cb46a345cb9b722eec0a78c4e8b8b17c42f480828b87225c7c842c5858a34ca2ddc09114290b161998b76824f0b1408a81271ebd16de77c8f090c0916d610a878a8b5b188404882a08b573e4444b82128b0b244c43f88fd0f76243a2b6c7750469144623985ef173d141e64a8c9b06622d6a268c32b0fad0afe19682be894f0bc43db41ef86be07ba243c4c31ce111361138a8087ff00644be438588120ffa172c63905c90e0e7f5878086530bc43b541338b8604ca103c5110b8902c60588206861b15b459e42f18b56028216ac4eb09d20064050845a858f078469d421d8b6e0872160c2df192103fe01880fe853b0064874429b80324532144c037070509ee763890684a70df417842258a76150c2bb41fd928e102c45b41ef86520a5a0e9c6b909bd06ee5bb8d2b067234ca076c0ed034906be8308f831d4d05b6011877c826f011c24490a08267094414d41218b8215c2067cb2904e902ae705841e80bb13dc1e6805680a3101c20488ba805713ac067401f9ec23c3200cc05d005607840d081cb00a2190400f853909d6048405681ed0156006200fc05100ba07dc00f4121805601741c2835f03c204cc44288d5124e240c48b88e70c723a1c0d981151fa21afc33a86f502420c0c75d413380560d7c02e81e102da00ac1af805d0a7201441c281e10342072c88b82a3026612740f78a150a0a0a740de8e611f0e3c147314133805601740e5805103c206842758539019f19043b980ab8b763e02041ca750c55014602e81f703e607840d081cb00a23d2405681eb01063cb40558885124e240c78c88e7125206f476e8ab31e0a092c15380eb0546397c47a40ab80560d7c02e81e102da01740f081a100a207ac015835f03e602b406780cd0a1e435c0e581bb1ede1c6435e80ab026e16d2055c05100ba07ac05681e10342072c73a888910f23b742cb8e6a8107085402e81f703e600ac1c2849f0a3a02ec4cd87f909ea197437f845d090d0146015805d03ee0e1424f81e100a2020c31680ab110a23544938903122e239c49482c7084a141c12585971fa21aec35e874d0e4a173c17240ab80ba00ac1c2849f03ee0d7c0f98051010618b478081e1019e02ac224813302db21f446f8b0f120d04ce0dd81330b6a39d2099cf6f0e2a1a9c88b82a302da04cc14490a51cc904ce7b781331da505b643b8881112607f411240ab80ba07c4055802b070a127c0fb835f00a2020c31681e1034203347bc87f51f8604ec44991291da604cc47f8e15119904ce88b816d054e048e58788ec81073f8c2a3808311a23a8432e405180ba07cc0f08a4103e202ac0288123110a249c4818f1911ce24a40de8fc1025f3a4c1254123805601740f9835f03c2048c067c1a7037a39d42da80cf161e237a091c02b00ba07cc0fb8385093e29040f880111eca1bfc055801d0a7215040f081a1019a3b647bc87f51f861e0c1e7882d028e289401b8fe90d2219bc77680fc805701740fb854901a242040f9851d017606bc24f89e111e208548258f4100562464401824501b71a2c0e940cf9472241a053ce5d123d01760978f1f00ba07e4053835f070a14fc06780db053a1cfc442844d11cd036e15b85bf0b1a375a067c4b1095e024432082bb1daa008c32a8dd70b0a09c412e845b102a09ec7ff84d0814f1b1c16a84e901a2429416b89790f921f1c25884af014e221447389271206449406d873e814f1b1c16a84e901a2429416b89790f92) (ReplayFast.packedGroup 6 0x1a7c41b83cd077228c40c385a3174a1bd46fd427b824a04d20c0ce7504f63a5c58788a3158e237a09ac603118a450a093c05d03f60a8c0f0835f00ff00640b68181222e241c46f8aad10f901760f9807f0076017423b826704b20ffc09a86c7054a420409342a58032206c20e84f2824f250436384531e8204c43e48707034e246400c82fb094212646d18beb11ee1cfc1528421225a233446f88ef11fe049c38a413588ee0ffc01d81c91e6e04d20efc4090e6d04d600c84f3019604d438383d7142a11c41e5413583be120c09a41df812613dc55c405d80fe00ec0e4826703be096402e86c709de39cc36387c9123214a440d90cf11a63c12294c6c708a6029400c809d1ff21264101852f11ed080e101816c89df07cc05689411bba188487d41cd8032126202ec25903be099c03f803b03e6072479b80c9039a01742c484ee80bb14a404980c90b1e206c1e5805d0269163e04980c909ee05a2294c0a50196032400c809d0e0e01cc1ea8fc6839b01c486e809d027207344a0845289df3cdc68d44a19346229a241c019016e0e1a238c3d10e0d03361e985ec80ff01fc066804180823d92066c07f003213cc03f826708e20f2c23b801909de034427884c3019a0e1c0ca83cd06b911c600c807f08ee17a42f884f11ba6130c315801901a203341c38195026f0f4c1ae407fa0a6072413387b900fe04dc21384cb115104de03f82670c0607243dc910d03e6006405d8471090609643c58299026e23dc1528ec8855b0ab448444718eba0fa600c80a51282050a17dc0190ea5050e47e8529122101fe133807f03e6346c0e487b9221a006412c8d310286120c3c5829911ee12b45f54143858a25443b2847080ff07cc052894101a20eac0e482670f720494886801903be077412c80f100fe050c20f864307d218ac1c382c3863618920a1c0d1024a00644628387068a450a03fc77d014a00641618143083e190c40580ab00fe187c01482fb09410b0e1fc84170eca25d443a873f17d623dc48682a5114e233448088ef0586237a152c23b11420a944654171842e012c2c7416d8032221c492911f120905760b8816d02b917f630d86210bf90bb617685b6934743c44574975921e23f44a8910e926f072c02a8028904336ec4108b088303239c4818927030224c649284ad124d0a4e03c80eb0526286246ac62507b1234e1d580f0918b186430f902d1f0904ce0998e0708ca3812099c45f026504de09b8daa8267118470440e981d204ca09bcda9160a335409b8cf291832bf41828d768a0707ec7d28502917b1e346a6488f8666379a43ace171b55033600c80cd01a10a3e1478a0f1c251fe6231846108be332a39bc91f154e243a379c4ad0da9033639b80cc826704cc22d461389e61ddc83687f88957241c458892b122612ac493412983ae04a4379441582a210520dcc6130371219630988650362214a2c4cd3519d6345422a8d3287ef067c0788788827f0fdc2c4813e90df10640be48639076212c2cb8863104d219630981b9111d21664288ecb10b1218e423909110950ba617482cc86c73bb474a42e990860ba446d88d506c6232a174c23905d1210e480823911a520e66d48e071aee340422a8e0484ef2c6c13b8b1090532c6c5888333154906e60dc8828906f218c43f4027907a20e44218845108e009c420480d9076212c41b882684172034105845910990886426883f108e088441e486392262384587890e906f2c3c423483587a612fa419cb0d083d2096412886e8feb0fcc3c647d78816102442f47c7906a20cc2038836858f0b1c0f847ada22e01423c6c38510ea22f446284011181144e28988630f5a2162289c5130f191eb6200886a894318ac25085c08243107c5d88120818324dc06089748a27101c1fd8864839b0734289459b8f8e0fb227ec5d709f915b63eb8c96870b0e143d6404d8c0a013228ac2f10ad9132628a859a889b066c226422b899208aa3e8c1cd13bd1e6605080190fa10176008805c82b7268c0ad42c985921fd209bc527026d1b3e00c8d7c8a27144c36744fd88ca1e6227dc4fb09fa1a1a077c90901de24b2161c501058518ce27f893089df0bcc27745cb8c662492187c8cd061e23521f1c3e30b95030606180c115552ace47e8e0f12212a9e20188ac954713144a28f7095033c9c3b7489791f6225c2db4a7d90fa0c3c4424a7991be0c3c4734a75a082026c7c4825494731e843154a25814a08c449c49f1908e249411f890292970f4c50a477592961e2a115c22b204916ce2d987750465189630c86248ff30b5c12a47ad8f5a1fe24e7c1a30c520d624becac102a22a9a026c35506ae01343cd4979956e303c1818c0487c7254c1f1497595ea02fc5c0497395e234dc1818d4e8a0f141c650846119391b0601a86c086b71e241ad496180f2014a4afc46320d123c63ff89e091c7238c6fa47ff9df223c424f843f22891fe64af840312e508be3ff87f8821308bc084495382a605545a645ef8bce17bc79749479296084a1d3cb1d017a2eb2117c329074e16cc117491b9236303249bcd4d177602f4596491d8c6e16920e1c4890385246e56280bd169d0e2e7d28941071523ee77c8f910c091ee68868103220d07f63dc8b1680a301440fe48f3817a2da2478cef9093e0ca4789822e821308bc0cd819f139d040e08181091b3d))))) (q (q (q (ReplayFast.packedGroup 6 0x259c361404d803a1e0c054826d04b6007c0118039019206f404e807100e60a640fd81e111e20134114816b0405032601c87c901aa206438340a9803a007c054810b026102a600e80c90196039c136801f004600e400c81fb0f06056c55c8e57005201cc1c388f11df223441ae401f84d2007600e80a901a2007c40a813186be07dc0fc84a305b202de052894100320fa402e84a1081204c400c805d05f606d42168719016e1c6a054c01d003219a405483f9003e07dc0fc84a302da1b1c3e4859b026a140c8528f0d10e6250209ac59b03f209d41fc8019089604d40578169191a09541b682d7083d04d600c86690a3607e40fb907309461264786822905f601740da8429026a1c6438d8717016f1ce405b416d80320d7c1c38fa505b20bec02e81b508521c6438d8739016e04c6486863b125502de2c480b708ae237c3a588c8816f241c3a588d88153007c00e80a90d8e1f242cd86c71036323400c86690a36180c22581f703f209d412a80b70a06429414a84991dae25041fa80a5117902de363881b191a0064225827504aa19a428d8f3506da0a7c7678621026212647868229039e0fa2054c01f003a0064334851b0c063cd40fc835f0192032c321827505b202940bc405d92063334492401f803a07e402e81f7003e02a402180d106be0494886809112820adc15d82570546006437b81a9070e0e7c0b682c900fe03345018d6d05f6128405b82a100521024887863b063a233446f88ef120e240410d821c835300640a182d1122502a600c846f0966124c24881251d410176054801d03ee007c79a80810122250415b82bb054601744df80cd819a282202ec01907d20bec25081a9024e0172054c35f003a07dc00f809112820adc04082bb05460b241af894100320fa417d84a1035201761508409164e19e200fc01d03ee007c068835f00ba0a6c7d282c880bb03441af82a303ee128c00c80a512820a6c05790f5073e09ec15087ad164e2b8c890401f8032007433481f71e6a017436387c90b3602a400f82bd214a02b451089be803f1f2436381bd2192007c4df42bd8d8e3cd458685ad1d9e04c46c540a9803a01743e486c70b363cd400c8669068207dc0fc80a507d2250485282bd037a03b40b990c9003e02a44b481ce857b07e40fb80a51282006433490a507d23cd41a08b0d1d9e04c478689691066073e772913b03aa1a2434a8cfb19ba085c4c28dd480bb00641af80c901960e1c00c801d03f207dc2818fa51e6a19a437b80b717062c344198ecf141235b405282c8803b007402e80d081d7006445788b1114621b43fd88ac80bb017400e80eb039e0af484081cf01220074149894b1bb50af612b816b8c06105c0fd87c9026a127c4f0816b11e108a600c849905b1080e00c882305fe23dc2958180839f03ac00e805d0406073a093c229024d073e00c8257039e07ec06886c70f9207844f0859b0f3607c43ca849d093220840c088571e09080e12b801903f60344363904b03c207b432184f3057a080c24c81808407006427981cd04050af67408ef90a32438c23f87728407080c68e42a19262239c49388e512050a4e5048dda852323046b8422986e20dcc4924127921e0dec48840eb81d6017400e87c90d8e03442cd80d103f607c44f0843f061103ae02e8275003a034400c834300ba07ec0f581ed003a412c06882f1015a09d4646852f007a11fc07582b701223e7c7a784e7103d03ae068829120961b1c1788019057a0a843218209045232d200ec0eb003240743bb805d03f60f44048812704ea0e1c14989e103e235b400d801d10021e2c1b6429381d600643bb805d03f60ffc1e88091024e09d40f58f4f0526010c5408021049e4262149c3d101223d3c02e8019070e02bc075812704ea032c1498ab908860f5c2dd44439f920ffe02e812704ea03ac00c84750e0a130400c906d203a1ddc0fd899b03e2004400e82550c26442c88643d18cfe03aa0bcc7bf14ce0f2c31583d102f10d0e27982b70122230c7a742d1803223f443f891103661bcc16842d9803229e4169890d14fa0ea416c81b312050b66169890d0752115c48186d305b10b4e441890685930a8c00c8585061e29e40b68501059213643de82bb073e12ac25688c706ca240a164c53105a6241a13dc8d9120e244c49588b10da23d52075c05d03f609ec07582c904ea032c06488f105262b7a164c9e10522015406580c903960d0c5c1801907a60ffc56640eb8a0e197413d80cb01920174277827501d607ec01e8f370396110c164825503d602c401444ef80ba141c13d81fb0a52197406584ee8a53141c13d865d003214a41c3452f95b63c14014896700e216b2294c5b70c0a0ad4871450784f601740fd812704ea14a417d80cb0192017413a80eb03c20d7c29785068b1323a449583a91249141e283801900fe24fc37f881103aa175c347868d0e6a1cb43b3857b0876164c4868fcf09be06d429391208a5f0b2479b45298196032407580a500ba07ec0e581eb21ae3d3c0148293007a2ae47a7801907a20f5c1e58a390c860e1c20b88fa859310fc22182c904a913be79b803d087e2b6c7bc44839a720c0c6ab447195f20c0c69e43ff87aa0f4c1e687070bda306a148c62105223d3a152c8db121208ec496427b80ba049c0fd910d220e39540f0835f00fe06042e6860304f6) (q (ReplayFast.packedGroup 6 0xee460f8d97075a05446c880df0119059e6bd82a11b3a0a5468c8b03017a059a150c1f71b360a846bf830316050a866bd82b71b060a8458142b7852a346444d8d8901862c0a14acb0303ee366c12a8c8320221a4433082951af6360c1508d9d21022e3c1dc87d30662365a150c255190607dc6cd8d1920220516346872d1dde0cbc0a2429b842a278214ccf351af50a5618183051af635fc44d8d8884f705440754269817a2c0a12acd7b008209b413382551af6307c6b58b8f029e367400783b91b2e05f430185db117d096e1f38f9084ab42ac6bd4167a1022e3a03ac16700ea03b2129c5db1c0509062fe8b0684533c5c896404b85ea01240258ae0844f119c70c4221987a30e41978c32843b00641858142843700d42e98ea88407109c075417b82ee09a40bd41ef881a102449441e78c8211b42f384e90a6e1fdc3af41d583c23e920e7c23f0de61c72075c0eb10d906260f0894081d722b40e788b30c6203ac457837b22521c8436c8189116103ae4568019105e075407541cf914e07bc45888ad0c7e17347b787190d7a1d44451811501463f2c1728b2f03ce00bc23081b18ab203744ac4189914e22bc45684ad1d8a22bc31a81cf114e128411f882f1282078474388a2818f06c402f86390312031a0e7c0a5039e080c45780190a1a20bc455886d00be06c473386650ce63efc4514203916212b40e780a509f221b445381b306c9073e0e788ab0a1a22bc1b988a8839f0da41b381ce83df22b40eac8a906ee0de40e7c8af003220ba0d4c1150b61062e31b8631125d0606261881c82f306d40c5811e82e333744c08ce282db12e4102416b88d2075434787350afa3fcc2ab8d8482cb1f3c2fe415d806a0d2c043415b891a05c20abcdf31bc20cbc6f741458772365a098c49312a9043e257853d0a7e008c239845b12fe043c098859104ca12fa087c53d095e11cc011845b0a7e1f4400c810b03f2043c1e484be821f1644251857303ee0ca408787eb1a5638ec3bc81b9224104c62518019013615cc08783bb03dd043e42089131946243a086c76b070d04263ab90fa81d302946ed881f0a4a278205bc10301d213cc48c8103014224e40528ddb0b1a252c3ff8a0912de042c08680b7070503a6081891902061d5c3f880a50a9a1904854810309a602846ed83d5026207ec136826f04ce11dc12c81dd0526181c3e880e902120fe4096822100be043a098c49f13c223c41138f9f1d023e440a290d50ef5043e06687eb0599040e080805380a606840f0810320a607ea081c26500a7014c080c53f0fd903363bc8e3b019a3f2c56840f1826a03c453e8a7905a63f2c1d240f18ef238ec73b8b251ed6033646488df04a620ea064cfbf1f5e2cba054c82b224a2172029c01504de16342c381fb0722150429c84730142290427a83890fa225fc2608ef911e2235c3664027804e210c166887705d20fec2008928802b00541f6809b07220e242a0805304ce0ad44618ef913ce07ea029c015013602a41c885390a820e24029825903e6043a029c2750ffa07ec02981011f761e8486a88fa80a70fb477c8a750fdd005605481310722150429c81f3002a010c064805301420e2406683cb073a0e8447d878913ce22dc1ae40cd8bf228d41d58a4102061a2c0ab8f7907ae0bb447d405384ae028450489e100aa0f341ea87ff019a28d458f80f100a5032605481310722150429c81f3002a09d408085390a8207841af838902b6299c0be80cf0a0a03220adc0a10756040c261815b09d617120adc1e11482032443788fb12f62002081c60506ba066c0ca819f0f4617d2080c9e10ffe0f4c51c4015814211d47b281030712004400a87fd04ea040477c8105061a1b320abc4c3146a059209ac83f1076212c8928826826302a41c881fb04b2043e0ee85390a8202841c484c900561f0426184bf106a0d741e7819b07ed041e59980e31555041613a87fd04aa1d647858a40820711d46d88f650712004400986cd199e3be2080c7d1093a28e2075c86d115a228c458805f1f95039e02f8a7c81ab18dc1d440cba1ce1e32054c3910782096c134835f01960e240548ef901aa0ef417140d584da03cc0fd81e111e2042c1d883d9073e043c32e880d0ef239dc691805f1f8a239a054c38909d213ac29c80a1154602a47d290c5092d032e1e0835f019609b413481fb03c223c408580c881530e240548897204902de0df80b681970434082810b0a7209b412d8269014207ec0df844d016e02a2064c181067d02a60548388816f24dc1ea896081530d7444b85aa809b18644d4401f803a007c026910d024a09a403f813101a1024628083e4809b007c068801d04d2008c00f8103009a007400f83bd04d2006427982e306be09b4048901d03f607c409288bb0535024600c84f3012240743bb810504d2008c086877d04da096c07982151282129c7a7910d03c21d9441b8f09077a443405d8ab51e7a0b6c1f880eb0d1a077c3578245048214b40ab88dd11f223d43fd887a809b0074134801f221a0494026807f837a05ec080810702b9013600e826d03f60784134835f00fe06041de8602803f006402687ed009a07dc25180a9003a09b412d801f004600e400c80c9037a02740388127016e1a0a026c0a9003a007c011804d037a0322026c01d0072013400c84f3012209b400c901d03f6) (ReplayFast.packedGroup 6 0x43e239906c81cf11d4822408b806200dc560402781ce1e3a00ecc3f002b009c79a801513ba0074629807981a2219a00ec01d0721009e0138aca80830ccc0338f39028212dc199821b080a3d5a013cc1318ca009c5aa8303188242046338527060a0484629869f18960ee482984b718c22f9c1978c7e804f319401680bd00f2319c08780271896019c04586610d2240440208be6821f009c0b18c4a804f3194013905e80f30c0c620807906720ccc09f8c5280f30c0c620852708be02f40168081002a06bc625889b01a2216a00acc3f1596304c03c8b55017a00b400a8c670a3a414c5f387e11e721a4434686610d5e091410a83b918c20cec63f89fd011612d45fe8063041d01e603c8be7215630fa084c345021901e661f810918963cd400a80791595042661f8acb002a1f8401881d70d1a1cb4633851d1d4e0cbc0b0407998ca1524013c3031136310200ac01516aa420461f40159596009c0878be7182602f40f9801918263194565851d13ba2fb402384890d32085410b8bfd1f723dc403c80150211043e565802718ca043c28e8c13017a425c181868d18821abc14d8244804f02040134163866205861dc8c60827f226c625413d821a1522090c10f20a62f9a087c03120be1c4c3449057021e2d5461f889b2102312c63383b9075a318462d832f07ba1f72087d05700621c4c346872d0d22198434486dd20be118c0878c67187e226c5068c4a821f2fb42318c3f1eca004c01887130d121a5424480470a9e08547dc8bfd15b2304a082c3cd178503c6132801e81970ee4059c09f0042006405981e1034202da059c0190042014c05081fb215211dc1a7861d016d027e04f84eb00420064081905303f639cc00886410a9a25ac3cd409f8c82008400c80b700a618a42a6405782fa080a010c0190042009c88a80210776009c1dc81f9003205bc1e48e8508d614dc29e80a10136410427a8161098a0412013c021077a07e429b853d013e03c43fe80f101660064050853d0a7e14dc23584af00420ee40fc809f0196116c3e882d5021e059c40b84c304ea07dc41a804304620d541e783d7027e26c401381910336160402b813c804f00642e3887706c2009a078c0b3003214fc29b846b00420ee40fc80cb054641d409a81f7046239dc02f8375162502ce065809f00420ee4257846b0a6e14fc29e801901421f0c261845b01e217e42b48f510ace16647c082b91e1e1a8c1a980b307aa058c09040f18a7a027c29b8019014212bc23580cb00420ee429f87c30986116c0fc87fc819700840fc8019019617e4251884112262454317887f1d222382065c3bb1082244c13a824911c2032443f409f80420ee41324021813e004c2358e730042006c03184af0a7e006405080cb01e2116c3e885b3063e3c340bb82cd100505de26184b5087a375467d815b03ee3372078c46b095e027c0098e730a6e09948548019014200aa065c019014211ac2578167013e004c73980210a6e14fc42a817706b642a41328496813f12bc235853d0032028407880cb08a242a40f48195013e215431282b6813f14fc14c80eb0e6e077c04f41958a7a11ac25780cb08a214dc00c80a10355032e00c80f1014211ac25781670a7e0b540bb82990f1a0e7406541778d9e068c0bb40f182160064050846b095e059c15e81f901e20f2474f825514cd05de74f8019014212bc235845b098614fc42a83d314b903c684080f10d9e066c0ca817681e314fc07842bd88d612bc29e845121520aec0f441ab8c4a06aa15bc5370a7e26e419389ce83d30064050858303d106ae2e085771d99032e257846b0032028422d82d5019503c61dc801905320f0484082b703f204d414c83c121020adc00c822f03f214dc0fb84a3035603ac15d82b5129203c402f8e7714f906ae0d587b712f90ade1518953054305f40754299894600646f790810182218a14ac3c104c9079e23981e70bdd04962358991096501fe40a910d024a01fa115c35504560d5a134c4c30e090956135810e83d3059c2ff84f482cf13042dc414588da12ca054c02f0b4500060008d890152366c1828b02815335ec1e0808d9a3235ec0468c1f0152360c2378255190600046c48f371ce62e3c00882bf067a3c32054c16719a62c0c02380011b12030c2378255190628dc79b8b8f01a202842408d9d08ce14ac79c800f0a161a24346914b086e1a54357814f03d202a4123408d800236246bf83011605000668c8255190602346ce846700021a248588d7b0782307a000c0011b0605140b38cd30d2a26146bf889b1af500060a2816719a609a45c78d7b1e6a366c00086890d2a41645814001811a36740008d7b065e365c12a8c8308ce42c41e38c1e800309a45c7814504aa320c0468d9d08ce059c669829503ae35ec0008f351b363bbc75290cc852b02346ce825519061a343968a3708ce3a9c28e801f072109a60468d9d04aa320c23380351e721a2434883930d19051612a8c83011a36742338145171e003c79c86910d1a198439682691b0610cc3e9426982ce334c10b85b519e105160b38cd3042e33c410a81450f16360a0a2c08d1b3a0a646cd8d7b028a0954641808d0f5e3672046cd7b210235ec046825519062e3c01a816719a611d41dc8e731606365c0098047075a0cc46c188011fc2251c2188cf0811b2e3c6bd82690782))) (q (q (ReplayFast.packedGroup 6 0x28f4689803b038a023c017800701ba450471581f303f2359c6748e51008e070a035c26f016e016454c801e80b3414c02c826f1a6901660fc805904de414c47180f120c602dc133826f10822124413884b107609042cb884706d6213202cc08f04de02f48298bad03f202ec51e9053031e0714047802f000e03740e3826f00b220444718d05021237ac16f829b00d63e5a0c7d053031e099c1378dac831f099c829818f03f20cfa0c7c267038a001c047824d20a602dc12a82590ab200bc06e81c7031e368c0fc8da90212368416f84b700ce3aac1484259a0a602dc1338daa849b02dc133824d173600ec35a8267016e36ac126c1f920a6099c1268147067e0a6430382670972119412c429997220324679424d84ce09340fc895c849b119412684b904ce414c0fc833f04b309640848da084b3099c8298da9000e15640e2808f005e03740e38259052307cc66a425985be01ac755424d88ca0714047802f000e06c42ea824d04ce096415f83b9172d09661dc8cf4849b099c5c882bf19e5063e0478267060a414c0fc8da8811f099c8298b05049a414c003826f011e2c74829845515c9023e126905304ce09bc136808f163a09640c782a084b3051c0648a9c811f414c1378b1d049a414c05b81c5057e2a9476d808f1629093682980b71635023e12d8829011e2c420c7c5d708ca001c05b81c504ce096422a8ae503f2093413b8298819300ec7ea40778066053c0d8400f8092123456c400783f2096405b8007001e0ee46bc400f800e0ee412c8d7704b209bc000800f000e0714132801f1a2a149c03b83ab1ae501de2eb85571db6074c5c484b9147a33ba007c00704b2099c1dc8d68800f0964133800720a635a2003c29104b2071405b826f00020adc064826720a62bf48298d7920a6003c197818f1ade093468a8cef0a4e12e47c9872b0d3a1a540038cd1060601da007c00f171a00ec35a8d748193099c05b826f0c06096400082bd1b2a175c06442bd84b209bc0008267016e180c2ec80c992ca12b44b1801910be24ec0648898856f364c6cc8b0108ca00bc8578d8d075a35da148c25920a60a420bac1752205023e25b80671de23e0c047429b850a01ac0b6429983621564017857f16362c4458c8743096e1cb48008aee85270a4c0a9815117310a4e4528dc6851b00cc0178aa484ab11946d5420f82a6053c5e641df829e00cc06e8559050a0a3407e409d88aa02746f441c9829e03aa05bc0f120a602dc137826d03f2040c149841d019613ca078d05301e102de0e4905304de07e40ef8265016d0726829826f0391077e574801e83bb176462f41c583be42ac13681c503ba30f20efc26f04da07140ee8ac913b2099c5a98c11017a007c0ef83b91879077e5a98c2f003a317c301817d0bb21ed20eec47703ba39cc0fc826d01e2040c0ef8c3a81e309bc07841c5a0a609b40fc8c3b038a077e61a83051579071613681f91876071455e8303021230c20e2c26d20a630cc13684d3038a414c33e826f003a083c2eb8465096e139439886611692300c0338abd005a188a0e2c26f04da007410785d704b2095414c81c507660a6c0ef82b7182e306425b855703a507160fc825504de09b400e820f04b20af40498c15053615642eb846518662fd436f828505720714395874120b63e4a15ec26f04da00741078259057e2fd415e8c14857f09bc14d42bd8bae119425c860f0e560ae634e86b30ab2256a14cc26704de0954136820f21560a6215bc5d70ab211540e984b717ed0a6e51e89ff003d077e0ef85270536115479a8c1c85373cd45fd429989a6180c00e85d70442245212ac20f04de09b400e826704b2093412a829908aa07e45fd429984da096412a81f91839095612c8267049a083c137826d003a09540efc1df17fd095612c8267049a09bc136801d041e175c293825517e212e40e9855718320eb460a425588aa42ac5fa41d388ca074c2bf424d899e170c85b421b85ba1e92107c26d04ce080e8298c2083d3022c5ee802f15ad077e22a8bee83b31cd43b341b983220ce419d80930372226c68441b9877238d20c8c19120a62d920cac46703b106460c88194800b00140eb41ab85ea10e43b44191877e2f4439d8191075a2f120c8c68f0e6a155c3b483b91795024e0c88333012606ac5d4419587822d42049c1ab0126381c1dd8194812706440d58a570656294c0ca8093096e06e461d8b1903be051c0b98da91dee175c348868f0d1a19bc39a86cb0e5a03e43b3857b05663e4c2aa85530c6a189c29087230e9a16a20efc1ab0ae60726132801f013506e61de8194835f01c475c41ab877206560498191065e37fc1e083ad077e343c62e8e3f0e523932004cffd001242e2049c191065e024c6ff9053198103ee06e855901f5024e1dc8c9d01260ef461d409383220ccc5d48267012609bc6d48a3d1a02381c04e82591aed027606e85590499024e1998ba9065637c4133803b0392099436d8ab9013a024c27b409d8076134c04e807104de096441c419183222ed419d8e230772223a0c8cde703220f0462341918322414c65541919fce38a41dc83ad1c46387c2ea817708063baa0bbd0550ac90106233804082df06e443241679902043e00c810e82c706f45c141618a9a00842a541418a9a040c2a3413f9f4a0432087d005021e007a090c0ad0a29) (ReplayFast.packedGroup 6 0x26844c190110d121b7418184bd135a2694262906d042213d42df81c284d3178c126c5df049a099e1dc8680849b108c21083311f2a1bb4328870f049a3f5c12f424d876e41942ee40a981521a5c134809f01cd02a6125824d015211d451140a9898613d42e6898f14460f0482983ad138627940548a28849b0934261902100a700640294265814a13c427a851d0a821e6487685bd0105096e1d689b284b30eb45344255875a1772053c01f04b2095412d84f3014e295477c8938814f026c2118421014d096e12c83910e11096612c90811445096612a8019084a108448b8ef91c750956461810f0136108c210891f0b924352125c2551536092c4dd908114bd09361268421072202947a7805c849b043c1c8424b84b2095454d824b14de26742e8824d143a0f14532830320462a5a126c0650382297c1258a6f133a00b42e883c11136007453282dd009209347e980df2125092e12a8a9b0846297c1e0847520a600744fd824b06622a4c1d98a8b1fa60a2437e8a3f0dd641d425e8a1c84ab095412cc9fb20a6297a12aca5f133a00c4233825513763af42e88f35152e109421186dd0df20c0c532889b14de12dc1888319065e002c549839707662a2a12ac3c1003a3ce434486f91fa609361d68a8a849703ec517423b814a0582116c16321e908ae3ae80fa804b17dc011802482531c4c094421d997205445ef4111920e21f4482811111bd079e4f081fa804b00940f3407f804a01fa03ac02500e9007e012801e82d300940b44163804a058a076c02501d9080e01284c68403009419041f3804a1442015c0250055073601289b88107009404141c7804a29220e2c0251571070e0128496834b009417e41a3804a3d420d0c0250ad10676012862a832f00940d2418f870a1e5a0c4c19f1b7905ee7ae8514828706cc7c541339d860ab207dc9130266238405280fb10fe050c47e8ab30312092a099c17b0266078441b417b80321f52099c13302eb001c0fd41338032210447084a30266244a0b6cb2f05ca09240a7c57301a5050e55988fd059e244443f891307d212b40f08e8711c104ce2cb8cc9121d03ee47e88cf0472210400c814281e3066c1a4880e81a7001c13a40b79f7a1e2c115408f811e30b46108f35168e2aec1018bd7013a30bc79c86910cc2027461780b7184e3bcc5f9820317ae119c01a86a9184a0ce405f87a90d121be4610808f185a11bc1808c230926335c2a883cd073230a205bcc2101e2027461780d30676418c346872d013a30bc610875b077e0072047c20317ae027461780b7185604cc613808f168e010407d8c24811f04cc61380b71856080c5eb8abb00620274617846718421c4c346872d1fce00742ea8e89011e3092099c305157503ee55d8c21011f226c04740d39576034c07d802501a602746178c2701a21f24363832b184a30848718cf70f0d03ee04e8c2f01f6308c1818c2d18423cd41dc8b47067630aa07dc09d185e308444d8c25065e03c61dc8c2a81a7308400c8911180202746178527185a3cd45a38abb0176414c5eb846708f627f46128bf303ee1dd205bc3b91841027604e8c01184242045a38abb017a2104087821c813b30848408b47077e0ee461583370662309c612848704d2039c2a085fe811f0c0c611405995fe0cbc19d8bb6804b023c0d081e1013a09940fd8f35094602dc1af82cb00b2065c0ce80250ef2165c1dc817b0192448471d40c987c220c441240b7811e09940d081e10346065c0fd846f1dd1027613281a3032e02740699081052a18a450080b7039a0d647fc8eb31e6d02de13283ad077e0ee404789ef14f629dc53f89cd0d4e29ca04ec059059618a430e81611271023e829826480b3001c02c8a2d077e099202cc9e3052a270439d86890df2016450f90151426289a03bc0df073101664f1829513821cec34486f900b23fec5134059875a0992012c2cb0459003631e8ed0800f07e400380590ab2063c0e2808f005e009403b84650bae027407880b7001a06c42bf81470e82032437c8cff01f6074c25a86df1d9e01cc86f83db0aca33f207dc52719d500362eb84650ab20a1425c910305721adc39587410d42137c2bc816d094a003434240f18bae11940a981b0816f02740c7805900ee009400381c5016e34c488186b70e5a1b2435085d708ca05d40a380c9055e340425c84df0476080205bc09d004a063c0038285057e340204ed0ab004901de012803b0d6a071402c8007004a027488186b3016e063c03b808e813b063c00380b7050a0afc6814077807600bc06e866b01fa051c0648d031e820272012c0b7004a023c8298e05175624fc1828df3038a063c0a78059011e00bc00380dd038e02dc0ef80fd1a0619b41e281f31bd2338c16f8067008e193a012c18f00b2175c05b826f20a604cc00381c5004a01dc5d44025831e016405b826f20a604cc00381c5004a03c422a8b7081e3175c03b4025a0a602dc1378133031e01642eb8025038a01dc003406b817a021a012c18f00b202dc13790530266001c0e2808f04da175c2ac802f038e06c407d857f0d72046c3a087431356269c359872d2106440c1438025174a096c5d082df096e3e4c343852309f61214244905c80b3016405b826f01e207140c7806b03922f4a078c059016e09bc035826704da05f41dc8e0880d709bc02c80b700d6)) (q (ReplayFast.packedGroup 6 0x4ae07d8c7f18f104961c2832f01f60494233804116fe3d6c5a14125865e03ec63b908718f901ae2698033092614ec2a18019014201ac080846f0782414c1df83ad0bf639543f2812501f604ac654833b16b904ae00c80a10fca134c2fd846703ae1a2437c812b0262144c2ea80588263389470e8a13188904ae23381d70d1e1cd400c80a10fca134c2fd851d044e12d422d81a1025638943ce8d8082570e14289833b00b22ecc7758b4a824b35146038d431a92063c6394101845634a2035c0331e6a07e464a806b09a600cc79a8d2901f6124c1ea853b0a860064050851d08ce01f40eb82270d1e10ec25a8735015204ac07287671bd5039623681a308b502a604d807582be01d203ec03104ed01ae26980331e6a34a407d8de509b610342ea85db1bd604ac139826307860ebc64a8d6f1866378c0728e948077213402f888a806b23b4494884d125e222c0c58e908067150c098834500360f4c0354017802e00ec236803509260efc34b84b3203e00cc00c85430a76296c52880a11446068c22d80fb065e291c1e98202806b00ec03e80351e6a290a01dc1250202005c01d8a5713d209c44e380a9149a3f4c38186932021049601a80171fce264a080c26f002d01f603e80a9875e005a03ec03b149a00d403e803d08f2005a03ec01700fa0f0c4e3407d9fa61bec3258269140e07dc0ef4025804a0492035c203064900d600b83bf006900b6016806a806b00d40198a5100fa1a5c511801708e600cc528803501f60cc452384c304c9029e19d80fa80fb296c19d825880770efc00b4035802e0efc4d540338776005e01980170076096c0198017014e267c1258423006a05dc4d04035a0a600ea00bc03500763cd400b824b0772414c1d680a9020206345428a87150601f4126418d849641943818693035606348728a8c8357005c4fc901115290636125803b006a40ec03e89f713da0c0c44d89ea820302a401d80350772029c79a80170496276c4eb89d500fa0c0c4e5889b139102a605389870076414c01d824b0846434c0bb8988814f0f0401d40398072450201dc01f007600cc00b824b084610844d58a5b14a21754053870b0151029e01989ab0496005c52d803b14a2175400f84230842029c054d03d0825029e388874704961be48328a4d0c8e005c52d803b14a2264c05383cd1485029e2128049035501f61978fb28077092c00b8a5b00fa00ec0b98a3b0bae108c210891f083624a201dc0a700fa0ef44e3824b007627a421183ab02ee2932053c07d077a271c00b8a5b0496108c1d58a4d0aca1bf437c86eb0e823a8c51d81af142e12f47a08a4680fb00cc4d540358d2e092c01985e30782097c2118f3708fa17940bb8254806700d412580170bc2029c2ee80a90d021a5c01983b704bd00ce08085df0baa0cec21084150e1e1cbc817861100fa133c388874702a200cc2328769036210ec3248ef120ee0a2a0c1c1510fb61cea054c0350496005c2f080a707561772053c69704ce0cec8284035806a0eb401a82110386092c0538a6920ca1c0c37e86930e1a02a453583c720a6272c39d89ec814f00d40e1824b1136029c0c1810d040e414c0c690650e061bf4349870d01520ee41e089f50e7627520c6ca6104d2282c0e5818d150a11bc24a86250b8212cc1dc81f5844a0fca0c6c303132d060e44d8182814f414c37286e10d26194438790650152029c541873b078e27420c1d053084610844ab893d067625c444e818d03061b9437086930ca23ce483289f2831b0ee453141838306063430482691d0e3f441818fb0806b0844523824b04da04341a280351486293483286fb0c9607d2136c1c30756294419d826c806b092c4f481c30422291c12c8035149a0cec52883e721d900d601a819520c9084612581c30666084412c426d884610841ce895684230ccc212904d0dda1c3c207865120ca0ee41084269884a3442126ca6911360c0c53041f593260124212830305ea295c24681f5140d04060338425084604020e1c01714b60f044ed83b900662a3c0a881c282030cc47da81008387005c1e089db04960eb4543907920c902a619d840e814f27d41d989f2802f005c12580a9014e26ac0e189c7077a093212cc0fb1445093652883311f2a1bb432883b120ca29320efca570606264a054c0170152291a0e1c0170152291c12580a7002e26ac0338697084a108c0e1868f0dda0c6425a81de83871a5c4d581c30dde12f450b810f0205070e34981c3098a077e38f89e908ee099451141c38d4a1c3c0808a510842070c75680191446264c05e88468387285c21186510aca293451d81df14663bec14190128203108c21083311fad005e05480a70496005c12c824d0496029c00b80a9038609648298269020227da134c73b08ea109421186890dba09a429f8a2b14da099403384b5063109a634486dd08ea1c14836866914da12f450d42598bc604044db41c383860f044cf41c388ea1094211905302fe097c4eb89cb137a40840338469096a0c6436086ee802f02a405383c1002e272c4cf81c306620ee44ea41c381f6270a00bc24b014e02a41348f65002e004c82984751c22108c21083b9038609d412c89ed04da27d213ac423084226544cc826d8662104212cc42320221a2437c856504b2108c34486f90aca1b747ca833104230eb454141c3935e) (ReplayFast.packedGroup 6 0x37ec06184d1048a378c10a81f719be085c67e8cd7042609440264171957a2c545098b1c82bf03ec1d586bb01561064089815f1e1902ae039841f06460d440b44003809e029401087e307560d4c1d5800300421f8c25781890155000e0fb801303f215b40d08013009e006442a80fb004207e41dd8ee50756000c0b88b131cee1d820d0c013009e029401087e307560fe400c84a306a62154589805f10c502ae0fb8e8a809f004c4df802100261f8c1dd8019009e19043938e8d10aa080429980aa809f008400981f9009e06840a383bb1dca0eac1de8d2d1806037c74a8c6e834300641d5876307aa143420f815f883215144bb81bf07d6065a027c4af0042004c1ea80191e1a013c0af8855022606ec055415f803205a442a81bb0b09038e2eb8226814736e46df8db71912016601b80a280a31b1432d83b4802b2d9c5a98bd31caa028c5e340138782008400c80a103f239e479a83ad07720efc3e28051002a004c02c40cf80320162053ccad0146312202cc841109a101c42340159caa00545578aa915621f7c54f401581c62bcc0538b3480270144009853b0a863cd41e081f91caa0efc2588021095e016400a80cf17aa02f45a040cf8a3a11a40eb868d0e5a033c05e815f1821033e23481d70d1e1cd400c80a10a3a2d4c2ea82270f3a12d40678b4480b301440098021077e0ee479a83c103f239541d6851d034206ac0d78bd3170e01ac23380fb175e42c402c868903ee1a545b7800f16e63e447f08946835f02f40a88d271eb6356a0d5c8f318f9068608c81a101be155c0d58b5716ce03ec2ea8465212a1da420188910e8106ae05e815118f617542329094834331dc05e8b6082331cec346872d0146046405e8d5902bf175419d84e282331cec3478735178e045e2ea87690876089a051c73b0d2219bc34486f90b4615942028e9c80a307e41d683b9077e39e479a81070782028c02840dba06e1cea051caff1236028c39d86890df2284c060cd55017a2f0a051cb63017a31e2028c01306be00642518051109620fc5b587190ea2028c41d40518032211a009c02100320efc1dc8f35078207e472a83ad00a2004c42a8c4f196638dc71c815f1c59004e1d683b9077e00843b1801901421f1406d83c11e6a0eb41dc83bf1cf2004c0288021003202843e280210032215405580c10f623b7c0f780ea81830cb41b78bbe80a300843b187e3003202843e281f9096212bc28680c101b60144734811703ee3e944878119129e227c499805f04720dd45784119921e100448f411786fa02ac1fd8407124501463c68f9d06363f8422d8571022e014407541179fc2197c12b822e80a321c4028840912a20df488f40db8a2639a43e387d71d0621aa060ce550032030406d88471e46046407d87210db20dc408b416b8bae213208ccd61181a2e046aa8d5f1db63c5208bcc4f196638dc71c8e2d08ce037c2d191511d29036e00c851d10a621441b88d4d1966036c12340cf8342116a055c0cf01f600846a881f918ea12c425780190142147479a817f16fa30242858f39087612d425b84b90d12116c6a08ced0df23e441ed83a30f0a352a001c01910aa07dc01087e303f212c425784a30312046478683170ada1d8c4df811703320064050851d047619046f987af0d121a5437c800300e6139c1928ee10e4a1ec467d84b508a20f6c1b681e90776089c6fa816b0aea0e545958ce7001e3832001cdf30332006428e800301560eec0b98df51362175c01a41198ec6006428e8119022605a486a8ee1227637cc001cdef000637820cac94d047221a20c7c021095e11b426582970eba02942a181a319ad063605b80ea831730e461e833b169105e600c80a10ee105b663b8d591aaa350c018888c816f163405b4017802e3a6a0b3c0171fdd058600b86768287005c329412b802e1852063c0c71205047e637803718050416320850f02c1033e07d8d2a816f0aec05b810b083a05f205bc11f02160aec06980a9016e00f40828bbc816f107415d8007021602a47c6880505e6040c06783cb0b7e3cfc504839d1f7602dc49a82351cb607dc0748d2a823f027c32080a90142047c3e286552111047e3208241216a151a08ac0210fd904160b3877714e902a62c6801e810703ec2c2407d904e045431b81b5107e02a4426810500fa19cc3a8812b0286047c87f80eb02a60c1488f407d907e02a4426816d108a16f408283f9036a028436987191d8a22e47b780a5054601f4300864109d213ac041416d907e04141fd88408257045433986bd0ea2047c07982bb02d9041608a910f1e4605e4151871901e60412054ccd901d6042c054884507fa443c79182a30e32041635e875102d902a666c80eb21aa045431b81b50b9220f4153911f1e0e0c14472407d909224e472d81d50ff501ae269803300d6041409584b703f2326c0c5875d00fa119c00c81d70d1a1cb434486f90a3a124c1ea83cd1bee06347018f930152369a0c6c25d1ff635d20c5c0fb1a5d04ae019806b020a07e419780fb0255000e19784b708ce31fc2708b150e561ccc1ee800282570cbc25b812b0e661a4c63784671dea2bba095c51d044631ba092c151181504162378f37078212dc249854309a60064050851d20a60efc73c83ad1caa17ec3f28125020e04ac1998b4f020a05de5b18bcd02bf037c2ab81950731)))) (q (q (ReplayFast.packedGroup 6 0xbc64d8ba703fa33fc1138f3910961ab4344862f0b42086434e874d02ce3c0a017c4af014a006405080130002008400180fb052e150c07284b5001e00cc14681f90a3a0cec5ad82270bb609ac5c8400f800200cc0018013004234cc7008b1b175602f40a8818d019d0006019804d0002008400c80a10006003c3e2801303f238047048c9f00b237ec58d802f0a8637cc1ce80c30a2500be010801303ee338c70481f9193e02940798003096212bc00c80a1038e116c533819d040613346f48cdb1a05003e0198021002607e40008c9f006e000c700804d01f609741d78d791dda37ec7f486890d221be43379049080603f2000c001075e12bc000800f006600dc026825d08ce42c4348866f0d121acc07d8003002612c400c80a10a3a00bc135858701fa116c25a8227081a37dc6ba8da70aba427a017c25d1dd9003e00081f7009a03ec05280330006004c0fc84b1004212bc00c80a10a3a326c569913b18d20cd40178c970a8601ac07281a3192612d42678c6b001e11140ad869b001619bc380805f075e012c07b8435081a00d2025cc9b19321e1420180f6800307dc02680fb014a00cc0798003002607e42588021095e3b940008c9b15a644ec6508c69066a175464b854300d6324c0e380358032028428e845b19ae12d463584df1d4a003a000c0330042004c0fc8ee521621a34396868f0e6a1a2437c8695006e07040fb804d01f6000c00c851d00e6023426b8035000233847018da70096003c4c2821b19fe08542ac8d7520820a3a025c0030026380c01090cb14260f346fb400181f6008400981f91dca00cc2ea804b081a3a5406e8257000102360198021002607e477290b10d1e1cd401b81f70a3a089c21d84b7097215fc6f587751a0901ce01b8b1d022e2c5a031c227087612d42bf856f011901360198003002607e4010851d1a5e31bc6998467009a013a030c019016e026a026cd2f009a054c1358d1a809f31bc23380f3023e075c3478735022e34d2026cc6f075e09741b140338066000c00981f90042006464d8c6f17b2327c07d8e7b067600e45ad404b8baa176c6d64035844e3e4c129403380260084019804b187a004c019804b157a00c40018c39004200d407d8221014a12c425780190142147419a8c350a86043402681c708b5013625a831b1fea089a025c019214500d60018013004234bc6018d3315de119c01881d704e20ec4344868f1a6a34b437c87351ff626d468a82611a3500ce0018013004214740198d2f180634cc2658b771e721a34138872d0eb634d2019c013149e000c0fc802100320284251822b01f60a5c0c5810d006607dc1e1833d0f8a3b940eb8689006a191c865804b091a338467185d519c9000e00981f9004200641de83ab07763b940278003180630dc55e801d187a155c01881d70d1e1cd43b3804d169202f409a404d8006004c1de804f077600740108c3d075630dc2ab8abd006207e4772801903ae1a3c39a87671d0a3082001c04f006e000c28e8021002607e41d583bb021a14ec77284b1095e006405081d7034203ec0398e091bfa037c03081871bd6013425b835d044e03c42e687a680c3004c1d583bb00e637f406f82e100423824001804f0a3a07e41de80371dca075c0d086890df205c434686af0d22195c08681c10a76150c1af83f9096212bc00c80a102120d246ef80490c8a018c351819d0b2201840af83db063606241cd4061806e006428e83a7175a01841239069023a2714593886880e7004c1d583bb009e128c01081f9077a00dc77281d703421a2437c81710d2219bc1fc8019022601cc5d280bd10c501ce001851d0042004c0fc83ab0776013c08680371dca075c0d086910cde1a2437c811302e60d246fd853b0a8612c400c80a100e61a8c0ce82c302bd05ce00983ab004237ec1de83bb0006013c0fc8ee503ae1a2437c81710d1a1cb428e810d0a7612c425780190142378c25b847b044e3e4c5d285cd1b4a01340b9835d0336202a0d0c6910cde1a2437c80371a6a044c69641898aa2116a0afc073064e12d411385cd083e0f5c0b4404d800604341a683d500320132089c5570f0a168c74e83db20fd013e00981f918de000c29d85430042004c0fc84b1095e128c027810d067a04241af83bb07560ef400c8ad317b232646508c9f1926037c024811316b602f476d8a110e061bec0af864b09160bd20afc02f0032147432c86b100c2091c326911710d1044e084810d069201cc351819d19260cf43c083d718d63be40b486e302260b1c634404f8042004c0fc83bb07560ef400c851d01f628c45ec8c991942327c64a855701be12dc1cc86fd0e5a3e4c7428c84809b05a404d40038042004c0fc83bb1dca0eac1de851d009a2f6464c8ca1193e325c2ab80df07321bf43968003192a26347534003809e004c0fc804d0042000c1ea823b0c8202943b1801902bd01361de8013009a02ae01881e2809b000c1ea804f04761904010801303f20eec77283ab077a14740eb86890d1a1be4396804d1bea382400e8dfd01be0e641cb843b07b613841958791015637aa026c013077a0eac1dd804f047600840fc8ee503ae1a2437c8171095e000c1ea8641096214740268c35186e30f42ab81d70d22198434486f909a230cc1ca839907b6002c75780ab169101360eb868d0d5e1a2437c8a131bda) (q (ReplayFast.packedGroup 6 0x242c0784015878200141e6800320a60efc00a83bf20a6000c1e680050782014472a804500d201ac033833107ba01d400e802101be054409d86c5112a196c02f808880eb0f7419880670aae036c1ca86fd0dd60c4c19e890b021a3142035c0a71c5501a61df8003000a0f0482980f300a2011444d8069066e03c2022cac9008a2cfa034c89b00d2413c728406981f6036c608405196ce2f94665804581be155c1cc87030ce21eca010cbd304f60072002c3cd0006414c1df8cc31c9e39042ab83c118be037c82a83988007044c82983bf077200140018cb7198a226c657832f01f631f2001d05302260ee40028045023212dc0798cc1075a00842ab8c790a4e000c64585d703a5000e1dc9053000a044c659810d069a000c79b843f007a0102022c3ad0772000c00280211e6e10fc1ea845d0782044c82983bf00a2226c859804501da007c8754051800a044c829805118ea01ac6524051800600f479b843f00a204341a6804080a30eb41dc8003000a008479b845d0782044c8298045021a0cf408f8ad517b61fcc643404583d22f748578c888043044c8298cb91962226c653832f01f631da002c0031e6e10fc01e80f307720f041d68113077e0084086834d000a010656d801387aa01d40e281bf032d00161df83c101a60efc08983ad07820ee407980031e6e008444d845d20a6004c022804100b2023c4da80050e922afc3498ef68083226c79b845d003a037c0208f1b1b69010619780fb00823492022c2e10492014400e8b3b1c4a2a446e580df006e3ff474a81d7023a046c0a48689206a156c022814302c21c5435e842904fe239a022c04500d2126a028c55700a2023c5858dc701be022e502901080a31d9c3a486931dee1cec562401389a6004c71f8c551c862ccc70e8dc1006e12dc2eb82270a4e05b2009c013003a38846e28041806e2a22009c5d500262c8456180371119004e2ea80310026223470f4013a0221a3439680310baa075c34787350afe15ec21d8041185236cc19784ad002501062568f928043414c0208c4d1c6629c45958e2d1c5e175480886910d1e1a3433787350d961cb43b480cf0f3a10ec2c985550b3e361412b80a302a63e4c15980f90a3e149c01083de8083022c79b844108ba0104028801d01be075c74a868902a61be46df82570856292c3c28e1b07b63b3a028cf3708ba010404587de8083022c71c9039189d000e07983b90782044c82983bf0006010402880bb1c6a32cc5968e3901ee313a05dc0bb16be2f0402c8b4c817703ec6a98c750baa03ec2c58c0880a3010400190530782395407983b9075a044c1df889b021a0cf405d81170256007406f815100a203ec6a4412b81f6175408f8c730b16301a08bd053022e2d7408f8b68822f03ec5c3811f00b2045a08fc55707ba42143768651072902ee05d8aab17962d3c5e68b6301ef40dc80840bb81762f846628ca901be155c82686ed0ca20e6205dcf390d121b7437c904d026101061dc83c1075a044c82983bf00822f0c62a8e431c5a32e439d889b021a1a2470e833d2139010617783bf20a60eb41e083b901e603dc0018113023e010405d889b194e2c8462187e7202102ee6268cb1030638ca020c3bf02260eb41e0800305de414c1dc80f301ee047c05d8041196102ee1df83ad0782000c1779053077203cc07b811f00ce12dc26987f91caa010465f821d0baa043419e83150dde1b74331872b011202ec1c8851d09b9047e8298b6117922aa42ea901109fa1a3c5ca87350f3a095c5c5400387720eb40898003023e0cbc19d8bb311362ee208fcbc31c5a0ccc44d8e1c80070efc82983c10226000c197833b022e047c02c8b5d11362d7a08fcbc111362eda08bcb4d11362d2a001c4d3077e414c17780f303721fe41e08e550772044c08b83330006046408f8b2d11362c8a08fc5570ad6070417090110d12168c26b84a90d0d0466659889b1951045e72a8177169d044e1af80f309a615241df8101803e219a07bccbb03722f1462b8e3f0306391a079c46f09260392078c3bf1c7a38dc1d683c11c62016462840e5800212ca01fc00108de1f34259803f092a124c2488235033e3a8201fcf35003e000473c803f12720ee402b40cf88ca15ec2be85d50aae38b2061cc8f00b2370a05fc08f0bae0772046c19b0efd01ce000854906be023403980fa811b02340db82a300023cb42a4888910c23bfc0968879110a397c124835f046e1c6435e827d03c204fa046c019104d01ce22c888480d70cbc07d40638926013e0008144809b0f5403a404b8002152201acd3319f234a2002c4690aae26d41ee87410e921be43498005073500ce00081fa805f02b414e40218db204aa009c4670e7617543ec400f909620ec03e8846800738940848e388003000c00981f9096200842578019014214740198001001e00bc6978c6f15de132c5bb804f08ce31fc0a88041096a12e48a5810108b633ac05f855f0ac2158c7c881f51a5500be00780330026000414680f3000607e42588021095e0064050851d01f600bc3e28ee5006a204c19d80cf16b62eb485881190baa1a3c416873500c500d6010801303f200bc00c80a100061f14000800f1c0607f40b58134805f004c0008021000603ec14b8543045602940078033051a07e42578019014214742518573031e039425a82030b22) (ReplayFast.packedGroup 6 0x73a029c35f12161e54433401b80da006c02983bf003e0e44036c0fb002a004a02dc39100250146022893880870a5c07d404186be219c52e8854805324ac4c589070052079201ec01900520172015c04500020bc40528043007a00ac0f684c900d900f601e88890082249a021c03d1112249c0228001014a2c1c020c92f00d2212c0d488ea807b0114000851d00d208540528007028218b401e82a300860104442911710f9010e473911711bd01068928eb11206090c0378b0f22021aaa01ec04500d2016c74581e1101a00f44738051110900f6034804500b63a2c0f0880d014a00040a086410c2e01c401e80810082040c740893521aa026a020c041018a21e201ec04500b63a2c0f681eb03c20294119800100d205043208617000e0bc401e887911be23b403a8ebf041202c40758e7f068e397c22d824f0ede0bac021407180d2011402d8e8b03c220340f580a5000205043208617000e0bc4039807100ea2c3c46f8ebf01d60d1c72f824f0ede01dc03c80b11cfe010a03cce8b03da0004253813c80ef0204062407383c20114052800100d20504320887d10f2222c039803d0206420452a80e880b70114052800100d2050432086170172016c0cd81e1089a0a7c449807580e201d4473812f120501d658788df11ba0a9c88f4071824624a2037cfcb223e237a036c04500d20e24082404580d2262c486806913e2001c0b7806b007601f402282a3224a24141c08aeb0ff61c640f08278808b01a402280d503c23e9472d403b807620ea035d119110d01a6054802980d60294034894103d6078405682f1003208b40758029155a0ac4497406b911601ac04080691112165c052894103d6078405682f102c621f444580eb1dfe454436986d70d7a19ec140818502b22212035c0ad21ea034443e80eb06be3afc442406991d621e400c88e911ce0dec25682290ae6007a033c59712720bec2c684a3000e09c412e826b00ba0354848835f07f20344363881b08a603ac099840b224a242202dc007006500f600c803d110a211c028cfd10d7e19d47df403d814a006400081410c82001c03e803d1cea011640480d48083000400c854906be2c3c445887d00e62b4201ec01900fa0294000814102de19043168ec1021603ec1fc8379161e222c2cb82e70e321af43a8827d0492053c2d2403b91be08fc474403782fa0f8c07540139a560eb40098d53077e34aa009c01320a634aa009c5731a560f041dc80131a9900b604280ea805324944828cd91259008601b8be2803b112422080e4803700041df8017803e0e4200ac0150002002403c401587720eb40018015024e15243ab83ef07e6066c74c807a802b000c093854908ea242c7398e6d14b9004e6a58d5318ea016460440098012002e01e8479003d0026829809900da01c400d8f3503f6000c79b843f03e23bf486b839110ce02944b940058126392a001c3bf20a6000c07980052102002440385490772040407840098012001479b843f08ba42041dc803d01e60f041e6800320a60efc086834d0082002c727801d1ba2054c009400b80160054010801717ca054c66140219592054c59c40178aae00c409485a30d1202fc37c8076802b00545f28ac9017e1e7a00acf5b19861fcc56e401399963d6c00e400b9b92030c047400980060f34002908100160024008c3bf003d002e1e68003000a42041e08c5920a632f479b844708ba0ee401e8019004214340088ff90015004600283b92102000c82983cd197a006459a8021077e39241e08c591c823cdc223845d087e00f41a6800b00de004c6e186030bb200ea005c097028e3a5406c82f9005100161dc80048013219c1c88e30800b03cc829800508ea39cc0088009001629643ff81e6801717cc2f581a507a607342868dd28013002400290530782395407983cd077e002c00a8017005a17642d1402d803a083c06f80fd0cda1a3c7f44017877e414c1e080f3000a00241e6800b002a027406f8059173a373c0a884631d2900560be8015110203aa00ac01516820554075401582a603aa005c17d08ea39cc829810700162d8c64581c917c1002e005809d01b6372a005c00b003a39345e680df12bd002e72a84690016037c00a90690cda2f2c34790108017155c0be8e55169e31742b5859f0b3a03ac2d185cf0b9a2d3c38f868d0d5e1a2437c869d13a605340a582a90556284400580e1005a2fe410281ff0976085400b89e1043e2db2016cfe50a3a109c48d8246802b155c06f8e9d01160a4a004c3cd002a0efc00284751ce6041c0798e3f00120c147164009879a00545e183c118aa0efc72190531972001423a8e73020e03cc71f90110d221984230889b1c3a03046aa8067001200b407a805b0581005607983cd002a2f145548045060a2ee2022c3bf000a007c0814015a0a60f0407983cd002a0cdc198804500d2226c621815100a101a66588b2b189a118c0a890111d2a1a440058661005a352a028c3c1079a414c44d8b21194e310c6a18463017a3a54005815c808b38bc44d8e1e802b03cc1e680fb1aae00541e683c101f6011409280ea808b011407d83c1079a051c60587db2021011607d83cd20a631da00ac0fb000a11d473983cd077e1db2002c3c1079a000c1df8005002a39248298cbd08d22f1c62c81511d2a03746c780eb04ae05f2010c003021a))) (q (q (ReplayFast.packedGroup 6 0x72002c01d07720012007c00100860082002c0010042007400280931136414c28e8023028e010400a800f03220cec59b8b31198239bc05e846703ae1a4434686610d5e021c1228065042a1e2c6864041803a0a8c1e0807a80470004010801d000a024c44d905306be1474871819103720cec59b8b3119820efc7378049017a119c0eb8e4d0d1a1abc07f8245048e010401191168083000402d80410c723ac201ccc0f02a6013445a401d8002007407d8d30805b03ec1fc8056803b001c0008005012600b402880210a3a07ec34f86ff00aa01840078039002a00740118811075e0eec1ec8a450332064c3fa405580020084002809303f61a7c37f801b0f960eac1de83bb1876381c06d8df8800b000400d800501f6358a002c0010036001402a893f003e0d1401240558002006c1df83c118c6000400d9053198e394402a83b91c95015602c83ad1c89001600d800100aa24fc00483b90009015600d800100063812002c09300da00141988e2680a3006c780404d801e005200ec0ab00390066026805c801f003c00c804386be00ac005807300be015200cc01f003100de088804280330144007c00f005e002401980190cba0bdc012400f802e004c01b890a8017002c00740278016009a01cc00b0071017600587d480a3002c028403b801600ea02dc00b0329015e005885880ab002c0664053801638ea027c00b0ef1013600587ea8097002c49c40478016262a021c00b107d0106005884e807b002c42f403780660ad47cf800b003e24e402b40338016026a017c00b00b5009e0b782d30f1e29f401380c7225a1c6c3338066805b006c7f1401180220e42014cd631aca17546ae40198cba013448c400b8032002c0088127002500566d483c10772023c00a8081005900565cc8015001200a2016c293054100566dd80151b5100a669080fb0052024c084833e8053006c6e64025821a007a011c1db01c61a3c21d81d88043006c2a4401f8036012a005c0690022034400c8045014a004400f87950b5e0d9c0058f350061007e00584a300320044249896d00ba0bbc022837b0c76069c21787190dce0c1a005c00b13c205d2005c0110016376a008c0a9002203ec034835f007a00b400f80eb003201141cf84d900421834280806f05562332010c03d0032007c022839f09aa00a2008c021003213cc0088d3280430064022835f0f7a007c075802106be136420587ab11f9008600c80d6803f02dc010826b003d0086011800706be006401280d7010613640104023816e06f401782b5004600cc0568fc1016201fc04a84f680670ad409c807f08a6097400f402f800e006c008802f003e00340f3893e805f00bc28480af21ea3e942db805502c500be0178019008a00dc01e8032806f001c1af8019003e15cc13580210106224c853838d080e06d438c80370f761d44014860b123900ce1af89030b2a00ca01bc87709fe1cf43784033920600cc0d98884806701c43198516806300cc0fb8013014a337401981f9192e00dc10a8fa5046a02d400d800d1dc62c4c02380310a9e12347868dd4806f004c01980011272003400f40338066006c6f9403389a6004c6f8854900e900b600c80690549009600c8044804324bc44580d511d900760108bd8801b0efc031804f003a123c1dd802d00320094006879500650036016801904d60032019c0d11dae014c03b402d84d600b40008390805b00b41dd83bf0002009443380130136010a016c04f089e00741dd806308da0f0c0c983af11a9006e00d80b300f1006e8408079016611d48048079000e0064059803308ea006c05b80a1148242a483781f102f2032c0468232803701e404f80790032040c03c80b301ce001c840847500f2006400d906f02fe00cc06588f1008200dc0168b0d0f1900b601b8bbb054600b203cc07900a2015c1c88079803e11cc03c810d015e06040f98dd3026d01e600f807901a2001c0fd9081021e23c46ed407b801205f2016c02d041501e6000802480ef004c0ab80fa80eb149c022405b90ce016a038c5010f2501b60c88bce80cf3e847e24045924a2414022806717d203aa033c0b7226a24b2022cecb1e461c643a88045127223a400f857305ca24aa02bc8670025005e02b800104d6005a02bc001001b003408a8066801b005c0fb87cf004a0e2c1dd8271003a0034852805680cf019c22581f7003a0d7c25180710ae611b413883bb075e01ac01482290b4e1d3c3a2803d00522434052893901de00ec11a817b1d2220147f0883f108a13b4075406780ce01b4038c01f00a101b6033800d003a0114106825d1289019e006844b03ee007400b846d04e20eec02b90a51f4a04841c7400d83ee019c036800d02ca08c2036c06d00ce07dc0528231015208f2036c067016e03ac0fb84a3125601d44868905144a06b400f825d0ae63c742d388f72271019e0368075125607dc0528231144a007c03388e880db07dc03680a5046200a4512801f00ce455a036c35f05a607dc03690731f6d01b61af830f012215cc00f878f00da0442006c4a306be02dc0758075001a241c46680710a0215cc00f80c91286240a006c00d035a1b541b2850111b101d61af85ca80e302dc075835f0b4e18d436a8755001a1ce429a8501119901ae038806a802b0d7c00a407395a201c603482fa80df101c490406d86fe) (ReplayFast.packedGroup 3 0x14019801f00060004012865d069a0f540b44005801e007c1af801b004a005401a85848007001c0078003003614740128b771a6631bc00a82c50dd234a2001c00320a6002c00f835f0056000400e800b000a00941df83c111f625e41ed802106062de46388d3f1e721a2437c8565073a120a010c3db077e2a845678afb1e721a2437c8565073a2bca00ec005003611c2005c01f00160d7c0134015803e00041a2865c8017000400f835f000e07ec0f0804f00a601cc0058b0f0fd2237a002c001003a001407d8af7002a02dc43f805f007a00b400d83bf00510056000800501f6007407580151aba0f0401c40158772)) (q (ReplayFast.packedGroup 2 0xc2006c0a50035002600681f9002e00fc1518013001200540089125001d007600180071d1e0002005c00b00050006000801100122ab400a401b846a002a009c019002500060008044802b00040354011800200ea007c001006d002e000804a80130004023400580020042001c02f0003000c0048003001e) (ReplayFast.packedGroup 1 0x38003003a07dc006800b000a002400b8f0d0001002e7d2800a800300042b64005816a002a000c005001e074400481fb03c20004001400f8032))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25894 : (runProg 6 (evenMask 217) (s25894,get4 s25894 0) p25894).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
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
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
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
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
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
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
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
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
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
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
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
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3966 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4305 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4709 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [30] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5971 := (m.poolC false [3, 20] [46] 0 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [30] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6153 := (m.poolC false [9, 45] [30] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6557 := (m.poolC false [33, 51] [30] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6629 := (m.poolC false [39, 40] [30] 0 0 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6697 := (m.poolC false [45, 57] [30] 0 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h34 h36 h68 h84 h86 h88 h90 h92 h100 h102 h108 h112
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u26 := (R u90 Z1288 90)
  have u28 := (R u92 Z1394 92)
  have u91 := (R u92 (R u90 (R u84 Z1422 84) 90) 92)
  have u96 := (R u92 (R u90 (R u84 Z1431 84) 90) 92)
  have u76 := (R u92 (R u90 (R u84 Z1434 84) 90) 92)
  have u124 := (R u92 (R u90 (R u84 Z1435 84) 90) 92)
  have u44 := (R u108 Z2242 108)
  have u107 := (R (R (R u108 (R (R Z2293 u76 76) u100 100) 108) u112 112) u124 124)
  have u106 := (R (R (R u108 (R (R Z2294 u76 76) u100 100) 108) u112 112) u124 124)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u42 := (R u106 Z2136 106)
  have u43 := (R u107 Z2189 107)
  have u111 := (R u127 (R u107 (R u79 Z2446 79) 107) 127)
  have good : Claims4 f s25894 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4608 u102 102) u112 112),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1045 u22 22),Z6242,(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2356,(R Z7084 u88 88),Z2356,Z2356⟩,⟨Z3227,(R Z7764 u34 34),Z3227,Z3227⟩⟩,⟨⟨Z247,(R (R (R Z4944 u22 22) u76 76) u86 86),Z247,Z247⟩,⟨(R Z1366 u28 28),Z6651,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2594,Z7225,Z2594,Z2594⟩,Z3462⟩,⟨⟨(R u90 Z491 90),(R (R (R Z5368 u22 22) u86 86) u96 96),(R u90 Z491 90),(R u90 Z491 90)⟩,⟨(R u36 Z1825 36),(R Z6815 u68 68),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u63 Z2815 63),(R Z7450 u34 34),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3704⟩,⟨⟨(R u15 Z727 15),Z5943,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z2050,(R Z6955 u88 88),Z2050,Z2050⟩,⟨(R (R Z2991 u26 26) u42 42),Z7608,(R (R Z2991 u26 26) u42 42),(R (R Z2991 u26 26) u42 42)⟩,Z4038⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4724 u124 124),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1148,(R (R Z6362 u34 34) u88 88),Z1148,Z1148⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z7118 u34 34),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3254 127),Z7807,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z300,(R (R Z5073 u22 22) u86 86),Z300,Z300⟩,⟨Z1499,(R (R Z6717 u68 68) u88 88),Z1499,Z1499⟩,⟨Z2645,(R Z7256 u34 34),Z2645,Z2645⟩,Z3521⟩,⟨⟨(R (R Z590 u28 28) u44 44),(R (R (R Z5410 u22 22) u86 86) u124 124),(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,⟨(R Z1918 u102 102),(R Z6857 u68 68),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2863,(R Z7519 u88 88),Z2863,Z2863⟩,Z3764⟩,⟨⟨(R u79 Z752 79),Z6035,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u107 (R u106 Z2113 106) 107),(R Z6993 u34 34),(R u107 (R u106 Z2113 106) 107),(R u107 (R u106 Z2113 106) 107)⟩,⟨(R Z3092 u44 44),(R Z7689 u34 34),(R Z3092 u44 44),(R Z3092 u44 44)⟩,Z4172⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z4790 u22 22) u86 86) u102 102),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1203 u20 20) u22 22),(R Z6534 u34 34),(R (R Z1203 u20 20) u22 22),(R (R Z1203 u20 20) u22 22)⟩,⟨(R u113 Z2526 113),Z7144,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3292 127),Z7838,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z369,(R Z5183 u112 112),Z369,Z369⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z6741 u68 68),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2731 113),Z7287,(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3579⟩,⟨⟨(R u79 Z658 79),(R Z5698 u112 112),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z2001,Z6884,Z2001,Z2001⟩,⟨Z2899,(R Z7539 u88 88),Z2899,Z2899⟩,Z3842⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z6114 u88 88),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u108 (R u106 Z2177 106) 108),Z7021,(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨(R u127 Z3162 127),Z7719,(R u127 Z3162 127),(R u127 Z3162 127)⟩,(R (R Z4282 u22 22) u86 86)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4879 u112 112),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u90 Z1320 90),Z6579,(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨(R u49 Z2543 49),Z7169,(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3378⟩,⟨⟨(R u1 Z421 1),(R (R (R (R Z5343 u22 22) u86 86) u91 91) u102 102),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z6769 u34 34) u68 68),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2776 u22 22),(R Z7358 u34 34),(R Z2776 u22 22),(R Z2776 u22 22)⟩,Z3647⟩,⟨⟨Z706,(R (R Z5814 u102 102) u124 124),Z706,Z706⟩,⟨(R u36 Z2031 36),Z6911,(R u36 Z2031 36),(R u36 Z2031 36)⟩,⟨(R u113 Z2943 113),(R Z7563 u88 88),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3875⟩,⟨⟨Z917,Z6170,Z917,Z917⟩,⟨Z2318,Z7049,Z2318,Z2318⟩,⟨Z3200,(R Z7741 u34 34),Z3200,Z3200⟩,(R (R Z4426 u91 91) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4636 u112 112),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1064,Z6270,Z1064,Z1064⟩,⟨Z2363,(R Z7088 u88 88),Z2363,Z2363⟩,⟨(R u63 Z3235 63),(R Z7768 u34 34),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z269,(R (R (R (R Z4950 u22 22) u76 76) u86 86) u124 124),Z269,Z269⟩,⟨Z1464,Z6670,Z1464,Z1464⟩,⟨(R u49 Z2598 49),Z7241,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3488⟩,⟨⟨(R u106 Z503 106),(R (R (R Z5372 u22 22) u86 86) u96 96),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1871,(R Z6832 u68 68),Z1871,Z1871⟩,⟨(R u127 Z2834 127),Z7465,(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3739⟩,⟨⟨(R u15 Z735 15),(R Z5963 u68 68),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R (R (R Z2078 u100 100) u102 102) u112 112),(R Z6961 u34 34),(R (R (R Z2078 u100 100) u102 102) u112 112),(R (R (R Z2078 u100 100) u102 102) u112 112)⟩,⟨(R u106 Z3008 106),Z7617,(R u106 Z3008 106),(R u106 Z3008 106)⟩,(R (R (R Z4060 u22 22) u76 76) u86 86)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4740 u76 76) u96 96),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1168,(R Z6379 u88 88),Z1168,Z1168⟩,⟨(R Z2476 u44 44),Z7122,(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨(R u127 Z3261 127),Z7816,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z328 79),(R (R (R Z5079 u22 22) u86 86) u102 102),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1510,(R Z6725 u68 68),Z1510,Z1510⟩,⟨(R u36 Z2655 36),Z7268,(R u36 Z2655 36),(R u36 Z2655 36)⟩,Z3543⟩,⟨⟨(R u15 Z622 15),(R (R (R Z5414 u22 22) u86 86) u112 112),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1926,(R Z6862 u68 68),Z1926,Z1926⟩,⟨Z2874,(R (R Z7523 u34 34) u88 88),Z2874,Z2874⟩,Z3774⟩,⟨⟨(R u15 Z759 15),(R Z6062 u34 34),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u107 Z2121 107),(R Z6998 u34 34),(R u107 Z2121 107),(R u107 Z2121 107)⟩,⟨(R (R Z3096 u28 28) u44 44),(R Z7694 u34 34),(R (R Z3096 u28 28) u44 44),(R (R Z3096 u28 28) u44 44)⟩,Z4188⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4796 u22 22) u86 86),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1235,(R Z6543 u34 34),Z1235,Z1235⟩,⟨(R u113 Z2530 113),Z7150,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3319,Z7842,Z3319,Z3319⟩⟩,⟨⟨Z383,(R (R (R Z5314 u22 22) u86 86) u91 91),Z383,Z383⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z6746 u68 68),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2739 113),Z7291,(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3601⟩,⟨⟨Z677,(R (R Z5743 u96 96) u112 112),Z677,Z677⟩,⟨Z2007,(R Z6891 u34 34),Z2007,Z2007⟩,⟨(R Z2908 u88 88),(R Z7545 u88 88),(R Z2908 u88 88),(R Z2908 u88 88)⟩,Z3849⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z6135,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u106 Z2182 106),Z7026,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u127 Z3166 127),Z7728,(R u127 Z3166 127),(R u127 Z3166 127)⟩,(R (R (R Z4297 u22 22) u86 86) u112 112)⟩⟩,⟨⟨⟨(R u1 Z207 1),(R (R Z4899 u112 112) u124 124),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u92 (R u90 Z1326 90) 92),Z6607,(R u92 (R u90 Z1326 90) 92),(R u92 (R u90 Z1326 90) 92)⟩,⟨(R u49 Z2550 49),(R Z7178 u34 34),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3397⟩,⟨⟨(R u65 Z437 65),(R (R (R Z5349 u22 22) u86 86) u91 91),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6790 u68 68),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2781,Z7397,Z2781,Z2781⟩,Z3661⟩,⟨⟨Z712,(R Z5832 u112 112),Z712,Z712⟩,⟨(R u36 Z2037 36),Z6916,(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨(R u113 Z2953 113),(R Z7578 u34 34),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3882⟩,⟨⟨(R Z941 u20 20),(R Z6195 u34 34),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2329,(R Z7058 u34 34),Z2329,Z2329⟩,⟨Z3211,(R Z7746 u34 34),Z3211,Z3211⟩,(R (R Z4454 u91 91) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4696 u112 112),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1074 u86 86),Z6286,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R Z2370 u42 42),(R Z7093 u88 88),(R Z2370 u42 42),(R Z2370 u42 42)⟩,⟨(R u63 Z3241 63),Z7785,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R Z273 u22 22),(R (R (R Z5010 u76 76) u96 96) u124 124),(R Z273 u22 22),(R Z273 u22 22)⟩,⟨Z1482,Z6697,Z1482,Z1482⟩,⟨(R u113 Z2622 113),Z7247,(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3495⟩,⟨⟨(R u15 Z513 15),(R (R (R Z5387 u22 22) u86 86) u102 102),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1892,(R (R Z6840 u34 34) u68 68),Z1892,Z1892⟩,⟨(R u127 Z2846 127),Z7487,(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3747⟩,⟨⟨(R u79 Z742 79),(R (R Z5990 u34 34) u68 68),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R (R (R Z2082 u100 100) u102 102) u112 112),(R Z6982 u34 34),(R (R (R Z2082 u100 100) u102 102) u112 112),(R (R (R Z2082 u100 100) u102 102) u112 112)⟩,⟨Z3018,Z7622,Z3018,Z3018⟩,(R (R Z4088 u76 76) u102 102)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4757 u96 96),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1177 u88 88),(R Z6410 u34 34),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u49 Z2509 49),(R Z7128 u34 34),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3267 63),Z7821,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z340 79),(R (R (R Z5086 u22 22) u86 86) u124 124),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R (R Z1525 u22 22) u26 26),(R Z6730 u68 68),(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨(R u84 Z2686 84),Z7272,(R u84 Z2686 84),(R u84 Z2686 84)⟩,Z3551⟩,⟨⟨(R u15 Z634 15),(R Z5484 u112 112),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1933,(R Z6867 u68 68),Z1933,Z1933⟩,⟨Z2880,(R (R Z7528 u34 34) u88 88),Z2880,Z2880⟩,Z3816⟩,⟨⟨(R u15 Z763 15),Z6075,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u108 (R u106 Z2166 106) 108),Z7009,(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨(R u63 Z3126 63),Z7702,(R u63 Z3126 63),(R u63 Z3126 63)⟩,(R (R (R Z4264 u22 22) u86 86) u91 91)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4850 u96 96) u102 102),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u90 Z1268 90),(R Z6555 u34 34),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R u113 Z2534 113),Z7156,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3324,Z7852,Z3324,Z3324⟩⟩,⟨⟨(R (R Z402 u68 68) u88 88),(R (R Z5319 u22 22) u86 86),(R (R Z402 u68 68) u88 88),(R (R Z402 u68 68) u88 88)⟩,⟨(R Z1627 u28 28),(R Z6751 u68 68),(R Z1627 u28 28),(R Z1627 u28 28)⟩,⟨Z2750,(R Z7322 u34 34),Z2750,Z2750⟩,Z3615⟩,⟨⟨Z689,(R (R Z5750 u96 96) u124 124),Z689,Z689⟩,⟨Z2016,Z6898,Z2016,Z2016⟩,⟨Z2912,(R Z7550 u88 88),Z2912,Z2912⟩,Z3860⟩,⟨⟨Z864,Z6147,Z864,Z864⟩,⟨(R u108 (R u107 Z2219 107) 108),Z7035,(R u108 (R u107 Z2219 107) 108),(R u108 (R u107 Z2219 107) 108)⟩,⟨Z3186,Z7732,Z3186,Z3186⟩,(R (R Z4302 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z4912 u76 76) u102 102),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u92 (R u90 Z1330 90) 92),Z6629,(R u92 (R u90 Z1330 90) 92),(R u92 (R u90 Z1330 90) 92)⟩,⟨(R u113 Z2571 113),(R Z7206 u88 88),(R u113 Z2571 113),(R u113 Z2571 113)⟩,Z3420⟩,⟨⟨Z455,(R (R (R Z5354 u22 22) u86 86) u102 102),Z455,Z455⟩,⟨(R u36 Z1771 36),(R (R Z6799 u68 68) u88 88),(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R (R Z2802 u86 86) u102 102),Z7422,(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩,Z3680⟩,⟨⟨Z716,(R (R Z5864 u112 112) u124 124),Z716,Z716⟩,⟨(R u36 Z2041 36),(R Z6936 u34 34),(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨Z2961,(R Z7590 u34 34),Z2961,Z2961⟩,Z3902⟩,⟨⟨(R Z969 u91 91),Z6207,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R Z2343 u111 111),Z7069,(R Z2343 u111 111),(R Z2343 u111 111)⟩,⟨Z3217,(R Z7751 u34 34),Z3217,Z3217⟩,Z4502⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4710 u112 112),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1133,Z6323,Z1133,Z1133⟩,⟨(R u106 Z2381 106),Z7101,(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨(R u127 Z3249 127),Z7800,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),(R (R Z5028 u76 76) u102 102),(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨Z1494,Z6710,Z1494,Z1494⟩,⟨(R u113 Z2633 113),(R Z7251 u34 34),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3501⟩,⟨⟨(R u107 (R u79 Z556 79) 107),(R (R Z5394 u22 22) u86 86),(R u107 (R u79 Z556 79) 107),(R u107 (R u79 Z556 79) 107)⟩,⟨Z1897,(R (R Z6845 u34 34) u68 68),Z1897,Z1897⟩,⟨(R u127 Z2852 127),(R Z7500 u88 88),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3760⟩,⟨⟨(R u79 Z747 79),(R Z6015 u68 68),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R (R Z2107 u42 42) u43 43),Z6989,(R (R Z2107 u42 42) u43 43),(R (R Z2107 u42 42) u43 43)⟩,⟨(R u127 (R u107 Z3056 107) 127),Z7630,(R u127 (R u107 Z3056 107) 127),(R u127 (R u107 Z3056 107) 127)⟩,(R (R Z4126 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4784 u22 22) u86 86),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1190,(R Z6494 u34 34),Z1190,Z1190⟩,⟨(R u49 Z2515 49),(R Z7133 u34 34),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3271 63),Z7829,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z5144 u96 96) u112 112),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1536,(R Z6735 u68 68),Z1536,Z1536⟩,⟨(R u49 Z2707 49),Z7279,(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3561⟩,⟨⟨(R u79 Z647 79),(R (R (R Z5604 u91 91) u96 96) u112 112),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1940,(R Z6879 u68 68),Z1940,Z1940⟩,⟨Z2888,(R Z7533 u88 88),Z2888,Z2888⟩,Z3829⟩,⟨⟨(R u15 Z767 15),Z6095,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u108 (R u106 Z2173 106) 108),Z7016,(R u108 (R u106 Z2173 106) 108),(R u108 (R u106 Z2173 106) 108)⟩,⟨(R u127 Z3151 127),Z7714,(R u127 Z3151 127),(R u127 Z3151 127)⟩,(R (R (R Z4271 u22 22) u86 86) u96 96)⟩⟩,⟨⟨⟨(R u36 Z148 36),(R (R Z4872 u102 102) u112 112),(R u36 Z148 36),(R u36 Z148 36)⟩,⟨(R u92 (R u90 Z1316 90) 92),(R Z6562 u34 34),(R u92 (R u90 Z1316 90) 92),(R u92 (R u90 Z1316 90) 92)⟩,⟨(R u113 Z2538 113),Z7161,(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3359⟩,⟨⟨Z406,(R (R (R Z5325 u22 22) u86 86) u124 124),Z406,Z406⟩,⟨(R Z1631 u28 28),(R Z6760 u68 68),(R Z1631 u28 28),(R Z1631 u28 28)⟩,⟨Z2767,(R Z7353 u34 34),Z2767,Z2767⟩,Z3619⟩,⟨⟨Z695,(R Z5810 u102 102),Z695,Z695⟩,⟨(R Z2027 u111 111),Z6906,(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R u49 Z2921 49),(R Z7555 u88 88),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3864⟩,⟨⟨(R (R Z888 u20 20) u26 26),Z6162,(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨(R (R u107 Z2241 107) u111 111),(R Z7043 u34 34),(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,⟨Z3196,(R Z7737 u34 34),Z3196,Z3196⟩,(R (R (R Z4307 u22 22) u86 86) u124 124)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R (R (R (R Z4939 u22 22) u76 76) u86 86) u91 91),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1356,Z6639,Z1356,Z1356⟩,⟨(R u113 Z2575 113),(R Z7211 u88 88),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3452⟩,⟨⟨(R (R Z482 u26 26) u42 42),(R (R (R Z5361 u22 22) u86 86) u124 124),(R (R Z482 u26 26) u42 42),(R (R Z482 u26 26) u42 42)⟩,⟨(R u107 Z1809 107),(R (R Z6804 u68 68) u88 88),(R u107 Z1809 107),(R u107 Z1809 107)⟩,⟨Z2806,(R Z7445 u34 34),Z2806,Z2806⟩,Z3697⟩,⟨⟨Z720,Z5879,Z720,Z720⟩,⟨Z2045,(R Z6950 u88 88),Z2045,Z2045⟩,⟨(R Z2987 u26 26),(R Z7595 u34 34),(R Z2987 u26 26),(R Z2987 u26 26)⟩,(R (R Z3988 u22 22) u86 86)⟩,⟨⟨(R u92 (R u84 Z1011 84) 92),Z6227,(R u92 (R u84 Z1011 84) 92),(R u92 (R u84 Z1011 84) 92)⟩,⟨Z2348,Z7078,Z2348,Z2348⟩,⟨Z3223,(R Z7756 u34 34),Z3223,Z3223⟩,(R (R Z4546 u96 96) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4616 u102 102) u124 124),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z1046 u22 22),Z6250,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2357,(R (R Z7085 u34 34) u88 88),Z2357,Z2357⟩,⟨Z3228,(R Z7765 u34 34),Z3228,Z3228⟩⟩,⟨⟨Z256,(R (R (R Z4947 u22 22) u76 76) u86 86),Z256,Z256⟩,⟨Z1447,Z6659,Z1447,Z1447⟩,⟨(R u49 Z2595 49),Z7226,(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3463⟩,⟨⟨(R u106 Z492 106),(R (R (R (R Z5369 u22 22) u86 86) u96 96) u112 112),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R u36 Z1828 36),(R Z6817 u68 68),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u63 Z2821 63),(R Z7451 u34 34),(R u63 Z2821 63),(R u63 Z2821 63)⟩,Z3706⟩,⟨⟨(R u15 Z730 15),(R Z5955 u68 68),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z2054,(R Z6956 u88 88),Z2054,Z2054⟩,⟨(R u106 Z2997 106),Z7611,(R u106 Z2997 106),(R u106 Z2997 106)⟩,(R Z4044 u124 124)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4732 u124 124),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1151,(R (R Z6363 u34 34) u88 88),Z1151,Z1151⟩,⟨(R u63 (R u15 Z2417 15) 63),Z7119,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3256 127),Z7812,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z308 15),(R (R (R Z5075 u22 22) u86 86) u91 91),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1500,(R Z6720 u68 68),Z1500,Z1500⟩,⟨Z2647,Z7263,Z2647,Z2647⟩,Z3524⟩,⟨⟨Z618,(R (R Z5411 u22 22) u86 86),Z618,Z618⟩,⟨(R Z1919 u102 102),(R Z6859 u68 68),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2870,(R Z7520 u88 88),Z2870,Z2870⟩,Z3765⟩,⟨⟨(R u79 Z754 79),Z6038,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u106 Z2115 106),(R Z6994 u34 34),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R Z3093 u28 28),(R Z7690 u34 34),(R Z3093 u28 28),(R Z3093 u28 28)⟩,(R Z4174 u112 112)⟩⟩,⟨⟨⟨(R Z87 u68 68),(R (R Z4791 u22 22) u86 86),(R Z87 u68 68),(R Z87 u68 68)⟩,⟨(R (R Z1204 u20 20) u22 22),(R Z6535 u34 34),(R (R Z1204 u20 20) u22 22),(R (R Z1204 u20 20) u22 22)⟩,⟨(R u113 Z2527 113),Z7146,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R (R (R Z3316 u96 96) u112 112) u124 124),Z7839,(R (R (R Z3316 u96 96) u112 112) u124 124),(R (R (R Z3316 u96 96) u112 112) u124 124)⟩⟩,⟨⟨Z372,Z5186,Z372,Z372⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6742 u68 68),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2732 113),Z7288,(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3589⟩,⟨⟨(R u79 Z659 79),Z5699,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z2002,(R Z6887 u88 88),Z2002,Z2002⟩,⟨Z2902,(R Z7540 u88 88),Z2902,Z2902⟩,Z3845⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z6115 u88 88),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u108 (R u106 Z2178 106) 108),Z7023,(R u108 (R u106 Z2178 106) 108),(R u108 (R u106 Z2178 106) 108)⟩,⟨(R u127 Z3163 127),Z7721,(R u127 Z3163 127),(R u127 Z3163 127)⟩,(R (R Z4284 u22 22) u86 86)⟩⟩,⟨⟨⟨Z194,(R Z4894 u112 112),Z194,Z194⟩,⟨(R u90 Z1321 90),Z6587,(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨(R u49 Z2545 49),Z7170,(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3380⟩,⟨⟨(R u1 Z424 1),(R (R (R Z5344 u22 22) u86 86) u91 91),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6777 u68 68),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2777 u22 22),(R Z7360 u34 34),(R Z2777 u22 22),(R Z2777 u22 22)⟩,Z3649⟩,⟨⟨Z707,(R Z5815 u102 102),Z707,Z707⟩,⟨Z2032,Z6913,Z2032,Z2032⟩,⟨(R u113 Z2946 113),(R Z7564 u88 88),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3879⟩,⟨⟨Z935,(R Z6178 u88 88),Z935,Z935⟩,⟨Z2319,Z7050,Z2319,Z2319⟩,⟨Z3201,(R Z7742 u34 34),Z3201,Z3201⟩,(R (R Z4436 u91 91) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4638,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z1070 u86 86),Z6271,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2364,(R Z7089 u88 88),Z2364,Z2364⟩,⟨(R u63 Z3237 63),Z7774,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R Z270 u22 22),(R (R (R Z4951 u22 22) u76 76) u86 86),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1465,Z6671,Z1465,Z1465⟩,⟨(R u49 Z2608 49),Z7244,(R u49 Z2608 49),(R u49 Z2608 49)⟩,Z3489⟩,⟨⟨(R u106 (R u90 Z504 90) 106),(R (R (R Z5382 u22 22) u86 86) u102 102),(R u106 (R u90 Z504 90) 106),(R u106 (R u90 Z504 90) 106)⟩,⟨Z1873,(R Z6835 u68 68),Z1873,Z1873⟩,⟨(R u127 Z2837 127),Z7471,(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3742⟩,⟨⟨(R u15 Z736 15),(R Z5967 u68 68),(R u15 Z736 15),(R u15 Z736 15)⟩,⟨(R (R Z2079 u100 100) u102 102),Z6965,(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨(R u90 Z3009 90),Z7619,(R u90 Z3009 90),(R u90 Z3009 90)⟩,(R (R Z4072 u76 76) u91 91)⟩⟩,⟨⟨⟨Z35,(R (R Z4742 u76 76) u102 102),Z35,Z35⟩,⟨Z1171,(R Z6391 u88 88),Z1171,Z1171⟩,⟨(R Z2477 u44 44),Z7124,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u127 (R Z3263 u111 111) 127),Z7817,(R u127 (R Z3263 u111 111) 127),(R u127 (R Z3263 u111 111) 127)⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z5080 u22 22) u86 86),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1516,(R Z6727 u68 68),Z1516,Z1516⟩,⟨(R u36 Z2661 36),Z7269,(R u36 Z2661 36),(R u36 Z2661 36)⟩,Z3545⟩,⟨⟨(R u15 Z631 15),(R (R (R Z5415 u22 22) u86 86) u124 124),(R u15 Z631 15),(R u15 Z631 15)⟩,⟨Z1927,(R Z6863 u68 68),Z1927,Z1927⟩,⟨Z2875,(R (R Z7524 u34 34) u88 88),Z2875,Z2875⟩,Z3810⟩,⟨⟨(R u15 Z760 15),(R Z6063 u34 34),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u108 (R u106 Z2163 106) 108),(R Z6999 u34 34),(R u108 (R u106 Z2163 106) 108),(R u108 (R u106 Z2163 106) 108)⟩,⟨(R (R Z3097 u28 28) u44 44),(R Z7695 u34 34),(R (R Z3097 u28 28) u44 44),(R (R Z3097 u28 28) u44 44)⟩,(R (R Z4254 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R (R Z4797 u22 22) u86 86) u124 124),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1259 u26 26),(R Z6546 u34 34),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u113 Z2531 113),Z7151,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3320,Z7849,Z3320,Z3320⟩⟩,⟨⟨Z394,(R (R Z5315 u22 22) u86 86),Z394,Z394⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z6747 u68 68),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2743 113),Z7292,(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3602⟩,⟨⟨Z679,(R (R Z5747 u96 96) u112 112),Z679,Z679⟩,⟨Z2009,Z6893,Z2009,Z2009⟩,⟨(R Z2909 u88 88),(R Z7546 u88 88),(R Z2909 u88 88),(R Z2909 u88 88)⟩,Z3854⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z6139,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u106 Z2187 106),Z7031,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨Z3175,Z7729,Z3175,Z3175⟩,(R (R (R Z4298 u22 22) u86 86) u112 112)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4900 u112 112),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u92 (R u90 Z1327 90) 92),Z6615,(R u92 (R u90 Z1327 90) 92),(R u92 (R u90 Z1327 90) 92)⟩,⟨(R u113 Z2568 113),(R Z7192 u34 34),(R u113 Z2568 113),(R u113 Z2568 113)⟩,Z3412⟩,⟨⟨(R u65 Z446 65),(R (R (R (R Z5350 u22 22) u86 86) u91 91) u124 124),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u106 Z1758 106),(R Z6791 u68 68),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨Z2790,(R (R Z7401 u34 34) u88 88),Z2790,Z2790⟩,Z3665⟩,⟨⟨Z713,(R (R Z5833 u112 112) u124 124),Z713,Z713⟩,⟨Z2038,(R Z6922 u34 34),Z2038,Z2038⟩,⟨(R u113 Z2955 113),Z7587,(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3883⟩,⟨⟨(R u84 Z949 84),Z6199,(R u84 Z949 84),(R u84 Z949 84)⟩,⟨Z2330,Z7064,Z2330,Z2330⟩,⟨Z3212,(R Z7747 u34 34),Z3212,Z3212⟩,(R (R Z4464 u91 91) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4704 u124 124),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1075,Z6290,Z1075,Z1075⟩,⟨(R Z2371 u42 42),(R Z7094 u88 88),(R Z2371 u42 42),(R Z2371 u42 42)⟩,⟨(R u63 Z3242 63),Z7791,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z275,(R (R Z5021 u76 76) u102 102),Z275,Z275⟩,⟨Z1490,Z6699,Z1490,Z1490⟩,⟨(R u113 Z2623 113),(R Z7248 u34 34),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3496⟩,⟨⟨(R u15 Z517 15),(R (R (R (R Z5388 u22 22) u86 86) u102 102) u124 124),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1893,(R (R Z6841 u34 34) u68 68),Z1893,Z1893⟩,⟨(R u127 Z2847 127),Z7488,(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3756⟩,⟨⟨(R u79 Z743 79),(R (R Z5991 u34 34) u68 68),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z2083,Z6985,Z2083,Z2083⟩,⟨(R u63 Z3019 63),Z7627,(R u63 Z3019 63),(R u63 Z3019 63)⟩,(R Z4104 u76 76)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4759 u102 102),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1179 u88 88),(R Z6411 u34 34),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u49 Z2510 49),(R Z7129 u34 34),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3268 63),Z7822,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z5087 u22 22) u86 86),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R (R Z1526 u22 22) u26 26),(R Z6731 u68 68),(R (R Z1526 u22 22) u26 26),(R (R Z1526 u22 22) u26 26)⟩,⟨(R (R Z2694 u100 100) u124 124),Z7274,(R (R Z2694 u100 100) u124 124),(R (R Z2694 u100 100) u124 124)⟩,Z3553⟩,⟨⟨Z643,(R Z5505 u112 112),Z643,Z643⟩,⟨Z1934,(R Z6870 u68 68),Z1934,Z1934⟩,⟨Z2883,(R (R Z7529 u34 34) u88 88),Z2883,Z2883⟩,Z3817⟩,⟨⟨(R u15 Z764 15),Z6079,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u106 Z2167 106),Z7010,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u63 Z3127 63),Z7706,(R u63 Z3127 63),(R u63 Z3127 63)⟩,(R (R Z4266 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4855 u96 96) u112 112),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u90 Z1271 90),(R Z6557 u34 34),(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨(R u113 Z2535 113),Z7157,(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3325⟩,⟨⟨(R Z403 u88 88),(R (R Z5322 u22 22) u86 86),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨(R Z1628 u28 28),(R (R Z6754 u34 34) u68 68),(R Z1628 u28 28),(R Z1628 u28 28)⟩,⟨Z2753,Z7331,Z2753,Z2753⟩,Z3616⟩,⟨⟨Z690,(R Z5751 u96 96),Z690,Z690⟩,⟨Z2019,Z6899,Z2019,Z2019⟩,⟨(R u49 Z2914 49),(R Z7551 u88 88),(R u49 Z2914 49),(R u49 Z2914 49)⟩,Z3861⟩,⟨⟨(R (R (R Z885 u20 20) u22 22) u26 26),Z6153,(R (R (R Z885 u20 20) u22 22) u26 26),(R (R (R Z885 u20 20) u22 22) u26 26)⟩,⟨(R u108 (R u107 Z2223 107) 108),Z7036,(R u108 (R u107 Z2223 107) 108),(R u108 (R u107 Z2223 107) 108)⟩,⟨Z3190,(R Z7733 u34 34),Z3190,Z3190⟩,(R (R Z4304 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z4917 u76 76) u112 112),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u90 Z1332 90),Z6630,(R u90 Z1332 90),(R u90 Z1332 90)⟩,⟨(R u113 Z2572 113),(R Z7207 u88 88),(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3434⟩,⟨⟨Z459,(R (R Z5355 u22 22) u86 86),Z459,Z459⟩,⟨(R u36 Z1772 36),(R (R Z6800 u68 68) u88 88),(R u36 Z1772 36),(R u36 Z1772 36)⟩,⟨(R (R Z2803 u86 86) u102 102),(R Z7434 u34 34),(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩,Z3682⟩,⟨⟨Z717,(R Z5865 u112 112),Z717,Z717⟩,⟨(R u36 Z2042 36),Z6945,(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨Z2965,(R Z7591 u34 34),Z2965,Z2965⟩,(R Z3922 u91 91)⟩,⟨⟨(R u92 (R u84 Z998 84) 92),Z6211,(R u92 (R u84 Z998 84) 92),(R u92 (R u84 Z998 84) 92)⟩,⟨(R Z2344 u111 111),Z7071,(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨Z3218,(R Z7752 u34 34),Z3218,Z3218⟩,Z4512⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4714 u112 112) u124 124),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1135,Z6339,Z1135,Z1135⟩,⟨Z2384,Z7103,Z2384,Z2384⟩,⟨(R u127 Z3250 127),Z7802,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),(R (R Z5032 u76 76) u112 112),(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨Z1495,Z6711,Z1495,Z1495⟩,⟨(R u113 Z2634 113),(R Z7253 u34 34),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3505⟩,⟨⟨Z567,(R (R (R Z5395 u22 22) u86 86) u124 124),Z567,Z567⟩,⟨Z1911,(R (R Z6846 u34 34) u68 68),Z1911,Z1911⟩,⟨Z2855,(R (R Z7512 u34 34) u88 88),Z2855,Z2855⟩,Z3761⟩,⟨⟨(R u79 Z748 79),(R Z6023 u68 68),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z2108 u42 42),Z6990,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u127 (R u107 Z3061 107) 127),Z7631,(R u127 (R u107 Z3061 107) 127),(R u127 (R u107 Z3061 107) 127)⟩,(R (R Z4128 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z4786 u22 22) u86 86) u91 91),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1191,(R Z6495 u34 34),Z1191,Z1191⟩,⟨(R u49 Z2518 49),(R Z7134 u34 34),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3272 63),Z7830,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z353,(R Z5147 u96 96),Z353,Z353⟩,⟨(R u90 Z1545 90),(R Z6737 u68 68),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u49 Z2713 49),Z7280,(R u49 Z2713 49),(R u49 Z2713 49)⟩,Z3572⟩,⟨⟨(R u79 Z648 79),(R (R Z5624 u91 91) u102 102),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1944,(R Z6880 u68 68),Z1944,Z1944⟩,⟨Z2891,(R Z7535 u88 88),Z2891,Z2891⟩,Z3830⟩,⟨⟨(R u15 Z768 15),Z6099,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u108 (R u106 Z2174 106) 108),Z7018,(R u108 (R u106 Z2174 106) 108),(R u108 (R u106 Z2174 106) 108)⟩,⟨(R u127 Z3152 127),Z7715,(R u127 Z3152 127),(R u127 Z3152 127)⟩,(R (R (R Z4272 u22 22) u86 86) u96 96)⟩⟩,⟨⟨⟨(R u36 Z150 36),(R Z4873 u102 102),(R u36 Z150 36),(R u36 Z150 36)⟩,⟨(R u92 (R u90 Z1317 90) 92),(R Z6563 u34 34),(R u92 (R u90 Z1317 90) 92),(R u92 (R u90 Z1317 90) 92)⟩,⟨(R u113 Z2540 113),Z7162,(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3372⟩,⟨⟨(R u1 Z411 1),(R (R Z5326 u22 22) u86 86),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1659,(R Z6761 u68 68),Z1659,Z1659⟩,⟨Z2770,(R Z7354 u34 34),Z2770,Z2770⟩,Z3620⟩,⟨⟨Z702,(R (R Z5811 u102 102) u112 112),Z702,Z702⟩,⟨(R Z2028 u111 111),(R Z6907 u34 34),(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R u49 Z2926 49),(R Z7556 u88 88),(R u49 Z2926 49),(R u49 Z2926 49)⟩,Z3866⟩,⟨⟨(R (R Z889 u22 22) u26 26),Z6163,(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨Z2295,Z7045,Z2295,Z2295⟩,⟨Z3197,(R Z7738 u34 34),Z3197,Z3197⟩,(R (R (R Z4308 u22 22) u86 86) u124 124)⟩⟩,⟨⟨⟨(R u65 Z238 65),(R (R (R Z4940 u22 22) u76 76) u86 86),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z1362 u28 28),Z6646,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u113 Z2576 113),(R Z7213 u88 88),(R u113 Z2576 113),(R u113 Z2576 113)⟩,Z3456⟩,⟨⟨(R (R Z483 u26 26) u42 42),(R (R Z5362 u22 22) u86 86),(R (R Z483 u26 26) u42 42),(R (R Z483 u26 26) u42 42)⟩,⟨(R u107 Z1811 107),(R (R Z6805 u68 68) u88 88),(R u107 Z1811 107),(R u107 Z1811 107)⟩,⟨(R u63 Z2808 63),(R Z7446 u34 34),(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3699⟩,⟨⟨Z721,Z5891,Z721,Z721⟩,⟨(R u36 Z2047 36),(R Z6951 u88 88),(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R (R Z2988 u26 26) u42 42),(R Z7596 u34 34),(R (R Z2988 u26 26) u42 42),(R (R Z2988 u26 26) u42 42)⟩,(R Z4000 u91 91)⟩,⟨⟨(R (R u84 (R Z1019 u68 68) 84) u88 88),Z6231,(R (R u84 (R Z1019 u68 68) 84) u88 88),(R (R u84 (R Z1019 u68 68) 84) u88 88)⟩,⟨Z2350,Z7079,Z2350,Z2350⟩,⟨Z3224,(R Z7757 u34 34),Z3224,Z3224⟩,(R Z4592 u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4620 u102 102),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1048 u22 22),(R Z6254 u34 34),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2358,(R Z7086 u88 88),Z2358,Z2358⟩,⟨Z3229,(R Z7766 u34 34),Z3229,Z3229⟩⟩,⟨⟨Z262,(R (R (R (R Z4948 u22 22) u76 76) u86 86) u112 112),Z262,Z262⟩,⟨Z1452,Z6663,Z1452,Z1452⟩,⟨(R u49 Z2596 49),(R Z7238 u34 34),(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3465⟩,⟨⟨(R u106 (R u90 Z495 90) 106),(R (R (R Z5370 u22 22) u86 86) u96 96),(R u106 (R u90 Z495 90) 106),(R u106 (R u90 Z495 90) 106)⟩,⟨(R u36 Z1837 36),(R (R Z6829 u34 34) u68 68),(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R u63 Z2824 63),(R Z7452 u34 34),(R u63 Z2824 63),(R u63 Z2824 63)⟩,Z3733⟩,⟨⟨(R u15 Z731 15),(R Z5957 u68 68),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z2066,(R Z6957 u88 88),Z2066,Z2066⟩,⟨(R u90 Z2998 90),Z7612,(R u90 Z2998 90),(R u90 Z2998 90)⟩,(R Z4052 u76 76)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4733 u76 76),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1155,(R Z6375 u88 88),Z1155,Z1155⟩,⟨(R u63 (R u15 Z2421 15) 63),Z7120,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3257 127),Z7814,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z5076 u22 22) u86 86),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1503,(R (R Z6721 u34 34) u68 68),Z1503,Z1503⟩,⟨Z2652,Z7265,Z2652,Z2652⟩,Z3525⟩,⟨⟨(R u15 Z619 15),(R (R (R Z5412 u22 22) u86 86) u112 112),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R Z1920 u102 102),(R Z6860 u68 68),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2871,(R Z7521 u88 88),Z2871,Z2871⟩,Z3771⟩,⟨⟨(R (R u79 Z757 79) u111 111),Z6043,(R (R u79 Z757 79) u111 111),(R (R u79 Z757 79) u111 111)⟩,⟨(R u106 Z2116 106),(R Z6995 u34 34),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R (R Z3094 u28 28) u44 44),(R Z7691 u34 34),(R (R Z3094 u28 28) u44 44),(R (R Z3094 u28 28) u44 44)⟩,(R Z4176 u112 112)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4794 u22 22) u86 86),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R Z1205 u20 20) u22 22),(R Z6538 u34 34),(R (R Z1205 u20 20) u22 22),(R (R Z1205 u20 20) u22 22)⟩,⟨(R u113 Z2528 113),Z7148,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3317,Z7840,Z3317,Z3317⟩⟩,⟨⟨Z375,(R Z5189 u112 112),Z375,Z375⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z6744 u68 68),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2733 113),Z7289,(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3591⟩,⟨⟨(R u79 Z660 79),(R Z5704 u112 112),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z2004,Z6888,Z2004,Z2004⟩,⟨Z2906,(R Z7542 u88 88),Z2906,Z2906⟩,Z3847⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z6130 u34 34),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u106 Z2179 106),Z7024,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u127 Z3164 127),Z7722,(R u127 Z3164 127),(R u127 Z3164 127)⟩,(R (R Z4294 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4897,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u90 Z1324 90),Z6599,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R u49 Z2546 49),Z7171,(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3394⟩,⟨⟨(R u1 Z426 1),(R (R (R Z5347 u22 22) u86 86) u91 91),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z6783 u34 34) u68 68),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2778 u22 22),(R Z7361 u34 34),(R Z2778 u22 22),(R Z2778 u22 22)⟩,Z3651⟩,⟨⟨Z710,(R (R Z5816 u102 102) u124 124),Z710,Z710⟩,⟨(R u36 Z2035 36),Z6914,(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R u113 Z2947 113),(R Z7565 u88 88),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3880⟩,⟨⟨(R Z938 u20 20),(R Z6179 u88 88),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z2321,Z7051,Z2321,Z2321⟩,⟨Z3203,(R Z7744 u34 34),Z3203,Z3203⟩,(R Z4440 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4644 u124 124),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z1071 u86 86),Z6278,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2368,(R Z7091 u88 88),Z2368,Z2368⟩,⟨(R u63 Z3238 63),Z7776,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R Z271 u22 22),(R (R Z4991 u76 76) u96 96),(R Z271 u22 22),(R Z271 u22 22)⟩,⟨Z1470,Z6691,Z1470,Z1470⟩,⟨(R u49 Z2610 49),Z7245,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3491⟩,⟨⟨(R u106 (R u90 Z505 90) 106),(R (R (R Z5385 u22 22) u86 86) u102 102),(R u106 (R u90 Z505 90) 106),(R u106 (R u90 Z505 90) 106)⟩,⟨Z1875,(R Z6836 u68 68),Z1875,Z1875⟩,⟨(R u127 Z2840 127),Z7483,(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3745⟩,⟨⟨(R u15 Z737 15),(R Z5971 u68 68),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R (R Z2080 u102 102) u112 112),Z6967,(R (R Z2080 u102 102) u112 112),(R (R Z2080 u102 102) u112 112)⟩,⟨(R u106 (R u90 Z3010 90) 106),Z7620,(R u106 (R u90 Z3010 90) 106),(R u106 (R u90 Z3010 90) 106)⟩,(R (R Z4078 u76 76) u96 96)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4747 u76 76) u112 112),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1174,(R Z6398 u88 88),Z1174,Z1174⟩,⟨Z2478,Z7125,Z2478,Z2478⟩,⟨Z3264,Z7819,Z3264,Z3264⟩⟩,⟨⟨(R u79 Z334 79),(R (R (R Z5084 u22 22) u86 86) u112 112),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R (R Z1521 u22 22) u26 26),(R Z6728 u68 68),(R (R Z1521 u22 22) u26 26),(R (R Z1521 u22 22) u26 26)⟩,⟨(R u36 Z2664 36),Z7270,(R u36 Z2664 36),(R u36 Z2664 36)⟩,Z3546⟩,⟨⟨(R u15 Z632 15),(R (R Z5416 u22 22) u86 86),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨Z1928,(R Z6865 u68 68),Z1928,Z1928⟩,⟨Z2877,(R (R Z7525 u34 34) u88 88),Z2877,Z2877⟩,Z3813⟩,⟨⟨(R u15 Z761 15),Z6067,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u108 (R u106 Z2164 106) 108),(R Z7000 u34 34),(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨Z3124,(R Z7696 u34 34),Z3124,Z3124⟩,(R (R Z4256 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4798 u22 22) u86 86),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1260 u26 26),(R Z6547 u34 34),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u113 Z2532 113),Z7152,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3321,Z7850,Z3321,Z3321⟩⟩,⟨⟨(R (R Z400 u68 68) u88 88),(R (R (R Z5316 u22 22) u86 86) u96 96),(R (R Z400 u68 68) u88 88),(R (R Z400 u68 68) u88 88)⟩,⟨Z1620,(R Z6748 u68 68),Z1620,Z1620⟩,⟨(R u113 Z2744 113),(R Z7297 u34 34),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3613⟩,⟨⟨Z685,(R (R (R Z5748 u96 96) u112 112) u124 124),Z685,Z685⟩,⟨Z2010,Z6894,Z2010,Z2010⟩,⟨(R Z2910 u88 88),(R Z7548 u88 88),(R Z2910 u88 88),(R Z2910 u88 88)⟩,Z3858⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z6142,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u108 (R u107 Z2217 107) 108),Z7033,(R u108 (R u107 Z2217 107) 108),(R u108 (R u107 Z2217 107) 108)⟩,⟨Z3177,Z7730,Z3177,Z3177⟩,(R (R (R Z4299 u22 22) u86 86) u112 112)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R (R Z4905 u22 22) u76 76) u86 86),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u92 (R u90 Z1328 90) 92),Z6619,(R u92 (R u90 Z1328 90) 92),(R u92 (R u90 Z1328 90) 92)⟩,⟨(R u113 Z2569 113),Z7200,(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3417⟩,⟨⟨(R u65 Z449 65),(R (R (R Z5351 u22 22) u86 86) u91 91),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R Z1761 u100 100) u102 102),(R (R Z6795 u68 68) u88 88),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R Z2800 u102 102),(R Z7404 u88 88),(R Z2800 u102 102),(R Z2800 u102 102)⟩,Z3666⟩,⟨⟨Z714,(R Z5834 u112 112),Z714,Z714⟩,⟨Z2039,Z6928,Z2039,Z2039⟩,⟨(R u113 Z2956 113),(R Z7588 u34 34),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3885⟩,⟨⟨(R u84 Z950 84),Z6203,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z2338,Z7067,Z2338,Z2338⟩,⟨Z3213,(R Z7748 u34 34),Z3213,Z3213⟩,(R Z4468 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4708,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1129,(R Z6310 u34 34),Z1129,Z1129⟩,⟨(R Z2374 u42 42),(R Z7097 u34 34),(R Z2374 u42 42),(R Z2374 u42 42)⟩,⟨(R u63 Z3247 63),Z7794,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z284,(R (R Z5024 u76 76) u102 102),Z284,Z284⟩,⟨Z1491,Z6703,Z1491,Z1491⟩,⟨(R u113 Z2624 113),(R Z7249 u34 34),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3498⟩,⟨⟨(R u15 Z518 15),(R (R (R Z5389 u22 22) u86 86) u102 102),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1894,(R (R Z6842 u34 34) u68 68),Z1894,Z1894⟩,⟨(R u127 Z2849 127),(R (R Z7491 u34 34) u88 88),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3758⟩,⟨⟨(R u79 Z744 79),(R Z5999 u68 68),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R (R Z2104 u42 42) u43 43),Z6986,(R (R Z2104 u42 42) u43 43),(R (R Z2104 u42 42) u43 43)⟩,⟨(R u63 Z3023 63),Z7628,(R u63 Z3023 63),(R u63 Z3023 63)⟩,(R (R Z4106 u76 76) u112 112)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4764 u112 112),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1180 u88 88),Z6423,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u49 Z2511 49),(R Z7130 u34 34),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3269 63),Z7827,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z343 79),(R Z5134 u112 112),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u90 Z1532 90),(R Z6733 u68 68),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨Z2700,Z7276,Z2700,Z2700⟩,Z3555⟩,⟨⟨(R u79 Z645 79),(R (R Z5587 u91 91) u96 96),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1938,(R Z6872 u68 68),Z1938,Z1938⟩,⟨Z2884,(R (R Z7530 u34 34) u88 88),Z2884,Z2884⟩,Z3823⟩,⟨⟨(R u15 Z765 15),Z6087,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u106 Z2168 106),Z7013,(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R u63 Z3128 63),Z7711,(R u63 Z3128 63),(R u63 Z3128 63)⟩,(R (R Z4268 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4868 u102 102),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1287 u91 91),(R Z6558 u34 34),(R Z1287 u91 91),(R Z1287 u91 91)⟩,⟨(R u113 Z2536 113),Z7159,(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3352⟩,⟨⟨(R (R Z404 u68 68) u88 88),(R (R (R Z5323 u22 22) u86 86) u112 112),(R (R Z404 u68 68) u88 88),(R (R Z404 u68 68) u88 88)⟩,⟨(R Z1629 u28 28),(R Z6756 u68 68),(R Z1629 u28 28),(R Z1629 u28 28)⟩,⟨Z2756,(R Z7343 u34 34),Z2756,Z2756⟩,Z3617⟩,⟨⟨Z691,(R (R Z5792 u102 102) u112 112),Z691,Z691⟩,⟨(R Z2024 u111 111),Z6900,(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u49 Z2917 49),(R Z7553 u88 88),(R u49 Z2917 49),(R u49 Z2917 49)⟩,Z3862⟩,⟨⟨(R (R (R Z886 u20 20) u22 22) u26 26),Z6155,(R (R (R Z886 u20 20) u22 22) u26 26),(R (R (R Z886 u20 20) u22 22) u26 26)⟩,⟨(R u108 (R u107 Z2224 107) 108),(R Z7039 u88 88),(R u108 (R u107 Z2224 107) 108),(R u108 (R u107 Z2224 107) 108)⟩,⟨Z3194,(R Z7734 u34 34),Z3194,Z3194⟩,(R (R (R Z4305 u22 22) u86 86) u124 124)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4920 u76 76),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u90 Z1339 90),Z6631,(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨(R u113 Z2573 113),(R Z7208 u88 88),(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3437⟩,⟨⟨Z460,(R (R (R Z5359 u22 22) u86 86) u112 112),Z460,Z460⟩,⟨(R Z1791 u43 43),(R (R Z6802 u68 68) u88 88),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R (R Z2804 u86 86) u102 102),Z7440,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩,Z3686⟩,⟨⟨Z718,(R (R Z5869 u112 112) u124 124),Z718,Z718⟩,⟨(R u36 Z2043 36),(R Z6948 u88 88),(R u36 Z2043 36),(R u36 Z2043 36)⟩,⟨Z2966,(R Z7593 u34 34),Z2966,Z2966⟩,(R Z3966 u124 124)⟩,⟨⟨(R u84 Z1000 84),Z6219,(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R Z2345 u111 111),(R Z7072 u34 34),(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨Z3219,(R Z7753 u34 34),Z3219,Z3219⟩,(R (R Z4538 u96 96) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4718 u112 112),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1136,Z6347,Z1136,Z1136⟩,⟨(R u106 Z2393 106),Z7104,(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨(R u127 Z3252 127),Z7804,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),(R (R Z5047 u76 76) u112 112),(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨Z1496,(R Z6713 u68 68),Z1496,Z1496⟩,⟨(R u113 Z2635 113),(R Z7254 u34 34),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3517⟩,⟨⟨Z576,(R (R Z5396 u22 22) u86 86),Z576,Z576⟩,⟨Z1912,(R (R Z6847 u34 34) u68 68),Z1912,Z1912⟩,⟨Z2859,(R Z7515 u88 88),Z2859,Z2859⟩,Z3762⟩,⟨⟨(R u79 Z749 79),(R Z6027 u68 68),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u107 (R u106 Z2110 106) 107),Z6991,(R u107 (R u106 Z2110 106) 107),(R u107 (R u106 Z2110 106) 107)⟩,⟨Z3073,Z7632,Z3073,Z3073⟩,(R Z4140 u91 91)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4787 u22 22) u86 86),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1192,Z6507,Z1192,Z1192⟩,⟨(R u49 Z2524 49),(R Z7135 u34 34),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3273 63),Z7832,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z365,(R (R Z5161 u102 102) u112 112),Z365,Z365⟩,⟨(R (R Z1550 u86 86) u96 96),(R (R Z6738 u34 34) u68 68),(R (R Z1550 u86 86) u96 96),(R (R Z1550 u86 86) u96 96)⟩,⟨(R u49 Z2719 49),Z7281,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3575⟩,⟨⟨(R u79 Z656 79),(R (R Z5643 u91 91) u112 112),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1977,(R Z6881 u68 68),Z1977,Z1977⟩,⟨Z2896,(R Z7537 u88 88),Z2896,Z2896⟩,Z3831⟩,⟨⟨(R u79 Z786 79),Z6103,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u108 (R u106 Z2175 106) 108),Z7019,(R u108 (R u106 Z2175 106) 108),(R u108 (R u106 Z2175 106) 108)⟩,⟨(R u127 Z3153 127),Z7716,(R u127 Z3153 127),(R u127 Z3153 127)⟩,(R (R (R Z4278 u22 22) u86 86) u102 102)⟩⟩,⟨⟨⟨(R u36 Z156 36),(R (R Z4874 u102 102) u124 124),(R u36 Z156 36),(R u36 Z156 36)⟩,⟨(R u92 (R u90 Z1318 90) 92),(R Z6566 u34 34),(R u92 (R u90 Z1318 90) 92),(R u92 (R u90 Z1318 90) 92)⟩,⟨Z2541,Z7167,Z2541,Z2541⟩,Z3375⟩,⟨⟨(R u1 Z414 1),(R (R (R Z5340 u22 22) u86 86) u91 91),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6762 u68 68),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2774,(R Z7355 u34 34),Z2774,Z2774⟩,Z3642⟩,⟨⟨Z704,(R (R (R Z5812 u102 102) u112 112) u124 124),Z704,Z704⟩,⟨(R Z2029 u111 111),Z6909,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u49 Z2932 49),(R Z7561 u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3868⟩,⟨⟨(R u90 (R u84 Z904 84) 90),Z6166,(R u90 (R u84 Z904 84) 90),(R u90 (R u84 Z904 84) 90)⟩,⟨Z2300,Z7046,Z2300,Z2300⟩,⟨Z3198,(R Z7739 u34 34),Z3198,Z3198⟩,(R (R Z4310 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R (R (R Z4941 u22 22) u76 76) u86 86) u96 96),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1363 u28 28),Z6647,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u113 Z2577 113),(R Z7214 u88 88),(R u113 Z2577 113),(R u113 Z2577 113)⟩,Z3458⟩,⟨⟨(R (R Z484 u26 26) u42 42),(R (R (R (R Z5364 u22 22) u86 86) u96 96) u102 102),(R (R Z484 u26 26) u42 42),(R (R Z484 u26 26) u42 42)⟩,⟨(R Z1814 u100 100),(R (R Z6808 u34 34) u68 68),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u63 Z2811 63),(R Z7447 u34 34),(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3701⟩,⟨⟨Z722,(R Z5915 u34 34),Z722,Z722⟩,⟨(R u36 Z2048 36),(R Z6952 u88 88),(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R (R Z2989 u26 26) u42 42),Z7601,(R (R Z2989 u26 26) u42 42),(R (R Z2989 u26 26) u42 42)⟩,Z4018⟩,⟨⟨Z1023,Z6234,Z1023,Z1023⟩,⟨Z2351,Z7081,Z2351,Z2351⟩,⟨Z3225,(R Z7758 u34 34),Z3225,Z3225⟩,(R Z4604 u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4634 u112 112),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1063,(R Z6255 u34 34),Z1063,Z1063⟩,⟨Z2362,(R Z7087 u88 88),Z2362,Z2362⟩,⟨(R u63 Z3233 63),(R Z7767 u34 34),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R Z268 u22 22),(R (R (R Z4949 u22 22) u76 76) u86 86),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1454,Z6667,Z1454,Z1454⟩,⟨(R u49 Z2597 49),Z7240,(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3467⟩,⟨⟨(R u90 Z502 90),(R (R (R (R Z5371 u22 22) u86 86) u96 96) u124 124),(R u90 Z502 90),(R u90 Z502 90)⟩,⟨(R (R u36 (R Z1839 u34 34) 36) u44 44),(R Z6830 u68 68),(R (R u36 (R Z1839 u34 34) 36) u44 44),(R (R u36 (R Z1839 u34 34) 36) u44 44)⟩,⟨(R u63 Z2826 63),Z7459,(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3735⟩,⟨⟨(R u15 Z732 15),(R Z5959 u68 68),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R (R (R Z2077 u100 100) u102 102) u112 112),(R Z6958 u88 88),(R (R (R Z2077 u100 100) u102 102) u112 112),(R (R (R Z2077 u100 100) u102 102) u112 112)⟩,⟨(R u106 (R u90 Z3001 90) 106),Z7614,(R u106 (R u90 Z3001 90) 106),(R u106 (R u90 Z3001 90) 106)⟩,(R (R (R Z4058 u22 22) u76 76) u86 86)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z4735 u22 22) u76 76) u86 86),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1167,(R Z6378 u88 88),Z1167,Z1167⟩,⟨(R Z2475 u44 44),Z7121,(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨(R u127 Z3259 127),Z7815,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z320 15),(R (R (R Z5077 u22 22) u86 86) u96 96),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1504,(R Z6724 u68 68),Z1504,Z1504⟩,⟨(R u36 Z2653 36),Z7266,(R u36 Z2653 36),(R u36 Z2653 36)⟩,Z3536⟩,⟨⟨(R u15 Z621 15),(R (R (R (R Z5413 u22 22) u86 86) u112 112) u124 124),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1922 u102 102),(R Z6861 u68 68),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2872,(R (R Z7522 u34 34) u88 88),Z2872,Z2872⟩,Z3773⟩,⟨⟨Z758,(R Z6061 u34 34),Z758,Z758⟩,⟨(R u106 Z2119 106),(R Z6997 u34 34),(R u106 Z2119 106),(R u106 Z2119 106)⟩,⟨(R (R Z3095 u28 28) u44 44),(R Z7693 u34 34),(R (R Z3095 u28 28) u44 44),(R (R Z3095 u28 28) u44 44)⟩,(R Z4184 u124 124)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R (R Z4795 u22 22) u86 86) u112 112),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R Z1208 u20 20) u22 22),(R Z6539 u34 34),(R (R Z1208 u20 20) u22 22),(R (R Z1208 u20 20) u22 22)⟩,⟨(R u113 Z2529 113),Z7149,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3318,Z7841,Z3318,Z3318⟩⟩,⟨⟨Z378,(R Z5190 u124 124),Z378,Z378⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z6745 u68 68),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2738 113),Z7290,(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3598⟩,⟨⟨Z671,(R (R Z5724 u96 96) u102 102),Z671,Z671⟩,⟨Z2006,Z6890,Z2006,Z2006⟩,⟨(R Z2907 u88 88),(R Z7544 u88 88),(R Z2907 u88 88),(R Z2907 u88 88)⟩,Z3848⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z6131 u34 34),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u106 Z2180 106),Z7025,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u127 Z3165 127),Z7727,(R u127 Z3165 127),(R u127 Z3165 127)⟩,(R (R Z4296 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4898 u112 112),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u92 (R u90 Z1325 90) 92),Z6603,(R u92 (R u90 Z1325 90) 92),(R u92 (R u90 Z1325 90) 92)⟩,⟨(R u49 Z2548 49),Z7172,(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3395⟩,⟨⟨(R u65 Z434 65),(R (R (R (R Z5348 u22 22) u86 86) u91 91) u112 112),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6786 u68 68),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2779 u22 22),Z7377,(R Z2779 u22 22),(R Z2779 u22 22)⟩,Z3654⟩,⟨⟨Z711,(R Z5828 u112 112),Z711,Z711⟩,⟨(R u36 Z2036 36),Z6915,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R u113 Z2952 113),(R Z7566 u88 88),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3881⟩,⟨⟨(R Z940 u20 20),(R Z6194 u34 34),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2326,Z7052,Z2326,Z2326⟩,⟨Z3208,(R Z7745 u34 34),Z3208,Z3208⟩,(R Z4452 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4694 u112 112),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1072 u86 86),Z6282,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R Z2369 u42 42),(R Z7092 u88 88),(R Z2369 u42 42),(R Z2369 u42 42)⟩,⟨(R u63 Z3239 63),Z7780,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R Z272 u22 22),(R (R (R Z5008 u76 76) u96 96) u112 112),(R Z272 u22 22),(R Z272 u22 22)⟩,⟨Z1478,Z6695,Z1478,Z1478⟩,⟨(R u113 Z2621 113),Z7246,(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3493⟩,⟨⟨Z512,(R (R (R (R Z5386 u22 22) u86 86) u102 102) u112 112),Z512,Z512⟩,⟨Z1879,(R (R Z6839 u34 34) u68 68),Z1879,Z1879⟩,⟨(R u127 Z2841 127),Z7486,(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3746⟩,⟨⟨(R u15 Z741 15),(R (R Z5975 u68 68) u88 88),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R (R Z2081 u100 100) u112 112),Z6970,(R (R Z2081 u100 100) u112 112),(R (R Z2081 u100 100) u112 112)⟩,⟨(R u106 (R u90 Z3011 90) 106),Z7621,(R u106 (R u90 Z3011 90) 106),(R u106 (R u90 Z3011 90) 106)⟩,(R (R Z4086 u76 76) u102 102)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4752 u22 22) u86 86),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1176 u88 88),(R Z6399 u88 88),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R Z2479 u44 44),Z7126,(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨(R u63 Z3265 63),Z7820,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z5085 u22 22) u86 86),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R (R Z1522 u22 22) u26 26),(R Z6729 u68 68),(R (R Z1522 u22 22) u26 26),(R (R Z1522 u22 22) u26 26)⟩,⟨(R u84 Z2680 84),Z7271,(R u84 Z2680 84),(R u84 Z2680 84)⟩,Z3547⟩,⟨⟨(R u15 Z633 15),(R (R (R Z5417 u22 22) u86 86) u124 124),(R u15 Z633 15),(R u15 Z633 15)⟩,⟨Z1932,(R Z6866 u68 68),Z1932,Z1932⟩,⟨Z2878,(R (R Z7527 u34 34) u88 88),Z2878,Z2878⟩,Z3814⟩,⟨⟨(R u15 Z762 15),Z6071,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u108 (R u106 Z2165 106) 108),Z7008,(R u108 (R u106 Z2165 106) 108),(R u108 (R u106 Z2165 106) 108)⟩,⟨(R u63 Z3125 63),Z7698,(R u63 Z3125 63),(R u63 Z3125 63)⟩,(R (R (R Z4262 u22 22) u86 86) u91 91)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4834 u91 91) u112 112),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u90 Z1267 90),(R Z6554 u34 34),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R u113 Z2533 113),Z7154,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3323,Z7851,Z3323,Z3323⟩⟩,⟨⟨(R Z401 u68 68),(R (R (R Z5318 u22 22) u86 86) u102 102),(R Z401 u68 68),(R Z401 u68 68)⟩,⟨Z1621,(R (R Z6750 u68 68) u88 88),Z1621,Z1621⟩,⟨(R u113 Z2745 113),(R Z7313 u88 88),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3614⟩,⟨⟨Z688,(R (R Z5749 u96 96) u112 112),Z688,Z688⟩,⟨Z2015,Z6897,Z2015,Z2015⟩,⟨(R Z2911 u88 88),(R Z7549 u88 88),(R Z2911 u88 88),(R Z2911 u88 88)⟩,Z3859⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z6143,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u108 (R u107 Z2218 107) 108),Z7034,(R u108 (R u107 Z2218 107) 108),(R u108 (R u107 Z2218 107) 108)⟩,⟨Z3184,Z7731,Z3184,Z3184⟩,(R (R (R Z4300 u22 22) u86 86) u112 112)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R Z4910 u76 76) u96 96),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u92 (R u90 Z1329 90) 92),Z6627,(R u92 (R u90 Z1329 90) 92),(R u92 (R u90 Z1329 90) 92)⟩,⟨(R u113 Z2570 113),(R (R Z7205 u34 34) u88 88),(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3418⟩,⟨⟨(R u65 Z452 65),(R (R (R Z5352 u22 22) u86 86) u96 96),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1765,(R (R (R Z6796 u34 34) u68 68) u88 88),Z1765,Z1765⟩,⟨(R Z2801 u86 86),(R Z7413 u34 34),(R Z2801 u86 86),(R Z2801 u86 86)⟩,Z3670⟩,⟨⟨Z715,(R Z5863 u112 112),Z715,Z715⟩,⟨Z2040,Z6931,Z2040,Z2040⟩,⟨(R u113 Z2958 113),(R Z7589 u34 34),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3886⟩,⟨⟨(R u84 Z953 84),Z6206,(R u84 Z953 84),(R u84 Z953 84)⟩,⟨(R Z2342 u111 111),(R Z7068 u88 88),(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨Z3214,(R Z7750 u34 34),Z3214,Z3214⟩,(R Z4498 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4709 u112 112),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1130,(R Z6311 u34 34),Z1130,Z1130⟩,⟨(R u106 Z2380 106),Z7099,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R u127 Z3248 127),Z7796,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R Z295 u102 102),(R (R (R Z5025 u76 76) u102 102) u112 112),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1492,Z6707,Z1492,Z1492⟩,⟨(R u113 Z2632 113),(R Z7250 u34 34),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3500⟩,⟨⟨(R u107 (R u79 Z551 79) 107),(R (R (R Z5393 u22 22) u86 86) u112 112),(R u107 (R u79 Z551 79) 107),(R u107 (R u79 Z551 79) 107)⟩,⟨Z1896,(R (R Z6844 u34 34) u68 68),Z1896,Z1896⟩,⟨(R u127 Z2850 127),(R Z7494 u88 88),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3759⟩,⟨⟨(R u79 Z745 79),(R Z6007 u68 68),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R (R Z2105 u42 42) u43 43),Z6988,(R (R Z2105 u42 42) u43 43),(R (R Z2105 u42 42) u43 43)⟩,⟨(R u63 Z3025 63),Z7629,(R u63 Z3025 63),(R u63 Z3025 63)⟩,(R Z4120 u76 76)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4767,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1181,Z6446,Z1181,Z1181⟩,⟨(R u49 Z2514 49),(R Z7131 u34 34),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3270 63),Z7828,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z5139 u96 96) u102 102),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u90 Z1533 90),(R (R Z6734 u68 68) u88 88),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u49 Z2706 49),Z7277,(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3557⟩,⟨⟨(R u79 Z646 79),(R Z5593 u91 91),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1939,(R Z6878 u68 68),Z1939,Z1939⟩,⟨Z2886,(R Z7532 u88 88),Z2886,Z2886⟩,Z3828⟩,⟨⟨(R u15 Z766 15),Z6091,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u106 Z2171 106),Z7015,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u63 Z3140 63),Z7712,(R u63 Z3140 63),(R u63 Z3140 63)⟩,(R (R (R Z4270 u22 22) u86 86) u96 96)⟩⟩,⟨⟨⟨(R Z139 u68 68),(R Z4871 u102 102),(R Z139 u68 68),(R Z139 u68 68)⟩,⟨(R u92 (R u90 Z1315 90) 92),(R Z6559 u34 34),(R u92 (R u90 Z1315 90) 92),(R u92 (R u90 Z1315 90) 92)⟩,⟨(R u113 Z2537 113),Z7160,(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3357⟩,⟨⟨(R (R Z405 u68 68) u88 88),(R (R Z5324 u22 22) u86 86),(R (R Z405 u68 68) u88 88),(R (R Z405 u68 68) u88 88)⟩,⟨Z1630,(R Z6757 u68 68),Z1630,Z1630⟩,⟨Z2761,Z7349,Z2761,Z2761⟩,Z3618⟩,⟨⟨Z694,(R (R Z5807 u102 102) u112 112),Z694,Z694⟩,⟨(R Z2025 u111 111),(R Z6903 u88 88),(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R u49 Z2920 49),(R Z7554 u88 88),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3863⟩,⟨⟨(R (R Z887 u20 20) u22 22),Z6159,(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨(R u108 (R u107 Z2225 107) 108),Z7042,(R u108 (R u107 Z2225 107) 108),(R u108 (R u107 Z2225 107) 108)⟩,⟨Z3195,(R Z7735 u34 34),Z3195,Z3195⟩,(R (R (R Z4306 u22 22) u86 86) u124 124)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R (R Z4937 u22 22) u76 76) u86 86),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1355,Z6638,Z1355,Z1355⟩,⟨(R u113 Z2574 113),(R Z7209 u88 88),(R u113 Z2574 113),(R u113 Z2574 113)⟩,Z3445⟩,⟨⟨(R Z481 u42 42),(R (R Z5360 u22 22) u86 86),(R Z481 u42 42),(R Z481 u42 42)⟩,⟨(R u107 Z1808 107),(R (R Z6803 u68 68) u88 88),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R (R Z2805 u86 86) u102 102),(R Z7444 u34 34),(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩,Z3690⟩,⟨⟨Z719,(R Z5870 u112 112),Z719,Z719⟩,⟨Z2044,(R (R Z6949 u34 34) u88 88),Z2044,Z2044⟩,⟨Z2976,(R Z7594 u34 34),Z2976,Z2976⟩,(R (R Z3986 u22 22) u86 86)⟩,⟨⟨(R u92 (R u84 Z1005 84) 92),Z6223,(R u92 (R u84 Z1005 84) 92),(R u92 (R u84 Z1005 84) 92)⟩,⟨(R Z2347 u111 111),Z7074,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3221,(R Z7755 u34 34),Z3221,Z3221⟩,(R Z4542 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4720 u112 112),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1141,(R Z6350 u88 88),Z1141,Z1141⟩,⟨(R (R Z2398 u102 102) u112 112),Z7106,(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,⟨(R u127 Z3253 127),Z7805,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),(R (R Z5053 u76 76) u112 112),(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨Z1497,(R Z6714 u68 68),Z1497,Z1497⟩,⟨(R u113 Z2636 113),(R Z7255 u34 34),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3519⟩,⟨⟨(R (R Z588 u28 28) u44 44),(R (R (R Z5408 u22 22) u86 86) u112 112),(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,⟨Z1913,(R Z6854 u68 68),Z1913,Z1913⟩,⟨Z2860,(R Z7518 u88 88),Z2860,Z2860⟩,Z3763⟩,⟨⟨(R u79 Z751 79),Z6031,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u107 (R u106 Z2112 106) 107),(R Z6992 u34 34),(R u107 (R u106 Z2112 106) 107),(R u107 (R u106 Z2112 106) 107)⟩,⟨Z3082,(R Z7688 u34 34),Z3082,Z3082⟩,Z4144⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z4788 u22 22) u86 86) u96 96),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1202,Z6531,Z1202,Z1202⟩,⟨(R u113 Z2525 113),(R Z7136 u34 34),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3274 63),Z7837,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z366,(R Z5164 u102 102),Z366,Z366⟩,⟨Z1553,(R Z6740 u68 68),Z1553,Z1553⟩,⟨(R u113 Z2727 113),Z7282,(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3578⟩,⟨⟨(R u79 Z657 79),(R (R Z5659 u96 96) u112 112),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1999,(R Z6883 u68 68),Z1999,Z1999⟩,⟨Z2897,(R Z7538 u88 88),Z2897,Z2897⟩,Z3832⟩,⟨⟨(R (R (R Z810 u76 76) u96 96) u112 112),Z6106,(R (R (R Z810 u76 76) u96 96) u112 112),(R (R (R Z810 u76 76) u96 96) u112 112)⟩,⟨(R u108 (R u106 Z2176 106) 108),Z7020,(R u108 (R u106 Z2176 106) 108),(R u108 (R u106 Z2176 106) 108)⟩,⟨(R u127 Z3154 127),Z7717,(R u127 Z3154 127),(R u127 Z3154 127)⟩,(R (R (R Z4280 u22 22) u86 86) u102 102)⟩⟩,⟨⟨⟨(R u36 Z159 36),(R Z4875 u102 102),(R u36 Z159 36),(R u36 Z159 36)⟩,⟨(R u90 Z1319 90),(R Z6567 u34 34),(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨(R u49 Z2542 49),Z7168,(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3376⟩,⟨⟨(R u1 Z415 1),(R (R (R (R Z5341 u22 22) u86 86) u91 91) u96 96),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6763 u68 68),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2775 u22 22),(R Z7356 u34 34),(R Z2775 u22 22),(R Z2775 u22 22)⟩,Z3644⟩,⟨⟨Z705,(R (R Z5813 u102 102) u112 112),Z705,Z705⟩,⟨Z2030,Z6910,Z2030,Z2030⟩,⟨(R u113 Z2940 113),(R Z7562 u88 88),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3874⟩,⟨⟨(R u90 (R u84 Z905 84) 90),Z6167,(R u90 (R u84 Z905 84) 90),(R u90 (R u84 Z905 84) 90)⟩,⟨Z2317,Z7047,Z2317,Z2317⟩,⟨Z3199,(R Z7740 u34 34),Z3199,Z3199⟩,(R (R Z4312 u22 22) u86 86)⟩⟩,⟨⟨⟨Z244,(R (R (R (R Z4943 u22 22) u76 76) u86 86) u102 102),Z244,Z244⟩,⟨(R Z1364 u28 28),Z6650,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2593,Z7223,Z2593,Z2593⟩,Z3460⟩,⟨⟨(R (R Z485 u26 26) u42 42),(R (R (R Z5365 u22 22) u86 86) u96 96),(R (R Z485 u26 26) u42 42),(R (R Z485 u26 26) u42 42)⟩,⟨(R u36 Z1824 36),(R Z6814 u68 68),(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u63 Z2814 63),(R Z7449 u34 34),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3703⟩,⟨⟨Z723,Z5939,Z723,Z723⟩,⟨(R u36 Z2049 36),(R Z6953 u88 88),(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R (R Z2990 u26 26) u42 42),Z7604,(R (R Z2990 u26 26) u42 42),(R (R Z2990 u26 26) u42 42)⟩,(R Z4034 u112 112)⟩,⟨⟨(R Z1044 u22 22),(R Z6238 u88 88),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2352,(R Z7082 u88 88),Z2352,Z2352⟩,⟨Z3226,(R Z7763 u34 34),Z3226,Z3226⟩,(R (R Z4606 u102 102) u112 112)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25894 ok25894)
