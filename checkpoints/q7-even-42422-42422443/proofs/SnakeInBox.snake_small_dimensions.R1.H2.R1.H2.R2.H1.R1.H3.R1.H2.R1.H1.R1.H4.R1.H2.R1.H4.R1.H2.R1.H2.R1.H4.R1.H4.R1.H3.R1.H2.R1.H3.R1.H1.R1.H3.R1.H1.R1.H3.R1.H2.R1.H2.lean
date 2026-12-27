import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1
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
private def s29564 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3514795) (lf 111057654382666) (lf 90117)) (node (lf 15369412773) (lf 981896879422521372) (lf 15369412773) (lf 15369412773)) (node (lf 130305886822541) (lf 1062954524816015372) (lf 130305886822541) (lf 130305886822541)) (node (lf 16040943791) (lf 972852292208951304) (lf 16040943791) (lf 16040943791))) (node (node (lf 1812045835) (lf 1335380) (lf 1812045835) (lf 1812045835)) (node (lf 100617462112403) (lf 16913105020) (lf 100617462112403) (lf 100617462112403)) (node (lf 103366625961301253300994070) (lf 97863514972210) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 140753999134936) (lf 801730900605157412) (lf 140753999134936) (lf 140753999134936))) (node (node (lf 679955) (lf 9297969740255699828752) (lf 679955) (lf 679955)) (node (lf 1405158271937314840) (lf 8855364996966898057270) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 139103053652125) (lf 945866978798223434) (lf 139103053652125) (lf 139103053652125)) (node (lf 2105473) (lf 990885382684540970) (lf 2105473) (lf 2105473))) (node (node (lf 4093911069) (lf 1080969471201902616) (lf 4093911069) (lf 4093911069)) (node (lf 1728707) (lf 1080987063388209236) (lf 1728707) (lf 1728707)) (node (lf 15369543845) (lf 6789140484234552836104) (lf 15369543845) (lf 15369543845)) (node (lf 3244331) (lf 111056043720764) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1204363) (lf 3482023) (lf 1062970465587003472) (lf 1204363)) (node (lf 1035927981061849222) (lf 8855446047466539712540) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1071978770998018190) (lf 945846088077295652) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 7852679219) (lf 738667310071709708) (lf 7852679219) (lf 7852679219))) (node (node (lf 9887580933094851559428) (lf 981890282822516800) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 33538661834789) (lf 138553498501216) (lf 33538661834789) (lf 33538661834789)) (node (lf 5973401625) (lf 107758515421244) (lf 5973401625) (lf 5973401625)) (node (lf 16846250171) (lf 882795693897973796) (lf 16846250171) (lf 16846250171))) (node (node (lf 5704687645) (lf 8265069165716397735952) (lf 5704687645) (lf 5704687645)) (node (lf 138001260109995) (lf 1008918479602712640) (lf 138001260109995) (lf 138001260109995)) (node (lf 53332555800657) (lf 6980100176) (lf 53332555800657) (lf 53332555800657)) (node (lf 3162371) (lf 9002902918560800620594) (lf 3162371) (lf 3162371))) (node (node (lf 86441664369572614215221262) (lf 131948912214040) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1035945575395639430) (lf 738665112055087112) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1621357445551800420) (lf 765686710423339016) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3277117) (lf 134148204068924) (lf 3277117) (lf 3277117)))) (node (node (node (lf 13221568645) (lf 3359103) (lf 1098999263142936668) (lf 13221568645)) (node (lf 15906201741) (lf 117659824472116) (lf 15906201741) (lf 15906201741)) (node (lf 63228026183699) (lf 945860936248999974) (lf 63228026183699) (lf 63228026183699)) (node (lf 68727329169461) (lf 7453367388276404027404) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 13758603405) (lf 927820693310210064) (lf 13758603405) (lf 13758603405)) (node (lf 101716973740197) (lf 918839889179967540) (lf 101716973740197) (lf 101716973740197)) (node (lf 138003542139035) (lf 1004411581708681284) (lf 138003542139035) (lf 138003542139035)) (node (lf 139105067245789) (lf 972867686445547556) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 14429642887) (lf 927827290380009496) (lf 14429642887) (lf 14429642887)) (node (lf 68723839311901) (lf 1008919579919646798) (lf 68723839311901) (lf 68723839311901)) (node (lf 876647) (lf 990910678095855704) (lf 876647) (lf 876647)) (node (lf 3408145) (lf 1098979471933276216) (lf 3408145) (lf 3408145))) (node (node (lf 2214830097) (lf 113260167282716) (lf 2214830097) (lf 2214830097)) (node (lf 5973254153) (lf 122604673957896) (lf 5973254153) (lf 5973254153)) (node (lf 1941613) (lf 828737105206640648) (lf 1941613) (lf 1941613)) (node (lf 3244363) (lf 107759119499332) (lf 3244363) (lf 3244363)))) (node (node (node (lf 13356032135) (lf 10469531676) (lf 13356032135) (lf 13356032135)) (node (lf 131403384971431) (lf 12482936890) (lf 131403384971431) (lf 131403384971431)) (node (lf 64327672045651) (lf 990896932791222314) (lf 64327672045651) (lf 64327672045651)) (node (lf 2023667) (lf 945832894541742092) (lf 2023667) (lf 2023667))) (node (node (lf 7600842263877932630150) (lf 102264245534736) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 93694038668630720082395158) (lf 981883680853753908) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 68725718605853) (lf 1098986074036666436) (lf 68725718605853) (lf 68725718605853)) (node (lf 115457138689183988937637950) (lf 882798990016872490) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 3959644179) (lf 16107044888) (lf 3959644179) (lf 3959644179)) (node (lf 1581121) (lf 963883575726997582) (lf 1581121) (lf 1581121)) (node (lf 8929278100447367282850) (lf 134148204068959) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3473695) (lf 101162049732664) (lf 3473695) (lf 3473695))) (node (node (lf 1335331) (lf 8855247889082935050268) (lf 1335331) (lf 1335331)) (node (lf 120410282221707) (lf 860278797688422412) (lf 120410282221707) (lf 120410282221707)) (node (lf 16980517101) (lf 7969876220142187741192) (lf 16980517101) (lf 16980517101)) (node (lf 3473751) (lf 945864778902536262) (lf 3473751) (lf 3473751))))) (node (node (node (node (lf 155659) (lf 3260771) (lf 972888577166475338) (lf 155659)) (node (lf 56628540203047) (lf 927827290783072284) (lf 56628540203047) (lf 56628540203047)) (node (lf 1062970472097464460) (lf 860280998322323492) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 8855513644349823500462) (lf 1098953083654373384) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 5033517067) (lf 15033720928) (lf 5033517067) (lf 5033517067)) (node (lf 102816619585683) (lf 123159127523406) (lf 102816619585683) (lf 102816619585683)) (node (lf 135804250415303) (lf 882810542673657912) (lf 135804250415303) (lf 135804250415303)) (node (lf 140753998905528) (lf 828752496758816804) (lf 140753998905528) (lf 140753998905528))) (node (node (lf 5570453523) (lf 9297996761853464100880) (lf 5570453523) (lf 5570453523)) (node (lf 12953526453) (lf 864793388674187322) (lf 12953526453) (lf 12953526453)) (node (lf 1135028616763637916) (lf 111063493050442) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 8657969249) (lf 972870984980430890) (lf 8657969249) (lf 8657969249))) (node (node (lf 6241624093) (lf 117661435084824) (lf 6241624093) (lf 6241624093)) (node (lf 125358017388738) (lf 8855419057754612645974) (lf 125358017388738) (lf 125358017388738)) (node (lf 7986815079) (lf 7453223270889304653832) (lf 7986815079) (lf 7986815079)) (node (lf 3506479) (lf 120952453726268) (lf 3506479) (lf 3506479)))) (node (node (node (lf 872488965) (lf 3228021) (lf 1099008059235991632) (lf 872488965)) (node (lf 10994520702000933650442) (lf 102266258800686) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 5436465169) (lf 105014367158308) (lf 5436465169) (lf 5436465169)) (node (lf 16577896691) (lf 7231889365801174908940) (lf 16577896691) (lf 16577896691))) (node (node (lf 1206980094371930116) (lf 123158993854560) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 64324987412517) (lf 9297969756748374245422) (lf 64324987412517) (lf 64324987412517)) (node (lf 6510288921) (lf 115461539381308) (lf 6510288921) (lf 6510288921)) (node (lf 68727732019261) (lf 891802893152731172) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 10182981059645553131524) (lf 1080943082922999824) (lf 10182981059645553131524) (lf 10182981059645553131524)) (node (lf 1126004372998078634) (lf 8265069192104676802624) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 106390194929471084095471648) (lf 134148203995216) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3293443) (lf 1062947375842721842) (lf 3293443) (lf 3293443))) (node (node (lf 1564833) (lf 1080981565829988376) (lf 1564833) (lf 1564833)) (node (lf 7047012421) (lf 801715506838388744) (lf 7047012421) (lf 7047012421)) (node (lf 7449960491) (lf 801715505831755784) (lf 7449960491) (lf 7449960491)) (node (lf 3440961) (lf 891820485338775620) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1105927) (lf 3539327) (lf 1105927) (lf 1105927)) (node (lf 129753781928076) (lf 138550545711156) (lf 129753781928076) (lf 129753781928076)) (node (lf 102158438020455122562727954) (lf 1062954526560845862) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 112434676543674628493180980) (lf 882782499758440460) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 3154255887) (lf 85771570872336) (lf 3154255887) (lf 3154255887)) (node (lf 101167217918116) (lf 9298023803242437673012) (lf 101167217918116) (lf 101167217918116)) (node (lf 138003407790235) (lf 107764957970500) (lf 138003407790235) (lf 138003407790235)) (node (lf 141304224653533) (lf 9003074047650059616292) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 3825410071) (lf 1134992876326060056) (lf 3825410071) (lf 3825410071)) (node (lf 11658900736126696767516) (lf 123158993305684) (lf 11658900736126696767516) (lf 11658900736126696767516)) (node (lf 106994141370981130044981282) (lf 1062968272133914712) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3277077) (lf 7969876246530466807864) (lf 3277077) (lf 3277077))) (node (node (lf 4362346521) (lf 131951865233436) (lf 4362346521) (lf 4362346521)) (node (lf 7047094281) (lf 972852292678778888) (lf 7047094281) (lf 7047094281)) (node (lf 13429788193594314408036) (lf 891787497708158984) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3359055) (lf 8117513256112264724548) (lf 3359055) (lf 3359055)))) (node (node (node (lf 1140924423) (lf 1008895937198424092) (lf 1140924423) (lf 1140924423)) (node (lf 1974447) (lf 13691781184) (lf 1974447) (lf 1974447)) (node (lf 7852433491) (lf 860288695843356722) (lf 7852433491) (lf 7852433491)) (node (lf 16577880279) (lf 972854492306014220) (lf 16577880279) (lf 16577880279))) (node (node (lf 10035389081661512728588) (lf 9664364560) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 135802102669479) (lf 8265123228703135580212) (lf 135802102669479) (lf 135802102669479)) (node (lf 68725718556701) (lf 108864469598278) (lf 68725718556701) (lf 68725718556701)) (node (lf 2105567) (lf 7305793452179133595690) (lf 2105567) (lf 2105567))) (node (node (lf 10537361547) (lf 927840484519739416) (lf 10537361547) (lf 10537361547)) (node (lf 96718788228421268288241696) (lf 8265105228598277226574) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7047258181) (lf 6789032397843495747592) (lf 7047258181) (lf 7047258181)) (node (lf 3195173) (lf 972878681561825336) (lf 3195173) (lf 3195173))) (node (node (lf 417827) (lf 837755298235498524) (lf 417827) (lf 417827)) (node (lf 8043708269824413548682) (lf 105012756185100) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 15906676941) (lf 9002893888271801679880) (lf 15906676941) (lf 15906676941)) (node (lf 3490139) (lf 1062958370958999622) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 1138821) (lf 3178861) (lf 115455700910160) (lf 1138821)) (node (lf 10847144912192639614982) (lf 8855364982673246896156) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 100949364644900102929465358) (lf 90166329311268) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 13577380161132323242088) (lf 9002956938666584981512) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 13624270987) (lf 864790095440904244) (lf 13624270987) (lf 13624270987)) (node (lf 8929043885775664726162) (lf 14630469716) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 9076798002144061571222) (lf 972882535221231672) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8389615675) (lf 972867685371576356) (lf 8389615675) (lf 8389615675))) (node (node (lf 14161240211) (lf 8855301925681393827856) (lf 14161240211) (lf 14161240211)) (node (lf 67624059232307) (lf 1008918479200059450) (lf 67624059232307) (lf 67624059232307)) (node (lf 778331) (lf 115461539381328) (lf 778331) (lf 778331)) (node (lf 17249050865) (lf 97861904072754) (lf 17249050865) (lf 17249050865))) (node (node (lf 121506840682637) (lf 113255335444504) (lf 121506840682637) (lf 121506840682637)) (node (lf 1630279) (lf 105014501302310) (lf 1630279) (lf 1630279)) (node (lf 6912794663) (lf 8117306057544056471560) (lf 6912794663) (lf 6912794663)) (node (lf 3277107) (lf 115455700910140) (lf 3277107) (lf 3277107)))) (node (node (node (lf 106501) (lf 3252619) (lf 9003002015344788996178) (lf 106501)) (node (lf 12550791339) (lf 11677630510) (lf 12550791339) (lf 12550791339)) (node (lf 7584096337) (lf 860280998456541222) (lf 7584096337) (lf 7584096337)) (node (lf 16577880275) (lf 828739302619283468) (lf 16577880275) (lf 16577880275))) (node (node (lf 86321394720901) (lf 1008926174237950042) (lf 86321394720901) (lf 86321394720901)) (node (lf 64325524332597) (lf 7084369478396991160372) (lf 64325524332597) (lf 64325524332597)) (node (lf 51133398278219) (lf 6979838012) (lf 51133398278219) (lf 51133398278219)) (node (lf 68727329366077) (lf 972867685371740196) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1677910023) (lf 8855446040869469945872) (lf 1677910023) (lf 1677910023)) (node (lf 35738222026805) (lf 1135012667535818816) (lf 35738222026805) (lf 35738222026805)) (node (lf 1153045214564942040) (lf 990907373118521426) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3293449) (lf 1062947375842918450) (lf 3293449) (lf 3293449))) (node (node (lf 1564827) (lf 1135030259721961496) (lf 1564827) (lf 1564827)) (node (lf 5436399625) (lf 882780300131205128) (lf 5436399625) (lf 5436399625)) (node (lf 16846266603) (lf 828737102253850632) (lf 16846266603) (lf 16846266603)) (node (lf 3547567) (lf 7748542345840383574084) (lf 3547567) (lf 3547567)))) (node (node (node (lf 9597689991) (lf 1008895936393117712) (lf 9597689991) (lf 9597689991)) (node (lf 11142328850567594852390) (lf 113261912113206) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 981902380672499858) (lf 105014769451050) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 139104664576181) (lf 891789699013197836) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 9731956871) (lf 7600761199080276983824) (lf 9731956871) (lf 9731956871)) (node (lf 134152566751396) (lf 981896881033134132) (lf 134152566751396) (lf 134152566751396)) (node (lf 9224371956933029609626) (lf 972885278027612228) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1153060609606975708) (lf 882796791798988838) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 5973155865) (lf 12482723864) (lf 5973155865) (lf 5973155865)) (node (lf 532543) (lf 1008923977966157910) (lf 532543) (lf 532543)) (node (lf 1876163) (lf 120953259155548) (lf 1876163) (lf 1876163)) (node (lf 3490073) (lf 891813886658396216) (lf 3490073) (lf 3490073))) (node (node (lf 6510092321) (lf 6715425576528734748700) (lf 6510092321) (lf 6510092321)) (node (lf 12175328519692063694914) (lf 105012488110088) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 1639378441600868452) (lf 990866690986704904) (lf 1639378441600868452) (lf 1639378441600868452)) (node (lf 3260753) (lf 972885278631592004) (lf 3260753) (lf 3260753)))) (node (node (node (lf 79174032212100) (lf 12483584058) (lf 79174032212100) (lf 79174032212100)) (node (lf 131954281660560) (lf 123158187999296) (lf 131954281660560) (lf 131954281660560)) (node (lf 5973385285) (lf 909832140035276850) (lf 5973385285) (lf 5973385285)) (node (lf 16577650871) (lf 747687703466000420) (lf 16577650871) (lf 16577650871))) (node (node (lf 9731956873) (lf 138548129792016) (lf 9731956873) (lf 9731956873)) (node (lf 9076653869361651826838) (lf 9298167918430513791028) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 139103322218715) (lf 108864469794886) (lf 139103322218715) (lf 139103322218715)) (node (lf 2056415) (lf 7969876238833885413418) (lf 2056415) (lf 2056415))) (node (node (lf 14698111123) (lf 1080962874132037656) (lf 14698111123) (lf 14698111123)) (node (lf 17248559289) (lf 8855446074954330406990) (lf 17248559289) (lf 17248559289)) (node (lf 7315693605) (lf 630578719991365640) (lf 7315693605) (lf 7315693605)) (node (lf 3326245) (lf 945863679390810172) (lf 3326245) (lf 3326245))) (node (node (lf 1466531) (lf 918839887569354780) (lf 1466531) (lf 1466531)) (node (lf 121509793849541) (lf 909832137485139980) (lf 121509793849541) (lf 121509793849541)) (node (lf 7584211023) (lf 891787499989942280) (lf 7584211023) (lf 7584211023)) (node (lf 3293533) (lf 972886378143219782) (lf 3293533) (lf 3293533))))) (node (node (node (node (lf 1138823) (lf 3342701) (lf 118754235842640) (lf 1138823)) (node (lf 127005875298439) (lf 1080949679992766492) (lf 127005875298439) (lf 127005875298439)) (node (lf 131405532684431) (lf 909817291058266148) (lf 131405532684431) (lf 131405532684431)) (node (lf 17248952557) (lf 1062924286098735112) (lf 17248952557) (lf 17248952557))) (node (node (lf 7453250302387237781643) (lf 112162669617210) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 33538930286643) (lf 123159664394326) (lf 33538930286643) (lf 33538930286643)) (node (lf 53332287348821) (lf 122607895380024) (lf 53332287348821) (lf 53332287348821)) (node (lf 16980598971) (lf 7305793448880598712356) (lf 16980598971) (lf 16980598971))) (node (node (lf 3557007385) (lf 1008918476381487120) (lf 3557007385) (lf 3557007385)) (node (lf 67623924949035) (lf 1135009369000935482) (lf 67623924949035) (lf 67623924949035)) (node (lf 1827035) (lf 122610042732624) (lf 1827035) (lf 1827035)) (node (lf 2105569) (lf 882803388868755506) (lf 2105569) (lf 2105569))) (node (node (lf 120956816408716) (lf 1080977167783411736) (lf 120956816408716) (lf 120956816408716)) (node (lf 127008023044231) (lf 12818645087) (lf 127008023044231) (lf 127008023044231)) (node (lf 16577781927) (lf 6789167505832317108232) (lf 16577781927) (lf 16577781927)) (node (lf 3359035) (lf 120953259130940) (lf 3359035) (lf 3359035)))) (node (node (node (lf 565253) (lf 3375485) (lf 990910672257384536) (lf 565253)) (node (lf 1400997) (lf 105565196386356) (lf 1400997) (lf 1400997)) (node (lf 12396716473473078771728) (lf 882810541465698342) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 16309182643) (lf 76971183144972) (lf 16309182643) (lf 16309182643))) (node (node (lf 112710479126669) (lf 702640708586242064) (lf 112710479126669) (lf 112710479126669)) (node (lf 4094074917) (lf 918836590645035060) (lf 4094074917) (lf 4094074917)) (node (lf 138003542139091) (lf 129755190755388) (lf 138003542139091) (lf 138003542139091)) (node (lf 114852675792889672658419772) (lf 1098968476817162276) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 5838921751) (lf 810733698323546136) (lf 5838921751) (lf 5838921751)) (node (lf 68723570860085) (lf 9298167925027583557696) (lf 68723570860085) (lf 68723570860085)) (node (lf 843877) (lf 1062964973599031378) (lf 843877) (lf 843877)) (node (lf 3260685) (lf 101160438956088) (lf 3260685) (lf 3260685))) (node (node (lf 1564815) (lf 100066027552796) (lf 1564815) (lf 1564815)) (node (lf 5973352517) (lf 909832137216704520) (lf 5973352517) (lf 5973352517)) (node (lf 16040943787) (lf 828737103596027912) (lf 16040943787) (lf 16040943787)) (node (lf 3293509) (lf 9002920942854914785348) (lf 3293509) (lf 3293509)))) (node (node (node (lf 11208351879) (lf 98960543219736) (lf 11208351879) (lf 11208351879)) (node (lf 11745452175) (lf 138550679928886) (lf 11745452175) (lf 11745452175)) (node (lf 48933972369477) (lf 93464864358442) (lf 48933972369477) (lf 48933972369477)) (node (lf 139104664461493) (lf 990868890010124300) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 13892706443) (lf 9297861653864642740240) (lf 13892706443) (lf 13892706443)) (node (lf 31339772698647) (lf 927840484922605620) (lf 31339772698647) (lf 31339772698647)) (node (lf 68725987057755) (lf 107759119622212) (lf 68725987057755) (lf 68725987057755)) (node (lf 1056863) (lf 1062940778772955174) (lf 1056863) (lf 1056863))) (node (node (lf 1946378259) (lf 688152) (lf 1946378259) (lf 1946378259)) (node (lf 1581247) (lf 1135026966556016730) (lf 1581247) (lf 1581247)) (node (lf 1892515) (lf 129755190755432) (lf 1892515) (lf 1892515)) (node (lf 3473693) (lf 909828286778523704) (lf 3473693) (lf 3473693))) (node (node (lf 12953329809) (lf 7600869292068403839004) (lf 12953329809) (lf 12953329809)) (node (lf 99740291233317385788735498) (lf 1062924286098661384) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 15906726093) (lf 7305793433487435923464) (lf 15906726093) (lf 15906726093)) (node (lf 3293523) (lf 9003002007648207601732) (lf 3293523) (lf 3293523)))) (node (node (node (lf 9664798854) (lf 1671203) (lf 9664798854) (lf 9664798854)) (node (lf 92487031319406406334308386) (lf 1671252) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 7852499029) (lf 972882534818578482) (lf 7852499029) (lf 7852499029)) (node (lf 17248985305) (lf 7231925407792333471780) (lf 17248985305) (lf 17248985305))) (node (node (lf 720655664502898824) (lf 7600869285471334072336) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 31339772813337) (lf 9298023804341949300790) (lf 31339772813337) (lf 31339772813337)) (node (lf 139103053766813) (lf 1098987168514957382) (lf 139103053766813) (lf 139103053766813)) (node (lf 2023615) (lf 9002893906963499352106) (lf 2023615) (lf 2023615))) (node (node (lf 8043618171440365453450) (lf 112163071459352) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 680003) (lf 1008923970718318676) (lf 680003) (lf 680003)) (node (lf 16443613413) (lf 630578721601978376) (lf 16443613413) (lf 16443613413)) (node (lf 3309863) (lf 1062957271447273532) (lf 3309863) (lf 3309863))) (node (node (lf 1315106069256880132) (lf 9298023790048298139676) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 121509793849485) (lf 972882532268441612) (lf 121509793849485) (lf 121509793849485)) (node (lf 16175194343) (lf 7969903241739952013320) (lf 16175194343) (lf 16175194343)) (node (lf 3408225) (lf 9003074066341757288518) (lf 3408225) (lf 3408225)))))) (node (node (node (node (node (lf 155653) (lf 3539297) (lf 1062960569982255178) (lf 155653)) (node (lf 1026919682161262724) (lf 1008918477186793500) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 130306960629901) (lf 1098983321835044876) (lf 130306960629901) (lf 130306960629901)) (node (lf 16040911055) (lf 990866690986868744) (lf 16040911055) (lf 16040911055))) (node (node (lf 2885787659) (lf 688195) (lf 2885787659) (lf 2885787659)) (node (lf 133602945179827) (lf 13825114190) (lf 133602945179827) (lf 133602945179827)) (node (lf 103367511432038939215052822) (lf 1062954527366152242) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 140753999134904) (lf 9002812838871671652388) (lf 140753999134904) (lf 140753999134904))) (node (node (lf 3422740499) (lf 7600878292670588829712) (lf 3422740499) (lf 3422740499)) (node (lf 106115288719541) (lf 1008906378532257846) (lf 106115288719541) (lf 106115288719541)) (node (lf 1135030266232520908) (lf 972888583004946506) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 8658067569) (lf 93465468338218) (lf 8658067569) (lf 8658067569))) (node (node (lf 33537319477261) (lf 1135012667535654936) (lf 33537319477261) (lf 33537319477261)) (node (lf 1613893) (lf 1135030259721961556) (lf 1613893) (lf 1613893)) (node (lf 1099008066820014244) (lf 738665109706276872) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3260715) (lf 111057654333500) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1335435) (lf 3506545) (lf 1098999263142838352) (lf 1335435)) (node (lf 8486322024707295297670) (lf 9298167905236374257692) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8781650092016033906830) (lf 972882533879054372) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7986896947) (lf 738667311682322444) (lf 7986896947) (lf 7986896947))) (node (node (lf 1206973497100812292) (lf 1008911880586788928) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 4094074931) (lf 138554572243056) (lf 4094074931) (lf 4094074931)) (node (lf 6510288981) (lf 111063492804668) (lf 6510288981) (lf 6510288981)) (node (lf 16846119099) (lf 8707745998485074772004) (lf 16846119099) (lf 16846119099))) (node (node (lf 10182836931263069306884) (lf 8855364976076177129488) (lf 10182836931263069306884) (lf 10182836931263069306884)) (node (lf 138001260109979) (lf 1080976073640771648) (lf 138001260109979) (lf 138001260109979)) (node (lf 106390194929471084095537232) (lf 14966128720) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 3219847) (lf 972875381953134642) (lf 3219847) (lf 3219847))) (node (node (lf 1319067) (lf 138546787287064) (lf 1319067) (lf 1319067)) (node (lf 8486466157489704943750) (lf 860278797419986952) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1925227) (lf 8707628889501600137224) (lf 1925227) (lf 1925227)) (node (lf 3350935) (lf 7453376426261984362564) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13221601413) (lf 3383707) (lf 1099008059235991656) (lf 13221601413)) (node (lf 1351821) (lf 119858847760436) (lf 1351821) (lf 1351821)) (node (lf 102158438020456222141603906) (lf 972882534013272102) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 13724936101522781798452) (lf 882782498147827724) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 7526974222789667537028) (lf 79170474541072) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 134702591025331) (lf 864790090139303988) (lf 134702591025331) (lf 134702591025331)) (node (lf 138003407855819) (lf 909834889686761540) (lf 138003407855819) (lf 138003407855819)) (node (lf 139105067180253) (lf 9002983975657512042532) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 14429905047) (lf 85767544340504) (lf 14429905047) (lf 14429905047)) (node (lf 68723570810909) (lf 1080977173957705806) (lf 68723570810909) (lf 68723570810909)) (node (lf 942183) (lf 990910671653404760) (lf 942183) (lf 942183)) (node (lf 3457297) (lf 7305793459875714990136) (lf 3457297) (lf 3457297))) (node (node (lf 4362346525) (lf 10469670940) (lf 4362346525) (lf 4362346525)) (node (lf 7046995977) (lf 945860934235734024) (lf 7046995977) (lf 7046995977)) (node (lf 68727060930667) (lf 8707691939896383438856) (lf 68727060930667) (lf 68727060930667)) (node (lf 3260747) (lf 1062957271447371844) (lf 3260747) (lf 3260747)))) (node (node (node (lf 7305658333200028598407) (lf 837759151358033948) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 8781505959233624260750) (lf 123157785346106) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 6241820755) (lf 105014769811498) (lf 6241820755) (lf 6241820755)) (node (lf 2023655) (lf 8707809035685718540300) (lf 2023655) (lf 2023655))) (node (node (lf 1187857) (lf 105562780467216) (lf 1187857) (lf 1187857)) (node (lf 101717107957927) (lf 1008905279020630068) (lf 101717107957927) (lf 101717107957927)) (node (lf 68725987057749) (lf 1098986069003329604) (lf 68725987057749) (lf 68725987057749)) (node (lf 2105595) (lf 93463857561642) (lf 2105595) (lf 2105595))) (node (node (lf 6107389979) (lf 16912449560) (lf 6107389979) (lf 6107389979)) (node (lf 35738222010401) (lf 981897974504915022) (lf 35738222010401) (lf 35738222010401)) (node (lf 1876069) (lf 134155384815720) (lf 1876069) (lf 1876069)) (node (lf 3490079) (lf 1062950674377605176) (lf 3490079) (lf 3490079))) (node (node (lf 303139) (lf 9297969746852769595420) (lf 303139) (lf 303139)) (node (lf 129207314800843) (lf 860280996711710732) (lf 129207314800843) (lf 129207314800843)) (node (lf 16175177933) (lf 8117450172732132589576) (lf 16175177933) (lf 16175177933)) (node (lf 3539287) (lf 972886377069412422) (lf 3539287) (lf 3539287))))) (node (node (node (node (lf 548875) (lf 3309923) (lf 1098989367538286666) (lf 548875)) (node (lf 56628003266567) (lf 7896134290838605381660) (lf 56628003266567) (lf 56628003266567)) (node (lf 8707854107422429315212) (lf 860285396368900132) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1974385) (lf 8117513223126915891208) (lf 1974385) (lf 1974385))) (node (node (lf 11476770955) (lf 15033172035) (lf 11476770955) (lf 11476770955)) (node (lf 133603213631667) (lf 131955220676686) (lf 133603213631667) (lf 133603213631667)) (node (lf 119311441649815) (lf 882806688410271800) (lf 119311441649815) (lf 119311441649815)) (node (lf 140753864687800) (lf 8117396144929766834212) (lf 140753864687800) (lf 140753864687800))) (node (node (lf 12013723795) (lf 7600923328666862616592) (lf 12013723795) (lf 12013723795)) (node (lf 105565532897460) (lf 8265006138411358617658) (lf 105565532897460) (lf 105565532897460)) (node (lf 1135030266232406172) (lf 111057654505546) (lf 1135030266232406172) (lf 1135030266232406172)) (node (lf 8657969217) (lf 1098971775352242218) (lf 8657969217) (lf 8657969217))) (node (node (lf 51131384569869) (lf 119860458373144) (lf 51131384569869) (lf 51131384569869)) (node (lf 112163408068740) (lf 9298167937122211463254) (lf 112163408068740) (lf 112163408068740)) (node (lf 7047274567) (lf 738665111048454152) (lf 7047274567) (lf 7047274567)) (node (lf 3522863) (lf 6979977276) (lf 3522863) (lf 3522863)))) (node (node (node (lf 73733) (lf 3277173) (lf 8117540285406610391122) (lf 73733)) (node (lf 10994736881380318601250) (lf 105564793733166) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 62128917192783) (lf 90166933577764) (lf 62128917192783) (lf 62128917192783)) (node (lf 16846332147) (lf 801717704855011340) (lf 16846332147) (lf 16846332147))) (node (node (lf 9731940491) (lf 131955086876784) (lf 9731940491) (lf 9731940491)) (node (lf 7852171315) (lf 918839888777314350) (lf 7852171315) (lf 7852171315)) (node (lf 15101272279) (lf 115455096930364) (lf 15101272279) (lf 15101272279)) (node (lf 70926889558077) (lf 9002902910864219226148) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 10182981059645553180676) (lf 1134986279256752144) (lf 10182981059645553180676) (lf 10182981059645553180676)) (node (lf 1126004372998078618) (lf 8855365002464456196160) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 106390194929471083827036192) (lf 972892981051457618) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 3318163) (lf 1098976173398556722) (lf 3318163) (lf 3318163))) (node (node (lf 1826977) (lf 1008926169741606936) (lf 1826977) (lf 1826977)) (node (lf 4765294601) (lf 860288693024784392) (lf 4765294601) (lf 4765294601)) (node (lf 8255266859) (lf 801715507442368520) (lf 8255266859) (lf 8255266859)) (node (lf 3473729) (lf 8707755023276515573828) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1006706695) (lf 1335363) (lf 1006706695) (lf 1006706695)) (node (lf 1433647) (lf 102266795671606) (lf 1433647) (lf 1433647)) (node (lf 102158438020456222074355730) (lf 1098983323579875366) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 13724936101521842143284) (lf 8707745985290935238668) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 5301739535) (lf 6641530507245635469328) (lf 5301739535) (lf 5301739535)) (node (lf 1098979476296319140) (lf 927853685504589876) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 9224371956933029675210) (lf 107758515519556) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 139104664527069) (lf 765703201487142950) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 3825475609) (lf 11677319192) (lf 3825475609) (lf 3825475609)) (node (lf 11658900734477227950108) (lf 131955086458964) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 1892581) (lf 1098997069152944216) (lf 1892581) (lf 1892581)) (node (lf 3293461) (lf 882806689014251576) (lf 3293461) (lf 3293461))) (node (node (lf 6509830169) (lf 138548935098396) (lf 6509830169) (lf 6509830169)) (node (lf 7047159817) (lf 1004421473286946824) (lf 7047159817) (lf 7047159817)) (node (lf 1639371844329750628) (lf 74772159889416) (lf 1639371844329750628) (lf 1639371844329750628)) (node (lf 3440975) (lf 945863680867319876) (lf 3440975) (lf 3440975)))) (node (node (node (lf 13745036271621) (lf 1134996726765027356) (lf 13745036271621) (lf 13745036271621)) (node (lf 1581201) (lf 113262583201856) (lf 1581201) (lf 1581201)) (node (lf 64327672078421) (lf 105015306321970) (lf 64327672078421) (lf 64327672078421)) (node (lf 16577880247) (lf 990868890815528972) (lf 16577880247) (lf 16577880247))) (node (node (lf 10035389081661512728584) (lf 117657408552976) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 7010591510958326464662) (lf 8855419039062914973748) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12839492374438441861204) (lf 108858027147334) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 2105535) (lf 7453367404769078444074) (lf 2105535) (lf 2105535))) (node (node (lf 12550643867) (lf 98961684070424) (lf 12550643867) (lf 12550643867)) (node (lf 11806492703664705601568) (lf 8855401038958056620110) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7047258149) (lf 630578718649188360) (lf 7047258149) (lf 7047258149)) (node (lf 3227941) (lf 1062950674377801784) (lf 3227941) (lf 3227941))) (node (node (lf 1351843) (lf 8264979100320919928860) (lf 1351843) (lf 1351843)) (node (lf 8634004080183119200394) (lf 882810539720867852) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16980484301) (lf 891787498379329544) (lf 16980484301) (lf 16980484301)) (node (lf 3178845) (lf 1098987168514834502) (lf 3178845) (lf 3178845))))) (node (node (node (node (lf 1204357) (lf 3244397) (lf 1062964968028782672) (lf 1204357)) (node (lf 100617059360903) (lf 9298086840443081441308) (lf 100617059360903) (lf 100617059360903)) (node (lf 100949364644900102929432590) (lf 882810541331480612) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 13577380161132323242064) (lf 972852293282758664) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 11476885643) (lf 112162266964020) (lf 11476885643) (lf 11476885643)) (node (lf 8929061900174174208146) (lf 15033172052) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 9076798002144061472918) (lf 1004421476508172344) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16980599027) (lf 990882084149493796) (lf 16980599027) (lf 16980599027))) (node (node (lf 14161436819) (lf 9298023783451228373008) (lf 14161436819) (lf 14161436819)) (node (lf 33539064422427) (lf 1080976073238118458) (lf 33539064422427) (lf 33539064422427)) (node (lf 778327) (lf 115455096930384) (lf 778327) (lf 778327)) (node (lf 17249050849) (lf 972875381952970802) (lf 17249050849) (lf 17249050849))) (node (node (lf 87971467575436) (lf 963883575726948376) (lf 87971467575436) (lf 87971467575436)) (node (lf 5839118407) (lf 12818571324) (lf 5839118407) (lf 5839118407)) (node (lf 16040911047) (lf 738665112659066888) (lf 16040911047) (lf 16040911047)) (node (lf 3326259) (lf 990910671452045372) (lf 3326259) (lf 3326259)))) (node (node (node (lf 2483134469) (lf 3449251) (lf 1062964968028962898) (lf 2483134469)) (node (lf 12550758539) (lf 123156980039726) (lf 12550758539) (lf 12550758539)) (node (lf 6510223377) (lf 860285396503117862) (lf 6510223377) (lf 6510223377)) (node (lf 16577880243) (lf 8117396131735627300876) (lf 16577880243) (lf 16577880243))) (node (node (lf 9731940485) (lf 1008926176385433690) (lf 9731940485) (lf 9731940485)) (node (lf 3825639461) (lf 918834391621746740) (lf 3825639461) (lf 3825639461)) (node (lf 104576584825608357357961242) (lf 12818645052) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 68727329235005) (lf 990882084149657636) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 3691192343) (lf 9298167898639304491024) (lf 3691192343) (lf 3691192343)) (node (lf 35738222026781) (lf 8855401031261475225664) (lf 35738222026781) (lf 35738222026781)) (node (lf 1013431976714764448) (lf 115461539561554) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3178765) (lf 1098976173398753330) (lf 3178765) (lf 3178765))) (node (node (lf 1826971) (lf 1135039055815114776) (lf 1826971) (lf 1826971)) (node (lf 7047159879) (lf 1004410478170505224) (lf 7047159879) (lf 7047159879)) (node (lf 15906726091) (lf 7231952413996934955016) (lf 15906726091) (lf 15906726091)) (node (lf 3178821) (lf 7969903274725300846660) (lf 3178821) (lf 3178821)))) (node (node (node (lf 10134560903) (lf 286744) (lf 10134560903) (lf 10134560903)) (node (lf 11142328850567594852366) (lf 12214501430) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1089988771729391762) (lf 882810541734133802) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16980549861) (lf 909804095912099852) (lf 16980549861) (lf 16980549861))) (node (node (lf 11745239183) (lf 702640712344371216) (lf 11745239183) (lf 11745239183)) (node (lf 134152768102564) (lf 1008918478797406260) (lf 134152768102564) (lf 134152768102564)) (node (lf 9224371956382669815962) (lf 1004421477313478724) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1153060609606910172) (lf 8707745999584586399782) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 48932092846089) (lf 12885426200) (lf 48932092846089) (lf 48932092846089)) (node (lf 516155) (lf 1080981572004216918) (lf 516155) (lf 516155)) (node (lf 1876131) (lf 122610311299164) (lf 1876131) (lf 1876131)) (node (lf 3522841) (lf 7969885253729721565240) (lf 3522841) (lf 3522841))) (node (node (lf 10805813393) (lf 6862999529118679597084) (lf 10805813393) (lf 10805813393)) (node (lf 12175256455500754599946) (lf 74773770788872) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 139104396091627) (lf 74773770502152) (lf 139104396091627) (lf 139104396091627)) (node (lf 3162451) (lf 9002983993249698086980) (lf 3162451) (lf 3162451)))) (node (node (node (lf 79174032212100) (lf 12885426211) (lf 79174032212100) (lf 79174032212100)) (node (lf 1466419) (lf 131954281152576) (lf 1466419) (lf 1466419)) (node (lf 7852466261) (lf 105015306485810) (lf 7852466261) (lf 7852466261)) (node (lf 16577896665) (lf 765702101975515172) (lf 16577896665) (lf 16577896665))) (node (node (lf 9731940489) (lf 6641611572038928285712) (lf 9731940489) (lf 9731940489)) (node (lf 9076653868811560468630) (lf 9298239976024551850036) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123709890977949) (lf 108858631249990) (lf 123709890977949) (lf 123709890977949)) (node (lf 2056383) (lf 8117450191423830261802) (lf 2056383) (lf 2056383))) (node (node (lf 12550627467) (lf 1135006070465789976) (lf 12550627467) (lf 12550627467)) (node (lf 1153027620231119008) (lf 9298167932724164952142) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 7852564549) (lf 7748263089678137262088) (lf 7852564549) (lf 7852564549)) (node (lf 3162407) (lf 972885277557686332) (lf 3162407) (lf 3162407))) (node (node (lf 1351717) (lf 864776895999770652) (lf 1351717) (lf 1351717)) (node (lf 130305886871749) (lf 105012756348940) (lf 130305886871749) (lf 130305886871749)) (node (lf 7584210991) (lf 8707754990291166740488) (lf 7584210991) (lf 7584210991)) (node (lf 3342685) (lf 990900776652734534) (lf 3342685) (lf 3342685))))) (node (node (node (node (lf 1204359) (lf 3285391) (lf 1062968266563715152) (lf 1204359)) (node (lf 819750800901554310) (lf 1134992876326518812) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1071978770998051014) (lf 105014366961700) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 140753663541484) (lf 1098953083654569992) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 1155085) (lf 981886984287633466) (lf 1155085) (lf 1155085)) (node (lf 31339638579237) (lf 123159932829786) (lf 31339638579237) (lf 31339638579237)) (node (lf 48934106603545) (lf 1062954527768805432) (lf 48934106603545) (lf 48934106603545)) (node (lf 16846315739) (lf 882795692287361060) (lf 16846315739) (lf 16846315739))) (node (node (lf 5704491033) (lf 1080976070419546128) (lf 5704491033) (lf 5704491033)) (node (lf 94905178124558541550665754) (lf 9298167921729048674362) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1827031) (lf 120959097602128) (lf 1827031) (lf 1827031)) (node (lf 2105537) (lf 882803390479368242) (lf 2105537) (lf 2105537))) (node (node (lf 120957017759884) (lf 1135020364117164056) (lf 120957017759884) (lf 120957017759884)) (node (lf 1035945575865442498) (lf 860264503768612872) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 15503777959) (lf 765686707470549000) (lf 15503777959) (lf 15503777959)) (node (lf 3391803) (lf 1062970465587003452) (lf 3391803) (lf 3391803)))) (node (node (node (lf 4630814725) (lf 3391869) (lf 8707854113463434182744) (lf 4630814725)) (node (lf 1400973) (lf 13691682868) (lf 1400973) (lf 1400973)) (node (lf 1728595) (lf 891817740720455718) (lf 1728595) (lf 1728595)) (node (lf 9224480056519836713138) (lf 990868890009960460) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 13758505101) (lf 9663873040) (lf 13758505101) (lf 13758505101)) (node (lf 64325524299813) (lf 837768492375031860) (lf 64325524299813) (lf 64325524299813)) (node (lf 121510733439131) (lf 134153237332028) (lf 121510733439131) (lf 121510733439131)) (node (lf 114852675792889672658288700) (lf 945846088681275428) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 12282159251) (lf 837755296490422296) (lf 12282159251) (lf 12282159251)) (node (lf 68723570860061) (lf 9298239982621621616704) (lf 68723570860061) (lf 68723570860061)) (node (lf 876645) (lf 1062964968028889170) (lf 876645) (lf 876645)) (node (lf 3293453) (lf 990893079265771576) (lf 3293453) (lf 3293453))) (node (node (lf 8191210140627507527822) (lf 102265050841116) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 7047094341) (lf 909801897895477256) (lf 7047094341) (lf 7047094341)) (node (lf 16846250187) (lf 7748461248061741924360) (lf 16846250187) (lf 16846250187)) (node (lf 3342661) (lf 945863679390908484) (lf 3342661) (lf 3342661)))) (node (node (node (lf 13355835527) (lf 123156241842200) (lf 13355835527) (lf 13355835527)) (node (lf 16040452267) (lf 105565599039546) (lf 16040452267) (lf 16040452267)) (node (lf 64327403610195) (lf 945860936517435434) (lf 64327403610195) (lf 64327403610195)) (node (lf 1135041812513980596) (lf 76972793921548) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 11745222791) (lf 95667175669776) (lf 11745222791) (lf 11745222791)) (node (lf 65424767508519) (lf 8265069185507607035956) (lf 65424767508519) (lf 65424767508519)) (node (lf 53332555816989) (lf 122608700686404) (lf 53332555816989) (lf 53332555816989)) (node (lf 1007735) (lf 1098969576328986662) (lf 1007735) (lf 1007735))) (node (node (lf 1946378251) (lf 14362001432) (lf 1946378251) (lf 1946378251)) (node (lf 1564859) (lf 1080987069562355808) (lf 1564859) (lf 1564859)) (node (lf 1990891) (lf 129749620686943) (lf 1990891) (lf 1990891)) (node (lf 3490077) (lf 945857082321141816) (lf 3490077) (lf 3490077))) (node (node (lf 15100813457) (lf 810733700471226396) (lf 15100813457) (lf 15100813457)) (node (lf 120410416455883) (lf 1098983321566609416) (lf 120410416455883) (lf 120410416455883)) (node (lf 139104396091621) (lf 7453367386077380771848) (lf 139104396091621) (lf 139104396091621)) (node (lf 3342675) (lf 1062957271447568452) (lf 3342675) (lf 3342675)))) (node (node (node (lf 9664798852) (lf 1671331) (lf 9664798852) (lf 9664798852)) (node (lf 92487031301390908245950482) (lf 14362968150) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 7852433477) (lf 972875382422962226) (lf 7852433477) (lf 7852433477)) (node (lf 17248985273) (lf 7305712384087305895972) (lf 17248985273) (lf 17248985273))) (node (node (lf 1204243) (lf 810727103401459728) (lf 1204243) (lf 1204243)) (node (lf 35737953558553) (lf 112162400534582) (lf 35737953558553) (lf 35737953558553)) (node (lf 139103322218701) (lf 111063492853834) (lf 139103322218701) (lf 139103322218701)) (node (lf 1958111) (lf 891806190077001770) (lf 1958111) (lf 1958111))) (node (node (lf 1286173) (lf 927847081589604376) (lf 1286173) (lf 1286173)) (node (lf 1614019) (lf 1008926169741606996) (lf 1614019) (lf 1614019)) (node (lf 15906676933) (lf 8707493781512778776584) (lf 15906676933) (lf 15906676933)) (node (lf 3326247) (lf 1098986069003108412) (lf 3326247) (lf 3326247))) (node (node (lf 10773348927598900822020) (lf 927853683893977116) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 130305886871693) (lf 105012756545548) (lf 130305886871693) (lf 130305886871693)) (node (lf 16175194319) (lf 909801898499457032) (lf 16175194319) (lf 16175194319)) (node (lf 3440993) (lf 945866977925791818) (lf 3440993) (lf 3440993)))))) (node (node (node (node (node (lf 90119) (lf 3162467) (lf 1098989367538090058) (lf 90119)) (node (lf 1368103) (lf 1080976071224852508) (lf 1368103) (lf 1368103)) (node (lf 990904631520952460) (lf 1098955282677751820) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16040911023) (lf 74773770665992) (lf 16040911023) (lf 16040911023))) (node (node (lf 5033271307) (lf 14631067738) (lf 5033271307) (lf 5033271307)) (node (lf 102816485367955) (lf 117661569302606) (lf 102816485367955) (lf 102816485367955)) (node (lf 119311441748167) (lf 1098983324385181746) (lf 119311441748167) (lf 119311441748167)) (node (lf 1153056760913395896) (lf 828752495416639524) (lf 1153056760913395896) (lf 1153056760913395896))) (node (node (lf 3422773267) (lf 8855256889685120040976) (lf 3422773267) (lf 3422773267)) (node (lf 12416639157) (lf 8855446061760190873654) (lf 12416639157) (lf 12416639157)) (node (lf 1008927827197264028) (lf 972888576562495562) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 8658067553) (lf 1098971775352045610) (lf 8658067553) (lf 8658067553))) (node (node (lf 4093878285) (lf 113263388508184) (lf 4093878285) (lf 4093878285)) (node (lf 11953940565910645915652) (lf 1135039055815114836) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1892455) (lf 7231862342004387381256) (lf 1892455) (lf 1892455)) (node (lf 3309867) (lf 115454224498748) (lf 3309867) (lf 3309867)))) (node (node (node (lf 7158066364012550996100) (lf 3539313) (lf 129749620686928) (lf 7158066364012550996100)) (node (lf 1400875) (lf 9298239962830412316700) (lf 1400875) (lf 1400875)) (node (lf 6510223439) (lf 972867685841567780) (lf 6510223439) (lf 6510223439)) (node (lf 8255332403) (lf 8707601870102859120652) (lf 8255332403) (lf 8255332403))) (node (node (lf 1206980094371930122) (lf 1135012670153392192) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 64325524299827) (lf 7084360467899201519662) (lf 64325524299827) (lf 64325524299827)) (node (lf 53332287332377) (lf 12818448444) (lf 53332287332377) (lf 53332287332377)) (node (lf 9298289549712696230074) (lf 9002893903664964468772) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10182981059645553180690) (lf 981863889644453904) (lf 10182981059645553180690) (lf 10182981059645553180690)) (node (lf 138001260044443) (lf 1135019269169315904) (lf 138001260044443) (lf 138001260044443)) (node (lf 106389051217826615441096736) (lf 129749620613200) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 3227907) (lf 990889780731052082) (lf 3227907) (lf 3227907))) (node (node (lf 1319063) (lf 981902372551442456) (lf 1319063) (lf 1319063)) (node (lf 5436399685) (lf 860280996443275272) (lf 5436399685) (lf 5436399685)) (node (lf 7315742795) (lf 9002776794681489833992) (lf 7315742795) (lf 7315742795)) (node (lf 3375425) (lf 891820483728162884) (lf 3375425) (lf 3375425)))) (node (node (node (lf 13221798021) (lf 3408255) (lf 13221798021) (lf 13221798021)) (node (lf 1941669) (lf 123157382692916) (lf 1941669) (lf 1941669)) (node (lf 102157552558725185994768402) (lf 990896932522786854) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 13724936101522781667380) (lf 7748515293456293724172) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 1140973579) (lf 1008885487810838544) (lf 1140973579) (lf 1140973579)) (node (lf 134702322573477) (lf 8265006135112823734324) (lf 134702322573477) (lf 134702322573477)) (node (lf 120410684874907) (lf 909834883244310596) (lf 120410684874907) (lf 120410684874907)) (node (lf 141304224719085) (lf 1062939679261524004) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 963870385950048390) (lf 1008892084880637976) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 11658630518499585720348) (lf 117661435084884) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 942187) (lf 118754235899992) (lf 942187) (lf 942187)) (node (lf 3490065) (lf 882806687403638840) (lf 3490065) (lf 3490065))) (node (node (lf 6509830173) (lf 119857237147676) (lf 6509830173) (lf 6509830173)) (node (lf 7047159889) (lf 945830694914506760) (lf 7047159889) (lf 7047159889)) (node (lf 68727060930661) (lf 9002839845076273135624) (lf 68727060930661) (lf 68727060930661)) (node (lf 3293515) (lf 1098986069003206724) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1122313) (lf 864780749122306076) (lf 1122313) (lf 1122313)) (node (lf 1581231) (lf 131953878499386) (lf 1581231) (lf 1581231)) (node (lf 64327135158341) (lf 93465468461098) (lf 64327135158341) (lf 64327135158341)) (node (lf 2023639) (lf 9002956940865608237068) (lf 2023639) (lf 2023639))) (node (node (lf 44531361882121) (lf 13691387920) (lf 44531361882121) (lf 44531361882121)) (node (lf 101717107957911) (lf 1080962874132299828) (lf 101717107957911) (lf 101717107957911)) (node (lf 53332555767837) (lf 909835989198389318) (lf 53332555767837) (lf 53332555767837)) (node (lf 2105591) (lf 990885382684377130) (lf 2105591) (lf 2105591))) (node (node (lf 85232590957988797898440714) (lf 864786790262095896) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 70922862567481) (lf 1008919572671791182) (lf 70922862567481) (lf 70922862567481)) (node (lf 7315726437) (lf 1099008059235991647) (lf 7315726437) (lf 7315726437)) (node (lf 3522847) (lf 1098979471933440056) (lf 3522847) (lf 3522847))) (node (node (lf 319523) (lf 7084369465202851627036) (lf 319523) (lf 319523)) (node (lf 120410416439435) (lf 860285394758287372) (lf 120410416439435) (lf 120410416439435)) (node (lf 139104127590605) (lf 882780300735184904) (lf 139104127590605) (lf 139104127590605)) (node (lf 3359067) (lf 990900775847329862) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342691) (lf 972892974139195472) (lf 77978150488493595035746308)) (node (lf 56628540137479) (lf 8043708243428550230044) (lf 56628540137479) (lf 56628540137479)) (node (lf 1062970472097415308) (lf 860288694903832612) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 62129856946281) (lf 945830695518486536) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 13624254603) (lf 16107462768) (lf 13624254603) (lf 13624254603)) (node (lf 6863008549520194945170) (lf 138552290541646) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 9076798002144061571270) (lf 105015709139000) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2056315) (lf 9002839860469435924516) (lf 2056315) (lf 2056315))) (node (node (lf 14161207443) (lf 864770298930003984) (lf 14161207443) (lf 14161207443)) (node (lf 1531963) (lf 8855301948771138011194) (lf 1531963) (lf 1531963)) (node (lf 1826911) (lf 1062960575552520266) (lf 1826911) (lf 1826911)) (node (lf 8657838145) (lf 828760191998033970) (lf 8657838145) (lf 8657838145))) (node (node (lf 85837127663781805736280076) (lf 123158993305624) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 125357547602052) (lf 8855446081551400173658) (lf 125357547602052) (lf 125357547602052)) (node (lf 7047274535) (lf 7748371176069194350600) (lf 7047274535) (lf 7047274535)) (node (lf 3162419) (lf 129749620490300) (lf 3162419) (lf 3162419)))) (node (node (node (lf 2483101701) (lf 3309941) (lf 9002984000946279481426) (lf 2483101701)) (node (lf 10994736874783047434250) (lf 13691633710) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 53331750412305) (lf 1062954526426628132) (lf 53331750412305) (lf 53331750412305)) (node (lf 16443662547) (lf 828739301277106188) (lf 16443662547) (lf 16443662547))) (node (node (lf 10537246859) (lf 123156241842260) (lf 10537246859) (lf 10537246859)) (node (lf 33538930286629) (lf 7600923345159537033262) (lf 33538930286629) (lf 33538930286629)) (node (lf 15034163414) (lf 118760074313788) (lf 15034163414) (lf 15034163414)) (node (lf 70926889492541) (lf 909817290051633188) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 1237015) (lf 8043744265628499492880) (lf 1237015) (lf 1237015)) (node (lf 1126004372998013082) (lf 1008911876090396736) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 141302345474265) (lf 972892974609006674) (lf 141302345474265) (lf 141302345474265)) (node (lf 3350935) (lf 8117540267814424346674) (lf 3350935) (lf 3350935))) (node (node (lf 1269911) (lf 1135026961187029016) (lf 1269911) (lf 1269911)) (node (lf 5973352519) (lf 105012487749640) (lf 5973352519) (lf 5973352519)) (node (lf 7181262891) (lf 8707664918298619166728) (lf 7181262891) (lf 7181262891)) (node (lf 3506497) (lf 9002902928456405270596) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1543577607) (lf 10939924496) (lf 1543577607) (lf 1543577607)) (node (lf 25841409253391) (lf 105565330604086) (lf 25841409253391) (lf 25841409253391)) (node (lf 133605361377491) (lf 860285396771553322) (lf 133605361377491) (lf 133605361377491)) (node (lf 16980549875) (lf 9002893890470824935436) (lf 16980549875) (lf 16980549875))) (node (node (lf 3154239499) (lf 6862891436130552741904) (lf 3154239499) (lf 3154239499)) (node (lf 134152768102578) (lf 112162266316852) (lf 134152768102578) (lf 134152768102578)) (node (lf 8191345281055680184474) (lf 945863686705791044) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 9445872513900345131228) (lf 91264834306086) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 3825410057) (lf 12080021528) (lf 3825410057) (lf 3825410057)) (node (lf 11658900736126696718364) (lf 138552156323924) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 1925349) (lf 1098997064119607384) (lf 1925349) (lf 1925349)) (node (lf 3326229) (lf 8707746009480191049784) (lf 3326229) (lf 3326229))) (node (node (lf 4362346513) (lf 7084333436405832597532) (lf 4362346513) (lf 4362346513)) (node (lf 12101460473105837752328) (lf 990896930509520904) (lf 12101460473105837752328) (lf 12101460473105837752328)) (node (lf 1639378441600868458) (lf 945830694041911304) (lf 1639378441600868458) (lf 1639378441600868458)) (node (lf 3457359) (lf 9002956971651933814852) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1677860873) (lf 11678277678) (lf 1677860873) (lf 1677860873)) (node (lf 1974465) (lf 12885590080) (lf 1974465) (lf 1974465)) (node (lf 6241853525) (lf 882810542271004722) (lf 6241853525) (lf 6241853525)) (node (lf 16577781975) (lf 1062926485121990668) (lf 16577781975) (lf 16577781975))) (node (node (lf 10035389081661512712200) (lf 123154966773776) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 9076653869361651925158) (lf 9298140896832749518900) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12839366271999406669852) (lf 1004421477447696454) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 2056439) (lf 882798990822244394) (lf 2056439) (lf 2056439))) (node (node (lf 14698127515) (lf 981883680853491736) (lf 14698127515) (lf 14698127515)) (node (lf 11806492703664705568800) (lf 9298122896727891165262) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7852630117) (lf 7231754255613330292744) (lf 7852630117) (lf 7852630117)) (node (lf 3260709) (lf 891820483057057852) (lf 3260709) (lf 3260709))) (node (node (lf 1368227) (lf 8855274910680699322396) (lf 1368227) (lf 1368227)) (node (lf 8634058123378647646346) (lf 882782499154460684) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 9298240007368016167116) (lf 7748524298456525225992) (lf 9298240007368016167116) (lf 9298240007368016167116)) (node (lf 3244381) (lf 945864780378947654) (lf 3244381) (lf 3244381))))) (node (node (node (node (lf 1335429) (lf 3260781) (lf 1098993765584617552) (lf 1335429)) (node (lf 127005875364007) (lf 963856087936303132) (lf 127005875364007) (lf 127005875364007)) (node (lf 131405532717255) (lf 882795693293994020) (lf 131405532717255) (lf 131405532717255)) (node (lf 13577380161132323209296) (lf 8707836055084459556872) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 13624369291) (lf 1135006070465912884) (lf 13624369291) (lf 13624369291)) (node (lf 8929061901273685835922) (lf 16107044948) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 9076798001593970114710) (lf 105015709335608) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980599019) (lf 90166933291044) (lf 16980599019) (lf 16980599019))) (node (node (lf 5704458259) (lf 927853683088670736) (lf 5704458259) (lf 5704458259)) (node (lf 67624059232299) (lf 1135019268766662714) (lf 67624059232299) (lf 67624059232299)) (node (lf 778319) (lf 118760074313808) (lf 778319) (lf 778319)) (node (lf 17249050817) (lf 97863514685490) (lf 17249050817) (lf 17249050817))) (node (node (lf 120957017759898) (lf 981897974504865816) (lf 120957017759898) (lf 120957017759898)) (node (lf 127008023109831) (lf 107764958093380) (lf 127008023109831) (lf 127008023109831)) (node (lf 16040911015) (lf 8707601867903835865096) (lf 16040911015) (lf 16040911015)) (node (lf 3424567) (lf 118754235842620) (lf 3424567) (lf 3424567)))) (node (node (node (lf 4630618117) (lf 3187075) (lf 1098993765584797778) (lf 4630618117)) (node (lf 15772115115) (lf 100067638165556) (lf 15772115115) (lf 15772115115)) (node (lf 7583965201) (lf 860288695038050342) (lf 7583965201) (lf 7583965201)) (node (lf 16846315731) (lf 828739304229896204) (lf 16846315731) (lf 16846315731))) (node (node (lf 112709673787525) (lf 1080987066810892384) (lf 112709673787525) (lf 112709673787525)) (node (lf 64325255864357) (lf 819754093865517108) (lf 64325255864357) (lf 64325255864357)) (node (lf 104576584825608357357895706) (lf 6980100156) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 68726792364093) (lf 90166933454884) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 5838675991) (lf 9298239956233342550032) (lf 5838675991) (lf 5838675991)) (node (lf 68723839311931) (lf 8855419045659984740416) (lf 68723839311931) (lf 68723839311931)) (node (lf 1153045214564941984) (lf 115455701016658) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3195149) (lf 882806686598266936) (lf 3195149) (lf 3195149))) (node (node (lf 1237135) (lf 95667980976156) (lf 1237135) (lf 1237135)) (node (lf 5973270537) (lf 891817738707189768) (lf 5973270537) (lf 5973270537)) (node (lf 15906726059) (lf 7305739390291907379208) (lf 15906726059) (lf 15906726059)) (node (lf 3227973) (lf 909834883848290372) (lf 3227973) (lf 3227973)))) (node (node (node (lf 11208302727) (lf 1335320) (lf 11208302727) (lf 11208302727)) (node (lf 11142328850567594819598) (lf 123157516910646) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1089990970752647314) (lf 882798991828877354) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16980549813) (lf 945832893065330700) (lf 16980549813) (lf 16980549813))) (node (node (lf 13892722831) (lf 8264843985735028801552) (lf 13892722831) (lf 13892722831)) (node (lf 1499191) (lf 1080976072835465268) (lf 1499191) (lf 1499191)) (node (lf 1810525) (lf 990899676537126980) (lf 1810525) (lf 1810525)) (node (lf 1139548161054703836) (lf 972868784883367974) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 84628054252200188107210760) (lf 1671192) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 516151) (lf 1135024767532761174) (lf 516151) (lf 516151)) (node (lf 1925351) (lf 1062970471157170268) (lf 1925351) (lf 1925351)) (node (lf 3277083) (lf 891813888269008952) (lf 3277083) (lf 3277083))) (node (node (lf 12953329821) (lf 7084360458003596869660) (lf 12953329821) (lf 12953329821)) (node (lf 12175328513094792527882) (lf 122604674154504) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16175177963) (lf 1062924286098374664) (lf 16175177963) (lf 16175177963)) (node (lf 3227987) (lf 990899677141106756) (lf 3227987) (lf 3227987)))) (node (node (node (lf 79174032212100) (lf 12886237248) (lf 79174032212100) (lf 79174032212100)) (node (lf 63225878470707) (lf 138551351017536) (lf 63225878470707) (lf 63225878470707)) (node (lf 64327672045637) (lf 97862910869554) (lf 64327672045637) (lf 64327672045637)) (node (lf 16577896633) (lf 6789203550022498926628) (lf 16577896633) (lf 16577896633))) (node (node (lf 10805715085) (lf 6862999522521609830416) (lf 10805715085) (lf 10805715085)) (node (lf 1515577) (lf 7084387493895012302902) (lf 1515577) (lf 1515577)) (node (lf 139103053766861) (lf 122608834904134) (lf 139103053766861) (lf 139103053766861)) (node (lf 2023663) (lf 882798992432857130) (lf 2023663) (lf 2023663))) (node (node (lf 14698111115) (lf 864793387331960856) (lf 14698111115) (lf 14698111115)) (node (lf 565315) (lf 9298239990318203011150) (lf 565315) (lf 565315)) (node (lf 7852564517) (lf 7969624018563054534664) (lf 7852564517) (lf 7852564517)) (node (lf 3211559) (lf 990899676335603772) (lf 3211559) (lf 3211559))) (node (node (lf 1315079680977813508) (lf 8265006121918684200988) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 112713566560397) (lf 76972189941772) (lf 112713566560397) (lf 112713566560397)) (node (lf 7449731119) (lf 9002902895471056437256) (lf 7449731119) (lf 7449731119)) (node (lf 3318163) (lf 1062958370959196230) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1335431) (lf 3375473) (lf 1098997064119550032) (lf 1335431)) (node (lf 1035927981531652258) (lf 8043744272225569259548) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 999912930287337614) (lf 90166329475108) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 1990771) (lf 9003074032256896827400) (lf 1990771) (lf 1990771))) (node (node (lf 15944059559947) (lf 1135009371618508858) (lf 15944059559947) (lf 15944059559947)) (node (lf 3825639475) (lf 131956025983066) (lf 3825639475) (lf 3825639475)) (node (lf 6510288983) (lf 1098983324787834936) (lf 6510288983) (lf 6510288983)) (node (lf 16846315707) (lf 7748515306650433257508) (lf 16846315707) (lf 16846315707))) (node (node (lf 5704458245) (lf 927820693713305616) (lf 5704458245) (lf 5704458245)) (node (lf 94905178124558541550600218) (lf 9298239979323086733370) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1827023) (lf 120952655151184) (lf 1827023) (lf 1827023)) (node (lf 17248952545) (lf 8707746006181656166450) (lf 17248952545) (lf 17248952545))) (node (node (lf 270351) (lf 119852807913496) (lf 270351) (lf 270351)) (node (lf 963883583311200390) (lf 630578720997998600) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1108016365720617126) (lf 7231889363602151653384) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3178813) (lf 1098999263142838332) (lf 3178813) (lf 3178813)))) (node (node (node (lf 9463472261) (lf 3416479) (lf 9003002018643323879512) (lf 9463472261)) (node (lf 1941675) (lf 113261777895476) (lf 1941675) (lf 1941675)) (node (lf 50033618231379) (lf 909832139229970470) (lf 50033618231379) (lf 50033618231379)) (node (lf 2007157) (lf 76972793757708) (lf 2007157) (lf 2007157))) (node (node (lf 10537246853) (lf 810727101253746704) (lf 10537246853) (lf 10537246853)) (node (lf 7852236853) (lf 8264979113515059462196) (lf 7852236853) (lf 7852236853)) (node (lf 138003542139083) (lf 891820491177246788) (lf 138003542139083) (lf 138003542139083)) (node (lf 114852675792889672121417788) (lf 8707809048879858073636) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 14429642899) (lf 864776894657298456) (lf 14429642899) (lf 14429642899)) (node (lf 35738221977629) (lf 113263388557390) (lf 35738221977629) (lf 35738221977629)) (node (lf 942181) (lf 1098993770618060882) (lf 942181) (lf 942181)) (node (lf 3326221) (lf 101162049568824) (lf 3326221) (lf 3326221))) (node (node (lf 1318945) (lf 105563585773596) (lf 1318945) (lf 1318945)) (node (lf 5436383241) (lf 105012487913480) (lf 5436383241) (lf 5436383241)) (node (lf 16846250155) (lf 7969822176946659196936) (lf 16846250155) (lf 16846250155)) (node (lf 3424585) (lf 972885277557784644) (lf 3424585) (lf 3424585)))) (node (node (node (lf 11208417415) (lf 10469269532) (lf 11208417415) (lf 11208417415)) (node (lf 11745419407) (lf 13691732026) (lf 11745419407) (lf 11745419407)) (node (lf 5973385299) (lf 972882534281707562) (lf 5973385299) (lf 5973385299)) (node (lf 7986896951) (lf 1062926485121794060) (lf 7986896951) (lf 7986896951))) (node (node (lf 13892706439) (lf 98965710602256) (lf 13892706439) (lf 13892706439)) (node (lf 30239992635415) (lf 8855364995867386429492) (lf 30239992635415) (lf 30239992635415)) (node (lf 68725718605909) (lf 1062957277017636932) (lf 68725718605909) (lf 68725718605909)) (node (lf 1007711) (lf 7231952432688632627242) (lf 1007711) (lf 1007711))) (node (node (lf 3959660571) (lf 14630469656) (lf 3959660571) (lf 3959660571)) (node (lf 1564855) (lf 1135030265090900064) (lf 1564855) (lf 1564855)) (node (lf 1925283) (lf 134148204068927) (lf 1925283) (lf 1925283)) (node (lf 3522845) (lf 972878680488017976) (lf 3522845) (lf 3522845))) (node (node (lf 15101075617) (lf 8043591149838238384156) (lf 15101075617) (lf 15101075617)) (node (lf 129206509478091) (lf 1098953083654496264) (lf 129206509478091) (lf 129206509478091)) (node (lf 16175177957) (lf 882780299124572168) (lf 16175177957) (lf 16175177957)) (node (lf 3359063) (lf 1098986069003403332) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1138699) (lf 1671235) (lf 1138699) (lf 1138699)) (node (lf 92487031319405306755432466) (lf 15034056800) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1761367) (lf 990896933328093234) (lf 1761367) (lf 1761367)) (node (lf 16443449529) (lf 801730898994544676) (lf 16443449529) (lf 16443449529))) (node (node (lf 188435) (lf 8264952072126085890064) (lf 188435) (lf 188435)) (node (lf 35737953542169) (lf 1008918478931623990) (lf 35737953542169) (lf 35737953542169)) (node (lf 123709890863261) (lf 111057050402890) (lf 123709890863261) (lf 123709890863261)) (node (lf 1958079) (lf 909820588586516522) (lf 1958079) (lf 1958079))) (node (node (lf 1946378253) (lf 981890277923356696) (lf 1946378253) (lf 1946378253)) (node (lf 1630403) (lf 1080983764853276756) (lf 1630403) (lf 1630403)) (node (lf 16443547845) (lf 9002641686692668473352) (lf 16443547845) (lf 16443547845)) (node (lf 3162411) (lf 108857020432444) (lf 3162411) (lf 3162411))) (node (node (lf 10773348927598900822020) (lf 112160655704092) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 130306960629957) (lf 76972794044428) (lf 130306960629957) (lf 130306960629957)) (node (lf 16175194287) (lf 9002920909869565952008) (lf 16175194287) (lf 16175194287)) (node (lf 3473761) (lf 972888576092667978) (lf 3473761) (lf 3473761)))))) (node (node (node (node (node (lf 155655) (lf 3228003) (lf 945866979402203210) (lf 155655)) (node (lf 30239724199943) (lf 1135019266753396764) (lf 30239724199943) (lf 30239724199943)) (node (lf 1062962225558880396) (lf 860278799299035172) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16040714415) (lf 1062924286098538504) (lf 16040714415) (lf 16040714415))) (node (node (lf 2885902347) (lf 15033172003) (lf 2885902347) (lf 2885902347)) (node (lf 133603213615283) (lf 119860592590926) (lf 133603213615283) (lf 133603213615283)) (node (lf 135804250415315) (lf 105015708975160) (lf 135804250415315) (lf 135804250415315)) (node (lf 135256306548920) (lf 7231952429390097743908) (lf 135256306548920) (lf 135256306548920))) (node (node (lf 5570256915) (lf 7084387473004291375120) (lf 5570256915) (lf 5570256915)) (node (lf 12953526455) (lf 918839889582620730) (lf 12953526455) (lf 12953526455)) (node (lf 1135030266232520860) (lf 990902981514461258) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 8658067521) (lf 8117540263416377835562) (lf 8658067521) (lf 8658067521))) (node (node (lf 6241361933) (lf 13690896408) (lf 6241361933) (lf 6241361933)) (node (lf 125907840311429) (lf 8265123247394833252438) (lf 125907840311429) (lf 125907840311429)) (node (lf 7449944167) (lf 7305649318299359805448) (lf 7449944167) (lf 7449944167)) (node (lf 3359023) (lf 118753162035260) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1089541) (lf 3178869) (lf 134148204068944) (lf 1089541)) (node (lf 58827831894059) (lf 98967723868206) (lf 58827831894059) (lf 58827831894059)) (node (lf 7583965263) (lf 990896932388569124) (lf 7583965263) (lf 7583965263)) (node (lf 7718199347) (lf 747674509326467084) (lf 7718199347) (lf 7718199347))) (node (node (lf 1206980094170578948) (lf 13691543636) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 3557187621) (lf 810743596075876398) (lf 3557187621) (lf 3557187621)) (node (lf 5973385241) (lf 6375997500) (lf 5973385241) (lf 5973385241)) (node (lf 2072701) (lf 891802891542118436) (lf 2072701) (lf 2072701))) (node (node (lf 10182981059645284696068) (lf 1008885487811330064) (lf 10182981059645284696068) (lf 10182981059645284696068)) (node (lf 855786745484361882) (lf 927847081992372288) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 106390194929471084095537184) (lf 134153237332048) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3285391) (lf 97863514849330) (lf 3285391) (lf 3285391))) (node (node (lf 1319055) (lf 1008923970718318616) (lf 1319055) (lf 1319055)) (node (lf 5973270597) (lf 860285394489851912) (lf 5973270597) (lf 5973270597)) (node (lf 7315742763) (lf 7231925392399170682888) (lf 7315742763) (lf 7315742763)) (node (lf 3408193) (lf 7969885260326791331908) (lf 3408193) (lf 3408193)))) (node (node (node (lf 882795696314450053) (lf 3506559) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 1941645) (lf 131953475846196) (lf 1941645) (lf 1941645)) (node (lf 102158438002440724053245970) (lf 105014501376038) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 13724904574675183108148) (lf 7969876222341210996748) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 1140973575) (lf 1080943082922508304) (lf 1140973575) (lf 1140973575)) (node (lf 134702591025317) (lf 8855301945472603127860) (lf 134702591025317) (lf 134702591025317)) (node (lf 138003407855771) (lf 107757508788287) (lf 138003407855771) (lf 138003407855771)) (node (lf 141304224719069) (lf 1098968476817358884) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1677910025) (lf 1080949679992307736) (lf 1677910025) (lf 1677910025)) (node (lf 11658900736126696767540) (lf 119860458373204) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 876611) (lf 122610042863704) (lf 876611) (lf 876611)) (node (lf 3178773) (lf 7748515317645549535288) (lf 3178773) (lf 3178773))) (node (node (lf 2214797329) (lf 123155772080156) (lf 2214797329) (lf 2214797329)) (node (lf 5973352457) (lf 972882532000006152) (lf 5973352457) (lf 5973352457)) (node (lf 13429788193594314408036) (lf 882780298319200264) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3342667) (lf 7969939303522319876164) (lf 3342667) (lf 3342667)))) (node (node (node (lf 13745036271623) (lf 864776894858919964) (lf 13745036271623) (lf 13745036271623)) (node (lf 1433745) (lf 138550948364346) (lf 1433745) (lf 1433745)) (node (lf 5704933445) (lf 1098983323848310826) (lf 5704933445) (lf 5704933445)) (node (lf 2023607) (lf 8117540246923703418892) (lf 2023607) (lf 2023607))) (node (node (lf 10035389073414974177288) (lf 113259361976336) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 135802102669491) (lf 1135006070466052148) (lf 135802102669491) (lf 135802102669491)) (node (lf 68725987057693) (lf 909835982755938374) (lf 68725987057693) (lf 68725987057693)) (node (lf 2105583) (lf 93465468174378) (lf 2105583) (lf 2105583))) (node (node (lf 10537361555) (lf 112162266054680) (lf 10537361555) (lf 10537361555)) (node (lf 11806208975238779568160) (lf 1080977167783460942) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 7852597349) (lf 6051162634893771505672) (lf 7852597349) (lf 7852597349)) (node (lf 3178789) (lf 9002956965054864048184) (lf 3178789) (lf 3178789))) (node (node (lf 352291) (lf 7084387479601361141788) (lf 352291) (lf 352291)) (node (lf 8634058124478226456770) (lf 860288693293219852) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 16980484325) (lf 8707745983091911983112) (lf 16980484325) (lf 16980484325)) (node (lf 3391835) (lf 108858631127110) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1106053) (lf 3211625) (lf 990907372917112912) (lf 1106053)) (node (lf 10847144907794593103878) (lf 8265069172313467502620) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1695823) (lf 105014366797860) (lf 1695823) (lf 1695823)) (node (lf 62129722695761) (lf 8707809033486695284744) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 11476787339) (lf 16912769148) (lf 11476787339) (lf 11476787339)) (node (lf 8929061901273753084066) (lf 14362001492) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 8191327264458147414166) (lf 945860937456959544) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8389615707) (lf 90165322678308) (lf 8389615707) (lf 8389615707))) (node (node (lf 12013756563) (lf 8265006115321614434320) (lf 12013756563) (lf 12013756563)) (node (lf 33539064487979) (lf 112162668970042) (lf 33539064487979) (lf 33539064487979)) (node (lf 794719) (lf 1098989367538212938) (lf 794719) (lf 794719)) (node (lf 2105597) (lf 828760193340211250) (lf 2105597) (lf 2105597))) (node (node (lf 121506572230797) (lf 138552156323864) (lf 121506572230797) (lf 121506572230797)) (node (lf 1026932878448541828) (lf 9298240000213807661152) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7986798631) (lf 7969732104954111623176) (lf 7986798631) (lf 7986798631)) (node (lf 3227955) (lf 134148203872316) (lf 3227955) (lf 3227955)))) (node (node (node (lf 4630585349) (lf 3342709) (lf 8707854110164899299410) (lf 4630585349)) (node (lf 10994736881380117200906) (lf 113261375242286) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 62127843434513) (lf 1098983323445657636) (lf 62127843434513) (lf 62127843434513)) (node (lf 16443662515) (lf 7231952416195958210572) (lf 16443662515) (lf 16443662515))) (node (node (lf 112710479093899) (lf 123158389325908) (lf 112710479093899) (lf 112710479093899)) (node (lf 4094107701) (lf 6863008549512073887796) (lf 4094107701) (lf 4094107701)) (node (lf 1794139) (lf 120959097602108) (lf 1794139) (lf 1794139)) (node (lf 68727329366109) (lf 945846087204864036) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1677910035) (lf 8265123208911926280208) (lf 1677910035) (lf 1677910035)) (node (lf 9224227823600260169882) (lf 1080969471202066496) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 123709890961569) (lf 990907379560972370) (lf 123709890961569) (lf 123709890961569)) (node (lf 3211529) (lf 9002983983354093436978) (lf 3211529) (lf 3211529))) (node (node (lf 1269903) (lf 1080987063388209176) (lf 1269903) (lf 1269903)) (node (lf 7047094343) (lf 882810539452432392) (lf 7047094343) (lf 7047094343)) (node (lf 16040960235) (lf 9002812823478508863496) (lf 16040960235) (lf 16040960235)) (node (lf 3522881) (lf 909834882237677636) (lf 3522881) (lf 3522881)))) (node (node (node (lf 2617319431) (lf 112161125957648) (lf 2617319431) (lf 2617319431)) (node (lf 61026049810471) (lf 13691699254) (lf 61026049810471) (lf 61026049810471)) (node (lf 1089990970954113218) (lf 860288695306485802) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16443662517) (lf 891789697402585100) (lf 16443662517) (lf 16443662517))) (node (node (lf 5301985295) (lf 7084252365015470014480) (lf 5301985295) (lf 5301985295)) (node (lf 1098979476296319140) (lf 963882482523619380) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 9224371956933029675162) (lf 945863680263340100) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1153060609606975724) (lf 91266444918822) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 5972893705) (lf 12214255640) (lf 5972893705) (lf 5972893705)) (node (lf 1564735) (lf 981902380201885782) (lf 1564735) (lf 1564735)) (node (lf 1990885) (lf 120959097700444) (lf 1990885) (lf 1990885)) (node (lf 3424537) (lf 9002893914660080746552) (lf 3424537) (lf 3424537))) (node (node (lf 6509830161) (lf 7600842270470639566876) (lf 6509830161) (lf 6509830161)) (node (lf 1663051) (lf 990866691188293640) (lf 1663051) (lf 1663051)) (node (lf 1639378441399517284) (lf 972852292208787464) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3490127) (lf 8117540277710028996676) (lf 3490127) (lf 3490127)))) (node (node (node (lf 9739988966106397196292) (lf 12080930868) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1974417) (lf 117660629778496) (lf 1974417) (lf 1974417)) (node (lf 64327403610181) (lf 882803389875388466) (lf 64327403610181) (lf 64327403610181)) (node (lf 16577781943) (lf 1098955282677825548) (lf 16577781943) (lf 16577781943))) (node (node (lf 9731956877) (lf 131951059927056) (lf 9731956877) (lf 9731956877)) (node (lf 9076653869361651925142) (lf 8855446060660679245876) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 123709890977997) (lf 990900776048754758) (lf 123709890977997) (lf 123709890977997)) (node (lf 2056431) (lf 7748515309948968140842) (lf 2056431) (lf 2056431))) (node (node (lf 12550627475) (lf 1008905279020367896) (lf 12550627475) (lf 12550627475)) (node (lf 12953526433) (lf 8265123242996786741326) (lf 12953526433) (lf 12953526433)) (node (lf 7315693637) (lf 7453115184498247565320) (lf 7315693637) (lf 7315693637)) (node (lf 3309861) (lf 107757508788284) (lf 3309861) (lf 3309861))) (node (node (lf 1400995) (lf 9297996768450533867548) (lf 1400995) (lf 1400995)) (node (lf 8634058124478159274122) (lf 891789698409218060) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1957999) (lf 7969885227341442498568) (lf 1957999) (lf 1957999)) (node (lf 3277149) (lf 8707809067571555745862) (lf 3277149) (lf 3277149))))) (node (node (node (node (lf 1597573) (lf 3309933) (lf 990910671452045392) (lf 1597573)) (node (lf 127005338427527) (lf 1008892084881096732) (lf 127005338427527) (lf 127005338427527)) (node (lf 113813078204559) (lf 891802892548751396) (lf 113813078204559) (lf 113813078204559)) (node (lf 16175194349) (lf 9003001974662858768392) (lf 16175194349) (lf 16175194349))) (node (node (lf 13624500363) (lf 864793393975787578) (lf 13624500363) (lf 13624500363)) (node (lf 1482805) (lf 16912449620) (lf 1482805) (lf 1482805)) (node (lf 1777753) (lf 101162049855544) (lf 1777753) (lf 1777753)) (node (lf 16980599003) (lf 1098968476816998436) (lf 16980599003) (lf 16980599003))) (node (node (lf 5704491027) (lf 112159850397712) (lf 5704491027) (lf 5704491027)) (node (lf 32439015923739) (lf 1008908577555513402) (lf 32439015923739) (lf 32439015923739)) (node (lf 1843423) (lf 118753631862864) (lf 1843423) (lf 1843423)) (node (lf 2105585) (lf 1098976173398392882) (lf 2105585) (lf 2105585))) (node (node (lf 990879889489084556) (lf 1008919572671741976) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 118211393151111) (lf 118760074371160) (lf 118211393151111) (lf 118211393151111)) (node (lf 16577781959) (lf 9002749773083725561864) (lf 16577781959) (lf 16577781959)) (node (lf 3277113) (lf 1062968266563715132) (lf 3277113) (lf 3277113)))) (node (node (node (lf 303109) (lf 3219847) (lf 9003074072938827055186) (lf 303109)) (node (lf 8633913991695749628042) (lf 102266661453876) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 62128917192721) (lf 105014501015590) (lf 62128917192721) (lf 62128917192721)) (node (lf 16846315699) (lf 882782497342455820) (lf 16846315699) (lf 16846315699))) (node (node (lf 10537279629) (lf 1135030262339436640) (lf 10537279629) (lf 10537279629)) (node (lf 7852204085) (lf 9297978767246163886132) (lf 7852204085) (lf 7852204085)) (node (lf 121510733439179) (lf 14966128700) (lf 121510733439179) (lf 121510733439179)) (node (lf 114852675792889672658419804) (lf 1062939679261327396) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 3691175955) (lf 10469212184) (lf 3691175955) (lf 3691175955)) (node (lf 33539064504349) (lf 8855446067257749012544) (lf 33539064504349) (lf 33539064504349)) (node (lf 1153045214564909216) (lf 122609640210514) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3244301) (lf 891813885987225656) (lf 3244301) (lf 3244301))) (node (node (lf 1564823) (lf 98966515908636) (lf 1564823) (lf 1564823)) (node (lf 7047012361) (lf 891787499385962504) (lf 7047012361) (lf 7047012361)) (node (lf 16040943819) (lf 7453313342881852227592) (lf 16040943819) (lf 16040943819)) (node (lf 3260741) (lf 8707773037675025088580) (lf 3260741) (lf 3260741)))) (node (node (node (lf 13355786375) (lf 548888) (lf 13355786375) (lf 13355786375)) (node (lf 11745452199) (lf 131953610063926) (lf 11745452199) (lf 11745452199)) (node (lf 8929206034056095482002) (lf 105014769614890) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16443547829) (lf 972854491232206860) (lf 16443547829) (lf 16443547829))) (node (node (lf 11745222795) (lf 8855139796094808195088) (lf 11745222795) (lf 11745222795)) (node (lf 31339772796967) (lf 1135019268364009524) (lf 31339772796967) (lf 31339772796967)) (node (lf 53332555817045) (lf 107764958167108) (lf 53332555817045) (lf 53332555817045)) (node (lf 1153060609204256988) (lf 91266445082662) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 1269787) (lf 13825064984) (lf 1269787) (lf 1269787)) (node (lf 516143) (lf 1008926176989413466) (lf 516143) (lf 516143)) (node (lf 1990887) (lf 1098999263142862940) (lf 1990887) (lf 1990887)) (node (lf 3391773) (lf 909828285167910968) (lf 3391773) (lf 3391773))) (node (node (lf 15100813469) (lf 918833290499489820) (lf 15100813469) (lf 15100813469)) (node (lf 12175328519691862294538) (lf 1062954524547579912) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16980484331) (lf 1098953083654209544) (lf 16980484331) (lf 16980484331)) (node (lf 3277139) (lf 8707854102468317904964) (lf 3277139) (lf 3277139)))) (node (node (node (lf 9195012228) (lf 12885450816) (lf 9195012228) (lf 9195012228)) (node (lf 92484965266054652776169490) (lf 13826097230) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 6241820741) (lf 945860937054306354) (lf 6241820741) (lf 6241820741)) (node (lf 16577667257) (lf 801730897652367396) (lf 16577667257) (lf 16577667257))) (node (node (lf 10805715081) (lf 7084360451406527102992) (lf 10805715081) (lf 10805715081)) (node (lf 35737953558581) (lf 8043645207327418089526) (lf 35737953558581) (lf 35737953558581)) (node (lf 121510733389981) (lf 1062958370959122502) (lf 121510733389981) (lf 121510733389981)) (node (lf 2023647) (lf 8707746001783609655338) (lf 2023647) (lf 2023647))) (node (node (lf 14698373275) (lf 1135009369000722456) (lf 14698373275) (lf 14698373275)) (node (lf 614467) (lf 981902372551442516) (lf 614467) (lf 614467)) (node (lf 6778560549) (lf 8117197971152999383048) (lf 6778560549) (lf 6778560549)) (node (lf 3227943) (lf 107759119401020) (lf 3227943) (lf 3227943))) (node (node (lf 1315106070263537698) (lf 8855301932278463594524) (lf 1315106070263537698) (lf 1315106070263537698)) (node (lf 130306960629963) (lf 945860934504169484) (lf 130306960629963) (lf 130306960629963)) (node (lf 16175194347) (lf 909801896888844296) (lf 16175194347) (lf 16175194347)) (node (lf 3375457) (lf 1098987168515031110) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1597575) (lf 3457393) (lf 120953259130960) (lf 1597575)) (node (lf 1035923583015338118) (lf 8265105201110486532124) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1071978770998050958) (lf 945860936114782244) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 7852679251) (lf 7231862344203410636812) (lf 7852679251) (lf 7852679251))) (node (node (lf 9887580933094851559428) (lf 112163072270400) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 64325255864371) (lf 131956428636256) (lf 64325255864371) (lf 64325255864371)) (node (lf 53332287348761) (lf 107764957872188) (lf 53332287348761) (lf 53332287348761)) (node (lf 16846250203) (lf 7969876235535350530084) (lf 16846250203) (lf 16846250203))) (node (node (lf 5704687641) (lf 7896134284241535614992) (lf 5704687641) (lf 5704687641)) (node (lf 102816351084699) (lf 112163071623232) (lf 102816351084699) (lf 102816351084699)) (node (lf 1843297) (lf 12818645072) (lf 1843297) (lf 1843297)) (node (lf 17248821441) (lf 9002893911361545863218) (lf 17248821441) (lf 17248821441))) (node (node (lf 188431) (lf 123151745450008) (lf 188431) (lf 188431)) (node (lf 1035941177349128326) (lf 860277697908342792) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7584161895) (lf 765686708812726280) (lf 7584161895) (lf 7584161895)) (node (lf 3244349) (lf 129749620686908) (lf 3244349) (lf 3244349)))) (node (node (node (lf 11074084997) (lf 3539325) (lf 1062968266563846232) (lf 11074084997)) (node (lf 11476967565) (lf 12080283700) (lf 11476967565) (lf 11476967565)) (node (lf 63228026200147) (lf 105014501179430) (lf 63228026200147) (lf 63228026200147)) (node (lf 68727329415253) (lf 7305793435686459179020) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 13758472325) (lf 864770297587499024) (lf 13758472325) (lf 13758472325)) (node (lf 7852171301) (lf 9297996781644673400884) (lf 7852171301) (lf 7852171301)) (node (lf 121510733373595) (lf 891820484734795844) (lf 121510733373595) (lf 121510733373595)) (node (lf 139105067245805) (lf 8117540260117842952228) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 12282159239) (lf 112160655245336) (lf 12282159239) (lf 12282159239)) (node (lf 68723839311925) (lf 981897982155374670) (lf 68723839311925) (lf 68723839311925)) (node (lf 827459) (lf 1098993765584724050) (lf 827459) (lf 827459)) (node (lf 3375377) (lf 1062950674377441336) (lf 3375377) (lf 3375377))) (node (node (lf 2214830105) (lf 13691486236) (lf 2214830105) (lf 2214830105)) (node (lf 7047159877) (lf 74773166686216) (lf 7047159877) (lf 7047159877)) (node (lf 15772246187) (lf 8117396129536604045320) (lf 15772246187) (lf 15772246187)) (node (lf 3162443) (lf 990899676335702084) (lf 3162443) (lf 3162443)))) (node (node (node (lf 13355901063) (lf 10940022812) (lf 13355901063) (lf 13355901063)) (node (lf 16040452263) (lf 113262180548666) (lf 16040452263) (lf 16040452263)) (node (lf 51132995625029) (lf 972870984376451114) (lf 51132995625029) (lf 51132995625029)) (node (lf 7986667575) (lf 1098955282677628940) (lf 7986667575) (lf 7986667575))) (node (node (lf 13892968591) (lf 100065222246416) (lf 13892968591) (lf 13892968591)) (node (lf 65424633258023) (lf 963869282075836468) (lf 65424633258023) (lf 65424633258023)) (node (lf 51133398294557) (lf 1062957271447494724) (lf 51133398294557) (lf 51133398294557)) (node (lf 974959) (lf 828755796904312874) (lf 974959) (lf 974959))) (node (node (lf 6107144219) (lf 15033171992) (lf 6107144219) (lf 6107144219)) (node (lf 1564847) (lf 1135039061183922288) (lf 1564847) (lf 1564847)) (node (lf 1990819) (lf 134153237332072) (lf 1990819) (lf 1990819)) (node (lf 3359007) (lf 990893079265935416) (lf 3359007) (lf 3359007))) (node (node (lf 1008911880453062800) (lf 8264952078723155656732) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 113813212455051) (lf 860277698176778252) (lf 113813212455051) (lf 113813212455051)) (node (lf 139104396091597) (lf 7748515291257270468616) (lf 139104396091597) (lf 139104396091597)) (node (lf 3424599) (lf 9003074065242245660740) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1006739467) (lf 688163) (lf 1006739467) (lf 1006739467)) (node (lf 102816619602099) (lf 16107798640) (lf 102816619602099) (lf 102816619602099)) (node (lf 48934106587207) (lf 105015306682418) (lf 48934106587207) (lf 48934106587207)) (node (lf 17248755897) (lf 7969795170742057713700) (lf 17248755897) (lf 17248755897))) (node (node (lf 417811) (lf 8855247882485865283600) (lf 417811) (lf 417811)) (node (lf 1405154423445291032) (lf 8265069186607118663734) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 139103322218653) (lf 945866985240674378) (lf 139103322218653) (lf 139103322218653)) (node (lf 9445859000902036996286) (lf 972870983906623530) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 2214830093) (lf 1008911876090232856) (lf 2214830093) (lf 2214830093)) (node (lf 1663171) (lf 1135026961187029076) (lf 1663171) (lf 1663171)) (node (lf 16443547813) (lf 6567779555349635563528) (lf 16443547813) (lf 16443547813)) (node (lf 3195179) (lf 108858631045180) (lf 3195179) (lf 3195179))) (node (node (lf 12148056197) (lf 963882480913006620) (lf 12148056197) (lf 12148056197)) (node (lf 121509793800333) (lf 122604942589964) (lf 121509793800333) (lf 121509793800333)) (node (lf 16040943823) (lf 945830694042075144) (lf 16040943823) (lf 16040943823)) (node (lf 3490145) (lf 990902974870585418) (lf 3490145) (lf 3490145)))))))
set_option maxRecDepth 524288 in
private def p29564 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x106e28e841a8843147421042ed86ba0bb2178c35d05e10bce1ae82f2889f0e04227432f86b60cba194c35b06510c9e1ad8326844307b4110421d83da0872111c1ed044509660f78258851b07c4146429183e20a4222bc38108ad11461c08450843707b410d43a186fa0e8224ac51b0929124e28d84928923146c24842eb86ba0baa177c35d05dd0a560f88294851f07c4147429383e20a4a11bc1ef046d0e8e1be83a2873f0df41cf439b86fa0e6a1cec37d07390fae1bf83ea87db0dfc1f6445587021152246c51b0919123e28d848e89a7146426944cf8a32133a266c5190999134628c84d0a09f0dfc82745338a2e14ca298c5170a6114d628b8534a2270e0488950f183d643c283cc51b20f1066e0f8819aa11f0d7484751418ff61d3e419874e8f2b20cc3ca513f84620c9a89ec16b032544ee3dc882ca273064c0b68502a26f1d2c41651358b321a0a407c57b101d44ce2e985db0ac144c60f886990d260a5206bc0db01ae0092897c50f0e1a149a896c47308d211ec7e344538702114a895c4e5223144a62348fc89f9711ec2348fca8ebb1ec43ae511983a24462295c50f0a550e36020838ca24f3f4423b9038a24b17e42fb8560a24702dc0cc4b3396662cba59acdd3030a35e2599cb33087a2cd26bbd123031206146bb51239ad6061c6e851219fa611747e6511f9fb2119c81844538c72114a88ec169015a064a88dc7110bc21b3a229c11308a54466287870d0a4e42cc1b5511786fe16fc2b0507f808641fa195c35b06550e3e1f8838ea22b01141c751138a32146c22751118b32165437f427b83d209ea887c69906550dce38a8372a21b0e0422947318fea1cc2396c0c904a9163e2c7862305be1524108872d10190cb61ad832ca2170d6c34c832ca21305ac0cb5107a1fe440a882c1e7010608a2300c6050c021582881c1e7010608ba29bc71d0a6d44068808fd1076e3e9a880c3c307563fc287fc7d70e6543f637686e30d1143ee38186baa0bf0ddc2d6905f21e943e601a90f2a1ef0d6c315862f065143d60f38089045d43ce2b783848efb15bc2d3837503ce020c01a822f0efa0e123dcc7f50f7143c62c0804504051d2e3fa874a8e9b1e8c3a64e0b9c1611e42318e109c17382c2348e16a0a715542ab86a48f0f15342a786a48f03166c82942178de61bbc10b8262883f145c06a841e8eef0d6438f81dd06e51d0e38f85348cbb1c543694137886e073c384850f0be60d5c064830d0fee1ff442188210ebe1e1c4208743103e43bc12a80e901d6184c30a82250b1a013c04180290b4e159411787850f021fd44188729100e1ddc0068549042204dc32e81a10dc2055c346832ca1df17cc1ab80c904a543b63838368a1d7143c38484370a5143a61218e36a1cf020c85150e58ada1ac42e750e38ae2169c0f3808303fa08b4870c7d70ecd437e860870f0dfd436e38f90daa1bb0224116478d906a1e3286dc51703ba14da86cc0d501f1435e86b8fc30ae640a286bc56d0ade3f1286ac5610c9a17b2869c499093e261a858c351216143461719052a19f05b40b483e8a19b146c82b802502ce06ea865c43708562452864c7a5218f210c3c350c5835206e407c50c38ff21d5e41e8756903b20743e450c18d2a1a4c2b050bf8b6e182210fc1ed043d414e0f69052a17b0d641b950bb8d2e13e436946d78a3a037c36b50b9811a0fb285bc4f90da942d628781d1216214a4859c7ad0fff20043ff50b183a20db2857c51906b61a8c37f419b8c72044c14841998332068c0cd50a18a9242842e750ad855611ec07f812883f715ac0fd48378ed21cbe41b872ea15705ec25786a70a111a2e34c86fe8d0f1a2c3728686a1531c4436650a790261daa852c6af0b9d428e01480e50145428640888351009427e35784790c9107de0f181f683fb078c01981fca13b183c84dc5a50b9542660f19097857607f284ac5a70b95424e35885cca1231ed4409c8311025422e15d90878d6219223bed0870ef93d268458f48a11f19c40a182eea11b078c0fe508b9eba42261dd8f688f7f1efc843c8350f65421600c801100e9420e3df88350ecd42062b9803908f60e1283fc3ff071d41f62348101025141ee2ba82bf03f941e63388143092141de09490758eda1d2640d8748a0e71efc41a8732a0e3061c054407b8d2e133a03cc07b001e01e2836c5170a6d17461bf906c8b9b174429d85cca0df16942e7506d8b7e025c1f5506b8ac2182431586fe8daf181c20f44238a3a181c211438b86f60e2a36ac6d50dc61b5a3bdc51d083d1cb6396877a903b210c40e5069906a1efa833c37b071d41961bd8581071d1f5e41a877c8e4f1c9c3eb480f87fa0e3a391c723101d1e463938790805f00a40178e42a0c71f0441887d4a0c30dec1c6505f87aa1cac3c2505d8b9e1f163df883510211dfe1218e3c8e571cac3e247758eea20dc3bf4773906a1dca3c7c78f10621e0282dc7fd20b320843a15057827a05040125055827e04ec012505380c208821b5c35106d509660478259046d41460d281ad032d413e0b4816d07d941360d381af032d412e1d483c3077e37ba788c3c51eed07e60f181f89e1f3c3c7888299055a39f2788cf1105363a3a79fcf3d0c1e3cfa824c431084e2d02787cf0f1d120a8479c50478086411a6b3c02b006200dc6b3504787ea0e3a822c1d106d1) (ReplayFast.packedGroup 6 0x487e0e784330a5548762738a96a4374154012828105dd4866142832aa42f10c42128a10a42b3e64909c1871c7948460a18494a283072c8a0520f83960552906c111021a06ea905c35b02d606ea904c16b0659474e03691d2a40f138c2529118a40b181c06f8420a2db05a406c916c8f371e6c3d350c9a192094a8aec1d122b9480e82d80e8a40308c4196475f8ebe03a2852c50f093e04d4852852aa3ff013c10851fd80da05528fdc68f0d7947e620887cd0ff947de0608192a3eb050c24951f387b647ca8d2d1a50f9547ce37186e709a247c60d7877a8eb31d640c65099809e163484c514789ce451a8f7c15f096547b60d784d0a3d71cf43dd51e9845e013c0068784a3cf075c8d65109818244228cac707232a0db28f2c043101d478e35082350659437686e8526a3c301041c551df8e9e1ea41b651dd8bc2186a8b9c69722e5476e0b684f3032d475611991d4a3b313ec29a51d783ae13f48d6475b86d606343ad87aca29f1c4c8a751d5851200928d7c15d235d059e0b38169004946be19d91aea3a704cc0aa51d182da065a3afd0590ebd473e0b5910aa39b1b9437686d2a397173c8e4c73d1031471e0608198a38b1a6436951c38cd21bfa8e0c5f5082118ce31986fea37f17d412951bd8e461da28ddc6210ec91d863d687ff0a551cae3958760a37300d405351b780ae01ca8dac69709e21b4a8d9c7210ece42328bfc34122fd46c627387050a51463e1a0918ea35f1a4418e51ad8e3a14d28d5c57d20c146a6383836b234f1af440d87a6a34b1f7c24151a380da03aa8d0c16d22e545660e89158a2a3454430951418a5645040aa50ed8e1243b4875519f879e10428cec0430715466e38984fb22a5466603684a901da416c295519786d246563a88154a32741541785191819e104a8c7c1c309ce46228c6c5dd0ac1462e05980ab0049462621b9158a30f032c20983b70c291d762f99165104a184a3acc75d107d12d60c6875901d1058e0b184b4a30b015410f51838bfa186a8c0c57b071145fe383836aa2fb05b4268517b88d23eea8bcc59b074145de0d780f8a2eb057c270868f096945ce1ed84d0a2e315c48a1916fa14e173a861c1c52185102e2058410a2db0f7c04c516b87b61b5a8b4c1d709fa14d28b3c1770d4613428b2c1c322c71c2c1b5516189e614d28afc7450f59453e27f914ea2bb1c341b5515b807e080a205c3cf0815430e87590c303194566386836b216614a28abc81f0c2945562f88393082520963d78824a2a7076c29a5151a29214aa8a7c1d70a691d463a887aca29b057c347843d0965452e29491498ffe208a89fc26b00f11d6682c8758a2431c9c3db50f38d1e12ca876c6bd21bb206c3fc50d5a1d642d682d80eaa15b103420383db0a0d429639487f6a13f014402981baa13300343b0508b8342202283dc5fb0c3541c606580eaa0bf11a46cb5045822618e4149413786b604da424c57921a9163e0f2858e908f44b48904845806241c2421c56d213d21062ba908a907b15b4852483b86a242d241ac35b227d20ce044905e871f0dfc1c7472d86ae1cb23a1c5170e8520c61a890ec90570dd487948218b5a4372400c03720f51fd62ba909883f7078c0fd47e9807242b213bc1e904ed07d60f181f486db0d441b6425386ae094a115c1e7045508be0f3822e845b079c11643d986ee0f62294c50f0a5108460f28210841f0794107425586ae09521eac37707a90b861aa82e084a30d5c128422983ce08a213ec1e904f909e60f482788f630d44822436986a20da21b3c35106cd0e161ba8384888f0de4223444386f2110a225c379089511161bc8444896b144425a44118a2a10423aac7b10ea91ebe3d887ae8f171ec43c547538f621d4a0d0c80103411d6e400875a8f9f20043e747a390021fa23a2c8010e891d4640087508ee31e8c3b8473d8f461cf23c9c7a30f2500363fa800c8fe31fd43f8473b8fea1cea3ecc7f50fb1207e410881e8f9b20843e647df90661f7a3dec8330f79206e41e883a8fcf20f43f3479b907a1e6a403c843100d1ca642187288fcb210c3f247dd90861f723e4c8430f911e66421879882cb206c0b2480d903620aa3f7c81b0fdd1e8640d87a08f2f206c3cb47ed90621fb23e0c8310f811e7e418879e8e6f20c439b4765906a1d92390c8350e411f4e41a87d28dc32124370480b908a1b82404c8470dc1201e42086e08a9320242a44805900e15223b2c8050a911d8e40685488ec3202c2a441a18ec606823afc76103411d563b281a08e531d7c0d041658eaa0592006c72900191c96392800c8e431c840065147838a143c29487f9107a057441d86910d761fdc421879905560c6a84bc1e30ada425a18dc35306350c761a9831c8967144425944818a261202241c5130905104e28a841287a70ddc1e943d786ee0f5a1e8c37707a111261bc84488a4f143c29345238a1e148a292c50f0a49203e1bd880ea25f0744897438d86f60e3203dc51900f514de28b853686e70d641b9507f86f641fa88ac37b2229445e0f79116a21f0d6c88750d18b364342875c1cf21d5451638690b0a1eb16b487a421781b6085a867c37f219d42e61bf90b8a1030dd484051438ae207f2131c35f04c5080e0f58202a08f0dfc82344cb8a32132a1c4c37b07110fbe1bf83ee87d30dfc1f443e786fe0f9a20ec51d0839)) (q (ReplayFast.packedGroup 6 0x4a8e3c2873b24c94a861af8359218a09c294fc62d22194a76357906ea5371ad461c5299861e314a94bc55b046d4a56080835b06ba4a0414a862f1a79330e041808518a649bc6615293856a4232948d2910ad615a4609529199ae15dc6144bb5976a0942622c251188a2ed2944c5550bd94a1e39185a0a50b1acc3245245a48a28d2941c2a1193d46f68de85a099e30d6c1ae8ce124d631b25dacc41176a335c678923907562f42045c08b046d32f604180a2976b32f45da9239175d2ed662083a924722ed265ecc41076e0f0c65e52798ee207e2937c35b06be498e2df8097046d3116128835d06be31142a5821ca4af169c3b250b98e9604a2851c5ad07a9346e0c38d1a9897155c14a4c45988a0942624c515019e0682623c5751abd1f663ec876e988b0d741af9067001e086a621c00d0edd31061ae835f0b3601841114c3f806e0acc0a69256987716cc85c4c398ae24234853906e986b01cc00c80c298630e1492487ba980f015c03b4be18b9620643b881f690831d9c3b7876b20d21cec40983d5014610bc2e54587810a0a6e3b7873b014d094661f82510536312c23d8c39108215ec62492630b0e311c3b5881324de301c2ba8ba38c1e172a433c4b721712106128829b189611ec61c838904a20a6c625847b18720e345d18479188a41fc5f085870ede1cec618429b84a24a0c9378c07006e0a6c14b86f30dd606a40d888671082311423b8c390afa161c3b7874b0246061c27284df17c2411c26885351355210661a8c3b0cfa210261dcc3504a2152c2be8c471872119c62083c317460ea461d8c3d890a30ce02b83a090830944937829b1866210261bc0890b5a0f5a619c5870ede1cec947838d18662f8261ad28305360a5c433926f180e00dc2c3876f0e96048c1288c4308e230e4947928498672e8c1c48c3187e230f461f8b91810a428a433c25124de301c01b811b10ce310c2368471029e311461c8ba30b0e4a3c2be80410ede2f841c7873b187a021405348678cfa0944937829b186a05345d1923b108330e42338c4125020b22128d2830b0e1db4406829b052e49bc60380370ede1d2c09488411722312c4338c4924c61dac4098251186e0d042e74b9184a20a6c14b92790c920d0461b4867a4de301c01b928305360a5c4338c450b0e1dbc3a5812904a20d6c3658c37139b0ccc1a08b18908349bc4208c0690cf4a0c9378c07006e0a6c14b85870ede1d2c94481288b0f49bc60380370b0e21062b58c468b0f49bc603829b052e4232188c7b90709094661b835b035206c41ac884118664a1c5f08193030a279c1878c31047a21046198359035206c4943819306b62f840c289e7061e0c441ae89e504ea49bc6038c470ad60a6c14b8037211a1db43d0834d10ce0d7c4e6876703c62e441a78c4924c61ab43b285870b120942946c35b06be16d44078011046d4a1e4208c33250e0c3c9485287a4de0a6c6038c470ad60a5c01b908d0eda1e841ad8359068a2c2408d897490834a04620928710824a32948c23b18614a1e0d481b106b22f840c98185137921064208c4b24de301c623856b05360a5c01b908d0ede1d2c94192870252119c2318c39251e3112943c8411896062419d8c45250e119c61c928f8afa41fa420d26f180e311c2b5829b052e00dc846876d101a1dbc3a5863d24f20b449408c4120fa11a40c2884117c2091c624528d86b60d6452d528b8dd61be43415289831230da943c29b06b21954598528597c2061461b52798c4249e46195283820203fc6208c3325030d6c1ae927f822618e414a527d8b6617b293dc04120cd49e61ad835d0c3a187c14a8113188149de4068642a4c7169c9318c30a4eb1b840fa52738802419a3c5c001000608bc3c7827c8dc31dbc39d80a284a309443c586e0a4df090c9375271824e44dc323526f97c206a40d88245047230dc0c98c31030a49bc61b8c4905361bcc1ad86eb06b2279c1878c33058a312c36786b113f149be61b829b0de60d6c37589bb061e0cd461989cb058a1b3a936c6b1061e299a935c62f051d49a61998abea4cf472405352658106029a931c35b06be168c2d28237012e30f2930c30f24bf169c881525d8e6e1daa92dc62d0d96196a92cc193030a27564ea89d3066a278a92bc12720ea07ea92ac57b07fa0e22923c037024e41d4846523b8afa0e3214dc35d248e0a6c619923b1469494e3239241901a1db214dd241180e0d741ac829b248e30dc1ae835915620d6c55786f30dd60c3c19a833318622adc4e8823d0da614045595241a48e0d6c1ae9251186649045578239186e0c3c618525186b60d74147828d0a9e493e0098202a48f0d741ac830b248d49363108646a497191c417c82f24931dc48465247a4820d6461a9245929a0bec51c524386ba48fe1ac830a85370a6c91f5241a47630cc1ae8359053a48fe1858c34a47b00fc2bf8202a4770d6c1ae828f051a153c31780130406312c15f8c06a4730d741af923780aa086a91ac5f30c250d4e1a98691100d47de0d381af23ed18ce31b8632a4671a4435e52319eca0afc744522f806e07d229bc1db0a6d48b60d684d2a383033c8e051f9839e032c8fc852aa45702e4914c1d3032d20de41b908ca3b31c4c8ec515fa2be0db2913c15d0d220c6a912c4fb24491d0e0ee8742a44b1c4c2f586d2a447076c83652218e1a) (ReplayFast.packedGroup 6 0x22e5578ac9011631ac64f8be9007615dc153908d0ede1ee40b28cb91056082411d8c50841311ec65d8471195a059465c803b0aee31ac153908d0ed6204c2d385cf0d4e082433e82c88413169c23d8cbb08ce32a43168471195a00ec2bb82a7211a1dac409876d0f2e1d9c83487d70ee20dd45c9825103ca0d3c1ae83590cb6153433e82091966321c651858d05ae022441090f520de1d8c55882ff049e0c5c18c83d50e0e188c0e48149189220220b2c03b0aee31ac153908d0ece0dd42da8c5102ca09d4233847708f632a46578c0f19751aa636585a38af2196a13ac25103ca0d6c1ae835f156a2aec55382751a790596164816505a1082623384771952219c65741658cfa32b41df8cb281172abc56481a90362022c5f58be5032600ec2bb82a1211a1d9c3b787710e96059416482d10cfa2fe41df8bfa830309440f2835b06be06020b2c0ff06ea09444e882d717ce05942d1830f04122f8a2d1c35b146d082612881e506b60d7c1ac827506662a940c0c209040e1d8c39085a300fa08da0b2c9db0fd211c4601867d17f1022e5578ac9011605945648c6d05420d6c11d92c118a5059601b8c6d05422e54164824719ba15c484687670ede1db43b587d70f1a1d2c40992b50f420bd407f8251069e0c3c2d3818104fa09dc115822f0d5a1aa431182dd049e0934043880918c206840df8164830303fc128834f061e169c115822f04fa0d1c1a582770b92093c12680870c461894385818105ba422a045c03b0aee022c14b82c905a242343b787b918120e14238867d18f130266048c2e900f002413e4165861e1e841a281c90e0e0db43d687a50342201c08280870d1e0592604c03b0aee0a5c84687670f1a1f5c12880ff08e23024187827704fa0b7416f85450c4a08ac117824f049a021c62d8c3098c30a5c1ad83592572048a62dc35b069e0d6432a867d14ce296c4a88b970d5a07248454c318cfa091c6a44c09847611c46044c2f852e302e2bb8ab3807630c2045c08b06b60d6415c8abb15860ccc4ed80c11599022e559847b190a119c63b862d08ee31f415c8577007642343b5876910261c8c0458c0b0d4e1b2c6418c2d8b4e173a605c2510cb615e463f8c830b1a16843078c728117321463b862d189a30b40458c830b46153432d8bdf8d4e173a559c25106ba0a845ef847b08e2302c16b89d101822aca616c5b518ce316c6308c0f8af2496a605c23b18ce313c604c67d18b92f7e150835b25812abe5648c0b18262f7c5578c0d193a302423d847124a230ba604cc0f0546304c1ad8c09181e0a8c07f8c2c98133024960c30f146d32766058c9d05a1219e1fc88668f2709f43c987628f3b1e343ce4c9d981a327423892518cfa308a64ec0ff052e32742a2853d24a24b1c6074c9d981e0a5c07f8c2d18120c3c01c827d0f263272616c5b5011630b42d1856f258d32763dd882b24a12abe5ef8c0b05ea303c164829904a20b5c1ad835d155e0c3c11d8c0893a30d6c1ae8359155e2ac419989d0991f12c42244c3b8e921edc1c24c1f890a0e82564d2811876323c64e8c1317be307c564829725824a542338247181e08ec6048c2d0b4e4b1e01c835b06b20e143dd87b50e9a204c09485cf06824b0e19d8b08a58330ec64e8bdf24a230ec9408c9d183e323c5ef8ac9052e304c9649087181d2b26940835b06ba0a3414780fb0c5e2b2285cd2c3102e173a564cc2f183e304c60790b9159249461238c2ca1731bcc3758cd7848e1b3a64ecc9d24a12b2623d803906b60d6415e86b1210e2afc564882d066642e264eccd72582323c9408c9d052e4b1c1218be9210e4b26961882ca58f090c5fb4cd799ae4b161ad835d0c5e0b1414752c1848a090c6004d338ee6083a647cc3b191e15cc6098c9d84862faa647cc3b191e32746178cd78486300a64ec56906b60d74317828f058a30a2647c273182633c41628ce0987707cc9488cd71876323c940825103ca34cc96092811a66119c080803b06b60d746af862f25760a5464a8c9d0026006c846876f0e96049c0a6807317a14b0e3dc9080986b00f461a52bd802600840614c9d86b60d7414b82b3051e18bc64e5091870a42442e552b98682296a647cc8f19ae30ec5fd82510076038c159908d0ede1cc495b92bca52b03ec94a4cc98c3e191a647ccd7187600ec940835b06ba4b0c6478467257232743178cc9051d4b0e01d9281257634cc6af92b9857e4ae484652c1857e4afe95c8800a5770d6c1ae92baa57b03cc5e852bb8c5e0b0c1474cd79876335a95cc61f08d2494a95bc04f029a01ba95ac23b18a5421e234861f210d34f610482270ec9022e1ad835f0115332614b8c30987730ec664803b03f64a0469e83bb1a2134f63b787b908ce0e12664cc3b00764a041ad835d052e0afc147862f1a7a119c188c1f906221dba61dc27319920a5c15f8cf087f70fec61d4cc983ee2fac1af83590ed21c8c6648baf256a182c0798270a56b0944959c58d0b414ab601e923981e601ca2dac35b06be16d40454cc98792332268dc4b107ad311668d9264976b429c2e54251988a2ed412884010dfa1bac30d835f06b24ac2128d2ad188a094491c90c506be0d642f18270a56302ec13852af8b4e1694631926f1a111e2e187878aa55b094491c86fd0dd64aae1af83592553431430d8270a54f003c83052a5a4c2))) (q (q (ReplayFast.packedGroup 6 0x48e28f2c041136145de2348646934701144d15149807e26c2093c037024d444e91d86829ac70b8c1474d53808641826a3c3b30752334a69bc1e70aca495a691c18b014d33d604d824899b717348539142996f16041c64317866e0c5a64cc38523d6029a5ffd069181d14660bd851897ab15ac93c46a98c5e1aa250ac1d10e1a0db4859912e9363015403b49a38b0241824c5c57b20c114868a4861288ff1f1c39e80a083fb15ac0fe4403a4ca47ac41541ab835611fc6a941ab9346262c66d928f17fe10f46a38cb7134645dc69b84030a2e146c0d581b30326061422e89b088ff268c8bb8d370806145c28d8463142a351c0a78bd5133633d423f8d230a422de250ac98b19b6268c201923b17aa19f40a68c989363285424f8a16933b29b417d8a529317145c28d898b133926b630f913720f926a6021857b24e5268e37486f7087a1a024cec4ad1a8d266e28d851d21c5262e4c583a719e926460098450931f156c22b4941812e16fc1f746f18c5e0a4a28cc6a70a0d100e2018d47087b145c28d84ac8807263c92886f11352266c28b851913461a9c28381ab036610f40c9894113461bec37484031a46186c4c8499b8a2e14644d584991339263e24b91789317146c28e83c1073a015c5ea49418de21a9c4d185170a32140a378c941131e268c4d486f10dd2145c28c85031316261c21e8d37222618b43674941931e268c37d86e90a3a266c2808d230c3626449298cdb07fe2ffc4d68941030a32da4d6c517084a109c4d749918a2e14744cf8991085626824c7c9ad131e26b44d186cb1ac626c48f28cdb08f6261a4d8ccb7035606cc5ff8193030a24fa4d6c9a307fa100c66d8bff133614049298cb7030a250a4cdcd230a2e14744cd84251361268e4d18d530a3226b46a985170a324ad44d549ad89b24ae24d1cd530a2e146495f89ad134626c2188c03b06214afe37886e90da632dc6a981ab036606540c485eb127d44de89b8648a573138c4ce52b589ba267a4d1c4d7134546fe317865aa193033c8df49a98df61ba4864925b1352348a92dc5e30c3526a628b851b0a3a264c4d3842b1351432628d8988a1631c3485880cf0bea4322929c47b08ce358c928d1771a6d484638585f1039a10bc39bd15706d918568a486148e4b1cdc3925157a2ae1eaa8bcc6e90dee1a028bbc62d2225438e02b839ca1231a8c0bb832c92eb0d0419d8974a0ef15bc848505f80c245e282ec7170d111a2e388868aa017068c8bb50058e32454a68dc0851a35382e13e878f24bd35fe15582bf1afd36262a2844898930104022802708763b6c6248d971b12382c1fe83f11c1238746fe8571108232ec70d4841810a16944204d89808a01046248d970202009c6c48dfd010a375c15c8185014e3c2e09487490e7136466c881289b1301140208c491b2e040476d802707e638742b88cb91bad312676d8041008a009c30f846918920fcc1fe8c851b11364622487d30e8d36260808d8b1b1236440428187096211243ed87d50e7a1f043f680a107a610b42764d95857e078c95f4c49808201146248d95190b078c15f8575257d205640a85cc989301140138041190a15b46244edb8a860e22737c7170d0237d637a861a9abb0af40c2907c9a7b1acc50d4cbb8ad607e265cc2b9030a32a683b908c994719942464c9d83c62002643c5bf07d932162ba82bf08d2187c92991428d5b1c5c30d4543808601040228011001e152c2b1854d0afa15ec1c38a7908d2150c3568e1d20be35f45c991430ed6204c642854517463822642d1430ed6204c3b387d30202382484e8dfd07da12bc225847d074231de1d78df48d5b11a42a186ad08d20f2472f46ad88d2150c35683c91d711ab623485430d5a0f248144bdf80ce027a356c4690a86158c2a586ad076e009c0fc876b10261d9c834800f17be0f248024bdfa13a303c7f5840f073d2ac607280a88d5b009c2b181f90ed6204c3b7873b0e621d2c3b387d308d21174231854d0a96004400783ed07d60edc35680e518ee146425781012046349c80e8feb097e0e8420b847d0916112c0dd85450a5e2f7c09182b315612f7e0bd8bdf0a151ab62a6801107d60fb4080846908ba118c013800f07921ab463b8123030a3e3a63bc54b029a2ac628c90231a4e40747f58f65097a0e8420a848918ed1ab608f812100de001404f45438a9a152c8218ec71cde386c55885428b2302140514543801e450c3b687a10ede1d2c3b387d30ee6078c080802700220de46428edb009e041c3908083010a01fc785900b07da12bc356824b041e150c2c8844b1fee11f41d046ad9ac235740138011046e0c347d08185068a048c1a581c9028e053435681a10f5a0db2642c00f043e092c12b90e31e15041e1bc810701021c82630cc610e2e1bfa63bc67f0dfd31ae281816d0a15319e0b684d298c319942564c5b881e0f52607c085181d31264168d82986305ec2844c0f8b4a0f52416c2bd210e0614416874b20f930262c691fe97270ae46eb4ab185723e8232cc6590d9d2abe3389210954f02142d2905d07a91e7e846834b0f3e1daa552c033005a35b24e8c23302e60c9a104c109054209f4104908c8eb700dc18780ff045e1e0c3eb87910ece09f429e908c8b6b15dc01d81f8863300ec2bb8384862f0cec32442758aee00ec84642098f1a1d9a0b2c1c30eb5) (ReplayFast.packedGroup 6 0x3ddc1e08dd293ef2cec1a189f6a70f3e547b983c31b9d4e162dc8236a70738047de83c320314e062c9839aa6ff034409f8062a6f7152c9bd4b0d967627dc19d8b0ca237194488d535da6c64d724f7c331067a0cfc4f7537d92fe06fc4fa537b8a9a18229bcc5b707d54dde476842511cd4dd602d839ea62706b41775307878635d28c8c5df26251f7e0af81a08f9726dc3dec11b147d12061439306879b0e4c09a84a723221f2c3de87df079a119c2405343803a0e7a7d6cfad26854dce8488504a6e3155c2ad8608a6df0694248479d8f3a0d2a9b6c2ef05da04fc10f536b8dde1bd4145936985e606b4197514d82d609fc195480b83da07c417647e78a26453434787e710154b3630192cca6cf0a1c195536589fa454a0a0c491091a05041cf536387020df4246536183e20e0431c8560a6bf0a0c1774e7f855639fa9aed05709254d6e145863a8ea7124c3a9848ca6b344342695357a0323ef41d48fe2a6ab134c0d68494a6a7047c4e147e394f2047c51d4139819e04e43f150dda1ba48ca3f1c3930cbe1f8a9a8cf611ea20ea47a252e3820232a27d6d2e31fba0ebc7d647258e4a029a9a7c27f211d4d3678183c31dd94d2e0a182f2a3b307748ec5349a6964d244f0534b8232046c5725349823e286296fc3070d053a060e581c711d9365e96f8e811d8d35fe6bf8d96a68f35c472d83c31c854d1602b841c9d030aac15f8e80a34b0e9475051558e0a138c29347e3a34a104a3f0d2e11d691f36273834101511d4e09e8454890704cc1c9865f09061f843f187cd0ea645540ce81549df73bec1d48eeca6874b8c7e252e1a5ca3a6a8a0c13322814406384852a8a471c242914e7ba5c239ea825d10120954d066c58e9b07863ad241bc83700dd2ca62138b28a32f1c1c8cb533f821e06ea99ec70908624c2a99dc17702de115299cc14305e14cde2558688a66b0ef470c4d339a661d9a999ce07204a0edc7f4533191fe10a456e521f8952487a997c3b51fcd102e3ff87cf0a4614ac26a819d08154cb60e1834110614cae3f387a68c7f18fc3b25329806647ec65e5327806600048fdd25d03f11d660af875923f535fe0f98d7f054e36ba841d08307ad4c9601b81f88cb31bbc3738658a6470afc23d8c0aa28f1c148a3532189a6141a98fc96114e60bec52b51978392465a755c3ff071539ee75582ab1cf54c7682282f29d3f258454a84a5153d1b3627a86cc9b1f363c74f83c70772361274fce9b0782362a6c7cd8f1d620ef474f531b80c2087a595cb2b084a2cda98ccd8f07923b026cbcd7f1b2d4c5e59780a91701412e709904b1bc14c5602f848b07414c4e37786e709f61b32988c011003201da987c67d0b0502960e484a9084a0292986c05500a60bca985c4a922811dd63ba820ea6130744052512f87364b6a3d8c393090502a689790b30f61029638687610f610006054800101494c1e0b5832aa60b074c0c9530380ae0e7a980c62125ff03fc13e52fd8312272a97dc12925bb00240535187886a461a4d6c46913592f862b88be08413189c104475b85461d6a852c1cb214946660e39198a13b15c484e4d238106348a843c2bd210d32e60198cb8905b15b44164ab180522ac25d1c565174547e621691f8a3a7071c8e9475d8e161d728a3c339228d4b6696e92d8a407073c90152f9806607e28f5c03723d5323e2318c8e8d170d6c3454d5d8062357297bc0350709489e2b7906ea44b159484e5155884e45528c4c1cf2311453626f914c954b00ec55251db8676489a8d8c699244945860eb9160a2ff070c8bf51a183ae476a8b9c1c5236143e627a9172913b13dc8d0486b86ea43e2410c1e710411ec638687b090cb219497b889d066621aa97bc3350682218a432c897114a0cec4324e99875e0eec74c52f58aee11dc559527988d249e28fac0830b4e08b2876c4b707d92f7e1bb808517be1c827f6c67123e937b627390ec96e308c4848493192620f241d78dec92633fb41d88e0c9247017c1ce492192462484214843516e124864918921084e24c2979c5b707dd248e2198431084a248a978c593073d4bbe02d81ba922b245448c842916812456219842512294bb697684330862246a976c919086a2d6a975c2b9054639fa96dd2eb25da4b741db92daa5db4bac96c8ddd075e3792975d2ed25ba4bac96d52eda5b23762975d2dd07923e92974c30504394b9e75a83b11d514b6e96d8fc0a5bb0ef496e52e587520eec75352e3a5c60ea41d29026a5c73fdc1dd8feaa5c30a9c15f8f20a5bf0a9c15f8f32a5bb0f0c1d58fe6a5b70f241d88fa8a5b34b6470283a91bd54b661dd83a51be14b5e3198292a5ab147406a81baa5a707b41be859b21814b463f687d4a59f16fc04b850109f20fb28c3c5f101961eb43d587450f9e207c8c380eaa59b17fc2b051f389de0f6c8f985350346069c26892cb8dde1dea901c0c9086e480c875483b8e1a20ea963c0cb085e17c420952c1812a12fc1f652bf8e1e1a0295cc1d521794ad640187af228944562c09114a4f300dc15f89ac84f7188413d4c8f8202323a939c2c3052132a601b8ca8a4af2a0c549842b152947ae159908ca1c315fc92b4d89807a47aa68dc4b11b12346a400c1e3100243844105257858e080a4adc02d197512664af895b09322562929c03f00ed4946163923ca473109454551eb80aa)) (q (ReplayFast.packedGroup 6 0x324e2bf865a9923324c64881ba8ec31c2c0e884310ec1477e33186610ac1474e0e682fb23be474a9d1c5d72745516638d8309257144ce38b91330cc2193434154578be210bc309515f839a457a839c59120e6303a8afd15f01d547f60e391fc8ea31d449e154558e12073c21b852aa8a7193495f54518cca124aa27c5730fd2188489b544d8b660fbaa25c39b270251262cb86fea88f152c101533183da098a47cd331086a109c47c54458a96418202dc05b07392c2619c833f1611510e0e6836aa8830734385918706d541d601b908d20ea048aa1dd43b083550fe316844ea06b40d47ee53438ab24d0aa1ec07500a2015c210543b8742016c3bd54398bd61b52a1bc1af016e4c12a1ac5bb07cd50ce37786e30c354c760a18fed20f24c6c98e50c986c209c23c4d0c923821f3c3c4412b8e3241b2092c12b00060492a18c1e3009e310e62181f4a85f0cd44dd542d98d64c14285542b8af60ff42f6541b86fa506aa14c9bd14ea0cec52d542789b22a429cbc335144927ae4f5939696771c243828b3aa84b2a6c55084e1138d508e7a283bf1ec14d469a88f431e960e947aa52798aea49e295bc02b256d421e2b69086905b00c4416540b8466502a9f0c57727c14d7e335935ea84300b40fd541f8ae24be2240c69d09014ce63389338a637166c98d4bdf80522f7a3c9c1e90f254ef628091c6827304e49de541d830a4c9aa0dc5930ac149d60199274827309bc09c53f38026006c03b41398dde1b9c09c93f2a8334e141245401937e29741998a68a7ef16dc1f34fe79fce3e941d98fc09fcf0efc1d38fe6a69b005400e80769ee73e541dd8f72a24f449c6058fd099af0e9c1df83b91fcd2aae7588e571dfe4f1480c4979a78a3c1a09cc1390dea4d3227fc471108d04e632a826b0b5e335c988897923361bbc37386d109e20fb427f8267092e170417a85ef060a12aca0093d514fe26fc9fb8aab14d629bc09c8a4ca803180c619938c92f317ac13586ef0dce1b4426a84970b820bd42f79419283625e459194011641506e50a8b5b104a07244c654198dde1b9c36884d5092e4f2450a8a7ca82f0e941dd8f7ea483490432554158af60e321b3c1550ea20d9aa09c593082a4c0aa08c0551e9d503e275940d8fda1ed2722c4691c8940d62339034a81705cc19640a1830e04a400480a0a81324c47f0d0111fc20edc6ff4cd784de335aa02c73d103217329fbc1c31049335e66b93f7280e1bbc373940527e5501e0ed90d8a80b16bc9fb82670c12164c8cd85e728070e2496d45218e12148429154018396452a9ffc5950439452e384914b0c254ff60c292a4a7f7091436753f994960ccc4dc4825904a4f0a9fbd3bd27ee1b9c37793f2a7ef17ac17a826b0dde1b9c37a8655257e1b4424b84d527e229f29fac49b15314fce32a86cea7e328545345049a09229fa9f7c95514d20bec52750ff94d220ec53e50e7a1ce43fc8fa53899eba36f41e48f68a70f4e249c340d381a603e29f6c82522c54fae6b483c31c5d4fa62138431151120964129144a147022485153e796962d242158b3ca7cb15cc76350d3a1a629ea66bc6550dde1b9c66b53e38d9e4a3c36953e18ade15a47624f678ad615c42bb8fda9e9f165410f4f479e8e11ec2338f669e8f3d3c2348f46a7bf4f7c23d84671c214f7e6f484691bbd2c9e596842b164d4f7630f86489d3b3a742348ea4a7b7299419989c8a7b3109c54453d7915210c445553d594fe109c53b53c19e8a36e41e18f60a69b195495f4da1a69a36746d083bb1b3d4d369a683c927814f4e9e793d19ba6371c1dd8dcaa79f40fc1e483c31edd40fe7bb83bd1f15385681f901b07923852978c5710aca3b0285fc415217d446e0f8911a82834bc40a0801b08a94f3630f8642822718e40895275810649d29e5c5712119472e2bb93288147169c04191cb01454ece2328c0aa6fb4ecc9be53c9964610c459051578e16455c8b2538b89b62d1a7a1d35107760ebc7a1537da7164df29e3d20d08a1050637a859302824e02595c1c910b52ca6595843116514f162b59328a7871c2c1b651458e16184a582cb0505f626ba3b0c76122894f061de8ef4a2a31c248a853bf83a21c3429590b322b94ef637386f52777195434153b98caa1a129dbc3db083918463858611104a458a6bac3c91ae94ed60d281b501f14ece9c581c9038625124f5d3b3066a0d044f553b396360ccc51153b18176101a9d7c231241112ce347815f09c212ca9d6c54f0525244e4668912960f0ce458353ab92260d0c47b4907a08a2aba466c8cd119e0cec48353a9866e0ce44fc48cd866a0d0446653a78b5e17b2786cf0d054e3a129d2c1d10a554e8e2f38560a2371bec01246598dde446c2f086592249044e0898454a7431bbc37a931384fe4c4c195539f807a01ca9ced39d067e0d04465539d91b20cf4480539b8dde1b9c36750a18b4a4282011c0150046030a9ccce01029a3d729aac6ef0dea4d5299fc431084e265a86ec4e721b9194613f89d08507194414182ca8df71bf437d810b267d4e5e4fa8b0b06762ce29cacf2b05423ae2170c13305c14e4e2c983a2a7231bbc373867d0d9d4e3e3178290a71b035420e4fe38dde0cac9c24def9fc64e341e483af1bdd4e3670983b11fe13f8e7008fe3076e40629c5c1d1038a072c49e5389a7120efc1e58dc6a713) (ReplayFast.packedGroup 6 0x2ede23c8d5097131c5c2ef861a925b1444289850f170e24b45c491e7183124b6288850f0a262e1c802843512592d4e28885130a1e2d4c5db8c17170e13f460ccb77143a046c4d24c178a2a144c28784ef07b62da25dbcb530a22144c60a8bb7169d30562898c058a1e2d425dbcb5316ab13cc2898b4513fe046c4c44b5396aa2d4c5db810d07e233625f7c771283d2eee37a841509292ede5aa87d10a22143c255847b16f52d562558b54973b0ef45e94b558fa204345ce84b716aa119469a4b558fa22e745aa84b70a2a143c1fb84ef09ea0f6c5b28b7308ca34ec3588caa973b1f4428a850f173a0fc41fb84ef09ea0f6c66f8c0516e52e763e8810d096e2e745d0c4691a692e762558b558a1e2d225a9c4ab0a22143c5ab4815890a12dc876855b089d150e12b931a821b150c5db87d1021a0eec1e48bb1102a154460a484384ce4c6a40ac3bb0c1e32743b588131941150e2a1810d0fa2159c001838d20fe0e2483083f1004e01145ce83c917762e844208c9c8a87150c40a8003071a306240ac7d108f21f44086860f0d5e2ffc3f788148a872edc2a187d1021a0eec30785c10ace144c2878cd509d61abc6678843090a33141e48bb1282611e46128b5516a22d4c389861a976f0eec00183af079232fc1c68bb68a870f141dd8cd10006307a086cbef021a0eec66f410d848e305c5f787d10a860eec1e48bb1075e32fc0868469199d150e5f78543182e1f441dd8bed198a2e8c3e1872708860f246678bb1021a1fb61d78cbe8a870eec3e8854317de305c6108bed075e32fc3f68c2b87922ec23f6c3f719aa14442878c25199e110c3ea87ed28fd30962888513090a438c1ed8b7698430fdc1dd847919a9305e5f783c5077633425f7c54317de10041fe83f3182d307e1e4838d1791305e0018c17071a1f4423c8c1987922f3a60bc003071a305c5cec3c91739305e1c68c1717460f245dd4c17871a1f0c3f783c9179e3046288850f28fd2fbe001838d07922f625d4c7190a612dfe2d985608fe30aec60547eb80661fd21ecc5150a2202242d683d88b031c4c911454380061f441dd83af07920f141c48cdf197e2ec46688245182a043466784690a85043602b8b95187a12142ab90e3089e44340b88013021a01cc25681db25a9154601f8c068a87110c3e988270c3e159c67c40038fa2343c2bd80031ab60ebc1e48cf717b20f7e02b804100ed000e2a585110a1e000c2a18d45078e0eb45e98cf3260616041ef83f107b63544357846b16fe15445bd45819a8a0f1c8f08bd28aa31c4c29845438006153c2a885811a6a150c1c54581871647840098bd3221a0ec42428cf28aa316040018c2b07be0fc46a88c9d0ede1fc423c8bfe87bf342c2d28cb507a1000e2c08563075e0f241e2860f07be15440018d951831000e30f85110a260f4442187c70f861ac43b887270886112c3208003279630422a8c5810a9615443f58ba907a241a4408909c97532eec6828c3d19cd210e2d283d10f8a171a3f5cd0128f60f4221cc3d10fd62ffa1efc3c507920ebc2a5942107be10e41c591e1001e2edc5e48c1f178910e62a585810aa2153c1c383f1087115465d08c17184a30f461044398c1e210c5f783db087218845d48c331a8615425d4cbc502262ea25f7c39b26062f242428bc490872fbc67786af057e336a21cc439179231945e244398c1e015c61985510872203415f88429a871abc30785cd103234c63b88c9c8aa334c42428d4287bf183c1e483af0aa615442a585110a26187c2a184eb07160fc45e78cef00ae4c0c21c83df0e4e4b44012542187ea46729bac6650d014b4607d844aa24301048db5093882e4dd2837c81120dd32d6834881121ca32d2650d093194135965538641228535862d3916e9a1f343c3e84d57857e50826a6c51316893196242844e974714542888ba297fb2ff41208c6497ff14442878bfe88871444289861f0885343e2a585110a26343c1de83bb07720e945e98d4519e630cc2428d3508ca187c22187271a7f1edc8404d0f99b20ebc65f83c917620f14668854b18661214667856300ae494c60a84690c3e144428984430fa6209c67cc2bf0c8d13ae28885130c3e118427592d1088513ae288850f0d5e11842754ce380ae4ab2602c6b119412f7600d910c9057144428984650c3e2f744154bff8d5e13aa5eed12108850f4628a85110b4a0f425d1c08507a51f463e88ce3077635823e8cbdd0082262c6b287d1180a51e46a690610a9635841d7860f19f2015c61984851a7e2e8c393843897471114231838b07fe355a3e8c0411316359428a85110a2641841c58d610a960ebc1e2860f19f2353402b8c33090a34fc08084390e4e111422584630a8a355c5d183f110222ffc68744398a2a143c3e884392903038c03a547f830e13b2222c5110a260404222547d87a61fae83487eaa8f741a44089224a8f30f146b054778e3245a2a3ac71d0a6151ce38e907a97bb2f741e48d6082c31f5c043822f02c21c82a38c501287151be2d283d6a8db1c2429445c98d6215b42e4546ba2b6152c8c254698c9a194c966546786ba199c37f518d8baa4632643c097190d51860309460a8cb19943414e79857e39e2a31c8dd00da2532a30c59b073d124e33684929cf30aac73c545f8c660a3a925c5752495517631a86310dfd516e31586290dfd)))) (q (q (q (ReplayFast.packedGroup 6 0xdf41ca80030a1e22a434d85790c364bb21bfc4950986106a0b8c0bf07b6106c1ca837d00e606bc87c81b90a1a000ca2d80dd01aa06d40d3850f0cca42bc37f869f0fda05c424884b9080a4e7c50b4171872a0df43f691f307b6121433e88af09ee305c2b08579080e4e7c9e990bd13d502fe03981b500061bd430185ff083212541c0862d0fda18a2039c8ab08961f5403980030a1a143c48f8485091202fc3bd83db1152213c0b88b9519b2516c2ac861b19be183c5ad41718a1a0eec69a8b9908be1bfc25e8d50817f112c37780731156247c242841509a605c40ba81a3115e319c2fd85ff072e0df43ea80030a1e24b460b80bf0fda193c1bf9349135d02fe1be8025000619f428783d3017e101c2bc90bd283618bc1bf908f160a2cda54dc3bb185524b645494690a15247e001841d07b6213c31448ab895601ca427c57d07111fb62be9061002a1582225c44b00e51f563018395084118a660f83bb0fd9112e288850f09562a6a1e9cc970776322a1bfc0030c5a18bc30e837f0c1e0eec1e483d30faa31bc314844a8fab18b42a7923b07120ff45e28463179d112e2888513198a333c5f681090896418c5d146298a22144c11d89a9198a333c62a81090896418c1ec43d399be48ec5ec437f8a22144c6858c811a6a042422587d50f820f441ec8ba317fa356a039c0030a2a1444289850f00e60dfc37a86070c521874317862d123e124420a81ad034a41b44d584a71a0a34b463d810908961f543e083d907a6317c03e8fe28c531bd42ff80030ea62cfc2be9061002a506a1bfc0030a1a1dec2108537072a2cfc1bf857d20c20e2400a86d88ab30dfc2bc8b7e80e722ac3bd83db16ca0e240394537a8b618b429b407388420e5c1ca877b07c60f6c1bf80030a1a143c49680730ac2156429bc629036e1242039c50f002a213c454853700e6285a496c37f0c5a12dc2b08531115122ae5b28003125a18b437a93630bfe180c455856096cb000c2be8b3f967e33441e28cd8967f0eec1dc8d44925b1bd4496891e915717ec377850f109e143c8f9889d182d213e45488ab244610d442745598d361bfc3bd866907c6158205ac5570ab20e5405a47d1a3e63532249c171004904360d68868816b4b3420d842107c606d4249856080071f4405a810d1a8a0f1c0868003071a2f4a50bca1719a20ef45e44a17878e0ee45d84933835a06d496584d2925b1bbc20a922d0921105e0d7841709a5247e247848d036a1bd421048b783a6436245ac12b0cca4dba1b4d1a706d121a633284908fa302d408687d090b714542888b3e90a31c6491147d19a8a0ee466c46dd8dce1a0236cc3dd0ac102d628a85110a26143c48f892d016a2e1c5b786d9090a106c9c685fb125e10d45c646d98db204345d087d0889b06d424a40b58dba24b448f80030a26143c22680b50702214442d8b8b116e309242dc6dd123e24b422680b510a217ec1c0800310b6285c27a8c1527ae309242dc92d016a1b6408687d10a26143c2428b5109ea2eda428c5130a1e1dec20d81af090a2e2c87c8b50816b113436e892d123e000c287885116da0df405a877b16fa06bc45b869709a502d648f86ef09a6319c36e892d089a21445b68397115e1b6408680030fa2143c42d843510d213d449988b7016921a62fd86d9125a143c2858a0325da04e40908ad290b7247c36e85fb125a1134457850f171e13d45ad4851915e144c2878b8b09ea2d42226c92d095a247c2268003125a1b6436e8b650a1e2db41be885116fa216c454811b09ee21a2428c003125a1b6436e87d1021a247c5b2844d16da1bbc63388b50d4e142c26983970a1e10d442880b5182f21a408d885a816b05c40ba81a306fa009405a90d9071a11ec66c48b58bf6143c510811b135d214628788d502362312226c003123e24b436e850f070212b4242844d08364e342fd92cd10a210d445a4b65915e285c24284ac942f106c20e86ef23d922be26584cd0dde47c236ec92d021a1f4461085150a1e24b436c89970dba13dc08d8a0e915b21048a146dd8a1e24b428a8b408db324b428a850f16ca24b4289850f16f21b7436c892d123e000c28788ad115e2e0c5be8697259a113426584f516911b7649685110a1e2dea36cc92d0a22143c5bd892d0a2a143c5b28003123e24b460b850f0db2106c1be88ad16f91b662fd86ef0dea000c48f892d182e1b7436c850f115a22bc5c092cd086a11345a4892726aa132c63384d30c7603541cb84d5142e068c0ba817704e6446c58b91db016a0cec3cc90d910720e3435e85c1080d309622692cc982f24b4289850f16f124b628a8513095624b460b8b6123e62d1260bc10d0fa2305c2978bb6982f24b438c84ab0a2614d4277898909561c6449691610a6a13bc4ffc11b0a2627fa496c4ab0a22144c5bb89a5169e24b427e8a1d823628725bec41b0ef612141ca81af0d36134a5b6d35508352dae492843516f91a6e34d869f0ac12d4e2fd877a923f2dac2558b53021a354448f87d10a1e11e45a44b6b923e35345a9810d176e1f425b4c6970da1247e5a9810d1aa2144c2878515182e0f6c6128b6916a61c648028b6122c2247c505843509d22dac5b691911711309660b83db16a604343e884ab184314542878bb716c9307e67983a519b1306606a8420982f2d4c496810d0fa2144428784ab16f6) (ReplayFast.packedGroup 6 0x82e2d3856f06ea09440f287b30fae1d941218bf9010647d410580350e41285e2d3856f07060dd412881e525022b246958035010621ac080861f0f661c843eb8765041647d2508c2bf1815283623284751a5612dc6a04a0b8f5a1f3c21785f10196467c065842f0f5a1eac3a2881f01d2515c04d85c1081127fe28d91c293f718cc14a47558c3e0404938419d84ba087a076c10119720ae429e8d9081cf039c0ce80ec86ab0d540998754935706b419549a78e0e057c2708164934b1a749b349958a96155c32d49938e364ae2225c71b0895262628086d484f318841878278930b0c1c497c6670d1114ae254852a8c2b17cc3849455086e1852496c4b9089d15662b88558924f180c619492582262aba48fc56b03ed22ce2d983ec91633ddc7b783af1ed922be0f781eb049122b6202944d081922ae0f98e79054e3c7a404c73b00011aae2b785690ae6410a312c56927c9188e019908d24ba027a2acc03311590d8e2ae85530bd90b6e0f793308503075c095424f9fda4c6c99c42078cce0bba0b3c28105d5041e0b381928207327c1b182970206304c0838c53047a08ec66e8beb2286330c0c1c76f0e7622a2083c363052e040c609825106b60d74083830f18da49fc5648ccd198600cc1bc818319c218bc14a81850202004c00d81f528621dbc5d7873b2902027a0c1c103020e0c3c6368ac9182600cc1ae835b24fe33340c187f4820f040c609835b06ba1564636927f1592333401981072576188c67081838ede1d2c6ae410786ba0d6c2ac8c6d24fe33341bc810318262b240198cc306c60a5c12881e5172a0d3c64481f50ece1dbc3b687d70e761e84114822f049e09342d58625040e0b6c16c800d020e03ec14a862f19c2216c0c181a110120d94355834690b70d2c04f83450d560734845462586b60d7452545598ab2040c60986230066022a311c363052e040c6099291211915663b385590fae040c881808a8ab31d9c3c68363052e151497f436386c6040c609928306c609441ae924319120b5c51a43638206304c1ad835d18da33c493f8ac9051e3334019861d08d21562081c85b18da22ac5ca825106b60d3c1ae83591162322416b824317d6091411c88af193e33746298af5053249841b18365049e09343c1879104ee09e408281030c4a188c84548b190b631b407f88b1052e0b1c67086211165245e1ad89ba9167216c63682450472090c4578cdd18a6382c5f548b190b631b41ad81a90362090c4578c9f03262fac151818513a522ae455885b18da22be11c9299193d216e564824519ba216c64f48ab86b60d7c51448a980620614053489d8ae22ed4a0f485b86b60d7493f92c5199a20b467047d183920734462477593fa2d342738b488ebf472493246d983ce020c39046298aea20bc9ee4559857e492a29cc10108d2112630f84488a6f15ec93e40c387ea010c06145338a6614ec29c8775045914ce0fc85130ece15043eb822c8a2734cc0fc4493a8aa42cc9e1444d89be47ba20bc0c90ebd0dfe1af86050dfd02d60e980b7032d000e05a84170956000a039c4351421000e05a800300e614542898b610e3245a44c9811b1415000e20b80b500e6000c42784ab0c52438c1bf4417816a01cc28a8511082e11345b1849309fa283408d8994892701cc42d444d975202d220bc51500e602d409587190a6213bc20b898502362cf220bc0b503ae01cc28a89fa82eb05d424943e38e2e496a1c0d40d09d902d603985150a1e2a22039c41716ca105c03986e50a6e4d8c226853307021b9c05a85590db24f5c2b083e30ef6035497646d98e2e01ca2acc073089a14cc37386e30a1e0f6c44e877b0e2e03542ac8b81086a249a2acc50f089a1b6408d85588db3288421a88d48ab326bc21a88c48a6f113429980730dc6144c2878537113a287c5bc811b134d14de289844d180914ce039871900e614cc1c086e70006144428788b3116219e438b8b8d16ca10d45ab892f01aa1f5436c877a8a671444289850f0e322e1a267c1db0a650e0603987190701117e1f8884e87030e04001862d0a9e01cc37386e50a22144c2878b87082e12440da89ab0ef6117c288850f16f6129c6968bc9071a119c668445f8a22143c032806d142e24bc82393b4882f01cc33c80028703113403986e30dce000c316841707b60e0426781ad0dca144c2878b510cf21242226c71900e50e0603980030dc61b9c316841707b60e042268c14882f106c20b877a889b47cc5aa838180e6000c31686e70dc61b941c084170ef60f6c33c845f00050e06226842080e7143c0398381152514362bc85ec88970c1c95c4381889612ac001838123e6117e4278b3e8703117c83681a501c601cc00185110a1a2dac2fd85370701117e03985110956488c49291f3122d112e03985110a262ddc03987d086070c0c3bb43d382ee1a8c19540bf907e1ebc1b54073817e01cc289850f153102fe05f91f307a601cc289898887a701cc8f9916113fd05c60d48534817f14440398513134a2d3c8b48a1c80e701cc0d381b901aa02fc0b880030a22143428788b3116224bc332843516ae2e342fd945b0dfe186c2bc85b10ac20e5431483f308350e0633280030922115400991ab0bf650f450b437f95362e7466c40bf80e6069c05f8171895641b205fc0bf00e605c433280d5037206d428686ff06fe)) (q (ReplayFast.packedGroup 6 0x2d562158b549717073c85a4b8784fe0b2222ec45d1f9104263138108970b1c1c8af4b81878a3ea23cdc68f0e0e1aea3c7c79b23b506ce0d986fe84fb199c176410982120c3c13e878f21e92dfe0b58326874b4d5c1d283bb1fe127be0f18033010a46ca188c577062109e613c89ee96fb00b42b88bb503f126ae13f82ed05d61bb44d54b7b8e1e4ee25bcc46720592dde37686ce89ff125c27f4b6f81922db60e780e896d7073c21b914a869f10ac8a542e9857e0d3a110c2e904412d960e7915096c707541b94b6186121dda5aac5f122a12d3e8158fcf08ca40f2211c0df08452cfe13f8206889f18d42274aa9955229f213cc34104f127be13c89ef24d12cde2748a02963b0c149a74b0d961a0aec1a74b0d85460af47414af58dfe130c2d44abf8d921b0c37f4ab787ee1dea554c9bf0f9a2a0254dcfbd08f6407254cc467202928d619a923294531c3c50fc4ad0d1128762cb86651865285e2128aee8eb339e43ac42f985fa0be45264a118b5e16c437f4a0d89c62a024f6c7cd1191279e2bc862d8c5a196a4f2c5e90bb215824b8d349128e04844b849d594322cbc5c087cd1709274e80e8ffd1d62200477f49858cce245e3878688920f12dc28348ab8cae160a44acb0d112a27b41a08b1c912b0ccc9cb48678c5a115242dc6f50dce1a22417cf6727c23a8c2b28ea0901f19343298560900f1c6c4c247e38fc625523fac71309f614c23f8c30f100e08ba3efc6cb0a191f3e21689988f8b17ec9c947ab9db60e2a3bec7190956488a3adc67126951d664558ea48d4312dc0894643a546497a11ac2350d420cba2d5c5bb097a0fb22d4d45d08a91046316838f896e11521a7c2a705723c5a16fc0cb03860d4428a93c324221eb43ef87ab103e1eb43e787450e160734a2b85f10196159420880e90b4a02742e787c528dd0b7617d8824855313843ac420b920e423a0c0c54d0ab6196a082ccad020a040c0d481b103020aa4105818503122fe49478d408553065494781928417082c4db818105720a8c61192c518f109e64ea89ef2752279a0c0c20b06b60d741af8d4b057a0aa461180370aea0b7c84687670eda1dc440682791a921ac48438abf112a2adc5548d2b250231e407f8621061e060213ccd4b057a0b7c16e827885bf041408186f30dd61b44367857b20fe1bcc37586cf0da21a9c1548c231a960af4105810502060d6c0d481b117f2064c0c289d324f234ac9408c79251a0c3c62e42a99a961bcc37593fb057a090c13cc20b06b606a40d8835924b22fe2126c0c1032d06060c08c5c841732b41058d41049a31e49408d2b0de61bac0d481b10312118c0ca827918464b146a586d11a7909e61268c79250234ac1058d4108c632b40c48101052e00dc09482418e921db4917420b995a09046a5824d18f24a0469582970dd61be41548d490d62082c30f846904f10aa615482dd820a26a408142a98482352c1268c79250234ac37586f917f200c46ae87490eda1fd4105c20b184509061268c79052e0414081835b06ba4a3c2be862f258a2fe414a8c230026203c1c78d490482340a13cc575006e20bc324424d849a308c1218cad035206c45fc8193030a09e41268c23048a352c65686f30dd6352436786b1139509e66568bf9030a06a40d88193049a308c12881b706b606e41ae8359058e324416b93f913c909366568273020a040c0f9824d18ba09e41688037251e2fe404182a90a761d6a13ccd41035232b41268c5d061e06c40ca8189122d0936126803304762fe2126c35f06b6498c681823d1a92169465682970ae24a6c8468d410ede1dac39d8813049a43946a5424d820a040c9478bf9010a22a2120c5591a29082e1608684820b082c6a48245020a308c3be8c79007615dc1058d49195a09e4120824d05530a8484687670f1a1f5c041830f045e082487a85451a56340c13e862d096e03ec22a42798706022a120cd4118461df463c82a125e90416611877d18f200ec2bb8d4b055218841208cad0fea1db440681050d4e190a082c77d18f20aa4605820b1a920414126c23d18b904162bb803b0fea1dbc3dc83fb1a821db43d0873b0ece1e343eb877d18f21884154820b1a922e5c128834f01060c3c13c9103220a43d413e82dd05be16a42d5824d1a06041442d83f7141a30c21fdc47525ed09066118bf9195a082c6a4824118ba1df463c8621055200ec2bb87f5061e1d9c3b682090fae203469590f51a0616cc1fd8867141a4a146a0477d8efa352c15f92811a561df49d98d4a8efb4a046958383159215dc31e929508ce32e4656420b86b60d741058d4b0efa31e496292810c5e308c695828f08ce30ba3bec77d142e1df404d838303e6022a3becbf9006a1df462e87f1030a32b23f8d2a519591df63be803500762fe411f8c228efb32b41af835b24c6340c1c180ff05461df404d823f01151df62b7837504a207945fc8085030a029c399873b0e421dbc024804f211a2f1c9298c22841711ec2b7837506b60d7c1058c5d24c6340c3be8bf9006a21ac04287b30f6e20343f882bd19591fc62d28251041a31e49408cc91a5508363c681e50c4203fc3b28721041a09ea3bec23f195a1fc4611420b8efa082c695477d8efa28445fc477da50231e43be830f195928465088a178486308a105ca111846285c63c86210212082c435824317f1) (ReplayFast.packedGroup 6 0x5343aa44478202119c223448da1220a5209ec48d027a123a4f2c73324c91a163328684934f0324334415f89c2057a493c4fb08111c7e38f916880bf017c977441f81aa501c20f8927083924b674b82ab1ced22d606e8024914f067c0aa40b181624c1242ac0bd015a21520afc15f21e64cac99648a5a6361b5ca304669886e073c86a448d891a3fb4334829091471a5c36746478ae64b2432348a18dea1b9c341489f83c6310a407c5932891005e00b880e9137005c4f24899802e4e8a3f6c0170fd91a6e00b869a82eb005c0ba4107802e041a44bc0172265224e00b91de9123005c8c9488f802e51a2446c0172319196600b86589113005c8ea4885802e4b32440c0172435180600b860090f7005c8c54875802e4492438c01721bd212600b884890df005c8664865802e4302431c01720d5217e00b905490ab005c82b4025802e00922b0c0170ac1213631a84b908ad20f642286af0e721cf440688190c92151441e4839a11a497465e47d18e2247723c9d2e71b25190632084e30d7511ae07f86210f250d9e0e4836683df07bc20341b3836206ca197c1c5065d116e235845a84f30d8413c47b181aa2ada295c1cb0a55124e0e884928f1715ac949475d860a2cfa3abc63512590fee2b983fa8c4b15dc31247418ad647aa061c1d10fa1023604680c282cf04ec0b3472b895622d229bc3f30a6d1c3633094528d7b1c3459d40038006332a35cc003177d1ade0018d208c4f000c68e45f5800630722aec00317e9154e0018d2489f3000c67e44838006344a209c0031a510f360018cea85b7000c68b40d7802e092c16d80d6814300c4050436b8bea0f32197c70521b90c76250848286373a64970424d886646620f7c40d09ee0fba00ac87b03de104c00a422781aa1dea05ac4f9016907be42f8881023621520f0c713236905960018c5882c7000c63a40238636089c18e401d8006329a00ac01d065e008c16d81e110f6058c43a888f10e21adc383826f0eae1a4444685c10be600548bf81c30eba05943d287a70c22000c3cc83531036162435c856703dd0056447802310ea0054444824d03a246a20b2c4e102c907be1bb869123b646bc35c86210b5a1cac61b416390f60cbc01182db049609c43d8802310ca21d444788710c4e217a00ec74102c60dac00ac1db003a07ac2a9855d03de0054137885f016e09242f68beb00ee03e21b5c02305b6092c138885f0f6221ea0b1c32f06d6058c35bc88f066a21c2346c4a51429058e011886503e207ac2a9855d03de229444b88a30d220ce4382878b11221af412485c10d1a09bc2f6884b1142058c3f288390d6e18f4168484b82da13dc05a468d85b6092c346827086d70dac425478b85b6092c26a84d91142227c0b687b10f15212e01188748d7b030444f436b911e008c3a0870706d61e9c40d86bd049b0b6c125885f1112093443d81d30f6209c21b5c36b22ba2caa35ec7070e820cbc42586bd0d76217c0f581ef0b820924060863d03e207ac16888930c82229a425c02305b6092c34786911136218c0b688990f6213dc3c5d22b04e11d06447832f0e811d5e16d824b03d607bc95882488e83008c0bd886510e2008c31388748d1b178c44f462782ca13a44404165a2fe1e9c40d870702ba07ac0f78a35031a05922c7c8af07d50cbe197888e86c743d43eb906e865f07c40f7832702d6008c1b1832e8abf00d493242098c4e1e2c104436390ea0d0442f432f804607c40f7832702d60ca4346832f03d621d4442885f038613844d3818d2351008e135802280e303040ea91d0804709b4011888905b607ac0f7884d111a223c0e785f3086e01c4438836310be07541269203031a452a126c4d509b2221443d816d04990d8e34881eb03de0cec273815d1bda430c0c6c5c119e901c621b884b05b607c40f081ef16fe04dc8b9885e804701c4136888d109a157c38f81eb03de0d8c011885f031a09243a183fd27a506360e082db0192026c21a80e90e821d5c3a184d509de06340af888486c70d8c060887a844f089c2c7436383d607bc124916906c5157e5fc886f03e207ac2af402383d6154c2ae81ef0bda008c1244bf983e207ac18482c890db0c140f881ed04f90d3e0e8834e85b721b413382da976f07343858bb697db07349e14beb89fa413216dc2db10d922be27783ee85b70b6c9a18553002a418403892da8fbb1c6429a455f8abe2c32038c01d002a01c216dc0df0c0e0b6a3d8c0c10bc622ba36fc0c12341157e2af85530cb5104e2f580c1115d0cbe0bb832e87270e4c3e487dd08261b7c3d84bd3890a417a5bcc6730cf21bfa36ec6f50db9211e331859c89ff44b442384ff16f101d60208074876b412c5e983b507720e9c6f54bd9867e281a5e9c3b51bb20eb46ee43b5876a0f1c1e08fa488b711bc22d8fc88d4738e40c38f88865f07c40f786a3065d2f3e5e7833f067a286a5e7cae70682276a076c18501d92f2654989c314da1f3454b47378e161cda5e3cbc71b8e0edc7bb4bc787560ea46e94bc5a016064a5dbd18727852ec6036915e975f12542564ba18e16474a5c6c7170d010dee3868b8c802f005c1bd41d9955e12b200fc71b03b242f200bc01f002e01da1bec70f27750dee1bd837d25b52e7633382f08a4f1c142934b9989962e5e0d186e30a692e567218e5508ca397a5c6d2b52749))) (q (q (ReplayFast.packedGroup 6 0xee41df8d1e9e5f0ee4844466d8cda167278bc13506cd3c2e2bd927a95532aa45344efb8a0e22b276dc35b03753b2e388861b0dde4f8a41bc02d106d3b0e37586fd0c353aa69e08ea39d460f241de8f4a9beb1b946fa4ea39b660eec6e04ea187de12fc2064e999fd23f0c1d490249b0f0f246c34e97875e0ec46c94df3a6663a5c7fa83c91be53a5e1d783b11c31123e015848e9d0700540124e7f86ba1584335863326d939e65698a15158139ce5348a7d14ee42c45164e6595424efc53a4e2594fa4efc5344cd180be33440dd40a5926e26f44e380a51381252649d89489c471c443674ded983e18cc1684dd9969220ec58f4dc98cd60bba6cbd17b1f89365603688c89b23103427789409b0b19ac1794d7f91261a02111d1350d06199c11147e194221a9218dc31b0fc246947544145803205126adcc21221926869a489711341310e38d8c4298c3318410d4d518ad641d26a6c66b0dfd352e1828b2b0d05352674682ab1ce9351e02f839c9a8b1b7442d8b2b06150df6333830506f9237e45d82fb11bd350e17d8a58827b066c09e4d4188f6447a2d8c5b10d3a158269ec9ff0cda158263dcc7b1cfe3b0a69dd465095922fe0e588be9a6b005c4504d3388ce11ec73249078a16241c2034d2d88f611e47e74d2b88e211cc2368fd89a53203c1cf466f9b723d841db8f508cd719bc33585609a4b16ec37f4d2182ee06ea68ec6750cf61bfa68dce4f1c860ea472d4d198eb235fc1e18d96828b00840a24d178cee19fc37f4d15802a21946764d1387763cd2681cd031c71343e0818bad078632ca458c8b1282e3e2c1d48f7c9a1744dc0944d059df63c0a680cd051ba634046e54d059a0a3dfc1d88f8a9a0b340467c4d039f123e042a48f849a030ebc1e48dc899fb3cf46d883c91e71336e4498682978f2f1c66d8f6c99f30edc7be4cf79cd24c1c7234cf5a7d638d2482c90505f62442679cced0dda0df2678c69919d933be3338682844316641104ced8caa33ae38786ce99cf06bc0d3819499c31bb4371868299bf4d0466f8d8507923a8266fc3bb077a364a0c7c191031e06ea66ec1450375336e7bf83c31b91336615f8f4099ab0afc7c74cd3912621c2668c48b0739333e15b8e96999b417434385791125230e07a80ef037522f602893448c5b15f431648b99186333445e81211171333608d811f1195230e46188fb0232234a665cccb1c4a15947114ccb8ad615c47364cc5a20e32f2661ce211ce600c465e4cc18d36322265fccbf0edd115e00d8456995b10c465644cb8d36132a65fc0310e961cec97d4cb98216051265ac2b3056e3ae214dc29b03e92ab62f985f1155932b62128b009957061c2b89326994f497464f4ca1806647ec64fc0330b2123ae2d29082893b23b424e88ea992f04040c280311e160002648c31f0491322e3198290971f078c0f281e71ce208e47654add884e10945c74a0f884e283a50bcadd084e285a56ecadd08622b6a264c4c9191316ec1f744c7898e06ca640c6b50b992ece8068f231dfe3e1c0848ffc900b3adc75986b51d1d1f0634d84d08e8f0c9411b45498202061c0188bb30e8e04a2258c0850a3511262b685a506ee12c430f88050a921f04393844898f70afc1538f2e98f33ac41538f2282e705cc0b7802498eb4ddc2148433151131be04a83ec98db3f9c9ab4c67a122044a496c2e912592a2e5458431084e23b460c8a8895172a7c477842518322a2a632c0d704c5318602e80590375317e0d790cf209e17fc2104c5d88562312223c61f088d316607b81ba98ab4ce42294c53812606ea621c66725bd30c60ea913c84c309849c24c2f8ae207da0d5ca8709b22a3202fc1ab00bd203e0d5880e96f306ac5bc4c2b8356517a508c1ab14212bd60d58af48b5306ac2d44abf83562afa4fdc1ab13f50dfe0d5837e984b06ac9e34c2383564b5a610c1ab28b9307e0d5945a983b06aca254c178356519a345c1ab0d1530560d58c608c6706ac3194bf98356482a5e0c1ab2419266e0d5909e922b06ac8884871835621c2431c1ab10c51bfe0d586fe837706ac0dd4499893218c4549849f151d18c625293f48a2f1c642559374887b155c318918505e506ae28b843d077606aa21ec43d1a3206ac1df8517887a145c8bc46e98dc207f2311c1850c45147613789148a37450c01986e08a2f145c33e851c8a2f266c28b851b0dd212b4669451d9336334c28e81aa933748ec21e8bc10356266c68c4bc197f206ac1e28bc08def095c12446e98dd21bdc609c4970d1130162168a6a97fb0ddc850451d877e14725fcc3cb03552f2e101800f043d2ece83487d31a35191e3108646956715dc1598ab284130c3c104498f931e0fba4cdc3c9075e266c5e5451d9a8e146c28e8cd319820f2c8718bb2938b13644e24bf58066492a224d46f001211225f5c2bb03ee1db43b5880d10262efe324854521c92d66155944e967f15a401c83849337266c6764a0194022d5c5ae84dd1691280659f84e309ae2d6226dc4db16ba2d5c2708a0289b7136c50384d914012cfe5a684d9168d136e26d84e716b127f64fe84e5271527f650084d713f925d61c58389001e152c1cf493d89e2454a49dc97512760cd449e40a9866a02a259dc4a3094e2632595c6570c9e158251ad31b1fd91d56310856d0d62169c32488270fae1e343f8448f856e) (ReplayFast.packedGroup 6 0x4b0290ec54f0919486e9b886328f9f317421b87cea42f0bd45ce899c99af1dd466b442b9ea24c7c2159178a423469411b520f8cce0bcc18293ad22b5483637c86eb0d01482e53691b506f62a4a8fdc29326e2308a110c221230a504482986fea1bb042c86e51f18d361bfa7e6c54d046d35066a084791f9924be38c892ea3df0c2c38c91ed8cce1a028f3cb2d267a256263dcc7b12bd253e4a782f712a50cbe51b832f148931ee8f38936874f0e9c63d51e7929a25448a38962a3bf085442351dd94720dec522438fa1da156c1c744c7898e41ba76dc10f02163b6c14743ed8b6e0fb28eac70f0d0541062779004940b410450251d1a30a152c2ab89150d82196a692c65b26e2307a2dbc5b71a493f267e48c7a9237237452384371489246648d8918a3872a542188a92a38329fc2188a7ca36b2a4c54a843711d1266664492f3182d109699f8999084a26ba41ec4791079432e5718a15158516ee2db85bb1a2d331625b84509687169c662432f94920cbc4db491ba196246c2168b4295972b2c56a842b15a539f60e9913c96970a9415d8e7c96932d2458f8761169546ce8718c330c06089a8d7c1810a191c363868601143531764638c5d118146a634c8236a34f434c53e51a58b7a16e468e519f86ba199c50851998a964a228cbc5e719b5111e74a8fa11f223ddc64e87d9088d410623d8477208146563878cdaa3271c3c3684d4d86ba35328c8cf89030a39628a0c70d113143ce2f38a1a9aff1c3c6bf469fa6f20fac1f4869f1a39433e0c28e489a8704e49d34b3d82722afa59dcd4314e9191e23d8646863f0c7c94b829495f3199c4404af794ba29a419a8a8092fb2cec86784a916911f9625b943e8a471af429187f70fca2bdc8a0898321e625f257bcaf921e62bda18ec31d1679420e428890696b704e42ce8d14968304e42ce8870923324645a0842f16b529be0b59082814b29bc052811b12a54636594912b141d462e8988cec9983345c4238c191981461e37686e30d01241e483840ca2f7163c206517992ae294417d8a6aa297061c7ba5137866a298a827c951066a258a537d30914aa2a84827895e949b29bc539895314d60c7452642dd945a29a453f895505ba293a899c1d30332064c0d88abf0fc144b65308a6d066a2a5a831ca6d152e0d044e14a218ad64c9a507d217141e288250dc70f20c527a64f48a1b066a27ca894c1a903253d9e33d8f66a24b27245518a9f065e299288fc8850841130e37686ef0b3912e626184b90809446e13f82ea940b3f7423c8fd48f9b28145918b5b0f9a2d7a88bc4ef0a5a414c48a5111a6be226a883d079022628d23aac1a50325188e15c86228c8f0aac323448f88d2123a382c2a50ea91906382864085bb072416e4107802a041a696c4731a5910f631c843ca20b15c461650d98c5e12325acc47b16b1100e01a8402812f16fc04b469d8d3a4362755c0431d553ea63179272927b1c4c49e46378c6e3ea2881c4b707e215341f680210a9e115248ac20512292e4e15f8b9285bf10bc16f49ef86ee27ba16ec5f305b905860f38160869f17c41a740ed806e03b287cc671263922260f888889103202c4404fd3a11e08549b048af9a563f3c23c8fd28b1f22bc2034097812e163a65accb524613e3e7c7847b1edd3e9e7a2847b1ec93a86750840694474c347d3497b92f6288c19f834113bd37265388a4505fa257a177c2ef1016217a175cdc903da0baa7e6c46308ee3f3286fc019043d288e562834313e925ee5118b39067a2bc24b2cb31068627ca448c639267641123e4c80b1121149698485250ff61fdc3a787c9241e25948e0897a9a27344c79e50dd821e06ea86cc287065126764ce8958a1ab16448e4909aa19f2cec4c350cd926e26dc17e89bca1871c5c3414a6794ce430a6a1cd4312c5299ea1483410666299a861c9cb285e26f27fac285064d25be7fa832886d32b144b78af1157a072419a8368a183257c789ca931d23046c4e34a039406046c5a443698e0e0da25c1d2eb1d220a9c7894b1797062c5c19a8b2ca1631b544518504a1432a844e3834114e1427e5228aa10686271a84ecbcf1585422693189a5222d420e04982369a83447c6a09128940f147c503507f84f250a2837cbc10b51281e3ba84e309ca281a836d42d224541ae7018fbf0786407a73dc14d1c0534f669e86fe865f0cec19746fb8df60a323acc7110da50e9e73d83a70eb1418e4498d7f0d7e1bfa82bc6b11c111f860b687e0a0ab04cc8ca504f8266465a5c4c7111712177c37786d28fc306c40d9816b0fc1412e1918c228173074c05c80f89b9f373c7ca83c91f0d1ba601986e8a08f17dc2fc8b2b114140b6102821d122b094448a501d897a140a51aca350eb53fd6143828b06153fc61db8d8a9fcf076c07c454988c615227f1d21d13853f2622984fe9ecf19d47b34fa98646043c14a4c8b865a05bc64583289f4f0d7442f80250376043c1794f7f943a1a0a7bec2d1227a0a527b6c0b91607402c914499f942a267c5814cdda37a07ea4cfccdd142a04cc4cf40a994c22a4c53680a9152d3d9e5088b2a9ea3257c53882fb14a9337650a8367133d335e5a48b1f21a628525abc99b19b927f627284e31395137e4fe8b571692137c5014c6d94fa2e064df84e514f10e966368b81074a3e9c1d78fd09703335c1d68b809e83)) (q (ReplayFast.packedGroup 6 0x4fcc988934d014a01041c680250a9615342a78053133604e420e83db07e211548028bae82730c143048d170c6e0b42052c6770cfe01e41338305246e02a4988934d05ea22ac9d885bb19821bbc03c80f3081a4ec4455829701ee03c49f99311269a02941ed8885027212ac9b28b57198a05e4648863a827312b4283883305a1029603c80f3081a13549d883cf105e125c133826f262201942c7890703de12b424a937d025a3eb418d81f70ede1db43dc880d02721494052918d218104e609c8e992102421c7dd40a9898e02a433a867b142219f49a6857916a20f7c11e807901e64fcc0af830b0cb6279c2ab90791865057e13786750cf6284433e857916a2143442880e305ea0a5c32782c31ece506c899889102be089c3d8839515ea1264555884b07763f3c7e38e4708c6325a0afcb0d02bd224623e8f8b1ede0efc555415fa25a057c34ec4a313d5131e054867d0af20e341d2447d9ee60ee4788444787720f148678a0e82bf2aac09cc4c7165102a603c815f143a02a495f823d04ce03cc9f993110272111c185826f23324c0c61986dd044e43e484888b2888f214450e830505a2111c23e870f22621b4223ec26f23324c0c36e82271166487493e4447967a50b209cc079015221440af8267263628741ef823d01e609bc07182f50bd6461c09c830b088e066423e849921f228d483c832d05164cea23ecaab1ee625ec218889513aa4da4196828b267613fa223c5eb07ee122c87c91b2827301e436e85eb10a20f7c11e80f301c64fcc14b830505a204e40cc88910d3a0a5493f85570c3a13fc619847d225a111c1df83c517e91a7603c80e301e608f41ef85eb052e06644489311269a424434e8efb11360e5424c48919556212c7b983bb1c8e061445789c29097449c76041398bd61ec42458c4b260502a60af8079262219fc054805722a612ac8d983a107ee16ac40740a982720c2c24b815f00f2099c98d83df047a170407b80f101e609bc9f9934d05ea12b423e81430eb612140dd82790bde504c2c9884b015217ac44c936b112228ec8e08a029123212c26a8a3b112228549e485211645224658883311641212e6a08405169109e633f904b1a2d02a611e807901e6038c26a942d091609e4223884b14060eec7b88f7b08d202a2425c891219509e62e0807904f20af415c8ec71d720eec752436996160ce459c4279947209e450a884b15d22bc43478368891739f484885068273057c50e867f142201e407b80f127e60c1409c9153095646cc5ab83f7258104e60af805705a20c1414b867f092e01e41ef80f701e209bc17a84ad08fa122c24281bb0c6e34a44078d17082a17bc09c893d12df31ac6a08b48927b08f42e0807901e609bc071934d05ea101444d84d512de1e1c22380a911233e3c1dd8ee11d391e1e2f68a7114e610c429045ed942a298c19a8aa082bf50540af44c7941e0d0456e8b750ec22dca0afc3a502be0c1403c826701ee03c4137931100ca19fc24684c70bda1a9c8cd893d11664e344588fad06360aec2ba81f70f0e49022f6c07901e603c4133815f0cfe131c18280f722a617b4246823d112242444f8ca671161224603c826704de019428483f7271a22c47d6831b057642743c3ca3d148e289c4a68a41084e0daa2f6d153233e09bc9828e7d229e45a48d092290bda4dec3c38c16898f01e407880f704ce057c182867f095a12363338143155e06ec44884c728220bca0afc3a500f2099c91b830b047a03cc9f99311269a19fc33b8a1102be12ac5268f870a9e179c13782f505a250b4836848d1166044c9c68d4113e129360af830b00f2099c91b823d01e64fcc988934d00ca17a42f584ab0cee19fc24b826f05ea0b444198a4d080a3304612869d0c7212546a0812d13aa22c48f3876113d53096442848d1159293613783f70a0e4e3490d848c90674c1473e81ad24fe12520afc67f0cee2844185823d00f2099c07b80f127e64c4417a8b57095a057c6a182d082bf01e48a980f701e24fcc5ab8297047a09bc988934d00ca17a49b2904107ee30940bc938d061a1a742b085851f5a0c6c2ba803703ee1db43b4880d0e4620cc925864b0c3e2934548815f138520ce18d8fad0aea20cc7cac47b1b2d20ce7e583bb075e16847d18ee9084e20ca7c3c26f168217b26a1c26f0c6e345c6a1854f26f61234459841c920f07bc4834d919b22101a66acf971f2a183c7c34b5f96262c8c19a8b5e94073354747498d940626324e6c9cd13d13ffe588833516b939be30d907b26f1297619a8a5c9bb314b48f88508971b00545c68e6f0cc2198c4464bf59c863f145fa8e9a8cb3178432c861a965b350453c4b27860a462a4cfc6ef04c514964cf8b270a4a2cb2593cb27262d273e2f985f1139d04268078f011ffe0424792493f8242047c49f47c58f8a186a4b3c9671582275c1a08ad697b31a9468e449b99ae137c24d925908ce40aa24fc4df093d27c63ba89f096a345042c98a1a961b27448578efa959f175c87949f1a7ce3762496cb0d1259259e4b38b25068627c24b3c33d17b1127e4b38acf15a6127c73c449ba1a62d4424d898c8fc31f840c9525989323f3a770cee124ea38da919d053101d48c636286bf1a99408e64386d690033acc7ff8f011002408a3aac1ad0ea948be98f842722f148b638c8eab0a6948a620e8c190bfe) (q (ReplayFast.packedGroup 6 0x25244c1833312ed1ec60a78db881a7076c0694645a8c219123c3d05f13551c0638e918285ef294c53682f7147d19ae42d86ac8c9719ac1784645a6720e6c491859705e117b698c8eb08a4b181c292458fa706163c70983bb1bc1163e1e483bd1fa114f66ba8e688a4b037c13145238cd60bb2279c5690ade3daa263cc5524fd130686e8294893f05e402f449b8c9614f4322448da8ae207496342f985f2253a22ec4e312b111564428226887b17cc8a8443b99b23a121f1d0dd05250c7e38d90bc863b221420d42dd93f60a542a793a684f344e40cc40b1816202942a8835d061609143798ced0352090c0d88193134622c41ad8a66816302949298057016232dc1d241eb960e2c920cbcabd066a2bc20abc331067e2c52058c0a5196e19dc052855100f2099c07b80f124a200fc12281eb01620c2ca35931127e6494c42f8a231336483c13c8bf92722055c4588177979e25945614157863e22c415e8fac816319dc33f80a50aa201e413380f701e209bc121823924a2091417a8065060a080491b8b5b27e6494c4cd80b102ee10740ab84ab22a60b742849091097622c40cb80a885bb09bc73e84f308a222c45af819715f6261c18e8b44832f3eb49ea8f9482ef19fc0528551092e0bd42dd8c5f258205da0abc41d20923a644588fad0d622a02058c07901ee0294929899b02ae4fcc988824504ce0c1491b86770aa208045ad82c10cfe125c1378243047249440f582f500ca101c20685bb1982135425f8ea10dde2214194863b02f210ec0bd9365016222c458b8a15165e10c429140b1848608e412280b11f1e065c23d8fac816309bc45885ed016106de0428efc832f390c7768fc31e3200c495240a5814a06dc37581970cfa041403c922305ba0f7ca28849885bb3d04081419780f203cc0cb8249014a0d74185835b06ba0d7c98893f3046e156c14a82d0832f065c03c823d1e1603cc13780e3014a0d7418582970206170494882dd07762fec6148c63006a20e216ec35d06be0b720cbc0a506b61bf41af83e301e6065c124926f276201049888fcd20c1065e052835f0dfa0f8c2f485eb241a029417a838d092e03cc1ad86eb0206111c0cb936514cd065e08184470b820d6c0d481b1087a0fdc0cb8a66887b09bc37e8227080a135421e4447994a0eec659443d86b60d7c2f68787155a29ca1f1c3e304e10f6e32a918719d90e9e236847108b907be33d8c1f17b1057e0a18aaf0376115425d84c5080904e62068407097a3222054c9cd13d24b0c59840a5814a48ec9f9807901e603c407b80a9014a04e433e88510cf619d4133931105ea057c18581ef24220922190d233074107be03c8267146a03cc73e83d303de103424f8221927e29e20f7d1d105e606b4887850682bf4fcc03c80f301e203dc05480a5027219f4428826726224d3417a86550c9e092411291a524222cac73e83d30a0e1154206849b0faa39ca09cc2c31f521bc41728c91037502c6538843114e50296054807904ce03cc98880a50e1e092436785bd23510296052830b00f2099c07b80f1016204e483c814321f210f499d81ba827301e4058885101520294185866702be04e417a81ef234e335c7e48a3a83df01e4058885101520294185866702be04e4079906c816302a4052830b0cce057c09c807904ce03dc078826f05ea125c33f930f0162050c255848d037612144b740b1861601e413380f701e203cc9f99311269a12b48a980b10a1207bc284824907a64e1411b85551bb107be1728d2103dd02c603c91530616099c07993f3262239f427981ef261a01dc11082f3035a02c20f7d4191845057e03c80f701e203cc9f99311269a01041c680251362288c2a7899b19220a4a09cc0a50616199c054807904ce03dc07880f32762057c0f792bf10a2103426a82f52106141c83c84ff097e0f6c0dd90e302720b941d341ef80f202a49d880f3081a0294185866704ce03dc0789311269a19fc98781ef09ea466c4cc84ad0faa050c2468871187a2eea0f7c07901e603c407b826701520294185815f276210340f78143095606ec25f850683df01e405493b10b764c3c33f849701e6099c052830b02be103433393f326220bd42568cc50b1e01e413380f101e64d34032824924c607bc02b83a1101e0c84496831f13b62b9c4b58ac315be0d0478b43259f9640d218fc94d023626da0f7cc19223e1bbc9ad415fa76239f4931824882732b8c86584a912d5029605493f3027202a418280a503de01e4428826f05ea057c8f0897d16921f3454d84311319057e03c80a510a202a418281ef01e64c449a682f502be199418f83df081a4ec48418507282612f41ed84ff10d21bfc0968701098209bc192844708f913060328a9326162562192c4ff17910c7e3328ca326ba0104841415f80f2099c07b80f101e64fcc9888b5702be09220f7c07904ce03dc07993f3262209240c9815f863e0b42052c0a927e6029409ccb2705a10296052867f060a02a403c826701ee03cc9f99311027219fc24b82f502be05de03c91531551057e03c8267015203dc07880f327e64c44285850909562d5c26081772832345a09cce7d283204e2052c67f060a02a403c80f701e203cc9f980a500ae0f7c9d8840d2826345c25e81390a0e12ac1d08b5720a60c9412441399bda3df2052c67700f2099c07b80f104de) (ReplayFast.packedGroup 6 0x8b687c845b20f108a618480d7014a08f41228247064a243431883f712560a5c138824b270e273466f8da1154a1164605908d01061d9c3b7876d0fae1cec4068821045a08a49328fb90a8a0c5a495c2470c62029480580b90bd62434192823d230e0cb405493868c63035c4868325014a08f43189187270e24ac9048b0e8c6318c41388015121a1c32318c90d01ae029400a8247167a18c24f9ca1913e60734412490d864a035c0528497121a17ac26a82f5163613f449e4b1ba0c64f4a495cb450a11243619280d7014a091c17a892b121a2c6c29793d3227a2c3a58dc49709aa24f2495c32501ae029411e890d0a12424458d490d85ea029406b8325092e135436186c9121a09c449e835f0cee345c255837f0c0e44ba486c0d7014a091c33b8b3691a72434495834111a52d1684880a88e1b0d7c2f385d70e1918c631888510a151f3625387cc817350dc05c4b3d83a62f1259cc6d125b50c9618280a5047a09141924b37a18a2cf2598cb3107760ef46fd4b31a0020f0c6fb4b2f9f8240442329026864b0b4457d93df064a0f241e18d968a270dd41bc8fba87c71634289432383760c8c1f149df90be0bca227c697089d18960c28e6a88b318942ba856b1fb9035e06b845903ae1f7206bc4590e86277c06b8af592b2270c08c8a3e8da312ac1ce40d795ea277c22c80a5047a091412380470da2035a58fcc6504e1035e38c853522a6068c13893d325b602a4868828501ae0cb258cca83288223a2368caf508b2029411e87130da21bbc29a9153034e09c413190d125b52bd622c874308b208f458c8af513be029458dc0a927a52bd64ef82450bd60b444968acc93bf11643a1823d13be2bd43408d4093bf029411e824513be3504496845b15524f4a58cc329172e0c9a211c42304e12b8657384d915c12c265848b3106622c62576cae313b6139c56685eb15cd1b7626b84e315d9137e56884d715a50da61318270832f065c1b4833f06622c6a22cc459048e1b740cc8ac50332137a587cb4d163e0cd45874ac59fc62a4a086c45b021a0c9a36ec4590dba11dc45749df848a0b4222cc24703321162318c5e70bae35fa22cc0a50dba1164562863113be418a562cf931ba20f047ba49dfa30e464a0cbc19715891166123819908b118d6550913714e1116611e86dd08b2116c597863113be299a22dd091022618d222ccb4f08b63f6422c9030965f3e4c7ce846f1ee9277e2eb85e70dba00546bf49d793be139427189d70bd6278a4efc9df09d22bc42f58ad28c6b0ca4193863526751b7612381990dba17ac24b863105ea29f45c093f089bf17ac26f869723251b7612381990dba125c31882f5218227f450a8953023626f257ac30515e92c9e34c8c2a8dbb29e43188497014a0bd42f586dd04ce482a4cfca9306f629b236ec271092e0bd47b68bc88c630c243184681965e044a318c26506e209ac36e8a3f133e17043408665129a18c459246dd860e08f412286dd15ea24b236ec30706e208f41228b2706b21a048c386dd0cc2322c147892c964f2564132826b0b82125c593499f84ca09ac11e8245133d2cbe8489044964f46d45498a31152a3a0421e499f8b820c1c24b899f164b246c5238a4511ba289c2f98b6495eb2bec6a0499f925a280c57d8af4882f0d5c20b40d781ae267a590c28f26e230aa16ec35905ba30c458bd0910a112c5689f80b0962300d47104b0d96964e52052c245227e0292585c6ed0dea1be469e4b078b6631ba577cedb05212b6e90287810a4923f64908a3f1536128c56d8ac511fa2edc57744238a4a1e042114afb98ce49fa556c80f0ac1280e5568a0295eb35048da4abd8af219d48d78a1116a12ab615c82bd1d712aa651b89b7066628e252eca39277e291234dc69b09a5283653e8a0d14f1294e6998e451c9926b601589ac948313a44e3449f91ca10cc53e43218642006400d849e940f281c59b8b5c908f219436747c58f8a2f5a216ca45147a237421691dc811f023c62943e58b9a429c617427d84fa29042ea8015199a177438e8cdb0bc2178c754861704da09a49f7835d173a305c73f8c1f035a06940da88470b4614d466889ab0ef61a941f285aa949b199499b4217842e0e72520c27d0e3a19ac255943320f63b0c60e92da939b33dc4e68d79077e35b24e6c3c1079639224bec4fb17111f164be8ba4890f121c57a468b8036038486e427d939a1c5c520827d173a199c09d86830de218bc34585a314821c5c5ce813f26721f1496d4a419d52273413682f88d171a2c00a85f70bf234d2511ca71067e2a8250fc717002a193432988750c35273638b89cd0cce4ce450f49eda08e186a4f4c3950959275603681cf216a14aa4e6c26d138a3aa42f193ee91c323c4471833511c1271600a90470d59237e46f88e2936312149c0498d80da254a4c3cbad17b61ac45eb4983a67212b24bec5a7107125de471930911d925be47188ed13da23c2467d39d2756233a4b2c8e311920d04478494f8b4e41da32cc0150e2219624a4ca691502482452e4091812206ea49fce23114650d249eca6d142a2a4a462c1c1118924ee27389c49247502c1948285065a00940d681af00c5241e134931a915702f405687c89123413c4a9484b84fa0be241cc571176a4232419c00f07410be617c9244903b15c484a43d38a0e0f4c05447cd9276)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4f67f6813c920b388415f8e5e917f073c45f48fd94222ab246cca151809234e6e581851ae110be2178a4115410dfe00b889306fd220663c8bb281531b94054421984322202248d051092123465118a44919b2b4c56684e315ad231e33d89be8d371a6c28348b58bae224c48b48b38bae465a386ca3714920cd451c450d8a1a19e43398a108dbb1c3436e8af109ba2ba2436cfe51c060edc80f47cd920a231a364c5d70d92465a235c86d0f9905b6358846a816b05b405a46058c0a477a44ac30515f102be057916c8453180c11448018e32293236dc0b71cf9132604a84c880471b6c011420d8556083225ac1c109691f363338d4a88931184224446b8ada2faa150c2ab08d5082615082088eb73f4c99c470d95c22b8a359c1890d3906de04181b6853700cc14d467b8cf6464234ecf3b030e38b233bc4fd033105168118524812302440a288b289e31c4c2788b6881232c1c04888b289bf137c56645b195ae2b0419a8ab8887710ec15982af199d10ee21d82b9057a3a3216ec6e5161505a62d8832c80e705a403994770d4501ce0b4823d048a091c052857b0d460fcc1fe85eb0e322ea429a838d20c212ac0d3800f0d861b4417a827104963404039880103120b74359867080e701cc34e8d7680e701cc46884270ced0cce44a843512262334484833311b1106620c8dce8d474604052469d87920ec40c48ff2884726cc4a38341130110661e283c71ba505a6052823d048a091c2bd85c107120fcc1fe85eb238e05a4138824b0dae248420c416985ea0b44182827108462bec125892102d2200424b867b0d3911b674982bf1f3905a64e988010cf611b435188d3143228242f889f2813305a404c46fba4124dca20cc41910011b0e3bd841d0c060e82351ca031a051a764b789c71392124c4de407580aa01d206ec6d726360372039c42900e51a064948427123919fe01880371c4119ee0c486a28cef235c4888341126919c67f58e09076e409a318c4c30ac1163e0c28e5a8a0b396475992751e01140e7b783111d1d1066501841889a74b546a344b98e26454a245c05f0da11166016806e85bb0b7446c40d781ae0a0614083bb077a386a217c9fd158910664eb8aec87a7004410143b983ae13f488443a794ce271c4e591671275009605680bd00490dc619889ba81bb107420d80dd1e9d0d1e2428452864727444ef4321835e069c0c943078b1e0c9418383bf07963772183c3251f820f0470241bb85ca0b9c19181b303750b7651289f9176e284a140cde907923f7213cc9f7158d08b67c58cf91b9507be41d8a38832f10cc21888ee82eb31744cb842f135d04364e7915081b3036445a40d7a04e3f141e18e0881531b9c2ce40a5814a005411e8245048e035c2bc867b0cea19f411682790bb202a41ac82650612436c4ca89e70b46218c60f840f139a0ed46c78da10b1e0ee420a8aa510d21014499850702f64994399906921462cc47da83cb1bb502a612380a501ae08b413c85d90cfa15e411e93870b1e02a42d190f7032e0a043e68176815319f41da81750cf60054161864f1656506c40780a9175204ac27781a3064e07ba054c2dd0b1e4e1c054810d077102a635280a909ee1a741e940a9874e066405442dd88b612e435242798cea19ec28692a1142108b62f580d70caa19f433d80a5002a05d455e83b484530e5433642178be617c451740d7814a08a410b80d704f208b4138837121b64dd41dc427984d60c2a0bac103020a0f041df8bd081af085c11480d7014a08f41228247045a19fc0ba830706b20dbc13c84ab27a6337c6d092db154a116416e83f722d213bc190830d08b607e43b3876f0fae1d2c87a8b311f7239046ae8fb085bb4b6c8cc83a100360b7468c8a3a84f30c1c135836f06b208a410b822d02ea19fc24b80d7014a08f412282470b824f4c13c8347083230c48fb86fb1855106666f8b25161a0aec1508f1f072f0eec7994347a7a6125c2839091164a427c8928431140509e613c850a82eb085c114923f01ae1b2436185d70d4e08a410b8677014a005411e8245048e345c183836106de4b6c281880f082a106498a81bb02ea12ac8a784f10742006400d8d6702f20c349e98cdf1b4211640fc87670eda1f5c3d090f5068e2cc415f8fb882eb1b24361880f262a10642f385d7283612b424283970c7605d48e786fa860f08a410b830a82eb17ac28284d3008e05d2116c2650615085e1148217045a09948f7822d04ce099410b822901ae029400a823d048a0bd43868307230e4e1c2c79209032f065c216c4a909462562183c50b0a0e45ac47e8921140508b61838217045a2144138422d842e0294114823d045a0ee624c858e864b0f1c1dc83c51bc9085e1ae80d7014a08f424583250a5a12ac96d905f0a4a0e6c10b8c1c864b122c1338265092e08a406b80a5047a091417a867f27a64b6c66f8631064a149415c842c864b097c4528325182d18c613382650bd64bb415c91dc89170c1c24584ad014a091c1388fe7280e034459c448b89560c1c338814306ba035c0528015048e09c480592db090a122c45b80d50faa134ca1685070bd20fdc34d44d38bd61b0c55f85051776134a245c23d014a035c11482470cfe467c96d8271201619c41ae930527a6140c245907e8a071b0c55f880f0c110c9625e83f70a050c5e3ad868120f1) (ReplayFast.packedGroup 6 0x103c01b8aff160a14ec978856b1c2a384c92a89a9207214f40c3808501ca11fc1ea4b05921e2bfc2f68037060e103c2c281f90ece1dbc3b5876920d21cec4098723160a14f44d48e152146489411d8f08960b327c21a80e50b42384a57fcdf90792402244ec4691139281e301841b0b2e089c36b905d0d121c6c13849ff93fe3ad42b48e9a93ff15ac2bb8fc08eeb281c3ba490f8c06089c03c48eb895e51ba423c085283e23ac2d2858709c2211a2a3cbd50f8d12266b885471cb5063e2fd8c1480a34e7c61a805100a6063a030c57900c2166c1d08489073e31040f686791422158431589ff0c0e4c6a02dd05f0a4a016c4874afb878637fa57cc6ed0dea2de2578c0bb23392bbe6af86b11ab12bb69578d5895d300d464c4ae1831211dc56bc039187604a256ad09b010a499a566c995226918ce2b98648837718cc0dd4a1b90b6286a370c0330dc2507a3decf631c623ce47b2882d1eb5046608c9353136d046608c87bc95971ac42af4aaf91ba29145239203144d28a630f91769167005432a870f116633ca28cd1430ede1cec3b390690066169404283d722e2029c257851893ef495400a85d5199a2c5418349b1874a4c0c18349ad87e646024cbc57d1aa5227601582bf0c510e5e7998f2b072e0ebc7904397872e227478f4397872e3caa44ecf2b1e660f241ef8dae90ab178c05245a981e231622a0d41f113a1da42a09286868716a41a18341147116a64db833f1379157e930830f0f061e841a544f3915603e404984f31e9a3dac1dd8f6289e713cc45580930b523d2c2b2899710aa03e4353817b0abe38bc1248edd247a26c4526455f915613cc2d480931c5e3d2c2b286a7135a1dac409855f0b9926c60148db2935b024c11c92f91d0d16a6455809309e63d2c79a885516c603e40608aaf0abe2b5459183310b522c4a2afc60f1e8913ce279855f017a02dc45580931d5246dc7a1455f89e6030405b88ab01f2453c55792ed1ec113ce45580f909e61a9c0bd855f1c6a00d445f8f59149a26c476f455f915603e4279899710aa024c4d68249247a33d4353817b13ee173c40b83c30e76157c6cc49f78b4e0f0c6cc49ad91561a9c0bd89ad117e0eec71849ad915626b44d8d2cf033126b61dd8f56932f03e44c2c6e523a922fe0429227239246e2455c8ab10aa2d8c17c48ab81f2005438786670d06194c45f86c110ca22ac10a89849157199c4559051173926168918aaf13ed22fe38786670d06193432980f9217626141ae8015229e1bfc4428a29124a26c4531485581f233ca116c01510aa1d5207cc0f9045a01e207cc5e101f2024c0528b6306ff175c2f380150e1e465435f837f04e103e60e980b7117e413407c48bf8bc2024c05280150d9108b62f08093014a0054364912281272b14049822d0afa2ae22d4c23b239d08b604989d7109d024e36a9471222a2b3412492cf0dca4e6c8a78321012608b421d877b155a280c48c80b1167908b69cd86e5159a51c488a824901260c8436a92cf229e1dec556822d12322b2c59e80b105a5024e38a81d504ca024c0c9422da7362b3419086d528e2445412492cf0ef62b0485b85a912ea08b22d4c70f0b5220f6009838a845b51c488a883d159a1a9c0bd91e1045920f645f883d0ae24092116c22d1fc226b44cb8d711c1220b47034acda8e246724cbc02d211a1db440693cd132d26b675c89ad1b152b162f5918086d308ec1b446e58dca2dda560c1b122512af611c8b1e9573030405e9066955f0054556939b0bee17e400b4aad8e22186a552c06d11c920ce1c4838b0a9620ca531c645155d161e019858725f1293693291c9185906ee0dd8aee948300fc8db4a3784e208c456d4a2f84de01e2512c62101fe342a1c9c0cb20e20e4c39f4a23a88e087a155c2ab2499286613593ee9427202c176862f0ac12826534895505fa28ea4fec01516551e3e13580b086cf0bf41b346319542298c4e3878f22fd1096137842516520bec656826f084a0bec3188b0493f3329ca0f49f7932609c2217c42f158910465e0841093e7315457d49df85564c024ebc501033119b6242866c925329cc50a8a9e854324a47ef8fb71e3a3bdc1bb85ad061e0a82489c9131b523c9c1e18f1893a71c3c9cd8b2719d527462bd80a49367244c78c45938b2642fa4d7c9af079231da4d7cff70762386a4cbd027076e3faa2a3c3b71c9d14fe0c28e4a88af151c29f85ce8747115c1d142118b1a08424c7cad3119a456456048478ae245bca0f47e7901e0e8214cc0150b06211a084cf251ebe0a64084435186a21c2c3f348498cf219cc50888490a1a180c35f8b788e8f0b5c52546c98d961b220d9c69919d5024e04981b30b7a1d1a4c0c39d0736003ca22497fa00e3aec7308559206524ee2d3891c924b24948474935a4ae267a0b4c01502d124ce00a886523250b7616e849492571aac494c9291fba15b47ed49298aca159c7ef491d8ada42e2489c9131b560eec6d3491387920ef478d49119fb60f246f3490fa0be098c2929380898b044404a84c5131d22fe41e8ec50ada3b1a41ec56b0ace159476442099e0e3e4c796903b1d7e40ac2d382088c63109c57f432b8ada20f211ac015065608d431840c3818622fa486c0c3121a071c48748c5837e23120f5ca3922b229120abc15703d5243606188bf12fd242672e81851f19)) (q (ReplayFast.packedGroup 6 0x39241de93468b1f14fc15086b1048a0b1c558892b058218cc0f4829704721d241e18e29061e169c3f8858f10221724307891c8e931ac40c2882d1366157c5ac84791dde3bcc3a483631dd51d2639c83b715951ce62428814854307a412282c7054244548218fdf077640a2150c24304722ac429f863300560b0416382a11c9a4ff477c42a1858e14fc11c863300560b0439c8185077a0a8239cc2c70c660ef472f47058496439a29fc1e9222a14fa044c37701124262324c0ff08f62b5a319cb2303d244543198dc7058e375c14b82c108f6091459288a5210118ce59182c703d20b043a486490c6644546f48da50e0a00e495287388e0b18cc0c287388c67445414b86210d621c1423d92c90c651c1631080ff1b3a0c3c70582431ad919263a481e9222a0b0407f8b23058e0a5c32487e90d62209c5ac8704904f08fc6bb47e99bd2385c2b78ae08c931d240f49115058203fc59182c7052e19246f4856f047e35f40c28ad727be234c6fe808511521ccc39e90691032303c4e884271c1119263a481e9222a0b0459182c7052e18842b686b10fd2209c324847b27be234c1218ddb06c635b23f4c74903d244541608b23052e1f4c11f87e91ada20b45938dde8fd31ac4310847b0c662c7c4148813244e35bc64388d3095e14e46b9474983d244541608b23048a0b1c70e8dd51bce277c6d18b310fd21d2469f49df858e09145918e1d03d244546f3847b0ae60b046ea8297061e277c3c6882724992cc60c2823f1af52c9e46983631bb52896187858e8e0b1ac42b682c11646091414b8de308f21c124d9c031030a2892469c4b7190d0b0616088d303d2445459189b295bb4e6c5564ab1808a07a483248d385820b1c1cb847b03d229e240accc500422052452c7b7101a49323cec3f11f01163e3ce89de86c7169404290e5239222a2150ce5f254a3c120f4cb23058e07a41b182a10b1e1ce61218d7c8b1f0b1c1228b231c3a375c160839700624a9411c8da485430b1c1b182a10b1e268c7e2458f87920a841b182c713463f721b1c9a30a7e229401587390b1e159c15081e905820a5c35888d315623c6451284791f7e0fe47d78363047e3bb2558c58f07922292469c739114a163c15081e911a60f2472148d38056159c3588a4d11a608e477648d38c1e501455848a58e72163c1508b230582268c6e38ddd1b4e1ac430785cd10221e344ef830f0472368239cc9a3054209145918de70b1e171e1e48fc28b1f0a84122858f13463f6a2c7c2a11646163c4d18de48b1f15b415081e905820a5c2c7847913463f547bb8f1b1f821ac459c8f1b0c421ac42b68ab124ee1ce22c7c02b0ada0a840f482c1052e163c51286b113463dda2c7c9a31e350a860f4824505820a5c150847b21021eec3db874d101a1fa42c78f1515ba3cc22c7c2c1054207a484087bb0e9a1fa41228b230b1e0f0c6d6458f8b1e0a8484087b510261edc406847b052e1b622c7c3830a7f2c8c9e942a1858e0e0c59180d683d3268c0f48b2304860a841dd83c311a50a8659a83bd0b1e3e2a0f4c2c7166207a41218e4c83d32c8c16089b3166243a40c48245058e0b040f485c71fae3f6c29f8ed307f222947d5858b04720a822e3cb3121d20a5c1218239164d07a631081e903120914163892b16462cdc6f18ddd1bce37946b683f90c1e1ac42c68ddb06ee16943b288110b8d2cde0c48245058e0b0459b8fd71fb614fc1fc858d047e0a8259bc189048a0b1c49586b1166e3f5459cce4907f23ed41b1823f1de92cde358862103d206242c683c9123a3efc1fc8bfd1f5d2cc6591818527a51c165ac8a250056379c38282391b3918963128189242518963128f98964f2c6c71448d583aa064a0e5c1c703962352592c56d0ae63de2565cfab1dd22b2c71f491d9c8606147b748af915e34b4695847720791b66358856d177d151658f85451239012677380490db12c8e18480b0963f15b4324913b10d52c6e358856d0b4e30b440887f18fae1e343f84363861e0d8a3f8c6210fe12c4e4cd9252961b00dc0158d8a9617085c8a842558be60952583c3c90c212c161828b9c871f440c833801100260e3a3edc57124921f6a57fc2c120892b76358849a946f1db440682bf1451211e2b8884693a315bc84d490d83b648b2293c4e30a4d067602c819c91570bd4455416f82de3fd2061c90d0a3e030a462c1c5118924fe2ee89d082bf0d740af43a789aa0e9a491c01512450c8e00a8322890f121c6ad47118e2224fa0d7c1af2451281e2bc92308b6313ec88b415782ae16c2038c4f700e126be27d94388a4f072c25285268ce326bc33847938f26281c74b8d86940f3fc475346b38d663d541d88dc08d670ebc1e48db4874712141d141bf944e26dc4a68a47148a17cc0df915086870d0c53a8a49067a272a34ec6b30d3a061471946098f9625321beca0906fa4fba2f6c5af0c1116162c293d904de2a7a2c2c26f086248e22a3cadd16ea10c45b9453d9352029229dc4d50812136a23fc30904e10f561ea860308360e543bd81a7025612621eac90f140e103c2f683d51c0240647fe802d08fe395c11d8eff0a8e428a23fc6030836166c76a804f1ffa0ddc80c856b005a078c11385850aae02140fc87670ed21dcc390872323fe03ec07f81010b420b54791900d0c160a4493f8309146d0f5648785ed060e) (ReplayFast.packedGroup 6 0xc1c9e98cdf25b64c6c13e867d14760aec06b435f8bba178c1c4435d8a3a41221add25501490d662b583e283ab02240ea80bd10dd0bbe009828905dd0b460448d24854f0af43588544851b0ae401b879e84eb0b440f482cc84a307a48ad41b986c20d0a0d8c973068224e20d4c429086a2d9a0cac1c70ea247f20b8c23b162d04a60ea830a82432564082c93702422532045c0890d961432044c6eb0dfa022c082808924aa3aac95540898116022437c86eb222504160d481b1032a02240dc808b06b61bac1ae86f906b20414889928b0afa05c4830842f00261954326829505f231a46068c9502522eaa0f2c7410eda203415984790d5e126a082c1e50372309c044808b06b61bac1ae86f922264a2c32a8bcd020a193414741e586b60d645338cae82e31bac0b841b99346022a044c08b058e022c04481b9247609d20dcc1b901124aec045857d06b60d7c91d8d5317a200dc5d38b9b0ad60a9c846876f0e7607945d292630d55079604188a9175906e604492bb011615f46a9884f00ca1bf4375835f06b204141fe92a8820b022c2be8d53109e04144ad876f0e7615ac016835b06be04a463e8be5030e49942c38c4d24c631c2094c08b0afa354c09483c917e504a607f82a712b61dbc3a5856b011615f48308013005a094402786f3036227bc0dc8d0709a2061c433812908c633fa0dcc95b0ede1cec01683c9071d0416016825103ca0d6c1af8c7f17f60a9c07f81f50ece1dbc3a5873b020a353c0c3926502462f7c63192631a11041604583fd07e2347c6ac85591a1102260448359020a02c45ed41059abe0f246934089851a111c04481050c922f4401681b91ab22bb40fc844701160e2c3b588130ede1cec04585cf0d5e353c1ff83f117f6347c5c88d088373022c11e89a90372318c9948bfa8373022c4d48bfb01ca347a082c35901620a34044810503722e6c15f8c9d0ede1cec2248bd707462ef2224c033011615ec11e9067174a0ff4932818717990e8e019835b06be170430785590f8a498c5dc41b9820a0a34128858d088e355c3b487230b921682082c28d088e02240dc810507960f145de41b9811626a4128858d03ca3aac22483a31aaa2f346838d5707920edc1bb85a50ece06e43b2861f1a5d0e8e2248037011626a41d18bd717720afc3578c388747112404589a907920edc0dc83a31a72343430f8d570fb2323a224c08b07ea0e2a1d1c6af04a216340dc83a3113a33fa1d1c25103ca112468841b98de606c40458eab09a21bf40dc906119d21dec2a5854f07450a3632482748113022c020808904eb2e7c61483c9183502262e3808b0dfa1bac30d89ad0dd61bf430d823d03722d4c223808b0082009c12881e504ea0a3415380ff211a1dc42b3858d01122f6c5dc8ba50c420ddc2d68762811309440f283c91a4e315c67d86210111159e0458041008609445fd8bd11a12013c4f744478ad6311a146cba718fe0f24639427581160104009800f04a20d6c1ae9281051a0a5413a82970aae111c1cf804f0ace34241db8ce48acf27bc0809408811316b4044427581160104021802704a207945cd8c0317f62fc45f18bf70ace09d42d6861f0111171e045804100864a82223c08b18922f0a1c7c35b06be498c6228c5684eb03fc0808be525022fda081c3f1071d022e04582751a3e022c1e1810284eb0ef4081408b8206022c5e883bb1779022e081808b0c9232541dd8c8c8117171c17a827502060d6c37e86eb03520d7437c808b01361b3c945926b0c5e19543f0844706b60d6453346cf8b8e0bd41ae835905920be22e3c24504eb171c13a8bd102060ef468f42758b8e09d4081835b06be1b3c045809b0492498c2b483c30d572e7c5d686ab17711b3e96286cf03d2490a367c2390d9e0f0c5d546cf87862e945d68747174d171e13a81030b8e4b1492886ce8e8f0c3c3a346cf8472090c3678c6317f632cc6ac8c7f006a4ff2367c1a90362090c0c982390ad21fa401a86cf0fe20eec65247f186b60d643f88c83030a29343538a668fe30c3c3a393fd19351d1e128835b06ba1d1a3f4c25106b60d745f48be517c62f9c16b830f14951b3e128835d18a2313462782d7030a26e22e3c103088e022c1af835b0136092493184070b8d1aae0c2858684eb09d4564808b0dd61bcc367835b048608e45f48be51802300c9368be284eb040c1ad835f0d56498c11c87f10fd2040c40882751a1e0aec6af83c317b509d608182750ed6343c40988151a120f0c5dc4815a44e2bbc1e18986902330a41e18b9e8d571aac3f8c64925151aae08186ab0dd61bcc36787e90fe22e945ed898712751fc601a835b06b20f0c6318d5f19661ac4526817b14cd1fa66ac83c317ad1d263588b3a8c930d64058463381fe048a2e4c60b2541171e1ac8ac12801163e36086c7122914fe2bc8ccd10ea2de227fc485253d107638b9182858f07a487840d981b2107204fc0e5013d0b06137896085431ac451241e9848609140f48297058218cc29f82a115620b1c49584ff0b8e3f6a27fc4ff030a192227fce6d0786392a0f4c245058e2ac449582c1054214fc0f48b23052e163c4e686b1030a26cc2af836316b211cc45784ff1f66234c778458f8a7e0a843588245058e2ac44958633058207a459182970b1e17240c289b30abe0d8c5ac8fcb140a3bd44698fb48b93))) (q (q (ReplayFast.packedGroup 6 0x20bc060823b03fa038433e8015229e1b0443281410252112c93582091706137a0a0c6ef016e0994185821519ce0da2070d14f01c21262094c6c1025209c40fe819882531b0489140e18cfa19d438790bb002a1934070888f02821d4a070c67d0c9a1c3c85d86750ea619543298015063204a418585450b421b041ca839904d6099488e80e10dfe075424843198ea6050c87c90790c02044c2a292d305e50b6e08090748007000c20b42bb8006422a155c00306a9068600181a0854b000c39441fd848e287a0ddc6bf0a7d058e0dd892c803b0acc0a6810108c6491a001c003003a0f0c35b401d8d7207f402b92ad02c5000e00e800283fb0f3400e83d90005007600e857d1aa6058a0b2c2fb1761058e35b81650906058c2ae85110a1e15a40fe862708ee061c1c092f683fb058c00e83bf07520f0c16d83cd0d7219e402b84850eae1f820b2c55d02c6119c22287270f6e21ac2a98319048a17d20b1c55d003a000c2be81fd0d6e48ec4d190610d7205942fa8013076e0b6c1e684ff09060a94313925507e2058c2a942a588c6061c288850f07f613b427c87f307e61dc4a0f855283fb0074427800282cb1ae41e586b682c713e42fa8515181e2fbc3e340ed857207f200ec413003a03b423d800281db058c2ae8eab02c900760b281630aba00747558002803b059420980ed0aa615b40b1855d0a220a942fa803b003a120c1c287b320d20f4427c83f908e9007601d84430fb60aec00e42a582c6090c2ae4165882603b42a981630aba189c0b282a500062ffc3f787b70632170a152c62702ca03b42a9841302c61574021838b07ea10e427c416588f2104a0b1c0ed0826154c0b186270d5e0f0400185b308f2061c64e82bf197d058e20980ed0aa605942fa82a502c6000a152c46f0906040c25b84f882c711bc241856d01360e0c840847b07561edc350880d0556058a0b2c41301da154c23784830ada145400e86b1154e13e43508163054a2c6c11c8164896f14546078d310f8d11be25b800308de13e4275862707e21eaa237c4b70006145460787c30e4e110c23785b3934617d225bc035105511d625b8b4688df303c3e387710ada35921fdc0850a2a1444a3e8c1087b30ea435b43ab8aba13e4001857308f60eaa1e0c5110a1e0fec23a940e87572e8c3df92f681db0914123855d003a104c31182470d0a19a48c085f5047a0eac3f5876720d214440b2800307b211bc1e080ed09f21ae424185b3210a43b21d5c4130cd246042fa87eb0ede1ee43b38575047a000c97b906908ca059416d848307b213e42d990ed0e7242141e683ab0d7122362ba8a368cd308f41238413230215740b285f5003a189c00180830aea19a2342c23d0aba05942fa801d00661fac3b3876f20d21cec5d18d2309f20fdc3134623848a091c11e80e30bea104c2ba855d02ca007404186228cd311d40c58ae88b8b12ac38c86848b87090c2fa435384ea0b4c18284c0804717cc06485c30b8a143c901866921d600a43fb90c70f3243bc12a864324ca013c1a9873302c2008a438c20705f121be33387c890c750cc854484996122b0c55d833515cd20a696d87fb104f26441c547fba5b61eaca044193847629bc0c947f5a37a1e2a3f8c6ef0b561dea34ec05f0736171c0b590528bcb0ce4530405f80be0e721f7c5eb0d450cc63d7944282ab01b40e387fb0ffa1d3c82c8155033e0e3a03dc9af0caa46c44d785e5002a453c27d91d90e2619346a989a320c2004400986f1104e200494f87f50fe220a42db85350346069c03d83ef111e447c32492d310961a744db89bb137a0cc478648298bd6249a413c9af0cfa1fd2340c57122de07e2174c2e91a9106a60d48680902b2b0c47d8ae512d62e8455a45e58bca13ec2be86d490232a5458c8a6c901f510451e408981122c4a29fc0890a7d130604484c08fe3022457c418f8112063a3f4c0891435014604480508917022424545a9811216a23f3c08913a51f8604487e6837702240dd4411811210423ecc08910911f1604488fc8f3f0224590450d81121432048c0890121134e04484d2890f0224243476381122b3a1f6c08907d916ee04485ba8ea302248d2474781122d022dbc0890b6d1a7e044869e8dff022483746fd81122d5a37cc08919a11bce0448d288dd7022468e46cf8112345a359c08918c11aae0448cd28d170224461405f8112017a337c089101d19260448b788c430224508461f81122afa2eec08913f5173e0448c228b93022460f45c7811230722d6c0891335168604488708acf0224431454581121bfa28ec25f282111261e5932e888f1acc33743ff84e618f413a43e3a21a02249b88c20874702248fd80210d15023e044808f046d0e3e0e391a2832f065c4768435153d0c960a893988433166410c4063811217842ee85e3002a091c30b8619048a0e3c517819906420c946f6888d0746018c1ae8b5308424074407406386421d541c481d7008e041c3f0859700c50e8e0448015048a185c30c83251bda22341238321071e17842f189070b3210843f081d706b90c961238a2f071e091430c861704d217742ea85e304da500c98d83890112066426a83210eaa005413e82f5061636140dd81d7064a4f4c66f82b91cf10e3e1af826f00f209141348247047a178c0bd838f052e368466f934701060a6a1c7c26f00f2) (ReplayFast.packedGroup 6 0x6ec9a680790746091411e826f04ce03dc33c86731002009c29a86210a1a0fdc27e841f23660b442b3859d26a20e8c03c826b04de038c4f88297061a4e8498f91790636109c0fa8d050ece49d43eb90f51ca506ee36584b900f1067e33c815f080a1bb43778015037618ac44d859d048a067c58a807901ee03c431584ad0b4627a499c82c90c6e1be2202c19f145e48ec58a815f0af200540dd85d9048a08f4123931100f24fcc449826b04ce15144c18405059218bc86c8295110a22b436d8506880b48ec24b93f3271e0be49a88593080a135449483691e1e0c9421888d08377067c517850c833f17ac0cf415f8a3a19e42e4857903da19cc31085610b3606ec365865b0cfa015403b80131b12452491d807904de099c07b80f10fbe086c0af8b870b6212b20ddc05500ee004c6c4851d03da48ec03c8b1504de210c1338c19230a086c2aa8a072332101433c9005090e298c256419f802a1afc07c86c50d9615e4785867d0c9a19cc32481bb0f8a22149ea819f22a601e20cfcc6d1f7e407c1d48fe4832b10d40368b85033e0652276c5ad00ed13ae0b5827f1069138650690fe8977213c88a84ba89bf0d7460c92ec899b06644df44bb88760b4c51d44b78332231a259c13721d512460e181cd1195120e2e485a288eb1c64677428385062262237d34f0f0d0b8e1718a5a88971e8c2594445888a00ec0198e42888b2c4474d44438e32336a21ccc190b09009e01c8439004e262a21cc0370062387a219c5fd0bf217ec86f9378820f004400c8106882f3d3c30d441582261caa209c1cd017d0fee33390fd26250fbe67e80d91a250556254843302aa487a05fc707017e1e6a1f6d31b27fe10821d1c0f300f10dce71c8e8f1f164f1477142d788760b4c48d427b8ae215020f8c585124103661ef923b1346036458a843b05a6182206cc0790082268c91d898b07164fcc0798015033219dc1f880d90b0a280c0f842119c6e38f41dd8e38800f1e343b982d704f6001c10843259e1a0acc14e8e7686334e6419287b0837f0dcc0d281a307da2d8c135801507461c542e082450bce08f42eb82652216248432587e9037e195418c41bf837e1e7c78743ed802a125c2f388b4874709940f687150bce175c1d1821d0bda21946a643a38b2a16641d183ef23a90e8e35f83a287cb1ba493a8ee687a32e7417c43af869a508c79783c51e9505160a2825715b50d361a68dbd1eba3da41e883af00ed0f461a68dbd00823d221d7c057075e3d4a1a6c0652711059e582813f02ce0c5e43d93b482eb1f3c0ba4241954a255204ec0310482048c04e889e851b2e642664163852e058c21d409fa33a0c5c146809f23c21eac92a90331c1e0f24809409fa3020c5c146884f069a1eac81b809f23c2383a04fd1151d7a15d4731803308f2061c15f8c9d19521dbc004873b013e404a1a6c317051a1eac8174317890a20ca146d1e10712152c1c5800f074212143d58317109e405418b87ab0712152c1c5800f074212147c2884f222a0c5c8ce87ab0712152c1c5800f074212147578d67212e1db43d086b1057e4c5400980110a9e158c4ba85c11caa0d8c0c28ffb051a0d348498415061a0d841f2900f0fe21b3c3de82d307a10f962e084d508f21b5458743d9806e0ae494d4317a22a1eac8f0838b001e0e242a583a1090a0f642b1919d109e0f947308e0d01ca0c5c99343e58792183c7088b9307ca1ac46e643d99b1a0f2475d43d1852621c21e6c7130d9614c21e0c82925b61fec1c58389220612ec009854f26b10ed63af9094875715c42c343a38d8a15121ccc35b0e850e5600a91d503761b921c9c0f923990e0636086c70a8904d609a81c700da0e020ddc8970ba6176c2ab81bb23290e162c687f4870310a41c943719126187a1b4ca39142a29120cdc4532672066a1aac9c9138223244e38337839e2d5218cc7770e3634ea18bcf91030a3982173c5a506ee07e4340863f0ecd0b962c7899485c7254417d8a4a824304640904287850e09d2144c5dd04e907c67c68e8f1c7214647c0413d806e32743b7874b0ece1f4c15f86290a72138483e4129955204a44de833714b504a619e8370821f09ac09e826f0586194c052830b05ca0a240948013021e080c345824882530b0c144862f0ca619d418582e30cfa0c5c09e826f014a1c3c05881f10de21a642a286d3110a04a491180bb0df504a61248203001e04a2144c2c30c5e194c18582e304ce1c3c09e80b103e208e43a8823b0ac2011c10486f10d322224337937e841300841448236827b0b0c387867d06160b9c161857d016218bc0f89061109e003c009807b0de21a642a288850de604f40eac4991bdd064682d94548283337c15c93d2815b03e405640e1802a21d2056c0ad0cfa13ca056c0ad239e08ec0704129a7260ed2070c70f015a4714280816b0ca6235427980b107120c1a056c4f3015a024c070867d0e1e42ec00a864d0ca6453c353817b0332275c36086eb111e21d49fb81290f1e2cf2094c9192036395c7fe88bf1f7902b6070867d0cea1c3c85d80150c9a194c32a914f013602dc060824303fa02b418c830b24d609945c184df155d02b605686750e1e42ec06083ed047607f432a8653048602dc070867d002a19348a7943f02521b4c3758191111e180448c83a3110104a638790bb287e024c32a86530486)) (q (ReplayFast.packedGroup 6 0x299c4d2845486e3050c1b3837110d212621b8d0391d7e25e4733436b88da3b9474992751c750d9e218942486632ca450783410a8d0bbe1779004863709bc35142ef84de0d6a0eec49f039709bc8e041bf918a072a083c01506fe0c7c2f585d70bce07748ca87e90fb206fa07cc0f905de453c0568ceb0daa2624670810705ea135487f4107863602b46758ce1048601e44c491150daa0bbc0bd86a706de041c2d582411c0e35c46ee88bf1bed0c6e17780ad063614041989459140628ea198c33105ea02b44c2433185de0c6c28084d5229e43fa18dc0ad0da90bbe8a780ad06ce0bbc280831a85df453c00a835d0bf60dac19882470bb6174c177904d0d561f54256436ba29e0d742fd8015155a176c2e9837086cf51c4976431b8bbe0cc2181c8e900da256216ecdcb1f160f2c6e7429f843601641f6425ba6361e0482f875b20f1084e38d8460842319f413e419b8afe0b148df4143952a258405a811f148d02d64b08213152a050c05a8a9f0422066c4e4896128b2481c53940b58422066c4e48143016a23bc1818a730e0e096c532869105ba0d9c17a8667063618f414f436782861a441818a730e0e02d44778961038e20c43d3881b0d7618f4182847486371c6434142dd82862a5426e8a7f0dbe2a7212dc3030336272405a82dc8423066c4e48143016a0844539833514ca096c16ec4eb04e1096e4b08213952a129c4b08a570422050c5398707016a474c4774211833651644e441439546050c4e4819b952a046c4b04143a77a29fa05ac0b504d629ca05aca95016a066c54f40b5816a08444e440b5858202d417e8a4706c2050c98f82f5094a147c0e488ab1546455440187af22ba0cd4256934f14c902d610984e309ca135c05a42138d1a0b02108c11b0581066e54a8719058229fc8b4811b1391050e1b082c105ea0bf498f8a470cce2dec551814309c62a520a1c51f1d3e0d841a6911905fa4c7c19a8a4707f6299205acaa3139202d454e412da83e256c81241198cc218ea04ac00f0032084c3e440898be21c248fc4055886a109c48588c105f6240a00fd2db00f2005e13780e3074a4b6c079878f002e4d440cd821103e20b74203840d00aa02242d484ad0286007c08c81d8803f4b6c07180f30f1e005c9a8819b042209bc0f882dd080e103402a80890b520e9404a8941095a050c25e84f509ee08941e784970c9217bc12d801f22f2430435e8b3b08161e243d689b522fe28aa04ac0e325b603cc3c78017042209bc0f880550259022625f89410259015696d80f303360b74206840704de1e3c00b821103e23a649a880f7074a4524044925304d606b404a84c9097e01545ce92f30c9233cc7d6874911610b7696d878f26a20b7418d9149007e21bc50c431ba5b61e3c9a8801f11620c661be8a0927de2e1c57b42dda6224b6a108d2db0f1e005c137821127aa0194400895504ce29dc53d8a7906d628b2108d2db01e6066c20684fd09de1e3c00b8d91080e4d4407b80e3074a084474c8d05025a4524135808924a620040d680950992131400d921725e619240bc8a53061a00c45a14211a5b61e3c9a8801701ee09bc108914904d602240d68b9d245d084696d80f30336103427783a50a5a1e3c00b840726a24c4409c92f304d6266432481d985a60be20cdd2db004e0e92096c31b13fe34149948d1a802f4b6c9a693f3183217fc301851d01e24d4403283a504d622845958a091832180c2ff88a1002e2cac0cf86f10db60d0c373819b05f207648a993b709aa125c45080170c7a2cac1e8819f025a1bc436d821105ba07241b38a43017e292216ec93703860e4a108c3a3137905a62ad828b046d046638d9464821b46041238119282a099c13583fd021a133c0b4410d87e64e341238119282a0ff47b693b50bd617642bd823d0b82099c135867b200a125c00a826f26fa12b416e845b139204344e789f513d64fb20b4c3fd1eda4df41f9938d0b8209bc18c867b128e25144a184a3021904662bd838d230209ac1238119276a402c2bd823d04ce17642f583fd07e63db410882eb090e15ec13f832d02d21b8c5664211a71a09bc35981db141e109459485470682084208cd00b0af608f408c839d0bd60ff47b6848794ce34021cec26f2382501c9ea4119865a130c0b4410582320412174c39b073a155c5ee415f85d20adc0af446191261a2220fd17f265645d2202c26f04d610c44e482c114e610145518341240e2a52202ca73139217ac54a8e9f2256047c9ed8cf1148d094e39691e904a50e8e1358953072f046c536439392c6257405f8952866302b443142ef872602b495f42d184720b4a14ac29504e90a7e35d8331107d055e0ab898e853b005438b824713d908466d88f3d076e3cda003c29f000d04f6230813c826b128409a41f5886e2dba0ddc02105dd067e17a884a82bf0e5c14e82e8804f505458a802700f2099c13582450b82057c1698ce1232601e413783a30876066451c894d144e291c4db8343039217cc33d82110c220eec8a5415f962a009c67088a100f2099c1d1826b04de08f41229311269a125c2e084d50d9210ec1698a27148e17cc02a819f05f2305c0af852d1086291421c8520833f33841b493510b8a1c643f0415f892e305c5ce852d035a1d54196832e80ab003c02b805510de0be49a84027a47615e40af8b15033e) (ReplayFast.packedGroup 6 0x48e05894068223212489e817681d30be437a936d0b2a067a067c3e707d215341e940cd96760cd417140a7852e370470c8d791bf607a42588d92808f07fc023409d8dce16bc9ff859508d5017e2e3805f02222132043c83d07c502067c586b1204d01fe2b28eb68017381c82b8dca800701447e182771f82000c7768e9b04763dbc721941f0ece1dbc3b9873b0016092c12b8ed10b1a083c00288a8801701447e182771d36000c776823b1c86507c3b687a10ede1cec7b78cc7010e101c931830d123a0ae44548001068a0014004800b00fe02041b081cd01d20272043c2771d36000c776823b1c863f04043891d1441021e0018eed019a3ebc931830d190e01447e182771d3608ec721941f0ed6204c7b781e3014e173422b808703162a0451681e1096629f2043c0e300a23f0c13b8e9b00063bb411d8e43283e1db43d08f6f010e43241a440a780063bb40668faf24c616fc0288fc304ee3a6c11d8e43283e1dbc39d84451ede331c35a8fbf11a6144c06789bf014e0014004807f0102064c61882b9013a06f4074c147054a1cfc1c740cf80063bb411d891c819b01447e182771d36000c776823b1c86507c3b39069088a1694423808507560f5c34090ab1f7d021e13b8e9b1f8228bc6ee860b13fe000c776895b076e1da47d287230a864acc7684051800608f477640039ede0144721808304ee3a6c0018fc300c63d141568fc10306247a028c003048e3f0a001c0510b4e09dc74d8571006e033c6ee81251e8a0acc0ef908d0ece1dbc3b6876b0fae1d2c39887971026497c117822b000a0024066808700de048c0e0800301d21cfc86385cb04aa0b6417f41259f82033c6ee82771d36256c2d383cb1f7a1dac4098f6f21ca19f47e240cf80a209dc74d80370ae23dbc15c908d0ece1f5c92f8e43007a301c00f405184ee3a6c0288fc5019e3d1415a8c2f0ed6204c2d390e51edd033e0288fc505420c340678fbb208a0c1493f40cf84ee3a6c64e876d101a421c7b7405185420c3413b8e9b0ae218bc7e0803700a23d141618d6305260a3c768801300360b540fc87670ee6302403b8ddc80a309dc74d8fc10e821dac4098f6f00a20cec882405185420c347e082771d361d043b7874b05660bd40c68e430ae2014409292e30292131c7dd4051831a390c13b8e9b0ae2033c0a5846300a23efa0a5cfc104ee3a6c150830d0566063472187410eda1e5c17a8fbb24fe131c16a82ff029336240ef405184ee3a6c15982db03be03cc02840cf84ee3a6c2b8818d1c860a847b78313062a3f043a0876b10261d9c83487d7056600dc2d38cc710724414381860d0d6a3efc1fc8faf06ee208461b90a3095e033c0898fbb05b610fc0a581491a6e162415d42a19e320c3c7b7418d84ee08940c641478292051c7a280b11bb909de12182450472390c7e18f6f1dda00c448e82771f8a435c3588a4c84ef09dc78c82c50c5e15fc121891d1c8600c411c8eed048a3f0c321830d249e0a4a13bc243123a390c01882391dda3dbc1228fc30546498418782a101fe157c3c287831f8a382c353874b0f221e842bf861d0cb618cc13b834503d20bec7a2436b931a238a153c47b054d0d9e4b1833f12990d6e51f895905fa29b2181ce31030a3ce20e1c1cd0386235a0efc14d1bb906fe29781de80470d6c549836b061223a4011835b12b21c6c0a1836f06ce19940df8c13019210dca2a87fd20b20c0a1b7c8e906b6008c0a182651462270c0648357086e1c244ac8499110621fc5479455214a057409b8a6086d72bd4011c8e902860daca2c8265146228fc0118a97277a29e2011c87f110617cc384817b14f201c454884d916d612cc2f2802286d72a4c1adc35b06d50c0e18180ea86d72d8457a436784ca28c21adc71f14f10d66031835583d2092216ec41905b90bbe4d4925503310ba67478dcb1d9a3e2c016804f06b1055624282e8814b11c454d40739c723e047c485491f09018e03180a502aa01cc92a867d175101ce031815505de0e64039431ba302007a031c1550e3a018c4fb853080c7018c01385e30bc208f41af93d306ce424433e845b0a122cb20aacb1502aa0dac351415586d614f41b5835b02aa06641b5831b05de215424b81430b820fcc33d83551192271c36b81cf087a26d20aac1550636215420083fd10da17ac0cc842e82ab1704177836b0636050c1c885eb10aa10041fe8155033219ec4e588c90e0612320aac36f05de239c544836b02861c2417a815512ad0dbe42a840107e60ff436b85eb06d60c6c0a182ef05ea0b740cc847f213e1c2433d893702aa23220efc36f03bd0dc602b87e086d7178c2f0893f05de0c6c031850b00f2018c11e85e30bc20e249e983672122136c835436784da500218dc1dd05de178c0cb42ef81c609bc11e82ef04d60c6c058853d014a0fcc1fe85eb058e402c915836706d60dc4533867d08310dc6071826f047a0bbc135853d063602941f983fd0bd60b1c058900b24560d9c1b593b521220c9c33e82c30c5a0dc21b3c31b04d602c413780a507fa14f4805922b0bd60fcc177823d06ce09ac16380e306d70dcc1a182970a0a06241d3436784d60bbc18d80b104de02941fe853d201648ac2f583f3127e08f413580b120160b1c137836709a21bbc1138a0f0c4a0f246bb4367802a402c13780e302860d9c1b583430662)))) (q (q (q (ReplayFast.packedGroup 6 0x70672d8c3f037b19f4718419b8f1e44820c9c0fb02024a7c72a418d8cfe00ac65b8d7082ab05542f1831a82ef11246f583b31c0905560aa8027120e018c1af827c82ab175403180151999052e2b58cdc8263015409685eb25d904b603d91808213109c21a88e680ab14dc00a857b00c646044d1812d00aa24842ec82d7134618bc3f6831d13d20f5202ad2550e8615ec8308013001e268c096838d23020bbc29b801500c61764098814b0212219c5958ba9082a1c6424b8535034e1b0c4c080550c0a09c202ac4471262340402a842316661f341b291d308522c020a5c9a30262051e03182d2826315ec4d1812d237e15ec1c689a324aa018c21d8146825f2b14096c35f24aa04c44d4806300e60b3c09681990296246c097414ba82a26a40cc813100c601cc167812d025e051e3a189a9033214dc2e088f90dae051c47f88f71196233c47984911aee17cc58341478332170421a918115e62b1c4f081c323e61c1c1a08d7715d603941544131935214dc0318073059e04b411e800b0262285c36b82270b5e09aca1586ef00160664194907f01d20fba098d255200904be33d89b680e701cc03182c90c2e18642e485e10b4504261468ba909564a7a039c063059246042f5862d0af60fcc92a812f002a2654265865b0c5626a40cc91ab001e0e34096823d065201cc48d874310020ccc1d08d0080e7066433d807313c6276c4ee84dd021104be92a89a90af6018c11e838d2302402c9da8f6d05920c9c03185eb001609ac83f887107dd04b60318325055e0ae41518e7481eb246c0f78a44814b481414f400d825e04c400640a39fde11a47fc405388f6035a017c04109d9002e051800300160f0c052902500a6028c0178eb51cb627fc005800301c616d418893270dc21dbc002873102361162052c0a30006002c11e83c300a600bc05189ff01c6396c75a93291e05028e017800b00a6038c05180a524aa3ad472d8065161a04b43b7873b0b22400408183f10f564042052c0a3005e014c00580e3014a03d44ad876f0e76051c1fe83f11cba327c80141478016028c05283b724aa3fa404f83cb203503d692a8eb6814b159405184d500160194029802f161a09ac07180a51c42078c4ad83b70ede1db47278731101a210c713858d256e0f2c7188e570cfa027c72f890507e228a47298e5505ce0554a03893c814b028c05285650146002c032826f028600bc58680e30b3e0f2c3c98eb11086027c5c78e7107e2013c756837720e616940428591081e1ccc0aa90690eca1c84757844128dd02962b2800b00ca014c0718a21194206141e5879d0249028e005806500a609ac05182f5005e018c0528b0304de40141e5867b028626f43b089c6814b029481240a38016014c032802f04d6099c581826f028619ec0a589b5137a24dc2f981c9031a401486688b3085d00be4d1800b00a6091411c80e300060524017800300ca0f0c9e98da1268e40945a180a3061e1a9c040819b1225028607a868b10be1aca029c0bb016e09bc4df826704d6091c516814314d217cc029940106820cf45408cf11475014e05d80b7137e002c032915707964f4c48681468017002c0018af101c6014c6b880a1032605dc6c541938016268c00140a19c0a014e00580030082262c050800b000632dc07180531cba3adc8128a210ad6061c650902103070fc480140538142002c0018cb701c6060c1f880531cb63ad44fc900080a7002c0018cb70082064c1358b1523ca01dc0298e888327002c0018cb70082064c1358b1523ca01dc718805380a60f448d582d28327002c00185650142060c1f880e3194228840c28f808307002c0018cb701c602940c18e5903263aca0c1c00b000632dc02080e3030638841358b1523ca01dc744805307a20a5c19591ab1d71064e33d8a208307002c0018cb7014a000c65b867f19761dbc39d80e3108a2c5471881e52476397a052c0e31cb63ad4655901e8143002c8f080028017002c1c18b15269a060c0de81930382028418880a5004e160c9d881df03b23e9a0efd0e3095a0f7422141d9908609ac99c81d881432c540de80f3038232d413580e31c423ae423d90810d0e28743dd87b70f6a009c341874d0e7a20344098eb70e32028466186d905a207aa0e0c383003d06f61c1819e8307002c1c18183033f154400f41838016064c079838313fe4fcc07b80f101c6067c0c18e211d6a0614000873d0f762cfc2338471002e3abc27f8eb083070e0c18880f301e203dc4ff819f01c6119c2388183047a4ec42068411283a39520cfc38301c638e47478503264e3284233867b1f0210447c2419380162c5407880f304d6099c1c1801700ae210c1378143145a17cc53489550392038c0c693ef14120c643229339170e0dcc93186c2831b038c71883030e6e2884744418381e6038c12480271555002e0058d8b0076060c05b80bb031a381c4df826b0476372c6cf85a714d20d04340418d848e060e7028d710016362c07181779b960614510400b848605dc704857301c635c411c8245006a002c6cf80a31c0d05de01c82431ae208e41228b3d1b96367c7038185254a100c6d482c5020904b60fc812d1995052e7af867b1cf624da0a4c56f0ad240920a3c26b1c490496092826b03ba3892092c77d280e034c0ed93b5201609bc269801f0ff60e2c38c801307c5) (ReplayFast.packedGroup 6 0x26c1c1803f081a1894266403f94f21a8420340358efe012c01a8dd301b23ddc84087b3007204041bc803f00ee08e4024404b805615cc2b68f771f3e05540988f8a806b4f3c163848f1e7900ae01a802b0efd00d601a802b1c7a26a40158e3d1f3e3a542b8803501b2374c01681f90ed6204c01a8043233a3aac8d583f51f323e8494e8f82805700d406c8dd31f16038c04d802b1d2a01fc7cf857119424c9c1e38f830c4a0fc4092402b810204f44aa803501b202e46e98cb10106079c01480e304d632f44a982c110ae24dc3998735005605fc0be91650e5e1eb4037804b034104f601a80fd81b20b1c79e814d1ba500d681f8dd3033e3ddc09e8f9f0ade03f481f8dd301e638f44aa878f1e7a038c74a803505664234605876f0236202209ecf8b207e374c093c02708f903f69e98f7701c603cc71e80fd047a091477391cb1d2903f607980f701e203f47bb840d033e3a54188932308ce3e842088f9081fb03f474a8245276103f69e98f770aee038c0798e3d080e4ca411e8ee6811b0ef47bb40859f163ddc1de8dd2810308e4773407f80c6036474a8dd31e7a46041f98f831f160214072823d05660f9203ac1550cd501960aa8df4809f055483d404d82aa1ab201ec35d000100de23d8a98806700cc0148d8a8057013407e8720800300040158eb51f160ae40008037005605548128f030b4e3ad43058be0806f05541348001204a00ac75a857104760544003803303f21dac40980372002498c186876d0f42000c7c582b9030a0d2c04086b508be407a01bc15500024094305909a8003013c0328075009e00043058a2f006e04f4001403782aa00ac03f804f006e07e43b5881304da01d40aa8ecb009e0004015807f286609bc3058127103a02341fa89491dc5007601e801c827b16d43b58813103a3682093d09b103a3bf203ac23b00e903fe0bb8dee80eb013c032c0070002182c13d404f805628bc6c583c300563a3c0278007030a05545178d8b0052000403f94330c16000c3c983cb1d62027c56a8ead07e2471c40287591395013e01581551bea09b403280031d9601d4027879280eb01940018e8f07be362c1e58eb1013e3aac0608eb3100a4bf2032c38325ca338c66f404f8162049a000c02b02aa000475b402b8486013a000c15500023d8c0a880030ad609bc30580370056381c91d807520520e1476c402b82aa07cc0008f6302a215ac0a4876f0e760acc0a5800300ca05346f9802b01fe001a015c1550056052a07fc09f006e053c0c3902107e2400c650806902da040407f815a800315ac0aa8b151c0e00b409e8cbb0ede1cec000416d829e061c81089ef03050006003802d1f1a242415c800100da053a09ec15502962c54703802b827a00ac76c414b82aa406c51783cb1c0d04f60328df307862f4c00190131d56265c810813d205100ae0aa802b0c1616341e18003132e40a415f814a82b7404c1a38f2882a30e0c5178311060e014c00f89070421053e96e907480ff15ac03f4149a3d63ada093c7172225013e0278cb704de00ea027c04f04d2049c878827d2636007a093c04f02aa2712027c26d016205540279025058e000c1e18e06809f055416380030292001c305804f24a208e46d08083212a205c39d88a927a5013e00382c7000600d4305826d0472013c4a780b100a503ee0aa841c80af0554124404f9e0a0a9c771403b9482007a00ed1b7003d001e00e8e57000e19f402780090706067c7188009003a395c003804f1c422acc72d8009007601dc00984670752395427f8e4e807700241c18057003d001e0278b151cb60024027801d1cae0e0c7188007033e3882003c0091cbe15cc01d82b50f160ea43b3876d1c9e203407d8bd3090a389c00384531c5503ee72f8009070639545ca8cc8809f00241c19346803b00241df8e5a8013390c0028e57001205440a78e31033635c2004c04f1cba007472f818d1c4232743b7874b120a001472b8473024e03fc71580090eda20343b39069111a3954721849b0d5e39640818e5311d6044a027c0051cae007472f818d1c4232744468e550ede1d2c4828473024e03fc715863901f61db43cb80631c620bfc16a82d30521007672d8e43000a395c91d83cb1ae10016721816d247612240b681bd02da390c8d5801309fe395408081931cba396c0c68e210ad648ec6b882b30e8200740ad87671cb20014027906908be389c72994610b4a316a0c9c16d1cb60634710856b1c8648ec6b880631c620acc0a6819320ea495433d418d9346390a0b6ce4302da268c710416d9cb6397c64e8e43057e15d43b6880d145239540c681c1090a12240b694151cb9070664e876d101a0afc2ba8453249a38aa0b6c18d02da38e20c6cc9d0ece390c15f85750eda20345148e5503c611e472c810324aa394c72e83770b4a06345e984851c4e114c2c691bb1c55063672184791cb2495472e8c9d031a0afc2ba876d101a28a472a81031ca6078c727858b05cd056e0de8e43038215f40c681fb0eda1e5c3b3856b00ca078c0a68d51106e12248d58389002613fc72a837908c61c8472c80c502b60fc41fe8e531cba169425a868106820c020c9c101032639540e181d91cae121424441d99ae20f2c72d41c3a476390a0e0ce43038248ec6b8419b8336396c1d98e4e8383070c0e0814f1cad070e923856b1cb5)) (q (ReplayFast.packedGroup 6 0x12c00f880100b5012e29281550286018c0969255033219ec53389bd138226ac38580cb126e05944dc4041808204b417789648083018c00f8ea90c8a237a01dc1550286018c0cb877704e2149408440398cbe0d4200bc0390076210c00b403b8082099c01c803b060a4a9c10d403b80720104133854b25d100e602080390075011611b8021052900ee01d826f005a402c982800b028610c4860403b84d621440168fe701a2048c1cf826f028600b40918063001619f401f919b1a02109c6f986710d622a3201cc04100c6092417a803b005a099c13593b52016002c13780150a96155402281db0246023c331877d10a21f74245867d012e08d43a38453028600e43078df2807300b480593050016038c14b8039014e25fc83183b1014619c44168e50808b0114016826b20164c14005826f02864fa4137814300c6002c06a87d5093233541ed8076808b00fc137814300c6092417a802d04ce09ac80593050016012c022801d0c1e0f246ea404b892e152c005826f002a498c22a8935080a3a444af404580c6002c13780150cfa06cc198854b01aa22144f48420808301042aa854b005a09ac9da900b260a0054025806f0c9601f4016940704de050c0058045007e3cfc8cd842713822a341a08a6a80fb09bc01681430a96155400a93b50c9609ac80593050016011479f8cf300ef10c4850406f8096092402085550a9600b413393b52016002c13780e31086165403781db151501be047911b0d65012e0258843021a007a025c0410aaa152c01d826b005a4ed48059305001609bc00a864b007e17ac0228ea307fa14dc22a900506620fba022c26f0286002c0168427086245e4a038f50808300ec00a8041113600fa020c02d002a01040b3803b04ce09ac80593050492012c2b085bd0089012e32b82d2808b09bc0a18cf3001600542b0908908aa478c2dc82d314ce192479f88510855010601d802d04ce4ed4005826f01c60054421819d043a087c7f3875d00320104124826115150106005826f1136027426f403f801600b41ce403b8aae00b401f803b201626942a7826b260a002c137864f059624cc1399005028610c4020403f807600b480589a50a9e156c2ab826704d64ed498280e3052e00540318249011e498c11b81db0f82102403e8d150a76500471d8e930a363e6a01dc557005a099c2ad900b134a00ec0318249276a023c0ed92630a9e4c1400a8d150c9e09d49b0869a80770b2431782d2805f0cb419382c519c100b6016878f005e00ec00b87191efd00ee3c7800b005a228421c8551227e00ec01f843105a63722020c63114e100fe137814280771e3c016868700161614017934d27e61e3c016826f1142089c21c81dd00763d1c8e1402f8f1e00b400583df005e228421c402fa3c200bc1f880f70fb900be8f080f7005e1e3c1ef810d008201dc65b93f3262203cc016800b04de22f4204858509fa13bc0bc8c91059a057c4d0842715b225a408d89d8805b03cc0258045004e00fc03794130aa248ec20693f3262203dc078878f0ce619e432483810b6e172425e81390d4a1b6c85684ab18662654237802c80df48ec00f404ba62203dc07880452476002c13781dd27aa19e43ee84ab0fe20dc400f4045801601144288584808b011442881cb001501169a68267227e035491d878f008a093c3ea885b044e0f7459582f9075d011689f878f008a21443c7804b09320d32025cc330b2e1e3c48b923b001609bc0a184311ea23724237863508f9011642d8c18807f48ec203403b987a13fc242854b03bd00b637e82c90c6e1924169402b87920076016801d162a3cf200ec039003a3e2c0cc803500563e7c71e8e95056600fa01cc04502aa3e2c01680d91eee007401d89bf007218947d0808b08f901167c5801d1c7a00ec4df80351d2a3e7c3128045007f156401f8f82808b088401dc02d01b2007401d840d080e00fe7c5802d01b23ddc01a8e9508fa007c58a80391e7a0acc7d08c0b08ce3e4424287e480773e2c01680d91eee00d474a80631e7a11f400f82b325ea302c7cc846707ee3e4461e8485121e438a015cf8b005a0364093401d805a0364015801c805b00ac01f8f8b005a3e7c09893d2805b374c9e9803b284200d474a85711ba64f4c01f814300763e0c01a8e95005a07e43b390691f1608ec21390a31dcd00ee01a8e950ae217040168f8b1c7a039401d941f10823e0a01fd3d302aa3e7c6e980351d2a00fc71e823b1dce169c3058b7c807f00d474a81551f3e15c43058dd3005a3e2c07290d51f0600ee04d8e951f3e15c401588e5264e0fc490a40359f1600ac01f803b009200d44e290f0806b00d47d0803b008a46aa01ac06f007e012c3bb803b01b2374c7c582431c7a0394014802b00923e7c79e82b7006a0cac7c88f9902063e0c839840f02e901be07e803a8097090c71e802b1f1600ec0248f9f01b2374c015823904e21c14773404982aa04c201dc085005600ea01fcf8b007e3e849288dd3058e023201fc039058e3dda01cc375007215cc84087b30f761dc464e8e95009200fc79e82431c7a0204128854b00c63e7c01a8f910fae020c92f91f50b4e0c341258aff230a3c541068ece80930e0c9e9403f807e03647bb93231d2900fe06c8f770c8e3c5417a8035007e3e4471e9149047e27ca01fc0351f2209143238f1508f6) (ReplayFast.packedGroup 6 0x18c84785790bb20364175905f034a06d40aa80630256015442d842103e203fa093c5eb0011016e02d8127271e02a2093c01313160154183405b80b6018c497405b80b602a6031868680b700240aa80630c5e08f487e885b182e201c0508127267202a402d808a824f0854045412595b607c2091c00907ee4c82087c43717165152004c1550012034e03181048013091c12280d3021e001e0048006821f009c02840d382aa091c8e080d30a1612da069c15523820144122823d00c646bc65a899302ae48243718d3a80a3018c34391810af20554031885b01a649f48cc824700a226c4190877a80a305548e0805100c6216c069850b0eea405c1df901e814b1e04052410d845a1252085c5f7014d034621780d111b24302019c0331d160abc749403385720acc79d400b801600ca024c00b009103d600580f48213002c1b54015802a084a011c00b0045041e00581be820b002c08340f9801603e2080c00b1b2903f60059462804b005401240f780162052079c00b035103c600a8d8481df00540b940e5801611fa071c00b1579030e00580c281b3005429140d58016065a069c0150ec50346005896e8197002c46f40bb801625da05cc00b18e902de0058964816b002c47040b380160902055c00b1235029e00a8d448147002c45c40a1802a226a04ec0151125025e00a8884811f002c95e408d802a217a045c00b04e1021e00588fa810b002c47a40818016240203fc00b11c901f600588dc80ef002c464406f8016238a02cc0150ac100fe00588f28073002c4744035801623b2016c00b1175005e478800b801600b403e808500fa005c005914f03a600b438c877d0fba458434e802b87821d5c3fd4017807e002e005801703ba02ec01c8077006a09ac00b800b0056022c218897a806b1c3c037826b04ce00e4031800b00fe0c2c040810f273633ac2e78695041209241638129006a02343078058810300b401c826b00fe0c2c3338267276a005c03182f31086020436a8ceb09aa005c01c82f5230e007c24b82c7125a0da2040c039005a19f451a81d480df00b4805803900c6020200bc02d00de034ca03801723361604389826f011e027c3be80870ff5023e00f802d00de3f9c0689407002e1b442c0406f802e466c8ce86a70072018c121882f047600e4031802d00de337c0158da1057235840fb401784d6076c00b87dc811709bc0dc8278802f00ac045802d0176501c805801703b600e401682c7003e122c1834017802e0d0a046c26f1341022e01c802b12ce50040f48171002d00ae005802d00560072042c4fd1ed90206887810f036501fe01c807780c601dc1aa4039807201f6005826f028601f4218803f218101f62c2800a80ef08e400b403f805a02dc45b40398072268c01f406f801600b403783bb266901be005802d122101660168035003a0f0c7bc403f8072090c016900b03b61df49da84d3003d00e601c81db005a1c643ee8267007e3f9c02c819d0446005c172403f84ce00e43be905f03b61f740f680bb016602ac05081af04de02ec9ea800a807301dc0ed800b04de09ac03787dd04ce00e405d80b7015608ec12380ef27aa1fc40828ced05a60b24284864f2122130201cc77d04de050c005802d280e00fc10b919b208251dc2138a5114d62a1454689c100722a1a03cc93707722242037c667101601ba03bc07704de050c0058427005a501c5414077817629e2037c02d05da0bc409f810b062d01a638b8e6e80ab00b403c401d80aa360c9e88069058e43c400e89c50169007602a8d831b96007430782451ba901a602a82451b05015600e8dcb00aa08f46ea860f047609ec6b54055a7a6366c00e8dcb00aa375402480e313524f146b540559b36372c2d3801d0ad6183c2e588190ee24c92025c155286501060aa8adc807705540fe8adc8013005c004807902aa09c40aa80630eee065c98d803b23024b64001403b82aa018c3bb8197263617ac18f809d034e10840254009847a005c132825d04be002403c803a8013097c12e823d002e51840a38579008200241c4801e8083005c03c403ba40a002403180150b361e042378283007615ec57b93d28077055493e80dc8013018c00a85e90bb20024210859b0f02096c98a91108013518468085eb052e055400f92d90f26015429b83fd001221b40c581b7053500ce8318810800f005c031823d007605540a1803304e21ddc00388db0be60102003c0630eee001c0348a3312be03240aa814300c617041c787451166208c5508703246901a60aa80630286073c03485f305d2264c0c289b480d305540a185c1085a4542025c1550286085c0318777000e1704020806915122a84381848d07223404025801e80d305540a185c1039e10b4585404182aa050c2e088ed0e12184c41187ff0a5622ea019c155002e08f401d80070286170412582650a4a0ba4020803311c6239c47685f103a20d3c8a888250316127425188c9045a485a019c525049605540038063028600cc459806f00ee29ac5448db90796124a019c0331d6a3c0c7028ed7010601a4299407780de29ac5468341066a270452f84eb22f101be0aa81430b8217c40378a7514e21c0c0e79151091a0e440bb406f82aa050c2f880070b821c2c8a2848d10460e443ff801f02ee4884025c18524aa06644e3404184960ba429280630082))) (q (q (ReplayFast.packedGroup 6 0xbd400280030082285426a819880832bf482a8b5c807b255408d8a78802b0004010801501ba00f200ac055002900860218020807b29dc214807e804300142e88057007a07a4010826900820fac0088019144501062aa854d17950086136803d03d2008400883eb06161c5c34f85bb23d9008601e81e90082033c16385d1000a4384101854b0a9a153c1f58019004209b4848809106160a4c33382f3073e1d5483f8bc6808309442a6931107d500f688a804d04fa10cc020803c809b055498880688093031c075403b80ae001602a8005060e012c01d871d00b6012425585c68093001400f403b809600040c780b8800b0014060919c800b00ec00283050241010e2fd804c8077010c11d800505ea00ec136830b009a17e413685f7014e125c4fe804b04d21c5c816804f0002034428b89811246121a002c00500ea1c5c07d804b053a08ec024827d263640b4256820b21222492024c29d0e2e0184450857d15720482002c0750e2e012402191ab00090126255827d20be007a020c71d00c100de3ba917d140100ce2538a788063022c12b80c10491009e5b8808a804736e401980231b6601246e180311b6e009c6df801d07b23602019c031004e008c6d980490066090c2044033804612ec6d940319b8200740138dbf0312008c6d980491b86159430784bb07ea35a40188c81076a20646cc8771047203b46c04027804636cc0248dc3004e4a3c6b48dc10aca183c018801d030a2b546db83f10975009e6e280231b6601246e180271ad200cc6db81031b7620b400e40339ad2008c6d980491b860d8c00e402780463aac6d9402387063aa200ac4bb04f900362f980c906ae073c880810f087a185401387f71006019c03590c721de1cb42d38083001a058400a89e4801b0aac1528c09001a1de200ac0c902ba05641294009812e1c3c366400580ca1a0a001c097000600141ca810519e50016031809719d6461c04b806327361f44001809700c61b5400484fb095a1c3c0f48005053203e40838ceb0d2633c49cd8b2306120bd40728023045207c400a402384ba0d4a00ac4970cda00544cf400981f2025c031800319e24e6c38788a303d22c8c18283090fa203940a293d50012023c144400984961bdca0082e8800b000c04b800513460b4a002c003012e018c67586d519e21a4c34a8093230e07a40318eab020e092412c83528007025c02f8ceb230e010402a807b012e017c36a80f90e1e027c62187e700060e0c4d18037001224b41f880ab01fa00147038df70a32362a001c097013e010403d8055004600cc0558053000500ce02a8032813f0104387809700be33ac07c86d519c2041c17a807b09aa1a5434c939b013e268c01b80f5049209640b1409f80aa04a49e94041812e010203dc09700be33ac8c3809700be1b5427d84ab012e017c675844f00aa01ec04b80b327be29e203dc4ab012e13c4050807b0af60e2c04f87ab104e33ac36a939b002216ac7f0804108364f52050c07b071102761368022812f02b432a8120812305543884047817a011a043c001011501ce0aa870080a3014432e406182aa186a02dc15528e5014607f80068013002485840379d56265c36a403381ae0af49e940158006035c597846515f5001e09380070029009e21b819116d9001e02a8247048a001a00ac02700b6002403180331142014406f8ab7048e0664019806319c2016c00480270bb217a404e86830e36018402892050b36028400a8bd3023202941458245006e125c83f843b14b90146019806300b600242ec85e9013a1a0c38d805080c30554030808a80b7016c013806101fe0142030c23d0a49016e00a84ab20be03fc0138155240a022a019c02702aa016c303803301fe022a019c01500c6009c02d89e70af2181c04b86ef092e05542e08245047a43dc045831f1326068c217832f024600ca02dc0150cf2120a01bc03701fe01240aa80ab00aa09140a04037806e055406a403780e6005401b8049003e15e40aa8063095601843398181132a284c6198ea900b60bda039c03702aa51dc8d74037806e01cc024815500c602ac02a80871d520ac4140408780aa01249e94037806e05544d04073804e00540aa806328ee1c6425581d7233245844508475012250ea013c02702aa4f540f8947701e6016e4b88037886a028a013c247002a009c122803700c6016c65a862f028246042f585a280b7016c33d8199136d016e12280370d52280c92a800300a605540a18ad90be2135400a84970b82148457180ff0a5e036408885eb14f100de12280a900b6005424b815500c61c6401b87430a6a069410380f700b61c6401b8535025e018c0d2874300e604947d3405f82aa034a01bc01500b614bc03980630b8a1c640549255006e25ac0438ad9026a2b7a01bc003006e017c00f407380b6018c400807324aa1b2c4ca839b003d01ce02d801500c619e4054849702aa1d0c29a81a5040e01cc00181251ebe11dc07b412580c621c207fc0630eed03660a1808715b2510456140a980c63c3a02dc063048a3c3c00a8155092e17040a18a3d00fa0cdc522405182aa022a00ac0a900c601442bc90db0012176400a405180b617ac1e6805080b7055404580ff02aa08f403190fd01b2016c1228055024a0ca4787870d05b903fe031885b0e32120a06cc06301b224bc02840d980b6) (ReplayFast.packedGroup 6 0x4405b80052166458a008c02f039200643858437085e14a48c487f714ce431c025800d14b2463c4dc400d84fe1d740d68326800f00bc0e4801927861eb43ff8049000b005c293803880030034003802f000600a400c801d000a00d44688635018200045f687a90f4a1e54863804b16fe4824124816f04e609fc37781ff002a295410282e0800305ac8f18481000e0bd40008f50800b007400180290032001424c84a5152e00e489680370036509a002c02f00520034002808701820074003800306f60bd417e80090642004401380cd0cce02540188257004a2e72018c0c1003209240ff8895015e02641f083cf011206ac546804314bd0046014802f05fa002400180b509d6032a002c01d001a001c01780030052006421b8011002e02d427184a5067e05ac50a800923c6269417a80cb000319444d58005000100760098019005e00a4385801d006202ec036801e806300a42548030803b00a4001803f02a6015400e403f805e00640e4916302f64efc73280351116221c0198a92801b00bc001801903ba01140048a7d00fe2a0401f918f27de26fc0068af7141a4562006c02909d62c748d3800c8097089411890ef00810116014802f05fa00fe0ee800309c100360ee8a7d10fa0032016c0c904ca0102014c04b003200b401f895f086e215c429800312c6011449b9173005225441328137008101160258003007e5164132804112aa01148e3404b805e0064016803f12be10dc003885710a6012c001896311220d9c8c7893712aa03044ac84e3107612cc17a8041004f08c4013404b800600fc4af8019005a10dc017915908ba258a01fc02b0032000c4b18703005a00bc0e689550096510ca3b8937009a257401f8958809b006400189630e0600b427791f31416255a025c02f0006258c1a08078809310bc87540458012258c00c802d12be215c42984d521d612cc3fc895110361a4419c864112b100ce3d68745039a129c019819480870cd48c44033829a045408e80eb01ce01240194041801e28c44a58041023626d2020ca311296516408f8008807f45fc3d687a3068213a434780bf08d21132006c01910f201fc0068a2c80772b6c5464037886e00bc41d918905ea0d6c4ce8335269e2982018c4a71525009609d813f004a1d52017ca69006251dc5368a71006200bc0bd8019000629d4381806f12a6071c43988770a4e1ff482c810913aa0934024811d022a00ce06287248063254c1cb89bc805f01bc21a8018805345cc3fc881b0fee1e6427386910676451c8ed90fb07fe0022013c16b005e0922010c1d702d62dc441a920109d608c408982850dda1bbc0108bf904c601743c0810d1971008606d8025064100260048021005628e2010ca3b001251dc00c807d0042009c4074021804228ec03e8009000647cc3e5896b127206c44b684e922fe104c3d684690895009e1b08003068500860018a48801328fc0148033147200240138019006229140038003006e00fc040883b22b20cd40108084806f009c5138009148a0064018803314720744a3688030f5e2fb48c480290006001c386802185ea4ebc11882f90dda1b8c37781bb012a0094124802119c100a601489b6806709940138a268013291426b84e30052001c01989e313ba26fc34b80088067000c46686dd018200ca013c029148a00dc26a84d7004e00ec028869715a24ef44ee403b804e291401b84e3005223344f180710db900de03e8019148a03f44d3402980060064018802902f6046c63d402980fa0c3452284e5006e00642f981c5006251b43fe881f20b21fdc863870921de03240fa89a7246a079c04185a70052275408b885904a500de513800304ca28e452281c5003200c4272946d10061ebc8bf8a48806713dc0cc402380aa008a018c43500f900ae3bb8743005613f4184812080570c243f140278496003a00fc1c906da1ea43a788a722bd0006000803080370004013400b8002002a00cc0010285005600080e28027000406a40118002470a007c001011500160ff820104320162000c043000a02e400040058e3a013c00a802b000a055400880190e3a01842fb917b003612ac00790610a9e44348d589a30096171c02a86710f263214a0440118e3a01842fb815500e6105c032804b00561b4400f89a3002246ac83090c30a9e004c182803b008a08cc07792191d05004e38e802b0da205540398417002209b4032801f2356430c02a89a306161c7400a815500e6105c03291d712fa0014680824920fe22241914011802a015400f89a30e3a0184032802b09560044009838701c200cc861826d0e3a018407085f700e601940258037050e4e1401d4037861600dc0b4803a806f0054078863b034a114427791ac80671c7403085f70bf201cc33e89fd0c5e09b4074844680570154015871d006e003c019403780aa0c1c8d58b8c8067012c3798dee8057005424b947509de015486d80010e3a0f141e383ad009601cc0308df10cde171c883810a802b25540198014804317240018c92802b005401e89bf03ae015402d871d00c204ac8d685f909560e6c015401584da02cc5348955002a0bd40108041009629e40018037023e2b4a020c015008229a4058803d137e012c32c914d009a3ffc00e404d8cb2012c00a802114d20bd401bca1509aa00da020c01514d2030c01e89bf12aa)) (q (ReplayFast.packedGroup 3 0x240058003149e2bdc25d86510eba011c046401180060034540400f80da129c00f400d801651dc000400b800e00bc00180290032003c005834314ce08c400680111396296459d813305be00ea008c02f0052072400c800b00060d0c533800f046200341a089b905f64f0c3d68745000e040421a80e70046026c1ac400b800e00a401781c9000600648b180150016218442e84350066270a005c029000600040088015001e00bc00591f30dae0f3c20f811b1521002e08d800a802b272c08d8a96802300f44df400780020014a3b807e800b00a403b811b00710006001802900023c4c01781c90032001c17e82fb0012) (q (ReplayFast.packedGroup 2 0x4c0008029005a2752002c005000f000401494590012047c04e40018052006401781c900021c64003800b02f60044006916322d2006453c887910fa10d4019400d805e004419f80090002002c00380190e16000c014843500da0034007915f225a03240108040801b003402a8029005e0bec17a8011067e) (ReplayFast.packedGroup 0 0x802b000600640038aa10e120012003c00700321c0c8608005800a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29564 : (runProg 6 (evenMask 217) (s29564,get4 s29564 0) p29564).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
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
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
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
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2519 := (m.upC 48 0 [52, 32] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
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
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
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
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4053 := (m.poolC true [11, 19] [16] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4121 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4217 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4225 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4237 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6521 := (m.poolC false [29, 51] [30] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6606 := (m.poolC false [36, 40] [30] 1 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6705 := (m.poolC false [51, 57] [30] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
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
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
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
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h10 h20 h36 h38 h76 h84 h86 h88 h94 h104 h106 h116 h124
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u74 := (R u10 Z459 10)
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u100 := (R u36 Z1818 36)
  have u49 := Z2507
  have u113 := Z2508
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s29564 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3763,(R (R Z7800 u104 104) u116 116),(R u1 Z4 1)⟩,⟨(R u86 Z908 86),(R Z5160 u38 38),(R u86 Z908 86),(R u86 Z908 86)⟩,⟨Z1969,Z6094,Z1969,Z1969⟩,⟨(R u127 Z2847 127),(R Z6864 u104 104),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u1 Z199 1),(R (R (R Z4226 u20 20) u84 84) u106 106),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1264,(R (R (R Z5284 u20 20) u38 38) u84 84),Z1264,Z1264⟩,⟨Z2211,(R Z6439 u116 116),Z2211,Z2211⟩,⟨(R u124 (R Z3118 u116 116) 124),(R Z7224 u116 116),(R u124 (R Z3118 u116 116) 124),(R u124 (R Z3118 u116 116) 124)⟩⟩,⟨⟨(R u10 (R u1 Z415 1) 10),Z4825,(R u10 (R u1 Z415 1) 10),(R u10 (R u1 Z415 1) 10)⟩,⟨(R (R Z1420 u20 20) u60 60),Z5629,(R (R Z1420 u20 20) u60 60),(R (R Z1420 u20 20) u60 60)⟩,⟨Z2394,Z6607,Z2394,Z2394⟩,⟨Z3264,(R Z7470 u104 104),Z3264,Z3264⟩⟩,⟨⟨(R u10 Z683 10),(R Z5009 u76 76),(R u10 Z683 10),(R u10 Z683 10)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5847 u106 106),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2577 113),Z6752,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3521,(R (R Z7705 u94 94) u104 104),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3830,(R Z7828 u104 104),(R u65 Z28 65)⟩,⟨(R Z967 u84 84),Z5187,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z2028 u104 104),Z6211,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u49 Z2921 49),(R Z6910 u104 104),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R Z269 u38 38),Z4534,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1293,(R (R Z5309 u20 20) u84 84),Z1293,Z1293⟩,⟨(R u36 Z2251 36),(R Z6495 u94 94),(R u36 Z2251 36),(R u36 Z2251 36)⟩,⟨(R u127 Z3165 127),(R Z7254 u116 116),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u10 Z478 10),Z4879,(R u10 Z478 10),(R u10 Z478 10)⟩,⟨Z1491,(R Z5721 u38 38),Z1491,Z1491⟩,⟨Z2465,(R (R Z6643 u104 104) u116 116),Z2465,Z2465⟩,⟨Z3317,Z7604,Z3317,Z3317⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z5039 u76 76) u106 106),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1815 u100 100),Z5963,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R (R Z2669 u20 20) u60 60),(R Z6790 u116 116),(R (R Z2669 u20 20) u60 60),(R (R Z2669 u20 20) u60 60)⟩,⟨Z3602,(R (R Z7731 u94 94) u116 116),Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3880,(R Z7850 u116 116),(R u65 Z65 65)⟩,⟨(R u86 Z1112 86),(R (R Z5229 u20 20) u84 84),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨Z2102,Z6270,Z2102,Z2102⟩,⟨Z2984,Z6993,Z2984,Z2984⟩⟩,⟨⟨(R u86 Z293 86),(R Z4743 u76 76),(R u86 Z293 86),(R u86 Z293 86)⟩,⟨Z1316,(R Z5533 u38 38),Z1316,Z1316⟩,⟨Z2331,Z6536,Z2331,Z2331⟩,⟨Z3209,(R Z7284 u116 116),Z3209,Z3209⟩⟩,⟨⟨(R u79 Z556 79),(R Z4913 u76 76),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1516,(R Z5792 u38 38),Z1516,Z1516⟩,⟨(R u49 Z2514 49),Z6674,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3393,(R Z7642 u94 94),Z3393,Z3393⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z5065 u20 20) u84 84),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u36 Z1833 36),(R Z6004 u104 104),(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨Z2753,(R Z6826 u116 116),Z2753,Z2753⟩,⟨Z3665,(R (R Z7751 u104 104) u116 116),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4123 u20 20) u84 84),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1168,(R (R (R Z5251 u20 20) u84 84) u106 106),Z1168,Z1168⟩,⟨Z2142,Z6334,Z2142,Z2142⟩,⟨(R u127 (R u124 Z3045 124) 127),(R Z7024 u116 116),(R u127 (R u124 Z3045 124) 127),(R u127 (R u124 Z3045 124) 127)⟩⟩,⟨⟨Z349,(R (R Z4772 u20 20) u84 84),Z349,Z349⟩,⟨Z1362,(R Z5567 u106 106),Z1362,Z1362⟩,⟨Z2358,Z6566,Z2358,Z2358⟩,⟨(R u63 Z3247 63),(R Z7434 u94 94),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z630 15),(R (R (R Z4934 u20 20) u76 76) u84 84),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1606,(R Z5817 u106 106),Z1606,Z1606⟩,⟨(R u113 Z2540 113),(R Z6707 u116 116),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3464,(R (R Z7670 u104 104) u116 116),Z3464,Z3464⟩⟩,⟨⟨Z811,Z5112,Z811,Z811⟩,⟨Z1906,Z6038,Z1906,Z1906⟩,⟨(R u86 Z2794 86),Z6843,(R u86 Z2794 86),(R u86 Z2794 86)⟩,⟨Z3721,(R Z7776 u104 104),Z3721,Z3721⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3771,(R Z7809 u116 116),(R u1 Z12 1)⟩,⟨Z935,(R Z5165 u106 106),Z935,Z935⟩,⟨(R Z1974 u104 104),Z6174,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2855,(R Z6868 u104 104),Z2855,Z2855⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z4238 u20 20) u84 84),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1273,(R (R Z5288 u20 20) u84 84),Z1273,Z1273⟩,⟨Z2223,Z6454,Z2223,Z2223⟩,⟨(R u124 (R Z3122 u116 116) 124),(R Z7231 u104 104),(R u124 (R Z3122 u116 116) 124),(R u124 (R Z3122 u116 116) 124)⟩⟩,⟨⟨(R u1 Z426 1),Z4848,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u124 Z1433 124),(R Z5656 u106 106),(R u124 Z1433 124),(R u124 Z1433 124)⟩,⟨(R Z2399 u106 106),(R Z6618 u116 116),(R Z2399 u106 106),(R Z2399 u106 106)⟩,⟨(R u63 Z3272 63),(R Z7480 u116 116),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u10 Z690 10),(R (R Z5023 u38 38) u76 76),(R u10 Z690 10),(R u10 Z690 10)⟩,⟨(R (R Z1759 u100 100) u106 106),Z5854,(R (R Z1759 u100 100) u106 106),(R (R Z1759 u100 100) u106 106)⟩,⟨(R u49 Z2596 49),Z6756,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3542,(R (R Z7714 u94 94) u104 104),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3845,(R Z7832 u104 104),(R u1 Z36 1)⟩,⟨(R Z1044 u22 22),(R (R Z5210 u20 20) u84 84),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R u36 Z2037 36),(R Z6222 u116 116),(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨(R u113 Z2940 113),Z6936,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),(R Z4606 u38 38),(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨Z1297,Z5430,Z1297,Z1297⟩,⟨(R u36 Z2260 36),(R Z6510 u94 94),(R u36 Z2260 36),(R u36 Z2260 36)⟩,⟨Z3186,(R Z7262 u116 116),Z3186,Z3186⟩⟩,⟨⟨(R u10 Z484 10),(R Z4886 u106 106),(R u10 Z484 10),(R u10 Z484 10)⟩,⟨(R Z1495 u94 94),Z5728,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2478,(R Z6651 u104 104),Z2478,Z2478⟩,⟨Z3325,(R Z7616 u104 104),Z3325,Z3325⟩⟩,⟨⟨(R u79 Z745 79),(R Z5044 u76 76),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u36 Z1821 36),Z5979,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u49 Z2713 49),(R Z6811 u104 104),(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3616,(R Z7738 u116 116),Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z88,Z3886,Z88,Z88⟩,⟨(R (R u86 Z1127 86) u94 94),(R (R Z5234 u20 20) u84 84),(R (R u86 Z1127 86) u94 94),(R (R u86 Z1127 86) u94 94)⟩,⟨Z2108,Z6286,Z2108,Z2108⟩,⟨Z2990,(R Z6998 u116 116),Z2990,Z2990⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z4751 u20 20) u84 84),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R (R Z1335 u74 74) u94 94),Z5541,(R (R Z1335 u74 74) u94 94),(R (R Z1335 u74 74) u94 94)⟩,⟨Z2341,(R Z6542 u104 104),Z2341,Z2341⟩,⟨Z3217,Z7292,Z3217,Z3217⟩⟩,⟨⟨(R u10 Z568 10),(R Z4920 u76 76),(R u10 Z568 10),(R u10 Z568 10)⟩,⟨(R Z1524 u22 22),(R (R Z5798 u38 38) u106 106),(R Z1524 u22 22),(R Z1524 u22 22)⟩,⟨(R u49 Z2524 49),Z6682,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3417,Z7647,Z3417,Z3417⟩⟩,⟨⟨(R u15 Z764 15),(R (R Z5070 u20 20) u84 84),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u36 Z1837 36),Z6011,(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R Z2775 u22 22),(R Z6830 u94 94),(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3680,Z7755,Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u36 Z148 36),Z4174,(R u36 Z148 36),(R u36 Z148 36)⟩,⟨(R u88 (R u86 Z1212 86) 88),(R (R (R Z5259 u20 20) u38 38) u84 84),(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨(R u10 Z2146 10),Z6402,(R u10 Z2146 10),(R u10 Z2146 10)⟩,⟨(R u127 Z3056 127),(R Z7028 u116 116),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R Z377 u24 24),(R (R (R Z4777 u20 20) u84 84) u106 106),(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1376,Z5577,Z1376,Z1376⟩,⟨Z2367,(R Z6574 u104 104),Z2367,Z2367⟩,⟨(R u127 Z3251 127),Z7444,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4971 u76 76),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1629,Z5824,Z1629,Z1629⟩,⟨(R u49 Z2544 49),Z6719,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3489,(R Z7679 u116 116),Z3489,Z3489⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5131 u106 106),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1919,(R Z6058 u94 94),Z1919,Z1919⟩,⟨(R u86 Z2798 86),Z6847,(R u86 Z2798 86),(R u86 Z2798 86)⟩,⟨Z3739,(R Z7780 u104 104),Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3810,(R (R Z7820 u104 104) u116 116),(R u65 Z20 65)⟩,⟨(R Z941 u20 20),Z5169,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2001,(R Z6191 u94 94),Z2001,Z2001⟩,⟨(R Z2881 u24 24),Z6873,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u65 Z233 65),Z4378,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1285,(R (R (R Z5293 u20 20) u84 84) u106 106),Z1285,Z1285⟩,⟨Z2238,Z6474,Z2238,Z2238⟩,⟨(R u63 Z3128 63),(R Z7243 u94 94),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u65 Z450 65),Z4856,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1454,(R Z5676 u38 38),Z1454,Z1454⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6630 u104 104),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3292 127),(R (R Z7581 u94 94) u104 104),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z712,(R (R Z5029 u76 76) u106 106),Z712,Z712⟩,⟨Z1765,Z5891,Z1765,Z1765⟩,⟨(R u49 Z2610 49),Z6760,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3559,(R (R Z7720 u94 94) u116 116),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),Z3854,Z7839,(R u10 (R u1 Z40 1) 10)⟩,⟨(R u86 Z1051 86),(R (R (R Z5215 u20 20) u84 84) u106 106),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R u36 Z2047 36),Z6234,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u113 Z2952 113),(R Z6975 u104 104),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z284,Z4694,Z284,Z284⟩,⟨Z1301,Z5510,Z1301,Z1301⟩,⟨Z2300,(R (R Z6521 u94 94) u116 116),Z2300,Z2300⟩,⟨Z3195,(R Z7273 u104 104),Z3195,Z3195⟩⟩,⟨⟨(R u15 Z517 15),Z4898,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1501,(R Z5737 u106 106),Z1501,Z1501⟩,⟨(R Z2501 u104 104),Z6659,(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3357,(R Z7630 u116 116),Z3357,Z3357⟩⟩,⟨⟨(R u79 Z749 79),(R Z5053 u76 76),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u36 Z1825 36),Z5991,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u113 Z2731 113),(R Z6818 u94 94),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3620,Z7742,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4034,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1151 u24 24),(R (R Z5239 u20 20) u84 84),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R Z2131 u106 106),(R Z6306 u94 94),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z2998,(R Z7006 u116 116),Z2998,Z2998⟩⟩,⟨⟨(R u79 Z331 79),Z4760,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R (R Z1339 u74 74) u94 94),(R Z5554 u38 38),(R (R Z1339 u74 74) u94 94),(R (R Z1339 u74 74) u94 94)⟩,⟨Z2345,Z6551,Z2345,Z2345⟩,⟨(R Z3226 u94 94),(R Z7355 u104 104),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R u10 Z581 10),(R (R (R Z4925 u20 20) u76 76) u84 84),(R u10 Z581 10),(R u10 Z581 10)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5803 u38 38),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2528 113),(R Z6691 u116 116),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3437,(R Z7653 u104 104),Z3437,Z3437⟩⟩,⟨⟨(R u15 Z768 15),Z5102,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z1892 u38 38),(R Z6018 u116 116),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R (R Z2779 u22 22) u38 38),(R Z6835 u94 94),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,⟨Z3692,(R Z7760 u116 116),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z4206 u20 20) u84 84),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u88 (R Z1233 u84 84) 88),(R (R Z5264 u20 20) u84 84),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨(R u10 Z2151 10),Z6418,(R u10 Z2151 10),(R u10 Z2151 10)⟩,⟨(R u127 Z3063 127),(R Z7181 u104 104),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u88 Z385 88),(R (R Z4783 u20 20) u84 84),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1392,Z5583,Z1392,Z1392⟩,⟨Z2377,(R Z6590 u116 116),Z2377,Z2377⟩,⟨(R u127 Z3255 127),Z7448,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4976 u76 76),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u88 Z1650 88),Z5832,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u49 Z2548 49),(R Z6724 u104 104),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3496,(R Z7691 u94 94),Z3496,Z3496⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z5139 u38 38),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1955,Z6070,Z1955,Z1955⟩,⟨(R u63 Z2814 63),(R Z6853 u116 116),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3747,(R Z7788 u116 116),Z3747,Z3747⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3817,(R (R Z7824 u104 104) u116 116),(R u65 Z24 65)⟩,⟨Z963,(R Z5175 u106 106),Z963,Z963⟩,⟨Z2022,Z6203,Z2022,Z2022⟩,⟨(R u88 Z2900 88),(R Z6881 u116 116),(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨Z244,(R Z4478 u38 38),Z244,Z244⟩,⟨Z1289,(R (R Z5299 u20 20) u84 84),Z1289,Z1289⟩,⟨Z2243,(R Z6484 u116 116),Z2243,Z2243⟩,⟨(R u127 Z3154 127),Z7248,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u10 Z471 10),(R Z4872 u38 38),(R u10 Z471 10),(R u10 Z471 10)⟩,⟨Z1465,(R Z5692 u106 106),Z1465,Z1465⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6636 u104 104),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 (R u124 Z3296 124) 127),(R Z7590 u104 104),(R u127 (R u124 Z3296 124) 127),(R u127 (R u124 Z3296 124) 127)⟩⟩,⟨⟨(R (R Z722 u74 74) u94 94),(R Z5033 u76 76),(R (R Z722 u74 74) u94 94),(R (R Z722 u74 74) u94 94)⟩,⟨Z1811,(R Z5943 u116 116),Z1811,Z1811⟩,⟨(R u113 Z2635 113),Z6781,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3589,(R (R Z7727 u94 94) u116 116),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z44 1) 10),Z3873,(R Z7843 u116 116),(R u10 (R u1 Z44 1) 10)⟩,⟨(R u88 (R u86 Z1103 86) 88),(R (R Z5224 u20 20) u84 84),(R u88 (R u86 Z1103 86) 88),(R u88 (R u86 Z1103 86) 88)⟩,⟨(R Z2054 u38 38),Z6254,(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨(R u113 Z2958 113),(R (R Z6985 u94 94) u104 104),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z288,(R Z4733 u76 76),Z288,Z288⟩,⟨(R u10 Z1305 10),(R Z5523 u38 38),(R u10 Z1305 10),(R u10 Z1305 10)⟩,⟨Z2327,(R Z6526 u94 94),Z2327,Z2327⟩,⟨Z3199,(R Z7277 u104 104),Z3199,Z3199⟩⟩,⟨⟨(R u15 Z531 15),(R Z4907 u76 76),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1507,Z5749,Z1507,Z1507⟩,⟨(R u49 Z2509 49),Z6666,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3376,(R (R Z7636 u94 94) u104 104),Z3376,Z3376⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z5060 u20 20) u84 84),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u36 Z1829 36),Z5998,(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨(R u113 Z2739 113),(R Z6822 u104 104),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3639,Z7747,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4067 u76 76),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u88 Z1158 88),(R (R Z5246 u20 20) u84 84),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2138,(R Z6323 u104 104),Z2138,Z2138⟩,⟨Z3009,(R Z7018 u104 104),Z3009,Z3009⟩⟩,⟨⟨(R u79 Z341 79),Z4767,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1349,(R Z5559 u106 106),Z1349,Z1349⟩,⟨Z2351,(R Z6559 u116 116),Z2351,Z2351⟩,⟨(R u63 Z3235 63),(R Z7381 u104 104),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z619 15),(R (R (R (R Z4930 u20 20) u76 76) u84 84) u106 106),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5810 u38 38),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2533 113),(R Z6702 u116 116),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3455,(R Z7664 u116 116),Z3455,Z3455⟩⟩,⟨⟨(R u79 Z792 79),Z5107,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1897,Z6023,Z1897,Z1897⟩,⟨(R u86 Z2789 86),Z6839,(R u86 Z2789 86),(R u86 Z2789 86)⟩,⟨Z3704,Z7765,Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R (R (R Z192 u76 76) u84 84) u100 100),(R (R (R Z4217 u20 20) u38 38) u84 84),(R (R (R Z192 u76 76) u84 84) u100 100),(R (R (R Z192 u76 76) u84 84) u100 100)⟩,⟨Z1257,(R (R (R (R Z5278 u20 20) u38 38) u84 84) u106 106),Z1257,Z1257⟩,⟨(R u10 Z2155 10),Z6430,(R u10 Z2155 10),(R u10 Z2155 10)⟩,⟨(R u124 Z3109 124),Z7217,(R u124 Z3109 124),(R u124 Z3109 124)⟩⟩,⟨⟨(R Z401 u104 104),Z4818,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1397,Z5607,Z1397,Z1397⟩,⟨Z2384,Z6599,Z2384,Z2384⟩,⟨(R u127 Z3259 127),Z7452,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z669,(R (R Z5003 u38 38) u76 76),Z669,Z669⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5839 u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2572 113),(R Z6728 u116 116),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3505,(R Z7695 u94 94),Z3505,Z3505⟩⟩,⟨⟨(R (R Z887 u20 20) u22 22),Z5147,(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨Z1959,Z6082,Z1959,Z1959⟩,⟨(R u127 Z2837 127),Z6858,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3759,Z7796,Z3759,Z3759⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3764,(R Z7801 u104 104),(R u1 Z5 1)⟩,⟨(R Z914 u84 84),(R Z5161 u38 38),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1970,Z6098,Z1970,Z1970⟩,⟨(R u127 Z2849 127),(R Z6865 u104 104),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u1 Z200 1),(R (R (R Z4227 u20 20) u84 84) u106 106),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1265,(R (R (R Z5285 u20 20) u84 84) u106 106),Z1265,Z1265⟩,⟨Z2214,Z6442,Z2214,Z2214⟩,⟨(R u124 (R Z3119 u116 116) 124),Z7226,(R u124 (R Z3119 u116 116) 124),(R u124 (R Z3119 u116 116) 124)⟩⟩,⟨⟨(R u1 Z420 1),Z4830,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1421,(R Z5634 u106 106),Z1421,Z1421⟩,⟨(R Z2395 u106 106),Z6610,(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨(R u63 Z3266 63),(R (R Z7471 u104 104) u116 116),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z685,(R Z5011 u76 76),Z685,Z685⟩,⟨Z1712,(R Z5849 u106 106),Z1712,Z1712⟩,⟨(R Z2593 u116 116),(R Z6753 u94 94),(R Z2593 u116 116),(R Z2593 u116 116)⟩,⟨Z3522,(R (R Z7709 u94 94) u116 116),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3831,(R Z7829 u104 104),(R u65 Z29 65)⟩,⟨Z969,Z5189,Z969,Z969⟩,⟨Z2029,Z6214,Z2029,Z2029⟩,⟨(R u49 Z2927 49),(R Z6914 u116 116),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z4538,(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨(R u10 Z1294 10),(R (R Z5311 u20 20) u84 84),(R u10 Z1294 10),(R u10 Z1294 10)⟩,⟨(R u36 Z2253 36),(R Z6502 u94 94),(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨(R u127 Z3166 127),Z7255,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u10 Z480 10),Z4880,(R u10 Z480 10),(R u10 Z480 10)⟩,⟨Z1492,(R Z5722 u38 38),Z1492,Z1492⟩,⟨Z2475,(R (R Z6644 u104 104) u116 116),Z2475,Z2475⟩,⟨Z3320,(R Z7613 u104 104),Z3320,Z3320⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z5041 u76 76) u106 106),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1817,Z5966,Z1817,Z1817⟩,⟨Z2700,Z6791,Z2700,Z2700⟩,⟨Z3613,Z7733,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3881,(R Z7852 u116 116),(R u65 Z68 65)⟩,⟨(R u88 (R u86 Z1114 86) 88),(R (R Z5230 u20 20) u84 84),(R u88 (R u86 Z1114 86) 88),(R u88 (R u86 Z1114 86) 88)⟩,⟨Z2104,Z6274,Z2104,Z2104⟩,⟨(R Z2987 u60 60),(R Z6994 u104 104),(R Z2987 u60 60),(R Z2987 u60 60)⟩⟩,⟨⟨Z295,(R (R Z4744 u76 76) u106 106),Z295,Z295⟩,⟨Z1318,(R Z5535 u106 106),Z1318,Z1318⟩,⟨Z2338,Z6538,Z2338,Z2338⟩,⟨Z3211,Z7286,Z3211,Z3211⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4914 u76 76) u106 106),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1519,(R Z5793 u38 38),Z1519,Z1519⟩,⟨(R u49 Z2515 49),Z6675,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3395,Z7643,Z3395,Z3395⟩⟩,⟨⟨(R u15 Z761 15),(R (R (R Z5066 u20 20) u84 84) u106 106),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u36 Z1834 36),Z6006,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨Z2755,Z6827,Z2755,Z2755⟩,⟨Z3666,(R Z7752 u104 104),Z3666,Z3666⟩⟩⟩,⟨⟨⟨Z139,Z4142,Z139,Z139⟩,⟨Z1181,(R (R Z5254 u20 20) u84 84),Z1181,Z1181⟩,⟨(R u10 Z2143 10),(R Z6338 u116 116),(R u10 Z2143 10),(R u10 Z2143 10)⟩,⟨(R u127 (R u124 Z3049 124) 127),Z7025,(R u127 (R u124 Z3049 124) 127),(R u127 (R u124 Z3049 124) 127)⟩⟩,⟨⟨Z353,(R (R Z4773 u20 20) u84 84),Z353,Z353⟩,⟨Z1369,(R Z5568 u106 106),Z1369,Z1369⟩,⟨Z2360,Z6567,Z2360,Z2360⟩,⟨(R u127 Z3248 127),(R (R Z7437 u94 94) u104 104),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z634 15),(R (R (R Z4936 u20 20) u76 76) u84 84),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1618,(R Z5818 u106 106),Z1618,Z1618⟩,⟨Z2541,(R Z6708 u116 116),Z2541,Z2541⟩,⟨Z3465,(R Z7671 u104 104),Z3465,Z3465⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z5114,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1911,Z6042,Z1911,Z1911⟩,⟨(R u86 Z2795 86),Z6844,(R u86 Z2795 86),(R u86 Z2795 86)⟩,⟨Z3724,(R Z7777 u104 104),Z3724,Z3724⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3773,(R Z7816 u116 116),(R u1 Z14 1)⟩,⟨Z936,Z5166,Z936,Z936⟩,⟨Z1975,Z6182,Z1975,Z1975⟩,⟨Z2859,Z6870,Z2859,Z2859⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4239 u20 20) u84 84),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1274,(R (R Z5289 u20 20) u84 84),Z1274,Z1274⟩,⟨Z2224,Z6455,Z2224,Z2224⟩,⟨(R u124 (R Z3123 u116 116) 124),Z7234,(R u124 (R Z3123 u116 116) 124),(R u124 (R Z3123 u116 116) 124)⟩⟩,⟨⟨(R u65 Z446 65),Z4851,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R Z1441 u76 76) u84 84),Z5659,(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨(R Z2400 u106 106),(R Z6619 u116 116),(R Z2400 u106 106),(R Z2400 u106 106)⟩,⟨(R u63 Z3273 63),(R Z7487 u116 116),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z691,(R (R Z5024 u38 38) u76 76),Z691,Z691⟩,⟨(R (R Z1760 u100 100) u106 106),Z5859,(R (R Z1760 u100 100) u106 106),(R (R Z1760 u100 100) u106 106)⟩,⟨(R u49 Z2597 49),(R Z6757 u104 104),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3543,(R (R (R Z7715 u94 94) u104 104) u116 116),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z3847,Z7833,(R u10 (R u1 Z37 1) 10)⟩,⟨(R Z1045 u22 22),(R (R Z5211 u20 20) u84 84),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2038,(R Z6223 u116 116),Z2038,Z2038⟩,⟨(R u113 Z2943 113),(R Z6964 u104 104),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u86 Z276 86),(R Z4610 u38 38),(R u86 Z276 86),(R u86 Z276 86)⟩,⟨(R u10 Z1298 10),(R Z5455 u38 38),(R u10 Z1298 10),(R u10 Z1298 10)⟩,⟨(R u124 Z2274 124),(R Z6511 u94 94),(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨Z3190,Z7264,Z3190,Z3190⟩⟩,⟨⟨(R u10 Z485 10),(R Z4888 u106 106),(R u10 Z485 10),(R u10 Z485 10)⟩,⟨(R Z1496 u94 94),Z5729,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2479,Z6654,Z2479,Z2479⟩,⟨Z3326,(R Z7617 u104 104),Z3326,Z3326⟩⟩,⟨⟨(R u79 Z746 79),(R Z5047 u76 76),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u36 Z1822 36),Z5982,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u49 Z2718 49),(R Z6815 u116 116),(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3617,Z7739,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z3907 u20 20) u84 84),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1129,(R (R Z5235 u20 20) u84 84),Z1129,Z1129⟩,⟨Z2109,Z6290,Z2109,Z2109⟩,⟨(R Z2991 u60 60),Z6999,(R Z2991 u60 60),(R Z2991 u60 60)⟩⟩,⟨⟨(R u15 Z309 15),Z4754,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R Z1336 u94 94),(R Z5551 u38 38),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2342,(R Z6543 u104 104),Z2342,Z2342⟩,⟨Z3220,(R Z7300 u104 104),Z3220,Z3220⟩⟩,⟨⟨(R u10 Z577 10),(R (R (R Z4922 u20 20) u76 76) u84 84),(R u10 Z577 10),(R u10 Z577 10)⟩,⟨(R Z1525 u22 22),(R (R Z5799 u38 38) u106 106),(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R u113 Z2525 113),Z6686,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3418,(R Z7649 u116 116),Z3418,Z3418⟩⟩,⟨⟨(R u15 Z765 15),(R (R Z5072 u20 20) u84 84),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u36 Z1838 36),Z6012,(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨(R (R Z2776 u22 22) u38 38),(R (R Z6832 u94 94) u104 104),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,⟨Z3683,(R Z7756 u116 116),Z3683,Z3683⟩⟩⟩,⟨⟨⟨Z152,Z4186,Z152,Z152⟩,⟨(R u88 (R u86 Z1222 86) 88),(R (R Z5260 u20 20) u84 84),(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨Z2148,(R Z6406 u94 94),Z2148,Z2148⟩,⟨(R u127 Z3057 127),(R Z7031 u116 116),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R Z378 u24 24),(R (R Z4778 u20 20) u84 84),(R Z378 u24 24),(R Z378 u24 24)⟩,⟨Z1388,Z5578,Z1388,Z1388⟩,⟨(R Z2369 u38 38),(R Z6575 u104 104),(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R u127 Z3252 127),Z7445,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4972 u76 76) u106 106),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1630 u24 24),Z5825,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2545 49),(R Z6720 u94 94),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3491,(R Z7685 u116 116),Z3491,Z3491⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z5134,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1920,Z6062,Z1920,Z1920⟩,⟨(R u86 Z2799 86),(R Z6849 u104 104),(R u86 Z2799 86),(R u86 Z2799 86)⟩,⟨Z3742,(R Z7781 u104 104),Z3742,Z3742⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3813,(R Z7821 u104 104),(R u65 Z21 65)⟩,⟨Z960,Z5171,Z960,Z960⟩,⟨Z2002,Z6194,Z2002,Z2002⟩,⟨(R Z2883 u24 24),(R Z6875 u116 116),(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4386 u38 38),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1286,(R (R (R Z5294 u20 20) u84 84) u106 106),Z1286,Z1286⟩,⟨Z2240,Z6476,Z2240,Z2240⟩,⟨(R u127 Z3151 127),(R Z7244 u94 94),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u65 Z452 65),Z4858,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1455,(R Z5677 u38 38),Z1455,Z1455⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6631 u104 104),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3293 127),(R Z7583 u94 94),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R (R Z718 u74 74) u94 94),(R Z5030 u76 76),(R (R Z718 u74 74) u94 94),(R (R Z718 u74 74) u94 94)⟩,⟨(R u36 Z1770 36),(R Z5911 u94 94),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u113 Z2632 113),(R Z6761 u116 116),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3561,(R Z7723 u94 94),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3861,(R Z7840 u116 116),(R u1 Z41 1)⟩,⟨(R u86 Z1057 86),(R (R Z5218 u20 20) u84 84),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R u36 Z2048 36),Z6242,(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R u113 Z2953 113),Z6978,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u86 Z285 86),Z4696,(R u86 Z285 86),(R u86 Z285 86)⟩,⟨(R u10 Z1302 10),(R Z5512 u38 38),(R u10 Z1302 10),(R u10 Z1302 10)⟩,⟨Z2318,(R (R Z6522 u94 94) u116 116),Z2318,Z2318⟩,⟨Z3196,(R Z7274 u104 104),Z3196,Z3196⟩⟩,⟨⟨(R u15 Z518 15),Z4900,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1503,Z5740,Z1503,Z1503⟩,⟨(R Z2502 u104 104),(R Z6662 u116 116),(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3372,(R Z7631 u116 116),Z3372,Z3372⟩⟩,⟨⟨(R u79 Z750 79),(R Z5055 u76 76),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u36 Z1826 36),Z5992,(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨(R u113 Z2732 113),Z6819,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3632,Z7743,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R (R Z4053 u20 20) u76 76) u84 84),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1153 u24 24),(R (R (R Z5240 u20 20) u84 84) u106 106),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R Z2133 u106 106),Z6310,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u124 Z3002 124),(R Z7009 u104 104),(R u124 Z3002 124),(R u124 Z3002 124)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4761 u106 106),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R (R Z1340 u74 74) u94 94),(R Z5555 u38 38),(R (R Z1340 u74 74) u94 94),(R (R Z1340 u74 74) u94 94)⟩,⟨Z2347,Z6552,Z2347,Z2347⟩,⟨(R Z3227 u94 94),Z7360,(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨Z585,(R (R (R Z4926 u20 20) u76 76) u84 84),Z585,Z585⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5804 u38 38),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2529 113),(R Z6692 u116 116),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3439,Z7655,Z3439,Z3439⟩⟩,⟨⟨(R u79 Z786 79),Z5103,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z1893 u38 38),(R Z6019 u116 116),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2781,(R (R Z6836 u94 94) u116 116),Z2781,Z2781⟩,⟨Z3697,Z7762,Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R (R Z4209 u20 20) u84 84),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z1235,(R (R Z5265 u20 20) u84 84),Z1235,Z1235⟩,⟨(R u10 Z2152 10),(R Z6422 u104 104),(R u10 Z2152 10),(R u10 Z2152 10)⟩,⟨(R u124 Z3100 124),(R Z7195 u104 104),(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨(R u88 Z391 88),Z4799,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1393,Z5585,Z1393,Z1393⟩,⟨Z2378,(R Z6591 u116 116),Z2378,Z2378⟩,⟨(R u127 Z3256 127),Z7449,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4978 u76 76),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1655 u94 94),Z5834,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u49 Z2549 49),Z6725,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3498,(R Z7692 u94 94),Z3498,Z3498⟩⟩,⟨⟨Z864,(R Z5141 u106 106),Z864,Z864⟩,⟨Z1956,(R Z6074 u104 104),Z1956,Z1956⟩,⟨(R u63 Z2815 63),Z6854,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3749,(R Z7791 u116 116),Z3749,Z3749⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3823,(R Z7825 u104 104),(R u65 Z25 65)⟩,⟨(R Z964 u84 84),(R Z5177 u106 106),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z2024 u104 104),(R Z6206 u104 104),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R (R Z2906 u104 104) u116 116),(R Z6882 u116 116),(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩,⟨⟨Z247,Z4494,Z247,Z247⟩,⟨Z1290,(R (R Z5303 u20 20) u84 84),Z1290,Z1290⟩,⟨Z2246,Z6486,Z2246,Z2246⟩,⟨(R u127 Z3162 127),(R Z7250 u104 104),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u10 Z472 10),(R Z4873 u38 38),(R u10 Z472 10),(R u10 Z472 10)⟩,⟨Z1470,Z5704,Z1470,Z1470⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6638 u104 104),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 (R u124 Z3297 124) 127),(R Z7594 u116 116),(R u127 (R u124 Z3297 124) 127),(R u127 (R u124 Z3297 124) 127)⟩⟩,⟨⟨(R (R Z723 u74 74) u94 94),(R Z5035 u76 76),(R (R Z723 u74 74) u94 94),(R (R Z723 u74 74) u94 94)⟩,⟨(R Z1812 u100 100),Z5954,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2636 113),(R Z6782 u94 94),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3591,(R Z7728 u94 94),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3874,Z7844,(R u1 Z45 1)⟩,⟨(R u88 (R u86 Z1105 86) 88),(R (R (R Z5226 u20 20) u38 38) u84 84),(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨Z2083,Z6258,Z2083,Z2083⟩,⟨Z2961,(R Z6988 u94 94),Z2961,Z2961⟩⟩,⟨⟨(R u86 Z289 86),(R (R (R Z4734 u20 20) u76 76) u84 84),(R u86 Z289 86),(R u86 Z289 86)⟩,⟨Z1306,(R Z5525 u106 106),Z1306,Z1306⟩,⟨Z2328,(R Z6530 u94 94),Z2328,Z2328⟩,⟨Z3200,(R Z7280 u116 116),Z3200,Z3200⟩⟩,⟨⟨(R u79 Z550 79),(R Z4909 u76 76),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1510,Z5751,Z1510,Z1510⟩,⟨(R u49 Z2510 49),Z6667,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3378,(R Z7639 u94 94),Z3378,Z3378⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z5061 u20 20) u84 84),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u36 Z1830 36),Z5999,(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R u113 Z2743 113),Z6823,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3641,(R Z7748 u104 104),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4106 u76 76),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u88 Z1159 88),(R (R Z5247 u20 20) u84 84),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2139,Z6326,Z2139,Z2139⟩,⟨(R Z3016 u106 106),(R (R Z7019 u104 104) u116 116),(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4769 u20 20) u84 84),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1350,Z5562,Z1350,Z1350⟩,⟨Z2352,(R Z6560 u116 116),Z2352,Z2352⟩,⟨(R u63 Z3237 63),(R Z7396 u116 116),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z620 15),(R (R (R Z4931 u20 20) u76 76) u84 84),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5811 u38 38),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2534 113),(R Z6703 u116 116),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3456,(R Z7667 u104 104),Z3456,Z3456⟩⟩,⟨⟨(R u79 Z793 79),(R Z5108 u106 106),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1899,Z6026,Z1899,Z1899⟩,⟨Z2790,Z6840,Z2790,Z2790⟩,⟨Z3706,(R Z7766 u116 116),Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R (R (R Z193 u76 76) u84 84) u100 100),(R (R (R Z4218 u20 20) u38 38) u84 84),(R (R (R Z193 u76 76) u84 84) u100 100),(R (R (R Z193 u76 76) u84 84) u100 100)⟩,⟨Z1259,(R (R (R Z5279 u20 20) u38 38) u84 84),Z1259,Z1259⟩,⟨(R u10 Z2156 10),Z6431,(R u10 Z2156 10),(R u10 Z2156 10)⟩,⟨(R u124 Z3110 124),Z7218,(R u124 Z3110 124),(R u124 Z3110 124)⟩⟩,⟨⟨Z406,(R Z4819 u106 106),Z406,Z406⟩,⟨Z1400,(R (R Z5618 u38 38) u106 106),Z1400,Z1400⟩,⟨Z2388,(R Z6602 u104 104),Z2388,Z2388⟩,⟨(R u127 Z3260 127),(R Z7454 u104 104),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z671,(R Z5004 u76 76),Z671,Z671⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5843 u106 106),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2573 113),Z6729,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3506,(R Z7696 u94 94),Z3506,Z3506⟩⟩,⟨⟨(R Z888 u20 20),(R Z5157 u38 38),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1960,(R Z6090 u116 116),Z1960,Z1960⟩,⟨(R u127 Z2840 127),(R Z6860 u116 116),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3760,(R Z7797 u104 104),Z3760,Z3760⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3765,(R Z7802 u104 104),(R u1 Z8 1)⟩,⟨Z917,(R Z5162 u38 38),Z917,Z917⟩,⟨(R Z1972 u104 104),Z6099,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u127 Z2850 127),(R (R Z6866 u104 104) u116 116),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u1 Z201 1),(R (R Z4234 u20 20) u84 84),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1267,(R (R Z5286 u20 20) u84 84),Z1267,Z1267⟩,⟨Z2217,Z6446,Z2217,Z2217⟩,⟨(R u124 Z3120 124),(R Z7227 u94 94),(R u124 Z3120 124),(R u124 Z3120 124)⟩⟩,⟨⟨(R u1 Z423 1),Z4835,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R u124 Z1424 124),Z5647,(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨(R Z2396 u106 106),Z6611,(R Z2396 u106 106),(R Z2396 u106 106)⟩,⟨(R u63 Z3267 63),(R Z7473 u104 104),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u10 Z688 10),(R (R Z5021 u38 38) u76 76),(R u10 Z688 10),(R u10 Z688 10)⟩,⟨(R Z1737 u38 38),(R Z5851 u106 106),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2594,Z6754,Z2594,Z2594⟩,⟨Z3524,(R (R Z7712 u94 94) u104 104),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3832,(R (R Z7830 u104 104) u116 116),(R u65 Z34 65)⟩,⟨Z1023,Z5191,Z1023,Z1023⟩,⟨(R u36 Z2035 36),Z6215,(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R u49 Z2930 49),Z6915,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z4550,(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨Z1295,Z5420,Z1295,Z1295⟩,⟨Z2255,(R (R Z6506 u94 94) u104 104),Z2255,Z2255⟩,⟨Z3175,Z7256,Z3175,Z3175⟩⟩,⟨⟨(R u10 Z482 10),(R Z4884 u106 106),(R u10 Z482 10),(R u10 Z482 10)⟩,⟨Z1493,(R Z5724 u38 38),Z1493,Z1493⟩,⟨Z2476,(R Z6647 u104 104),Z2476,Z2476⟩,⟨Z3321,(R Z7614 u104 104),Z3321,Z3321⟩⟩,⟨⟨(R u79 Z743 79),(R Z5042 u76 76),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u36 Z1819 36),Z5970,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u49 Z2706 49),Z6792,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3614,(R Z7734 u104 104),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3882,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u88 (R u86 Z1115 86) 88),(R (R Z5231 u20 20) u84 84),(R u88 (R u86 Z1115 86) 88),(R u88 (R u86 Z1115 86) 88)⟩,⟨Z2105,Z6278,Z2105,Z2105⟩,⟨(R Z2988 u60 60),Z6995,(R Z2988 u60 60),(R Z2988 u60 60)⟩⟩,⟨⟨(R u15 Z302 15),(R Z4747 u76 76),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1323,Z5538,Z1323,Z1323⟩,⟨Z2339,Z6539,Z2339,Z2339⟩,⟨Z3214,(R Z7290 u116 116),Z3214,Z3214⟩⟩,⟨⟨(R Z562 u76 76),(R Z4917 u76 76),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R Z1521 u22 22),(R (R Z5796 u38 38) u106 106),(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨(R u49 Z2518 49),(R Z6679 u116 116),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3397,(R Z7645 u104 104),Z3397,Z3397⟩⟩,⟨⟨(R u15 Z762 15),(R (R Z5068 u20 20) u84 84),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u36 Z1835 36),Z6007,(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨Z2764,Z6828,Z2764,Z2764⟩,⟨Z3668,(R Z7753 u104 104),Z3668,Z3668⟩⟩⟩,⟨⟨⟨Z141,Z4146,Z141,Z141⟩,⟨(R u88 (R u86 Z1210 86) 88),(R (R Z5255 u20 20) u84 84),(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨Z2144,(R Z6339 u116 116),Z2144,Z2144⟩,⟨(R u127 (R u124 Z3050 124) 127),Z7026,(R u127 (R u124 Z3050 124) 127),(R u127 (R u124 Z3050 124) 127)⟩⟩,⟨⟨Z366,(R (R (R Z4775 u20 20) u38 38) u84 84),Z366,Z366⟩,⟨Z1370,(R Z5569 u106 106),Z1370,Z1370⟩,⟨Z2361,Z6570,Z2361,Z2361⟩,⟨(R u127 Z3249 127),(R Z7440 u94 94),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z643,(R Z4955 u76 76),Z643,Z643⟩,⟨Z1619,(R Z5819 u106 106),Z1619,Z1619⟩,⟨(R u49 Z2542 49),Z6711,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3467,(R Z7672 u104 104),Z3467,Z3467⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5116,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1912,Z6050,Z1912,Z1912⟩,⟨Z2796,(R Z6845 u116 116),Z2796,Z2796⟩,⟨Z3733,(R Z7778 u104 104),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3774,(R Z7818 u104 104),(R u1 Z18 1)⟩,⟨Z937,Z5167,Z937,Z937⟩,⟨(R Z1976 u104 104),Z6186,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2860,(R Z6871 u116 116),Z2860,Z2860⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4242 u20 20) u84 84),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1282,(R (R Z5291 u20 20) u84 84),Z1282,Z1282⟩,⟨Z2236,(R Z6466 u104 104),Z2236,Z2236⟩,⟨Z3124,Z7237,Z3124,Z3124⟩⟩,⟨⟨(R u65 Z447 65),(R Z4852 u106 106),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1447,Z5660,Z1447,Z1447⟩,⟨Z2401,Z6622,Z2401,Z2401⟩,⟨(R u63 Z3274 63),(R Z7567 u94 94),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z695,(R (R Z5025 u38 38) u76 76),Z695,Z695⟩,⟨(R (R Z1762 u100 100) u106 106),Z5863,(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R u49 Z2598 49),Z6758,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3553,(R (R Z7716 u94 94) u104 104),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3848,Z7836,(R u1 Z38 1)⟩,⟨(R Z1046 u22 22),(R (R (R Z5213 u20 20) u38 38) u84 84),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2039,Z6226,Z2039,Z2039⟩,⟨(R u113 Z2946 113),(R Z6971 u94 94),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u86 Z281 86),(R Z4658 u106 106),(R u86 Z281 86),(R u86 Z281 86)⟩,⟨Z1299,Z5456,Z1299,Z1299⟩,⟨(R (R (R Z2290 u76 76) u100 100) u106 106),(R Z6514 u94 94),(R (R (R Z2290 u76 76) u100 100) u106 106),(R (R (R Z2290 u76 76) u100 100) u106 106)⟩,⟨Z3192,(R Z7265 u104 104),Z3192,Z3192⟩⟩,⟨⟨Z512,Z4889,Z512,Z512⟩,⟨(R Z1497 u94 94),(R Z5734 u106 106),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2492,Z6655,Z2492,Z2492⟩,⟨Z3328,Z7623,Z3328,Z3328⟩⟩,⟨⟨(R u79 Z747 79),(R Z5050 u76 76),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u36 Z1823 36),(R Z5986 u94 94),(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R u49 Z2719 49),Z6816,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3618,Z7740,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z3982 u20 20) u84 84),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1141,(R (R Z5236 u20 20) u84 84),Z1141,Z1141⟩,⟨Z2121,Z6298,Z2121,Z2121⟩,⟨(R u124 Z2992 124),Z7000,(R u124 Z2992 124),(R u124 Z2992 124)⟩⟩,⟨⟨(R u15 Z314 15),Z4756,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R (R Z1337 u74 74) u94 94),(R (R Z5552 u38 38) u106 106),(R (R Z1337 u74 74) u94 94),(R (R Z1337 u74 74) u94 94)⟩,⟨Z2343,Z6546,Z2343,Z2343⟩,⟨Z3224,(R (R Z7346 u94 94) u104 104),Z3224,Z3224⟩⟩,⟨⟨(R u10 Z579 10),(R (R (R Z4923 u20 20) u76 76) u84 84),(R u10 Z579 10),(R u10 Z579 10)⟩,⟨(R Z1526 u22 22),(R (R Z5801 u38 38) u106 106),(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨(R u113 Z2526 113),Z6687,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3420,Z7650,Z3420,Z3420⟩⟩,⟨⟨(R u15 Z766 15),Z5091,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u36 Z1840 36),Z6014,(R u36 Z1840 36),(R u36 Z1840 36)⟩,⟨(R (R Z2777 u22 22) u38 38),(R Z6833 u94 94),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,⟨Z3684,Z7758,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),(R (R Z4194 u20 20) u84 84),(R u36 Z159 36),(R u36 Z159 36)⟩,⟨(R u88 (R u86 Z1223 86) 88),(R (R (R Z5261 u20 20) u84 84) u106 106),(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨(R u10 Z2149 10),Z6410,(R u10 Z2149 10),(R u10 Z2149 10)⟩,⟨(R u127 Z3061 127),(R Z7034 u116 116),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R Z379 u24 24),(R (R Z4780 u20 20) u84 84),(R Z379 u24 24),(R Z379 u24 24)⟩,⟨Z1389,Z5580,Z1389,Z1389⟩,⟨(R Z2370 u38 38),Z6584,(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨(R u127 Z3253 127),(R Z7446 u104 104),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4974 u76 76),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1631 u24 24),Z5827,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2546 49),Z6721,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3493,(R Z7688 u94 94),Z3493,Z3493⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z5135,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1922,Z6063,Z1922,Z1922⟩,⟨Z2800,Z6850,Z2800,Z2800⟩,⟨Z3745,(R Z7784 u116 116),Z3745,Z3745⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3814,(R Z7822 u104 104),(R u65 Z22 65)⟩,⟨Z961,(R Z5172 u106 106),Z961,Z961⟩,⟨Z2015,Z6195,Z2015,Z2015⟩,⟨(R Z2884 u24 24),Z6876,(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨(R u65 Z238 65),Z4419,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1287,(R (R (R Z5295 u20 20) u84 84) u106 106),Z1287,Z1287⟩,⟨Z2241,(R Z6482 u116 116),Z2241,Z2241⟩,⟨(R u127 Z3152 127),(R (R Z7245 u94 94) u116 116),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u10 Z463 10),(R Z4868 u38 38),(R u10 Z463 10),(R u10 Z463 10)⟩,⟨Z1456,(R Z5679 u38 38),Z1456,Z1456⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6634 u104 104),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3294 127),(R (R Z7585 u94 94) u116 116),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R (R Z720 u74 74) u94 94),(R Z5031 u76 76),(R (R Z720 u74 74) u94 94),(R (R Z720 u74 74) u94 94)⟩,⟨Z1808,Z5915,Z1808,Z1808⟩,⟨(R u113 Z2633 113),Z6762,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3575,(R (R Z7724 u94 94) u116 116),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3866,(R Z7841 u116 116),(R u1 Z42 1)⟩,⟨(R u86 Z1058 86),(R (R Z5222 u20 20) u84 84),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R u36 Z2049 36),Z6246,(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R u113 Z2955 113),(R Z6979 u116 116),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z286,Z4710,Z286,Z286⟩,⟨Z1303,(R Z5514 u106 106),Z1303,Z1303⟩,⟨Z2319,(R (R Z6523 u94 94) u116 116),Z2319,Z2319⟩,⟨Z3197,(R (R Z7275 u104 104) u116 116),Z3197,Z3197⟩⟩,⟨⟨(R u15 Z519 15),Z4902,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1504,Z5744,Z1504,Z1504⟩,⟨(R Z2504 u104 104),(R Z6663 u116 116),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3373,(R Z7633 u94 94),Z3373,Z3373⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z5058 u20 20) u84 84),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u36 Z1827 36),Z5994,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R u113 Z2733 113),Z6820,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3635,(R Z7745 u116 116),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R (R Z4054 u20 20) u76 76) u84 84),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1154 u24 24),(R (R Z5243 u20 20) u84 84),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R Z2134 u106 106),Z6311,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u124 Z3004 124),(R Z7016 u104 104),(R u124 Z3004 124),(R u124 Z3004 124)⟩⟩,⟨⟨(R u79 Z335 79),Z4764,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1341,(R Z5556 u38 38),Z1341,Z1341⟩,⟨Z2348,Z6555,Z2348,Z2348⟩,⟨(R Z3228 u94 94),(R Z7378 u104 104),(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨Z590,(R (R (R (R Z4928 u20 20) u38 38) u76 76) u84 84),Z590,Z590⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5806 u38 38),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2530 113),Z6694,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3446,(R Z7657 u116 116),Z3446,Z3446⟩⟩,⟨⟨(R u79 Z787 79),Z5104,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R Z1894 u38 38),(R Z6020 u116 116),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u86 Z2783 86),(R Z6837 u94 94),(R u86 Z2783 86),(R u86 Z2783 86)⟩,⟨Z3701,(R Z7763 u116 116),Z3701,Z3701⟩⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R (R Z4210 u20 20) u84 84),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨Z1248,(R (R Z5267 u20 20) u84 84),Z1248,Z1248⟩,⟨Z2153,(R Z6423 u104 104),Z2153,Z2153⟩,⟨(R u124 Z3101 124),Z7215,(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨(R u88 Z393 88),Z4814,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1394,Z5587,Z1394,Z1394⟩,⟨Z2382,(R Z6592 u116 116),Z2382,Z2382⟩,⟨(R u127 Z3257 127),(R Z7450 u116 116),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4991 u76 76),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5836,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2550 49),Z6726,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3500,(R Z7693 u94 94),Z3500,Z3500⟩⟩,⟨⟨(R (R Z885 u20 20) u22 22),Z5144,(R (R Z885 u20 20) u22 22),(R (R Z885 u20 20) u22 22)⟩,⟨Z1957,(R Z6075 u104 104),Z1957,Z1957⟩,⟨(R u63 Z2826 63),Z6855,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3756,(R Z7794 u116 116),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3826,(R Z7826 u104 104),(R u65 Z26 65)⟩,⟨(R Z965 u84 84),Z5178,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R Z2025 u104 104),(R Z6207 u104 104),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z2912,Z6883,Z2912,Z2912⟩⟩,⟨⟨Z249,Z4510,Z249,Z249⟩,⟨(R u10 Z1291 10),(R (R Z5304 u20 20) u84 84),(R u10 Z1291 10),(R u10 Z1291 10)⟩,⟨(R u36 Z2247 36),Z6490,(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨(R u127 Z3163 127),Z7251,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u10 Z474 10),(R Z4876 u106 106),(R u10 Z474 10),(R u10 Z474 10)⟩,⟨Z1471,Z5706,Z1471,Z1471⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6639 u104 104),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3298 127),Z7595,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z5037 u76 76) u106 106),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1813 u100 100),Z5955,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R Z2645 u116 116),Z6783,(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3598,(R Z7729 u94 94),Z3598,Z3598⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3875,Z7845,(R u65 Z62 65)⟩,⟨(R u88 (R u86 Z1106 86) 88),(R (R Z5227 u20 20) u84 84),(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨Z2084,Z6262,Z2084,Z2084⟩,⟨Z2965,(R (R Z6989 u94 94) u116 116),Z2965,Z2965⟩⟩,⟨⟨(R u86 Z290 86),(R Z4737 u76 76),(R u86 Z290 86),(R u86 Z290 86)⟩,⟨(R u10 Z1307 10),Z5528,(R u10 Z1307 10),(R u10 Z1307 10)⟩,⟨Z2329,Z6534,Z2329,Z2329⟩,⟨Z3201,Z7281,Z3201,Z3201⟩⟩,⟨⟨(R u79 Z551 79),(R Z4910 u76 76),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1512,(R (R Z5789 u38 38) u106 106),Z1512,Z1512⟩,⟨(R u49 Z2511 49),Z6670,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3380,(R (R Z7640 u94 94) u116 116),Z3380,Z3380⟩⟩,⟨⟨Z758,(R (R Z5062 u20 20) u84 84),Z758,Z758⟩,⟨(R u36 Z1831 36),(R Z6002 u104 104),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u113 Z2744 113),Z6824,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3654,(R Z7749 u104 104),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4121 u20 20) u84 84),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u88 Z1161 88),(R (R (R Z5249 u20 20) u38 38) u84 84),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u10 Z2140 10),Z6330,(R u10 Z2140 10),(R u10 Z2140 10)⟩,⟨(R u63 Z3031 63),(R Z7020 u104 104),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z4770 u20 20) u84 84),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1355,Z5563,Z1355,Z1355⟩,⟨Z2354,Z6562,Z2354,Z2354⟩,⟨(R u63 Z3239 63),Z7424,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u15 Z621 15),(R (R (R Z4932 u20 20) u76 76) u84 84),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5813 u38 38),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2536 113),(R Z6705 u116 116),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3458,(R Z7668 u104 104),Z3458,Z3458⟩⟩,⟨⟨(R u79 Z794 79),Z5110,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1900,Z6027,Z1900,Z1900⟩,⟨(R u86 Z2792 86),(R Z6841 u104 104),(R u86 Z2792 86),(R u86 Z2792 86)⟩,⟨Z3716,(R Z7767 u116 116),Z3716,Z3716⟩⟩⟩,⟨⟨⟨Z194,(R (R (R Z4219 u20 20) u38 38) u84 84),Z194,Z194⟩,⟨Z1260,(R (R (R Z5281 u20 20) u38 38) u84 84),Z1260,Z1260⟩,⟨Z2189,Z6434,Z2189,Z2189⟩,⟨(R u124 Z3113 124),(R Z7220 u104 104),(R u124 Z3113 124),(R u124 Z3113 124)⟩⟩,⟨⟨(R u10 (R u1 Z408 1) 10),Z4822,(R u10 (R u1 Z408 1) 10),(R u10 (R u1 Z408 1) 10)⟩,⟨Z1406,(R Z5621 u38 38),Z1406,Z1406⟩,⟨Z2389,(R Z6603 u104 104),Z2389,Z2389⟩,⟨(R u127 Z3261 127),(R Z7461 u104 104),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u10 Z676 10),(R Z5007 u76 76),(R u10 Z676 10),(R u10 Z676 10)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5844 u106 106),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2575 113),Z6730,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3517,(R (R Z7698 u94 94) u104 104),Z3517,Z3517⟩⟩,⟨⟨(R Z889 u22 22),(R (R Z5158 u38 38) u106 106),(R Z889 u22 22),(R Z889 u22 22)⟩,⟨Z1967,(R Z6091 u116 116),Z1967,Z1967⟩,⟨(R u127 Z2841 127),Z6862,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3761,(R Z7798 u104 104),Z3761,Z3761⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3769,(R Z7805 u116 116),(R u1 Z9 1)⟩,⟨Z934,(R Z5164 u38 38),Z934,Z934⟩,⟨(R Z1973 u104 104),Z6170,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u127 Z2852 127),(R Z6867 u104 104),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u1 Z211 1),(R (R Z4237 u20 20) u84 84),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1268,(R (R Z5287 u20 20) u84 84),Z1268,Z1268⟩,⟨Z2218,(R Z6450 u94 94),Z2218,Z2218⟩,⟨(R u124 (R Z3121 u116 116) 124),Z7228,(R u124 (R Z3121 u116 116) 124),(R u124 (R Z3121 u116 116) 124)⟩⟩,⟨⟨(R u1 Z424 1),Z4838,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u124 Z1427 124),(R Z5654 u38 38),(R u124 Z1427 124),(R u124 Z1427 124)⟩,⟨(R Z2397 u106 106),Z6614,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u63 Z3268 63),Z7479,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u10 Z689 10),(R (R (R Z5022 u38 38) u76 76) u106 106),(R u10 Z689 10),(R u10 Z689 10)⟩,⟨Z1757,Z5853,Z1757,Z1757⟩,⟨(R u49 Z2595 49),Z6755,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3536,(R (R Z7713 u94 94) u104 104),Z3536,Z3536⟩⟩⟩,⟨⟨⟨Z35,Z3842,(R (R Z7831 u104 104) u116 116),Z35⟩,⟨Z1038,(R (R Z5208 u20 20) u84 84),Z1038,Z1038⟩,⟨(R u36 Z2036 36),Z6218,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R u49 Z2932 49),(R Z6925 u104 104),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R (R Z4594 u38 38) u106 106),(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨(R u10 Z1296 10),(R Z5424 u106 106),(R u10 Z1296 10),(R u10 Z1296 10)⟩,⟨(R u36 Z2257 36),(R (R Z6507 u94 94) u104 104),(R u36 Z2257 36),(R u36 Z2257 36)⟩,⟨Z3177,(R Z7258 u104 104),Z3177,Z3177⟩⟩,⟨⟨(R u10 Z483 10),(R Z4885 u106 106),(R u10 Z483 10),(R u10 Z483 10)⟩,⟨(R Z1494 u94 94),(R Z5725 u106 106),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨Z2477,(R Z6650 u104 104),Z2477,Z2477⟩,⟨Z3324,(R (R Z7615 u104 104) u116 116),Z3324,Z3324⟩⟩,⟨⟨(R u79 Z744 79),(R Z5043 u76 76),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u36 Z1820 36),Z5978,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R u49 Z2707 49),Z6808,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3615,Z7736,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3885,(R Z87 u74 74),(R Z87 u74 74)⟩,⟨(R u88 (R u86 Z1118 86) 88),(R (R Z5232 u20 20) u84 84),(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨Z2107,(R Z6282 u116 116),Z2107,Z2107⟩,⟨(R Z2989 u60 60),Z6996,(R Z2989 u60 60),(R Z2989 u60 60)⟩⟩,⟨⟨(R u15 Z305 15),(R Z4748 u76 76),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1329,Z5539,Z1329,Z1329⟩,⟨Z2340,(R Z6541 u104 104),Z2340,Z2340⟩,⟨Z3215,(R Z7291 u116 116),Z3215,Z3215⟩⟩,⟨⟨(R u10 Z567 10),(R Z4918 u76 76),(R u10 Z567 10),(R u10 Z567 10)⟩,⟨(R Z1522 u22 22),(R (R Z5797 u38 38) u106 106),(R Z1522 u22 22),(R Z1522 u22 22)⟩,⟨(R u49 Z2519 49),(R Z6680 u116 116),(R u49 Z2519 49),(R u49 Z2519 49)⟩,⟨Z3412,Z7646,Z3412,Z3412⟩⟩,⟨⟨(R u15 Z763 15),(R (R Z5069 u20 20) u84 84),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u36 Z1836 36),Z6010,(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨(R Z2774 u38 38),(R Z6829 u94 94),(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3670,Z7754,Z3670,Z3670⟩⟩⟩,⟨⟨⟨Z146,Z4147,Z146,Z146⟩,⟨(R u88 (R u86 Z1211 86) 88),(R (R Z5257 u20 20) u84 84),(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨(R u10 Z2145 10),Z6346,(R u10 Z2145 10),(R u10 Z2145 10)⟩,⟨(R u127 (R u124 Z3051 124) 127),Z7027,(R u127 (R u124 Z3051 124) 127),(R u127 (R u124 Z3051 124) 127)⟩⟩,⟨⟨(R Z376 u24 24),(R (R Z4776 u20 20) u84 84),(R Z376 u24 24),(R Z376 u24 24)⟩,⟨Z1371,(R Z5571 u106 106),Z1371,Z1371⟩,⟨Z2364,Z6571,Z2364,Z2364⟩,⟨(R u127 Z3250 127),(R (R Z7441 u94 94) u116 116),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4970 u38 38) u76 76),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1627 u24 24),(R Z5820 u106 106),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2543 49),Z6714,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3488,Z7677,Z3488,Z3488⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5127,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1918,Z6054,Z1918,Z1918⟩,⟨(R u86 Z2797 86),Z6846,(R u86 Z2797 86),(R u86 Z2797 86)⟩,⟨Z3735,(R (R Z7779 u104 104) u116 116),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3794,(R Z7819 u104 104),(R u65 Z19 65)⟩,⟨(R Z940 u20 20),Z5168,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1977,(R Z6190 u94 94),Z1977,Z1977⟩,⟨Z2871,Z6872,Z2871,Z2871⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4250 u20 20) u84 84),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1283,(R (R (R Z5292 u20 20) u84 84) u106 106),Z1283,Z1283⟩,⟨Z2237,Z6470,Z2237,Z2237⟩,⟨(R u63 Z3127 63),(R (R Z7241 u94 94) u104 104),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u65 Z449 65),Z4855,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1452,(R (R Z5673 u38 38) u106 106),Z1452,Z1452⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6627,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 (R u124 Z3291 124) 127),(R Z7571 u104 104),(R u127 (R u124 Z3291 124) 127),(R u127 (R u124 Z3291 124) 127)⟩⟩,⟨⟨Z706,(R (R Z5028 u38 38) u76 76),Z706,Z706⟩,⟨(R Z1763 u106 106),Z5870,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u49 Z2609 49),Z6759,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3557,(R (R Z7717 u94 94) u104 104),Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3849,Z7838,(R u1 Z39 1)⟩,⟨(R Z1048 u22 22),(R (R Z5214 u20 20) u84 84),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2040,Z6230,Z2040,Z2040⟩,⟨(R u113 Z2947 113),Z6972,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z282,(R Z4660 u106 106),Z282,Z282⟩,⟨(R u10 Z1300 10),Z5509,(R u10 Z1300 10),(R u10 Z1300 10)⟩,⟨Z2295,(R Z6518 u94 94),Z2295,Z2295⟩,⟨Z3194,(R Z7272 u104 104),Z3194,Z3194⟩⟩,⟨⟨(R u15 Z513 15),Z4894,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1499,(R Z5735 u106 106),Z1499,Z1499⟩,⟨Z2493,Z6658,Z2493,Z2493⟩,⟨Z3352,Z7626,Z3352,Z3352⟩⟩,⟨⟨(R u79 Z748 79),(R Z5051 u76 76),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u36 Z1824 36),Z5990,(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u113 Z2727 113),Z6817,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3619,(R Z7741 u104 104),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4014 u38 38),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1142,(R (R (R Z5238 u20 20) u38 38) u84 84),Z1142,Z1142⟩,⟨(R Z2130 u106 106),Z6302,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u124 Z2995 124),(R Z7002 u104 104),(R u124 Z2995 124),(R u124 Z2995 124)⟩⟩,⟨⟨(R u15 Z320 15),Z4757,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R Z1338 u74 74),(R Z5553 u38 38),(R Z1338 u74 74),(R Z1338 u74 74)⟩,⟨Z2344,Z6547,Z2344,Z2344⟩,⟨(R Z3225 u94 94),(R (R Z7350 u94 94) u116 116),(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨(R u10 Z580 10),(R (R (R Z4924 u20 20) u76 76) u84 84),(R u10 Z580 10),(R u10 Z580 10)⟩,⟨Z1553,(R Z5802 u38 38),Z1553,Z1553⟩,⟨(R u113 Z2527 113),(R Z6690 u116 116),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3434,Z7651,Z3434,Z3434⟩⟩,⟨⟨(R u15 Z767 15),Z5094,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1871,Z6015,Z1871,Z1871⟩,⟨(R (R Z2778 u22 22) u38 38),(R Z6834 u94 94),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3686,Z7759,Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z4198 u20 20) u84 84),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u88 (R u86 Z1224 86) 88),(R (R Z5262 u20 20) u84 84),(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨Z2150,Z6411,Z2150,Z2150⟩,⟨(R u127 Z3062 127),(R Z7035 u116 116),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u88 Z382 88),(R (R Z4781 u20 20) u84 84),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1390,Z5581,Z1390,Z1390⟩,⟨Z2376,Z6587,Z2376,Z2376⟩,⟨(R u127 Z3254 127),Z7447,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4975 u76 76),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u88 Z1649 88),Z5828,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u49 Z2547 49),Z6723,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3495,(R (R Z7690 u94 94) u104 104),Z3495,Z3495⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z5137,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1923,Z6067,Z1923,Z1923⟩,⟨Z2806,Z6851,Z2806,Z2806⟩,⟨Z3746,Z7785,Z3746,Z3746⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3816,(R Z7823 u104 104),(R u65 Z23 65)⟩,⟨Z962,(R Z5174 u106 106),Z962,Z962⟩,⟨Z2016,Z6199,Z2016,Z2016⟩,⟨(R u88 Z2889 88),Z6880,(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R u65 Z239 65),Z4470,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1288,(R (R (R Z5297 u20 20) u84 84) u106 106),Z1288,Z1288⟩,⟨Z2242,(R Z6483 u116 116),Z2242,Z2242⟩,⟨(R u127 Z3153 127),(R Z7247 u94 94),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u10 Z466 10),(R (R Z4869 u38 38) u106 106),(R u10 Z466 10),(R u10 Z466 10)⟩,⟨Z1464,(R Z5689 u106 106),Z1464,Z1464⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6635 u104 104),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 (R u124 Z3295 124) 127),(R Z7587 u94 94),(R u127 (R u124 Z3295 124) 127),(R u127 (R u124 Z3295 124) 127)⟩⟩,⟨⟨(R Z721 u94 94),(R Z5032 u76 76),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨Z1809,Z5935,Z1809,Z1809⟩,⟨(R u113 Z2634 113),Z6763,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3585,(R Z7725 u94 94),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z3868,Z7842,(R u10 (R u1 Z43 1) 10)⟩,⟨Z1075,(R (R Z5223 u20 20) u84 84),Z1075,Z1075⟩,⟨Z2050,(R Z6250 u94 94),Z2050,Z2050⟩,⟨(R u113 Z2956 113),(R Z6982 u94 94),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u86 Z287 86),Z4718,(R u86 Z287 86),(R u86 Z287 86)⟩,⟨(R u10 Z1304 10),Z5520,(R u10 Z1304 10),(R u10 Z1304 10)⟩,⟨Z2326,(R (R Z6524 u94 94) u116 116),Z2326,Z2326⟩,⟨Z3198,(R Z7276 u104 104),Z3198,Z3198⟩⟩,⟨⟨(R u15 Z524 15),(R (R (R Z4904 u20 20) u76 76) u84 84),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1506,Z5747,Z1506,Z1506⟩,⟨(R Z2505 u104 104),(R Z6664 u116 116),(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3375,(R Z7634 u94 94),Z3375,Z3375⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z5059 u20 20) u84 84),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u36 Z1828 36),Z5995,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u113 Z2738 113),Z6821,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3637,Z7746,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R (R Z4055 u20 20) u76 76) u84 84),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u88 Z1156 88),(R (R Z5244 u20 20) u84 84),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2135,(R Z6322 u104 104),Z2135,Z2135⟩,⟨(R u124 Z3006 124),(R Z7017 u104 104),(R u124 Z3006 124),(R u124 Z3006 124)⟩⟩,⟨⟨(R u79 Z340 79),Z4765,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1343,(R Z5558 u38 38),Z1343,Z1343⟩,⟨Z2349,(R Z6558 u116 116),Z2349,Z2349⟩,⟨(R Z3229 u94 94),(R (R Z7380 u104 104) u116 116),(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨Z618,(R (R (R Z4929 u20 20) u76 76) u84 84),Z618,Z618⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5807 u38 38),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2531 113),Z6699,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3452,(R Z7660 u104 104),Z3452,Z3452⟩⟩,⟨⟨(R u79 Z788 79),(R Z5106 u38 38),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R Z1896 u38 38),Z6022,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u86 Z2788 86),(R Z6838 u94 94),(R u86 Z2788 86),(R u86 Z2788 86)⟩,⟨Z3703,Z7764,Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R (R (R Z191 u76 76) u84 84) u100 100),(R (R Z4211 u20 20) u84 84),(R (R (R Z191 u76 76) u84 84) u100 100),(R (R (R Z191 u76 76) u84 84) u100 100)⟩,⟨Z1256,(R (R (R Z5277 u20 20) u38 38) u84 84),Z1256,Z1256⟩,⟨(R u10 Z2154 10),Z6426,(R u10 Z2154 10),(R u10 Z2154 10)⟩,⟨(R u124 Z3107 124),(R Z7216 u94 94),(R u124 Z3107 124),(R u124 Z3107 124)⟩⟩,⟨⟨(R u88 Z396 88),Z4815,(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1395,Z5603,Z1395,Z1395⟩,⟨Z2383,Z6595,Z2383,Z2383⟩,⟨(R u127 Z3258 127),Z7451,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z660 79),(R Z5001 u76 76),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5838 u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2551 49),Z6727,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3501,(R (R Z7694 u94 94) u116 116),Z3501,Z3501⟩⟩,⟨⟨(R (R Z886 u20 20) u22 22),Z5145,(R (R Z886 u20 20) u22 22),(R (R Z886 u20 20) u22 22)⟩,⟨Z1958,Z6078,Z1958,Z1958⟩,⟨(R u127 Z2834 127),(R Z6856 u104 104),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3758,(R Z7795 u116 116),Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3829,(R (R Z7827 u104 104) u116 116),(R u65 Z27 65)⟩,⟨(R Z966 u84 84),Z5179,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z2027 u104 104),Z6210,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u49 Z2920 49),Z6907,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R Z268 u22 22),(R Z4518 u38 38),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1292,(R (R Z5307 u20 20) u84 84),Z1292,Z1292⟩,⟨Z2249,(R Z6494 u94 94),Z2249,Z2249⟩,⟨(R u127 Z3164 127),Z7252,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u10 Z475 10),Z4877,(R u10 Z475 10),(R u10 Z475 10)⟩,⟨Z1490,(R (R Z5718 u38 38) u106 106),Z1490,Z1490⟩,⟨Z2454,(R (R Z6642 u104 104) u116 116),Z2454,Z2454⟩,⟨(R u127 Z3300 127),Z7596,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z5038 u76 76) u106 106),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1814 u100 100),Z5962,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u36 Z2653 36),(R Z6786 u104 104),(R u36 Z2653 36),(R u36 Z2653 36)⟩,⟨Z3601,(R (R Z7730 u94 94) u116 116),Z3601,Z3601⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3879,(R Z7846 u116 116),(R u65 Z64 65)⟩,⟨(R u86 Z1108 86),(R (R (R Z5228 u20 20) u84 84) u106 106),(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨Z2089,(R Z6266 u104 104),Z2089,Z2089⟩,⟨Z2971,Z6992,Z2971,Z2971⟩⟩,⟨⟨(R u86 Z292 86),(R Z4740 u76 76),(R u86 Z292 86),(R u86 Z292 86)⟩,⟨(R u10 Z1308 10),Z5531,(R u10 Z1308 10),(R u10 Z1308 10)⟩,⟨Z2330,Z6535,Z2330,Z2330⟩,⟨Z3208,Z7283,Z3208,Z3208⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4912 u38 38) u76 76),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1513,(R Z5791 u38 38),Z1513,Z1513⟩,⟨(R u49 Z2512 49),Z6671,(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨Z3392,(R Z7641 u94 94),Z3392,Z3392⟩⟩,⟨⟨(R u15 Z759 15),(R (R (R Z5064 u20 20) u38 38) u84 84),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u36 Z1832 36),(R Z6003 u104 104),(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨(R u113 Z2745 113),Z6825,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3661,(R Z7750 u104 104),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4122 u20 20) u84 84),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u88 Z1162 88),(R (R Z5250 u20 20) u84 84),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2141,Z6331,Z2141,Z2141⟩,⟨(R u63 Z3037 63),(R Z7021 u104 104),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z4771 u20 20) u84 84),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1356,(R Z5566 u106 106),Z1356,Z1356⟩,⟨Z2355,Z6563,Z2355,Z2355⟩,⟨(R u63 Z3241 63),(R Z7431 u116 116),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z622 15),(R (R (R Z4933 u20 20) u76 76) u84 84),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5815 u38 38),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2538 113),(R Z6706 u116 116),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3460,(R Z7669 u104 104),Z3460,Z3460⟩⟩,⟨⟨(R Z810 u76 76),Z5111,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1901,Z6034,Z1901,Z1901⟩,⟨Z2793,Z6842,Z2793,Z2793⟩,⟨Z3719,Z7768,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R (R Z4225 u20 20) u84 84) u106 106),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1262,(R (R (R Z5282 u20 20) u38 38) u84 84),Z1262,Z1262⟩,⟨Z2191,(R Z6438 u116 116),Z2191,Z2191⟩,⟨(R u124 Z3116 124),Z7222,(R u124 Z3116 124),(R u124 Z3116 124)⟩⟩,⟨⟨(R u10 (R u1 Z414 1) 10),Z4823,(R u10 (R u1 Z414 1) 10),(R u10 (R u1 Z414 1) 10)⟩,⟨(R (R Z1418 u20 20) u60 60),Z5628,(R (R Z1418 u20 20) u60 60),(R (R Z1418 u20 20) u60 60)⟩,⟨Z2390,Z6606,Z2390,Z2390⟩,⟨(R u127 Z3263 127),(R Z7469 u104 104),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u10 Z682 10),(R Z5008 u76 76),(R u10 Z682 10),(R u10 Z682 10)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5846 u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2576 113),Z6751,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3519,(R (R Z7702 u94 94) u116 116),Z3519,Z3519⟩⟩,⟨⟨(R u86 Z907 86),(R Z5159 u38 38),(R u86 Z907 86),(R u86 Z907 86)⟩,⟨Z1968,(R Z6092 u116 116),Z1968,Z1968⟩,⟨(R u127 Z2846 127),(R Z6863 u104 104),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3762,(R Z7799 u104 104),Z3762,Z3762⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29564 ok29564)
