import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1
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
private def s11705 : Store4 := (node (node (node (node (node (lf 57349) (lf 1089973376620322978) (lf 3187075) (lf 107759388057668)) (node (lf 5033385995) (lf 1053962173196812426) (lf 3391835) (lf 107763280150566)) (node (lf 14295408787) (lf 14430126278) (lf 9663873040) (lf 14295408787)) (node (lf 1315106069256880132) (lf 1908841) (lf 12483035194) (lf 1315106069256880132))) (node (node (lf 1335443) (lf 12550815898) (lf 3326229) (lf 9127297032)) (node (lf 1187981) (lf 12322920488879339913230) (lf 3309929) (lf 491568)) (node (lf 18143619751945) (lf 53332555767885) (lf 79173159321616) (lf 18143619751945)) (node (lf 57727112241161) (lf 13429788191944845590604) (lf 14228095060) (lf 57727112241161))) (node (node (lf 10000375941) (lf 11953940561512599404548) (lf 3506479) (lf 111060070252556)) (node (lf 13892968591) (lf 8043744303020015894674) (lf 3219847) (lf 120958225186866)) (node (lf 14698373275) (lf 843811) (lf 983064) (lf 14698373275)) (node (lf 10994736881380117200906) (lf 16443662547) (lf 116555749425228) (lf 10994736881380117200906))) (node (node (lf 13356032135) (lf 1630345) (lf 3227975) (lf 127553281785876)) (node (lf 5570207763) (lf 121510330785941) (lf 12214362166) (lf 115462277578826)) (node (lf 1269903) (lf 7047258149) (lf 11677564974) (lf 1269903)) (node (lf 96218744414351) (lf 7986667575) (lf 882782499154460684) (lf 96218744414351)))) (node (node (node (lf 548869) (lf 1499191) (lf 3285391) (lf 990907373118521426)) (node (lf 13624254603) (lf 59929625469003) (lf 3375457) (lf 127554489745446)) (node (lf 1677910035) (lf 104576584825608357357895706) (lf 102264245534736) (lf 1677910035)) (node (lf 88859811084653856798556166) (lf 13282196222757368004648) (lf 14227767372) (lf 88859811084653856798556166))) (node (node (lf 1409359877) (lf 516143) (lf 3522847) (lf 111059801817096)) (node (lf 1140973575) (lf 113813011087502) (lf 3482023) (lf 1044942872669356080)) (node (lf 1261025489527668744) (lf 105181121531399715726983244) (lf 981863891926204432) (lf 1261025489527668744)) (node (lf 57727649128457) (lf 7584210991) (lf 14630649946) (lf 57727649128457))) (node (node (lf 13221666949) (lf 1630279) (lf 3424567) (lf 9396125708)) (node (lf 26939175837705) (lf 1744981) (lf 3383707) (lf 108864805060676)) (node (lf 14832279693) (lf 1925349) (lf 11274911784) (lf 14832279693)) (node (lf 15771984011) (lf 2007157) (lf 116556554829908) (lf 15771984011))) (node (node (lf 22541129293829) (lf 127556637982856) (lf 3162443) (lf 882795691481890852)) (node (lf 12013707411) (lf 134705007206597) (lf 14362894422) (lf 134153975529546)) (node (lf 6509830169) (lf 7852564549) (lf 11677925422) (lf 6509830169)) (node (lf 11745411214) (lf 8389615707) (lf 81371108990996) (lf 11745411214)))) (node (node (node (lf 1106053) (lf 12282388631) (lf 3326217) (lf 15570108511)) (node (lf 1155085) (lf 51132458639373) (lf 3490145) (lf 11408900138)) (node (lf 5838921751) (lf 990912328639266970) (lf 119856431841296) (lf 5838921751)) (node (lf 8486285992611741450374) (lf 7315742795) (lf 917580) (lf 8486285992611741450374))) (node (node (lf 2483134469) (lf 680003) (lf 3326245) (lf 6125057699778824273932)) (node (lf 9731956875) (lf 102158438020456222141603906) (lf 3277173) (lf 1098989367538040880)) (node (lf 6107389979) (lf 778331) (lf 11677319192) (lf 6107389979)) (node (lf 128104447402149) (lf 1657386792662171752) (lf 983136) (lf 128104447402149))) (node (node (lf 4765048839) (lf 12027736546106338197510) (lf 3547567) (lf 882786895388868628)) (node (lf 10035244966473436872712) (lf 64327135158341) (lf 13087244312) (lf 115461874925636)) (node (lf 14765162636) (lf 1892547) (lf 119858042454056) (lf 14765162636)) (node (lf 1392804) (lf 16443654372) (lf 74773166424072) (lf 1392804))) (node (node (lf 9731907719) (lf 58829979623499) (lf 3408207) (lf 107763145932836)) (node (lf 12013756563) (lf 1098999269653364932) (lf 917571) (lf 134154512400466)) (node (lf 352291) (lf 16443547845) (lf 116560447045686) (lf 352291)) (node (lf 62125695688721) (lf 68727329366077) (lf 11140849702) (lf 62125695688721)))) (node (node (node (lf 1597573) (lf 1491112) (lf 3457297) (lf 630578721870413832)) (node (lf 9887797105876965343236) (lf 12249124504285601153036) (lf 3260771) (lf 127554758180906)) (node (lf 14429642887) (lf 1810525) (lf 9664692240) (lf 14429642887)) (node (lf 26940786663461) (lf 68727060930661) (lf 13825441870) (lf 26940786663461))) (node (node (lf 4630814725) (lf 1728707) (lf 3424553) (lf 7453367388276404027404)) (node (lf 11745222795) (lf 120410953392339) (lf 3424633) (lf 884784)) (node (lf 1794203) (lf 1585320401457348640) (lf 14227767320) (lf 1794203)) (node (lf 15637749925) (lf 1990771) (lf 1015928) (lf 15637749925))) (node (node (lf 11208351879) (lf 13893165191) (lf 3260741) (lf 1044916484390125588)) (node (lf 9731940489) (lf 51132995510293) (lf 11678277678) (lf 134153572876356)) (node (lf 221199) (lf 1876069) (lf 11275305000) (lf 221199)) (node (lf 1433647) (lf 8121147479) (lf 9127583752) (lf 1433647))) (node (node (lf 2885787659) (lf 99740291179273090748661770) (lf 3342675) (lf 882796790993518630)) (node (lf 1220629) (lf 1098999269653250196) (lf 983107) (lf 15570141288)) (node (lf 1400995) (lf 7047274535) (lf 12214730806) (lf 1400995)) (node (lf 11289920813158002606098) (lf 1007735) (lf 891820484734795844) (lf 11289920813158002606098))))) (node (node (node (node (lf 90117) (lf 1089971177395601554) (lf 3219847) (lf 13288333382)) (node (lf 5033517067) (lf 51132458688581) (lf 3244381) (lf 8560172046994641551398)) (node (lf 14295408773) (lf 14430126230) (lf 92368640737296) (lf 14295408773)) (node (lf 15369314469) (lf 66528037642343) (lf 12483166266) (lf 15369314469))) (node (node (lf 7158066364012550996100) (lf 12550750362) (lf 3424537) (lf 7453367386077380771848)) (node (lf 1155205) (lf 13893198023) (lf 3244397) (lf 120952453562416)) (node (lf 1261025489527685140) (lf 68725987057749) (lf 954842293356625936) (lf 1261025489527685140)) (node (lf 26940786647049) (lf 7584211051) (lf 14362214486) (lf 26940786647049))) (node (node (lf 11074117765) (lf 11953940565910645915652) (lf 3162419) (lf 8117477196528920117260)) (node (lf 7600842263877932630150) (lf 8929188018558074372242) (lf 3391869) (lf 127555295051826)) (node (lf 10403094669) (lf 942187) (lf 1015832) (lf 10403094669)) (node (lf 12550791339) (lf 16443662515) (lf 116556286296140) (lf 12550791339))) (node (node (lf 1122313) (lf 1908933) (lf 3260743) (lf 134150351650836)) (node (lf 5570453523) (lf 134704470319301) (lf 622659) (lf 120959835799626)) (node (lf 1237135) (lf 7852630117) (lf 116559910174766) (lf 1237135)) (node (lf 96218677297294) (lf 206716307161204) (lf 9396019212) (lf 96218677297294)))) (node (node (node (lf 90119) (lf 11437260579116744491030) (lf 3293443) (lf 1044950569250971730)) (node (lf 13624270987) (lf 51132458688525) (lf 3408225) (lf 11140956198)) (node (lf 1677910023) (lf 121510733439179) (lf 9664299024) (lf 1677910023)) (node (lf 88859811120682653817520134) (lf 15638257833) (lf 14362001484) (lf 88859811120682653817520134))) (node (node (lf 2483101701) (lf 565315) (lf 3178789) (lf 909801898767892488)) (node (lf 3154255887) (lf 1695889) (lf 3506545) (lf 1098986069003108400)) (node (lf 1269787) (lf 14832853205) (lf 79173159485456) (lf 1269787)) (node (lf 10920688686960707141640) (lf 7449731119) (lf 14630715482) (lf 10920688686960707141640))) (node (node (lf 13221798021) (lf 56630687883271) (lf 3522871) (lf 990868891083964428)) (node (lf 10035172900632860393480) (lf 51132995625029) (lf 3441023) (lf 111063828348996)) (node (lf 10335977612) (lf 1990885) (lf 113260972589096) (lf 10335977612)) (node (lf 8633913991695749628042) (lf 68727597867109) (lf 117655798153302) (lf 8633913991695749628042))) (node (node (lf 22541666230281) (lf 1663051) (lf 3244363) (lf 891802890870849572)) (node (lf 14161191059) (lf 121510330671253) (lf 14631329882) (lf 990902975944425546)) (node (lf 6509830161) (lf 7852564517) (lf 11677958190) (lf 6509830161)) (node (lf 96218677297294) (lf 8389615675) (lf 882795693293994020) (lf 96218677297294)))) (node (node (node (lf 1138821) (lf 12282290327) (lf 3178765) (lf 884831)) (node (lf 42332338626565) (lf 59928551661581) (lf 3514795) (lf 990885382684278826)) (node (lf 12282159251) (lf 120960977617050) (lf 9664462864) (lf 12282159251)) (node (lf 8486322021408760414342) (lf 7315742763) (lf 983116) (lf 8486322021408760414342))) (node (node (lf 4630618117) (lf 1614019) (lf 3162407) (lf 8560027917512914272268)) (node (lf 9731956871) (lf 102157552558725185994768402) (lf 3309941) (lf 14093533232)) (node (lf 1269907) (lf 778327) (lf 12482723864) (lf 1269907)) (node (lf 11342766217) (lf 1657386792662171696) (lf 1015904) (lf 11342766217))) (node (node (lf 9597689991) (lf 12027736550504384708614) (lf 3178821) (lf 909808493555744788)) (node (lf 10035244966473436856328) (lf 46734814781461) (lf 11274616867) (lf 120959433146436)) (node (lf 270359) (lf 1990891) (lf 11275075624) (lf 270359)) (node (lf 11409850508) (lf 16443654356) (lf 882780300131205128) (lf 11409850508))) (node (node (lf 9731907717) (lf 50032947060747) (lf 3162451) (lf 8560172045895129923620)) (node (lf 14161240211) (lf 990909030104334484) (lf 1597552) (lf 127558113624156)) (node (lf 417827) (lf 16443547813) (lf 117659958689846) (lf 417827)) (node (lf 62125695639569) (lf 14020088513050675347548) (lf 11409285162) (lf 62125695639569)))) (node (node (node (lf 1138823) (lf 33539064487979) (lf 3522833) (lf 90169080578056)) (node (lf 1207006482449645572) (lf 12249124504285601103884) (lf 3342691) (lf 134151828045866)) (node (lf 14429905047) (lf 53332555817037) (lf 954842291477512208) (lf 14429905047)) (node (lf 57727112241189) (lf 62129722662989) (lf 117661971955796) (lf 57727112241189))) (node (node (lf 9463472261) (lf 1613893) (lf 3162411) (lf 107761535320076)) (node (lf 13892706443) (lf 133605092925651) (lf 3449251) (lf 16375513136)) (node (lf 12550627475) (lf 1585320401457348640) (lf 14362001432) (lf 12550627475)) (node (lf 1044928033423917192) (lf 7852679251) (lf 963870383332311094) (lf 1044928033423917192))) (node (node (lf 13355835527) (lf 14430036103) (lf 3342661) (lf 81371108605972)) (node (lf 79724123619464) (lf 64327135043605) (lf 13087653934) (lf 990899677409542212)) (node (lf 188431) (lf 7315726437) (lf 954855485617045544) (lf 188431)) (node (lf 26941189349415) (lf 8121147447) (lf 990866691188293640) (lf 26941189349415))) (node (node (lf 5033271307) (lf 129207314800843) (lf 3359063) (lf 11140464678)) (node (lf 46730922074131) (lf 1761367) (lf 1597560) (lf 134155988795496)) (node (lf 1466531) (lf 6912794663) (lf 12214796342) (lf 1466531)) (node (lf 11289920815357025861650) (lf 974959) (lf 909834883244310596) (lf 11289920815357025861650))))) (node (node (node (node (lf 155653) (lf 1089973376418857106) (lf 3227907) (lf 13556768842)) (node (lf 9597722763) (lf 59928551710789) (lf 3277149) (lf 108862791794726)) (node (lf 116558232961156) (lf 14430027926) (lf 95667175669776) (lf 116558232961156)) (node (lf 1026913085091496068) (lf 66528037642281) (lf 12483231802) (lf 1026913085091496068))) (node (node (lf 1089541) (lf 516155) (lf 3359007) (lf 107761266884616)) (node (lf 1171471) (lf 13893197967) (lf 3285391) (lf 891820483057057840)) (node (lf 1261021641035644936) (lf 68725987057741) (lf 954842294161932304) (lf 1261021641035644936)) (node (lf 57727649128485) (lf 7584211047) (lf 14362280022) (lf 57727649128485))) (node (node (lf 13221601413) (lf 97926681115943859833552900) (lf 3277107) (lf 909804097791148044)) (node (lf 1187857) (lf 8929206032956583854226) (lf 3416479) (lf 14764703804)) (node (lf 14832328853) (lf 106994141370981130044981282) (lf 95668786282536) (lf 14832328853)) (node (lf 11745452171) (lf 16309182643) (lf 117654187327564) (lf 11745452171))) (node (node (lf 13745036271623) (lf 1613961) (lf 3293511) (lf 747687701318516772)) (node (lf 10134659219) (lf 117112149942421) (lf 1597516) (lf 127556905664586)) (node (lf 10335993998) (lf 7315693637) (lf 11677728814) (lf 10335993998)) (node (lf 11745444006) (lf 206716307161192) (lf 81370236190740) (lf 11745444006)))) (node (node (node (lf 155659) (lf 11437512784544503578646) (lf 3211529) (lf 14764728412)) (node (lf 13624369291) (lf 59928551710733) (lf 3440993) (lf 134151559610406)) (node (lf 3691192343) (lf 121510733439131) (lf 113259361976336) (lf 3691192343)) (node (lf 100617059377319) (lf 15638241449) (lf 14630469708) (lf 100617059377319))) (node (node (lf 4630585349) (lf 581699) (lf 3195173) (lf 127552476479496)) (node (lf 5301739535) (lf 1687696) (lf 3539313) (lf 1044943972181000240)) (node (lf 3959644179) (lf 14832845012) (lf 11274616856) (lf 3959644179)) (node (lf 11342766245) (lf 62129856913457) (lf 14630748250) (lf 11342766245))) (node (node (lf 2617319431) (lf 12027736550504854511682) (lf 3359035) (lf 738671705970737172)) (node (lf 10035244958226898321416) (lf 64327672045651) (lf 13087408144) (lf 8117477227315245695044)) (node (lf 14765211796) (lf 1876163) (lf 116559507521576) (lf 14765211796)) (node (lf 11476967565) (lf 68727597867093) (lf 666607518017028104) (lf 11476967565))) (node (node (lf 9740061023700435124228) (lf 50033081294923) (lf 3391821) (lf 11006246948)) (node (lf 12013723795) (lf 134705007206549) (lf 1597536) (lf 120960372670546)) (node (lf 303139) (lf 6778560549) (lf 102266795671606) (lf 303139)) (node (lf 26941189333009) (lf 8255135803) (lf 11006631972) (lf 26941189333009)))) (node (node (node (lf 1204357) (lf 100617260679318) (lf 3244301) (lf 16375513183)) (node (lf 1206973497100812292) (lf 59929625468941) (lf 3539297) (lf 1098971775351783466)) (node (lf 14429642899) (lf 120960977551514) (lf 9664593936) (lf 14429642899)) (node (lf 8486322024707295297670) (lf 15772246187) (lf 1015884) (lf 8486322024707295297670))) (node (node (lf 2483200005) (lf 1630403) (lf 3211559) (lf 8560036924712169029644)) (node (lf 11745239183) (lf 102158438002440724053245970) (lf 3252619) (lf 14764703792)) (node (lf 1269899) (lf 778319) (lf 622616) (lf 1269899)) (node (lf 128104447402121) (lf 1657386792662138928) (lf 983152) (lf 128104447402121))) (node (node (lf 10134560903) (lf 98531217821735768159698950) (lf 3195205) (lf 9932505108)) (node (lf 9731956877) (lf 64327135158293) (lf 11274838056) (lf 127556503011396)) (node (lf 270351) (lf 1990851) (lf 11275206696) (lf 270351)) (node (lf 1392780) (lf 134706416615636) (lf 891787499385962504) (lf 1392780))) (node (node (lf 756683911430455428) (lf 99740291233317385855918146) (lf 3195219) (lf 127554355527716)) (node (lf 14161436819) (lf 1098999269653364884) (lf 983075) (lf 14764834908)) (node (lf 1351843) (lf 15369543845) (lf 119858981978166) (lf 1351843)) (node (lf 1466419) (lf 14020088513050675216444) (lf 107758515421232) (lf 1466419)))) (node (node (node (lf 1204359) (lf 33539064487963) (lf 3178773) (lf 91268592222216)) (node (lf 9731940491) (lf 1695823) (lf 3178857) (lf 11945787440)) (node (lf 963870385950048390) (lf 68725987057755) (lf 981863889644388368) (lf 963870385950048390)) (node (lf 26940786663433) (lf 68727060930637) (lf 14227865684) (lf 26940786663433))) (node (node (lf 10000343173) (lf 11953940565911115702338) (lf 3195179) (lf 8117450174931155845132)) (node (lf 11745222791) (lf 118211795902611) (lf 3506553) (lf 120953527566384)) (node (lf 14698111123) (lf 193520556818464) (lf 786456) (lf 14698111123)) (node (lf 1400875) (lf 7852679219) (lf 100063612108854) (lf 1400875))) (node (node (lf 11208417415) (lf 1630405) (lf 3162439) (lf 107762072190996)) (node (lf 1204243) (lf 121510330785989) (lf 107214061436974) (lf 111063962566726)) (node (lf 86441664369572614215221262) (lf 7852597349) (lf 92365419806760) (lf 86441664369572614215221262)) (node (lf 91277957943850287122169870) (lf 7986798679) (lf 1044909887320743944) (lf 91277957943850287122169870))) (node (node (lf 5033287691) (lf 981897982089117834) (lf 3424599) (lf 1044926379994775590)) (node (lf 10182981044251920580612) (lf 12618104422856248672278) (lf 1597564) (lf 16375513196)) (node (lf 1351717) (lf 15638257831) (lf 12214829110) (lf 1351717)) (node (lf 133603213598867) (lf 14093861976347205419070) (lf 13154115652) (lf 133603213598867))))) (node (node (node (node (lf 286725) (lf 8929061901273685835922) (lf 3260675) (lf 14093639762)) (node (lf 10403029131) (lf 42336231399437) (lf 3318163) (lf 111061815083046)) (node (lf 1237015) (lf 104576584825608357357961242) (lf 100065222246416) (lf 1237015)) (node (lf 1368103) (lf 13282160193960349040680) (lf 13825065036) (lf 1368103))) (node (node (lf 872488965) (lf 516151) (lf 3440927) (lf 882780301003620360)) (node (lf 1140973579) (lf 13893165199) (lf 3457393) (lf 13153894448)) (node (lf 1261025489527685128) (lf 68725718556749) (lf 981863890047156240) (lf 1261025489527685128)) (node (lf 57727112224777) (lf 7584211023) (lf 14630518874) (lf 57727112224777))) (node (node (lf 11074183301) (lf 1026937276495052932) (lf 3359031) (lf 127552744914956)) (node (lf 26939175854089) (lf 8929206034056095482002) (lf 3359103) (lf 15570108476)) (node (lf 14832328845) (lf 1892581) (lf 102265856147496) (lf 14832328845)) (node (lf 15772115115) (lf 134156727763122) (lf 119853210615884) (lf 15772115115))) (node (node (lf 13745036271621) (lf 1908873) (lf 3342663) (lf 7231871364596804927524)) (node (lf 10403094675) (lf 134704470319253) (lf 13826023502) (lf 13556875338)) (node (lf 2214797329) (lf 7315693605) (lf 11677859886) (lf 2214797329)) (node (lf 11745443982) (lf 206716307144808) (lf 9932890132) (lf 11745443982)))) (node (node (node (lf 77978150488493595035746308) (lf 11437512784544503480342) (lf 3293449) (lf 15570108479)) (node (lf 13624500363) (lf 59929625468997) (lf 3473761) (lf 882798990016774186)) (node (lf 5838675991) (lf 120410684874907) (lf 116557896908816) (lf 5838675991)) (node (lf 96218610196615) (lf 128108541542568) (lf 786508) (lf 96218610196615))) (node (node (lf 1409392645) (lf 614467) (lf 3309861) (lf 9127690248)) (node (lf 5301985295) (lf 1728595) (lf 3178869) (lf 13556596784)) (node (lf 6107127819) (lf 794719) (lf 92364077334552) (lf 6107127819)) (node (lf 92919941079177) (lf 62129722695729) (lf 917600) (lf 92919941079177))) (node (node (lf 4764803079) (lf 12027664488512300269574) (lf 3350935) (lf 765693303735009300)) (node (lf 10035244966473436872716) (lf 51132995624981) (lf 107212048171024) (lf 909834884116725828)) (node (lf 14765211788) (lf 1925351) (lf 117659019165736) (lf 14765211788)) (node (lf 11409850508) (lf 13724936101522781798484) (lf 738665112055087112) (lf 11409850508))) (node (node (lf 9740061028098481635332) (lf 43435877294091) (lf 3359055) (lf 1044925280483147812)) (node (lf 14161207443) (lf 134704470204565) (lf 917539) (lf 127557442535506)) (node (lf 319523) (lf 15638241445) (lf 12214435894) (lf 319523)) (node (lf 62125695688745) (lf 68727329366109) (lf 882796792805621798) (lf 62125695688745)))) (node (node (node (lf 1335429) (lf 1499305) (lf 3326221) (lf 7231754255613330292744)) (node (lf 9887797105876965343236) (lf 12249052438445024641036) (lf 3162467) (lf 120957688315946)) (node (lf 12282159239) (lf 120410617757850) (lf 9664659472) (lf 12282159239)) (node (lf 1384489) (lf 15772237994) (lf 13825409102) (lf 1384489))) (node (node (lf 4630683653) (lf 1663171) (lf 3309863) (lf 9395634188)) (node (lf 13892722831) (lf 102158438020455122562727954) (lf 3375481) (lf 15570108464)) (node (lf 1532059) (lf 193520556818524) (lf 13825064984) (lf 1532059)) (node (lf 11342749833) (lf 1657386792527921200) (lf 1015920) (lf 11342749833))) (node (node (lf 11208302727) (lf 15503843527) (lf 3227973) (lf 990873288056373268)) (node (lf 9731956873) (lf 64327672045637) (lf 13087604776) (lf 13154222148)) (node (lf 221207) (lf 8929278100447367282850) (lf 11275272232) (lf 221207)) (node (lf 1343628) (lf 16443539668) (lf 945830694914506760) (lf 1343628))) (node (node (lf 1138699) (lf 99739700883462732043010058) (lf 3277139) (lf 93469628776486)) (node (lf 7748434236364146507923) (lf 1098995421161226388) (lf 1335416) (lf 134155183489116)) (node (lf 1368227) (lf 7047274567) (lf 12214599734) (lf 1368227)) (node (lf 32439284424723) (lf 14020088513050138345532) (lf 778288) (lf 32439284424723)))) (node (node (node (lf 1204363) (lf 94905178124557991190806554) (lf 3293461) (lf 9127198728)) (node (lf 1155211) (lf 12322920488879339945998) (lf 3211625) (lf 990889780730806320)) (node (lf 13745439023113) (lf 68725718605901) (lf 79171280273424) (lf 13745439023113)) (node (lf 57727649128487) (lf 13429734148749317144652) (lf 14227996756) (lf 57727649128487))) (node (node (lf 11074084997) (lf 11953868503918561476612) (lf 3359023) (lf 882782500026875916)) (node (lf 13892706439) (lf 133605361361107) (lf 3187075) (lf 1098999263142838320)) (node (lf 14698111115) (lf 942181) (lf 917528) (lf 14698111115)) (node (lf 10994736874783047434250) (lf 7718199347) (lf 981897974504865868) (lf 10994736874783047434250))) (node (node (lf 13355901063) (lf 1908935) (lf 3211591) (lf 115458653700116)) (node (lf 3422724115) (lf 134705007206611) (lf 12214255651) (lf 127556637229126)) (node (lf 1269911) (lf 7047258181) (lf 100067235512366) (lf 1269911)) (node (lf 91277957943850287122137102) (lf 7986798647) (lf 74774039224328) (lf 91277957943850287122137102))) (node (node (lf 2885902347) (lf 1053955576127045770) (lf 3359067) (lf 11140562982)) (node (lf 1243039678052057092) (lf 12618104422856248573974) (lf 13087014988) (lf 1243039678052057092)) (node (lf 10773348921001831055364) (lf 127558852591782) (lf 12482871354) (lf 10773348921001831055364)) (node (lf 837769598262853778) (lf 3162371) (lf 1044942872669577284) (lf 837769598262853778))))))
set_option maxRecDepth 524288 in
private def p11705 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x24c15680c1098616142dc8159818207a40c381e7037a193427c84f5064a0e741f5868f091a1224245848f087211242268497022e12641f983b3076e0fec1d183a506ba19f42ab854100d603440d581590302087c21583bd084d19f60c3818d0af61504086820e8c9b05ac2d844878ad216d428b85b10b72121c04883c5073a164a243c5b9090e1934347448786320c74243814e8c9b122421f81dd037a07521e2c0ab07520f12322c117091e0cea0e1c1c30446058426144ad895a0eca265c33d0e26049a1fbc3f70d1d1326218845a8233046419e44c787da09b418444c5816a130e0e181e6897f04c4184437d86fa064225dc1690a8112d601f871a8883124422044ad867a12ae24884aa895311dc22c44a788fa0bf21fbc3f7094b125c245449b86de1c6a243c1390b55106e029805502c9106620c868e878b033c1d9841b0959006e00d807481eb03d41e28204836301040d8428b851a0a2a228c2930e11113e016864483bf08a40ef42b584561c0a13fc22b0cf909e601a827e849b0d8432641c182e207020dfc171037d08b6116824c841f089c107418b82de062a0c4c16f0311082e117827883f7089c105417382e607ea120c22b048108f6115823c848b08ac122423184620ad2127c22d049d0946116825084ab08b412a42b184620ac2159c23105650c261988308853f0cd414f415d88a20572225c4510895106e228841a8863113c2184417889e105a208c44f0821003e243800e893312a4253447d897611f224bc4c509851206262848088db13142364429899210a2203c4c9080d11fe264847e88f7132423d446f899211ba226c4c90899111e2648446890b12942424483896a120a235c4b508d5105625a8414884f12fc21342eb897e0baa239c4bf08e50ff626583fc8853131c1fe434589320d12213c4970689109624d834482bb10a40ae440b884e0572203c42502b9003e205800e880b101c00743ff880a003a175c3ff001d012602482eb048d087e112821e860f0cc418342fd86660bf217fc33305fd0a8619a82a084ef08bc13b4275845e09d215bc231056d0cde1978336832705dc0c946ff84661bfa025c23300951a3e0b5833a8cf308dc33c4493878a1a3a21ac237092510ce115843484a708b412943d7808a10ca123c233048d09f611b827c832b05dc0ca41ff82f607fa101c17b04050b1e11c82c6858308e416040b981720f5a103c17b040d08060bd8200840b05ec10241cb82f2072a140c23705010b1611c82c48e2f0dcc352418582ea0612332c17b0cc91c2e024870a8e2b048c389c48d084712ec21140bd83c602f405a80748e1f00dc121442181fe10841214439897610e2224c4bb0891197e05e80b90045090e11582428cbb197c16a82d10cb9197e32f82db0da10b0e11c82c2867b0cbc19e470d891a12e625d84b88db702840a8464b80ae00f403a42c3878a03d4161404b8096091a321c01d00e9064e02b819283f305cc0fc463f84720b0a250c4a1081f121c20741df8156077a31ec35f071108fe115823e8c7318e431f863d050a192a31fc6390c860a0c31f464586be090a321c2890c731914321828f0c710a2e14582870db51c26019870386ca09120c2c37500960612356c37307a1107e243841e8843116c227842083bb0ea411481f10156077219dc32f067506c604f81b100b2008a258c3630961110e25f84428d4b05d402381848d1f03d4163420d844e0832206c40d08a919f601682408cf3022413e466b822a008c0998164887f132421f419182ee0642334c3a903de0ed2249c08905010afe15f83128923124c2484665878a03d410144c1816a036a129c37b00a2094a216c17f00da10b4206c4c10819196620084528c9b06940bf44b187e20e8221ec16d0879128e22b84b5094511a61f883ce8813102425883ce830305b40c0445f88d212fc229443d8062060221ac369006e0b6c122443386aa0d2c123440385aa038407f427f86d60602073c469097e104a052c237072a023c13f406981ce03940b24007818e001c35c40098e2e10ca003c0c7015601a405680a5005600a438780090c9a0024334802b04660974012866b0362001c33241b18286027c0b280e502ee008c0a1870280c3017c0114009801201841ba81cd02ea00940d88713030906c638c8435080610f438a869080c300b4014865102ea00b401281cd0d1e1c5421e8403086a117c38c87090cf21a940a1809f046a01840b280e50045002601481b10cb200240d8c02d0d5206c4003870c8cb3098c32c400986ea08cc0ba802d004a091c35680070466098c33e8143013e04040b2805d0045001e004800700020dec0c48251086e119624384648d5b098c356445d897e11a2200c40108b91c6e0ba81848e33001c000837903111c5e25f849c8e1708cc385443b897e10ea38ac00700060e4c0df4713835a19ea387c0c70e1d11de20484768e130024000837704a1127e201849e836300b43848175004a1aa433c81b10309111620484448e23100c22f470f804e18da334c02d005619a2386c25f0d491ab6354825d0d591c2e1b882ef048d1c261b783750d511c1e25f84328833034c08cc48f022f12a420c4115822a04640114113822e044c01143d7838a079a1e9c3d706960f4a0bfc16d02fd1c1609b82208e0701740b24701835a075a37fc045048d) (ReplayFast.packedGroup 6 0xfba13bc0430e35000e19a83310005090601986ad08be0902001c461080211ac229827700060902356c33506621ab2254c2d70c190ca6198832f06510fbe168824309520cc419983bb05610ca61f783288a2f145c2d24275866a0cc41c88274845b0cd4199822c8d5b01ec13b467f89521696198833301c20aca1e6c0eb004504b6027824e80ff10ec03f81c1025a0baa1cac08f0729039e1e680248133026407385b089770d1c38d40578976008c32f805703d107ae0bb81ea893f127c35341a383461692250c04f075e0d6c0d484a08c7316d40a5461f85b604ca234c36308d116961b3871c80c308d403044c9894608f2241c6c7033e19fa22bc48308ad04ce2d2836d007204ca228c5a50992114224fc6bb05b6195223dc61f0d6e068433d42958c3e19b40d386b6852311b4245428b893e11ea079c63901e60a2c14a82910d9d1a1624b83f28b7301442dc464583e214c2216c56503e216ba015c02b085916ee1ec83db0b7515ce05080da860b048c18243d186f21a120e9c17902ea074a1e1c3d90ae50f061e186ac810f021c042816485e70bcc17c83c107a11636192831d0b19131e1d786d6824708e411a83008127043c049847b05aa048a1f6c3ed02620c1a061c0c302c906ae192833682b3131c0d5815888e305a4086847087ff068c33a43f582d20ce41e683f907e9026e1ff809a8c7b191406544718e2a0cea129c5af08e215e2094c2530251164e086820c889705a422544a18942164a315c3db07c9186631e862b050e186231ec2850c5116e61bd825482a70a1415a412986f616e2092c12902a604921d2c63d074a08f2000c001048100261bc843d00120e1a38fc3db06711c3602b80550429165e0b4833c88cb0a1413f4253886e119412944a1894201b224fc70d0679116e05a81e2883b107407f445582c2036a026c04d08a6116c22a87070822127c2cb41b182ee06c2053c169014d100e1b184028c930d6c324471d806205fa38cc35f0e1d05660578158898f04c4263445186da1c620c5c1a1031508ae1158450889f08ac227471980720902140c30b050108361ed820c85fb04e4189405b80b605920c4c37903110a8605683a70541024e0b4809305f91c4e1b981ad0e351c26232842e835f06bc01f4703835a061207ec03501f9064e0d981928af700e42bd454182e20d6c2a0424d80620932025c37500951bae01e8643020910f61bc804d034206221b0c36108791b3607482048b4b0db42d2467d80a20dec128440988121162255c353058d10561e18204876b12ac1da43ff882a0ffa249c2390925165e1c3859700d919360a0822286730cbc19183cd06721c341f146498352155a2dcc051031109e60b68278872b0e54140409980f60a3404c45b582720cb22d8c07b072216c2259c377009e0942201c4690966107c201418b86f2062a2d8c28d041511e60b68479086209e22d5c2930481169601c818086d70dac1de817f03f2110c2154173801a05ca2cbc1f103111076175841c88d30b541dd84688b270ddc1c3440d805a090c206806c80df013c037458586a60f42008c011003a04122bdc13302fd0d3e1a781948ad30e5404781ca8aaf0ebc1c345418726109a28bc47708c513ee15180a4845b0ddc11644f9861610d227bc37105d21bfa27ac0790135132e00f8104898b0b9c261c0eb020900fe01f83730e350ece1d483b2844b08941f58428897705e40bb81e480c305940778060894b05a4091c1230846123419e4425816202cc011420f82d60cf2088c3e10222083a17ec10f07b20bf21fdc43108490ec6246848f097212641f283fb0761112e19e848708961252182c1150609121e08683db041d120611283eb074e10a2093c169024d11ee1ec83e288e3043420c40f38c720a2c36682930dd503be07980ef02c910e63738649050e1b5a20cc169099504de09b8164882f04dc111411987da12fa068c16b023203420c5c04d03150ece0f883b287eb0c8c0b483f4880b03a40ff411b82360c121fac33b094a0fd21fbc239046e0c421efc0c103d10f160ad80d083cf03040f343ab882e116a1d2c49f08a90e8e01e841b00450e26074810483f7120424541338992090a095c39d0789024e23d8489067900962d884bb0b6a16c42c9809303f616e4192833b0916125c244847f089a1234211839d09f613dc27c84f501420e242b480b5098a079c0f484c10b0a06f40e280630366015c1f583f30a820864104821302ca04ac09c8133043e16ac01183bd061200941398127021604240fc844508090e262dc83250676123421181ef0aae085c2a0857b021a0e2406d8161029603e4091438980c6049a0fdc5b1097616d42d881fb0b250a7e0998135004507ee04985b9064a0e7419d848f09320ecc1d382ab0b2d07de09c814e8357120423840a9826604040a640a7867a1c4c09440938b620cbc04985170c9a13ec27b84f909ea16d40f981f10aae15a410b85b9038602e42bd85410b0a089c08683eb0b260ab4192839d01821a3c1fb81e9091a1224245848f030e063c22484970932083c0fd83f307f60f841ef821d03ee0ec42d2840706ba0e2433580a9014e127401282ea82b309b41d5829e812716e404985b10b6a145c32684870b260ab4192839d01821a3c20c84c3091616142368159005a0a6a049c5170c9a121c2da85b10b26)) (q (ReplayFast.packedGroup 6 0x3ca05ec1c50179025e10c803f01ae0984031811b012e12d41e5834b05ee0be407782c7061a0c2c13e81070466103204bc2c904ce0864130811b028a0f2404b8132828b00fc06b82f701de00fc039807103a6008c09ac135029504ce01285530a9e0a2c2964097804a04cc1c285af0a7e0a2c2d1403f812e00fc0eb4097812e00ac13080150432046c15681bf03d20b040f683df01820664109830f02c9025e0158261002a006c10c811b02aa08cc0a0402b8056006c0a2801f0026041416480c504ca01dc1118637012e1a9a0a2c265028a08640158265093e09841338491096a0d2c0c9811b003e120a078c069020900ae015807101e200f406b806903a6008a0aac2f705f2055418584aa81e309940788145807e071a078c0f104ce127c0c940f183de0512076c0f101da05920a2c2650056035c17b80ef00e601c42488175004500ae11c801504ca00ac01e864b0dd601d402a8053069a04dc0a28219042a105407a82f08057086401581ef807e099c132822308a2152401283850b2100ae132849f04ce00ac0c9c6b7044612fa015c2610236099400a849f055a0a740f781930c6e1a9c35c86af005608fa0e3c223038d07be0aa82f706a609ec16341ed83da155428181f10a8907b60f781ed03e6159a0f7c51503de14120a0c5910a1607cc2a440a5814a0502111c6a70c6e0a4c35c41fd844607f425e82b706da0e4425884a3045505061ca81410ad1130616586f0897f170c2ad83850b81114635484510cdd005600a8642873f088c1b684bd07220e7a25ec6f9033e1a2a087c40d0b16043c29a41338cea04cc36a42238d0e067c37241938d5e064c35341a1808e088a03fc17100fd00260d08008838f19b422886a6827704ec0e344a18d421ae434e86bb02e61a42249c64d0925124635386550cda187c35d448385ee0be419582c688531c3421443ff87fe18b2111c6cd06961c6a0e3c239038e088a0fec4830d41071e0e381fd04410c0e08a830288cb0cac0a740ad887202b40a5418183020cea22dc6390db509f606b8164811b023413e444380b20642145c169051506960d481a50c350e7e1b284c9073d02be11780ae887308e40a78151007a0a7a04bc033012e08fa214c11300460594078821482b315242a3854b0aa615140ac8550884b01a407782f684b7096c011441386aa036a206c5350832163a1fdc08905510a0e14186e68603199418042bb804a150c243857c823b0f1c07782bb02390fde1d7864687e711540a543e9822605921f3c14702c90f660f382ac83fb07f412043d585520ab2152c0e9004501760f0816480b3017402c8164834f069c15243cf86d21c3a1e6c38507cd0ef6189827c87670a7c0b2404d833e0134227431d8a420c7428e43a3821e12921b7c39b0b29006e009801a86af0dbc1ab4173877a0d8c1f88393079e12bc21d844302e50e6e2c6858f063e169a1c7c39d07650e0620984f486cf05ac067405b80be016a05fc0bf00450d5e0dc86a485230fa418e842909120cea069c29705220cda00cc01901a50c5600c8314827b006409e40578032015a14fc019053d0d5600c8424869b00641d141b1803206c2143c0190cd5044e00c8112822b006408a40238032008a120c01906ad08fe019823e815b00f405641eb850e09020bcc01903b205e432f409382d2024a095c1f1025505e626c817702f2116c26c81eb05590b461f5831f04da12fa0f5c0c103d508e60ba817903a108d61b482428383028426041818d0a122a056c2ed020900ae22f85b0803302b41a680190e3602b40db802a815f05b41b3839107f60602056c4e503ae08d40e0809109d6028426680ad063e13f2056c0ad0056018c057423583ae024401580630632028426680ad015f13b40b5863c815b02b405784e7079a136a119c43904661b2c146863a815f02ac05784cd0556139a119c285052619020c9c2870c6d00ae119823504d2064c015423786ca11920c9c197071d048e3128629050a18ba015c4f3024613fc1c08193005607c426e402b824613fc0158233046e133c0508438805708d4119826909ae13cc09184ff073608e43648625009e00ac0dc867084730d541a68235046e08e414286290dc21b74027840d05920b441ea86e887030fcc35c412389ca009409184bd092206ac2cb84d082470e041ec812309d10e0611a823304d20e041f243f3846608dc1a8c6a7050a1aba0f4c65d0db2198c16986f082b30c6c0ac419387e60d3400c8193042e1c6c05081d683270d4405a8573032607a21f9c2ad079b08d411b819886931bb436982d10ded070609c83f6833303041544127824e06640e041278c6a069431840c3821a049a043c087018506fe2cf854d03e6143a052c3df014906261a48584814b02940f2400b83b60e4c0c4800b037d0f2e0db803e86db1a040cf86d4856f1a340cf86fa8437086c333819f0ce5086e0d281990d0507060cf863282e7086c0b981c0854b0db42bd4281804e0ada045c08b054a09f20aac2f905020bda069c03d07990336066815501a50e66113810d02b90c261e5839907e507ee19d81fb06110ed60f883a9076a083a04bc3ab012d0e3e1a8834d071d07ae0bc81ea88d70de41c3446187260e8215bc0c9094104fe07082d507760ada09ec13f02790c561ab827b062905060a08220827b04f401143ef86d2) (q (ReplayFast.packedGroup 6 0xcc1f7860681cb08b4057860b04ce175a070c6590459037623b85a4817f0d6c03e8556817b0d942d540af866a0ccc09640ad850a09d2028c377066a0ccc0cd805102fe1c2412a40a58366078c36b405380a61b4a04bc6ff04d1020629a85910b1e025c04081c3042e02941ef8169067a122419780250ade15fc2c3859507b61202052c025012e061c10b844b0add025e00a808103820502040c0bf0043008404080a1015a06dc0eb40818042005405080ac8043028404080210289020605281d680fb065c00a847b00fa06a40ce868880fb18b423d819f0c39002e21d8707001501be2928523073a146a02bc117091e083a022c3db07c500d60c98096803b00dc16d801c8053022418584f9018a022c1a980bc803b069411a400d8dca0a3432386e5050a1b54072800d02921982006c02901ca13dc37d804502fa05b4372822f006a09e4215842f0802107c20780570dde0b7408a826507ae0d1c12e862d0dbe013c006806f05d6020c13786990cfa093c34482fb0c7e0b0c0b1801d01de1b0c1b581e104120652037c62d0dbe00d40be80fb02c601ba006c0290dbe013c3778401006a183c308816d0dca08bc00682eb01ba037c31f86c30236080a006c04f001a01f4137808101fa093c1288121023e0f74253840a80af00a4372805705aa09cc1dd80e1006a05b41178279015e10ac23982eb0462092c12e86de805300a4072c6e505121bca014c0290dca0a1436a40298052099431640298dca0a3432381490dca198401483750ce900a6146864704ba1b7c27b8045022a1bbc0278029045e038437d80e5080211cc09f827304da0bac1a0825081cb12bc23486c680af11e409f40178082015a009c0170025031627c830b06a6022c07782c4811f0afc18a4087873a1522024c1ad03c9004600880c505ca0bbc07581830092085c0e6808f010d03160a48041002208e40a1809f0152015c1a6835704d1021e0e68011059203ac0c18239008203e40a1809f018a02a402b817706ae0dfc1e3810304820e5c1de809902ca041c03b81b101e61294034c42d0a2500460758183039a05ec00881430dfe03940348357035a06dc0f280bb010d040e0a48312818b0524020817701520312075c219047203ac0e68041013e044c10a8417034103ae0e68277068e050c1ec844281d30d3c0e540db85b60f3a05bc1b5002902d60dc849a814b06dc05240b3854609a2029c0530de902c622081dc803f0c1400f825a813b115c122404782b60342010c0150472008402383550ae5011e00a80470042007403480e501d202d410c821506fa064425d8162808f008404e8069008e041204ec239013a00840b080b1016602d405b835502aa03ac0bc822102b1027610c81490042011c1c48011020a01a407280b5042a075c25d8190808f08e400a809d04310086020804703ad005e00b802102090276080810306aa036c0a1809d07d105ce0e783d10dbd03de0b080f6829f1b0434b86f702e61bd2052c0a108aa076c0eb870103aa011c05684c30712053c0528317065902b60e980ac83c70a24365411585ba091a05ec2f907ce045405e41db81420fca026c04d0d15073e1bb837b0d1107262cf85a1073a16220ccc6190331071e26386d4838b0d8c1d084a3086506ce1478282834b0da42044163852a06941ff40f782c603dc04c41b18d461afc35e869f02e61a4a0ccc6270c460a3430b401f803e0af4181419382360c020c6c18d07bd05e61de831080ef05e403b417b80820412065c167019501361af804c82f30dbc1cd831b0b5905d60ba852702f2147a0bac175063905e618f852a82ef04040d84175864a0c6c294415f82be16742d983270b1d057e0af8589064616520afc321064a1682026c02d0099002e0cf800a82ab05ec152411d82c604720a2c0a108b504f61988290809b0de4026402382060404011413b840604ec100413781da07fa053c23904ba029c156413584ba0f52099c37906be0e92093c0990559043e0d9801481eb0f6c1e140f38a7e191428040d7872a0aa2062c17903c502fe285859103e2158205ec425090502b622a80ad029502ee1538268815b040408184128027004c082811301d20852053c2a9013302ec05f4097892603d204ac5bb0b7a0f842e540138026132a047c417080901ce1a4808f05ae01ca047c4c10db102361c283b6810b0e143344077873616ca03ac385076101ce16686d080e3032404c405b810a0fea004c1db0011015e080814300b6008a02ac3510d71014e14286e2807f01641be402b8746167200dc3a90959005610c802b01b200ac01d80750472006c089801500a600ec09b870d00ae08141a9834b039612d40e8403d806e1082015c26504ce00fc01e80550056035c078402b807e015403880d700d20b2401e80f90056018c10c808d00e605d41e5802303aa023c1198097097a07f41fb839e80e700fc02a80d700e200ac1308219012a0844382803d011a057c03482ab018a0b240e980230872119405681cf00ee02f41bf82e1078e0724120835900e6056204bc55d014e14ba04ac0d7007a08e41d9408d82ee084c1d94055807e00f411c801b0c9601d402a8053026e086421481a103ad01ce10d8127006602541d58242807f099410c803f055601c4039809704c2046c031810f03a6023413e8135022502362da813d011a) (ReplayFast.packedGroup 6 0x85c062841704d202cc05d8259072e04dc052805b00c20f1a03cc56b011e07c42db402981aa1522005c68d0dfa002c34d401b802a1882007c3a9015608a40b5833d01a2006c1da8057091212540328067087e07740ef839300f2003c03f8380801f0004014818b001e10da06ac06b008102360f9808c80af015c1b3407d80fa1a9c35b81330cf50326129853e818b095c1bf40c183ce00ea010c02102e9007e11c801e80d30084034406f804201ba05fc23901ed02f60108134814f008405340b7804203ca057c021037d02b601081ec814b08e414f406184720182050c239050d027611c811281330084287409780421422047c0210a3101ce010850680e30084289406d80421402031c0210a05016e11c824080b30084282405380421432023c0210a290106010850a807f0084288403b80420ab2015c32b0021004e2cb848f022e004a007c1090216003a006c00d0df1002e1d7835b0016127423540238b0604642d44019807614d200bc37304ed004e1e28418802304e40fb814d0142005c0098217028601640088041013e011c0aa82ad01821c1407481d0802f02840088013047205240a18041013e006415681bb03a2098c1c5838d04be0c1400b80a9011e026406b40198286106c050804104ca098411c814900b6008c00c8303002f0f4c0154013814200fc04f801504720104156801304d202ec00b80f080270ab404f8041007e050c00a823904ba0864089816501320304080809700260d1c221402b81f2130c039859b005614e201fc2190082027c11c81490022050c0898165007e02a4093403f802600fc02981d080bb039c191833907f2060202dc05b0559014e109805c80a306ac1ce83b0809f11141c18344808f01040bb80f0807714fc1ce8542807307cc019c06b008e1062000c001073100c60008224805b00041fe40298002101a013c00102b900263288653050a196a002c0a500a50006002825f0001001601680330012009c30885ed000a181c01885e7034e0b2c0274005804e00a400280630bcd00160d382c905b2014400286128003000430140338002180c13085d8801300a41e585d9004e00a40e680430e2600b430885f10bee17cc004861280630b4c33f844e805b0004301825d0bf900261af83af0011001611b845f0159000e0508010800300143038003007601b40168319000100b6016800301fa00e4019840108a601c41af82430062179a038c0390c2101b6016800301fa00e4019840108a60b24121835f0c2100ee0148063004d00b60168027007600140148607098a179a016c003007200143038611005a0b2416c800180a2000430940638082131201cc61304ce00e403185fd059200141b2806d051e08f4229840101d60392036c2c9000a00a403680fd0486114c20080af0bae0b7c2ed406d80520bb4173860880c7000c2ec800106ca02bc200845304fe0a3c002860700a3009c30680c50c09000e01c85fc80030cd41998365050a02b4001845d049e114c000403980520dc400280270dfe0b8c3034005804e00a4157800509ee183438585e704ca0b3c01c85d8800b17f4013800505a60b2c2f3804f82921832002c00508a61004027400586620ccc02882b30562001419f824280a311d4388804f815e08b42ec82670c2100c616c860c804f0cbc2c780270bc60a4c30940278bfa009c014826504ba098c01882c905c6013c2e685d50bae145c019404f8bce180c01cc0af08c60374303403184c609742f180310072180c2f180af08ce10c41b086108073012c2f640318096098c12e82650bba173c2ea822d08ce10c412685d0804f178c01885e304ba09842e980390bf6009c19a80710c0100e627d81d4806300a4018870b0bf100c601c803100a2119c218804f0c01014605e80af0bde02dc2e9404f8072013c13385d2809f00e40148027009e02bc23384110bea03240d1806d0bd6065c38b40318072018c30085ff045a100424e837706b602742f5803100a2043c2f7409d8bfe00a40d780bf0be9018e13480398e1600a2019c22d015e1772016c0e10e3100a6014802d006600a412e860306ee184c19a84b30802127432485f6806709942ec402d8052098c30840298bfa00a430a84a9005a00a4306402d8c2a00b401b8032805b00b407780390bda00442f480db0bc900e630a803900670274309402d805200cc01680d901dd00ce014803300c603ec2f080d50ae503ee07d8612813b0da404e40fb8c1a17dc06dc28f0101036606c85d101b6020204ec28f013a0ca206dc5db051e177a016c0330bc203642e940298bfa03bc30a80290bb200b40a485e701f60fbc06d860708a60c2c2008679015e0a8c30140fd805a00dc2e640fb8c2a184c2f38605006e0b6c07d402981de185401482db0292179a014c61301de08e401d86150292179c01b83ef01f6181c014860481f702b422f815281df00cc2f140eb86620ccc19785c50572171a05ec335066616e2019c6130066097413182650c0603ec30840338bfa03ac12f8603006602f4229840101d6099c05785d881d718442fe803301d603ba038c0710be903ee2ec82810bed03be30180e1017903ae075861506d207ac0778615066a0cc425486130c0a0c2c14982a30b7d03be30a836903d600cc19a8331046a11643098605090a0a4c19482a30c1a0c2c2df40eb8c2a)))) (q (q (ReplayFast.packedGroup 5 0x32400d858307d6085c00a8419024a056c08381570216042407c80cb043e024401781f502a2052c0eb8215063204e4381802304d601ec0cc809a8037070c10b80ac802f00cc2aa400b8076006c048800b0b1e1c0400b83df00d21ae200dc58f001614f410b85770b5e01c40b385b3002e04ac35c8565038616041f5803b001b089c01283db07be061c2438447089212dc01683ad07c9002e2d780710aa607cc2c780170d71002600c86b88007000c0ea400780d6006a002c3f10d41000e0e88003000e00240c1804b039a027c02481b7035a085c01580790076105c034808101220c94002826b03561224245847f08da0a641ce8022800b010c05a8397003e031402d8043016a020420b81ab091a001405d808105920f9c09b82a9020e017c08e8249024600341e4800b073a01340e3400b897211f404a83e305fe172a001c0030096002400580070306010c04f81b7035a14d405a8217003e0bcc2c78169067a123425c8147000600ec164804304d20a9c03082f700fa0f2407a83e280171ae4003804b039a010c00186a700160a3c35a40178b660e742d7400b8d720b2435380550caa0d9401e808901be1a72003c00b0d72012c0018091002e0c6417482dd0032007400386bb0d420fc42d9400782d20cec2478117019e033400386bb0d421acc2018654803b1aec35083f1011d005e12e800b00960b240e68003002e0974025803b0086000c17183c1031202fc17e84350551005e17a80350941002e005804b05c6062427b82fd0096010c0548435014d002e005804b00060bd400482c9039a085c332801100ee053c362400b802e08ec0488319010201a4005826b01a5002e0048017042e0734021804b030601a416e8703016a020418c823b032e000c048800d00160d7419b848b08da0a5c14d822f07220ebc12e803b017a0dfc0b980bf02760e1c1dc849d084e15040b78676802f00240e68048801302940c2801700de1a8435c804b059207340218003003a198c32883f100ae002414780890cad007600b806f0d72012c0e6807f003a1aac01b82c90086022c15a845308ba1a541c9809d0d62020c105829d00750276021808881170a1404486b0803b1a9c02181cd009601bc00b86a100fe1ae41f8801d038a0154044c089082e0cac045843501da0f9c1a9809d040d00761a1801c80ff000c17c406f802e012c16481cd0941012e1e9804a80af19443278365047a128c230404b80fe1ae40e680910096167c2c4806f073a172401d81e70ac602ac02b404b8096000c03f849e814b0734052407f839a01fc0c180a5818202b203fc04b013e0734021803b03ce02b40db81ad016a) (q (ReplayFast.packedGroup 4 0x4c012818f0016112c00187010172078408880a3014214ea009c01500161a3c244802500160f6c2258012802b061c005868f09120764002802507b6001c009c3df038600042998537074e00c42a140078d1e123425c84490846164c06184710c56037c033843d086e107c07f4005802a0014000800b002e009419b848d0912112425c846f000e05ac009801b0a8600e40498559042e0aec0c3812907be0a842cc401b873a0172009c00b02d6165404085350e3e004c01482170add001e0058001002a0cdc24684b9004a023c00380e70799005e002800b00b215ac298816b002e151401282170e3e157a00bc00b00720002002c005002b0b240af4005800200940058337091e12640428489087e001c00281dc800f018c0368169042e023c38f8072800b06f400140018002002c01280070d7214fc2cb848d0972085c2db8579000a0112003c00b0002011c00b853e8003009400585b70002001c29f8597091a112424a804702d613bc278821707ea15e4064859f044e043410680c700ce019401584a5004e037c2d4812f0839001e0238555000e14fa000c0250a7e002c023816b0b2e123424a8449002a031c0358555042e15e4086820d000207d410e87050b0500560058597091e045c244847f089a12342118003037a16dc27784f1008e) (ReplayFast.packedGroup 3 0x5c4271800e800f0044002800b000e157a008c0130632004403b4013803a070c00d80130412002c000868f0916125c244847f089a009400c84d509a6151c2ac83eb0612007c01580030aa206f409883ed02320054040401f8032006c0008559010e1ae200cc02500160004347848f093200e400c808c803b006c00280af03921ae200dc2170027004c2be800b00021a3c009848b092e122423f844d02d600940e1856d07d60c2400bc1c30ada0fac005802509c2137c0028571000200ac0018575037a04c40fd83070ade005610f83bf01c609c4028804f03f1004e0098218800f001c225401380161a3c2468449002a))) (q (ReplayFast.packedGroup 2 0x1b40b48597091e12640428063042e00ac0478073007e0f6c09e40038012001c000800b0a86000c0de80b10b2d002600380110ad5001e0008011000e02b435c839d001614d401c8548800f00940088217000e02dc00440078016165c2478499091210fc008800f000e0c942b0400f8002002c0f881dd071e) (q (ReplayFast.packedGroup 1 0x5a400380050132070c04b802b011e008401f83eb061201041ce82d100ea1ae40298063031a003400b4007804a001400180990002002c02c82290752) (ReplayFast.packedGroup 0 0x800b004a000c03685970916125c244847f089a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok11705 : (runProg 5 (evenMask 217) (s11705,get4 s11705 0) p11705).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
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
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4197 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4371 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4387 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4409 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4411 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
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
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6677 := (m.poolC false [43, 51] [30] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  intro h26 h44 h76 h78 h86 h88 h90 h96 h100 h102 h104 h108 h118
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u15 := Z724
  have u79 := Z725
  have u80 := (R u96 (R u79 (R u78 Z787 78) 79) 96)
  have u22 := (R u86 Z1076 86)
  have u94 := (R u96 (R u86 (R u78 Z1540 78) 86) 96)
  have u36 := (R u100 Z1818 100)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have u92 := (R u96 (R (R (R (R Z1653 u80 80) u88 88) u94 94) u95 95) 96)
  have u128 := (R u96 (R (R (R (R Z1656 u80 80) u88 88) u94 94) u95 95) 96)
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u126 := (R u128 (R u127 (R u96 Z3294 96) 127) 128)
  have u124 := (R u128 (R u127 (R u96 Z3297 96) 127) 128)
  have u120 := (R u128 (R u127 (R u96 Z3299 96) 127) 128)
  have u112 := (R u128 (R u127 (R u96 Z3300 96) 127) 128)
  have u28 := (R u92 Z1394 92)
  have good : Claims4 f s11705 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z1283 u90 90),Z3318,(R Z6563 u118 118)⟩,⟨(R u1 Z212 1),(R Z1922 u102 102),Z3735,(R (R Z7357 u44 44) u108 108)⟩,⟨(R u78 Z492 78),(R (R (R Z2236 u108 108) u111 111) u123 123),(R (R (R Z4737 u26 26) u76 76) u90 90),(R u78 Z492 78)⟩,⟨(R (R Z889 u22 22) u26 26),Z2647,(R (R (R Z5528 u26 26) u90 90) u112 112),(R (R Z889 u22 22) u26 26)⟩⟩,⟨⟨(R u65 Z31 65),(R (R (R Z1496 u94 94) u95 95) u125 125),Z3420,(R (R (R Z6834 u44 44) u94 94) u108 108)⟩,⟨(R u86 (R u78 Z287 78) 86),(R Z2002 u40 40),Z3799,(R (R (R (R Z7517 u44 44) u88 88) u94 94) u108 108)⟩,⟨Z576,Z2359,(R (R Z4875 u102 102) u126 126),Z576⟩,⟨Z980,(R Z2778 u22 22),(R (R (R Z5571 u26 26) u90 90) u126 126),Z980⟩⟩,⟨⟨(R u65 Z66 65),(R Z1735 u36 36),Z3542,(R (R Z7011 u44 44) u108 108)⟩,⟨(R u79 Z346 79),Z2131,Z3868,(R (R Z7623 u44 44) u108 108)⟩,⟨(R u79 Z660 79),(R u49 Z2517 49),(R (R (R (R Z4977 u26 26) u76 76) u90 90) u124 124),(R u79 Z660 79)⟩,⟨(R Z1048 u22 22),(R u113 Z2946 113),(R (R Z5799 u102 102) u120 120),(R Z1048 u22 22)⟩⟩,⟨⟨(R u65 Z130 65),(R u104 (R u100 Z1851 100) 104),Z3645,(R (R Z7164 u44 44) u108 108)⟩,⟨(R u1 Z415 1),Z2169,(R (R Z4371 u26 26) u90 90),(R (R Z7803 u44 44) u108 108)⟩,⟨(R u79 Z748 79),(R u49 Z2545 49),(R (R (R Z5422 u26 26) u90 90) u102 102),(R u79 Z748 79)⟩,⟨Z1167,(R u63 Z3037 63),Z6063,Z1167⟩⟩⟩,⟨⟨⟨(R u1 Z7 1),Z1341,Z3324,Z6659⟩,⟨(R u65 Z227 65),Z1932,Z3758,(R (R Z7389 u44 44) u108 108)⟩,⟨(R u15 Z513 15),Z2319,(R (R Z4814 u26 26) u90 90),(R u15 Z513 15)⟩,⟨Z940,(R Z2671 u36 36),(R (R (R Z5552 u26 26) u90 90) u102 102),Z940⟩⟩,⟨⟨(R u1 Z37 1),(R u63 (R u15 Z1573 15) 63),Z3467,(R (R Z6858 u44 44) u108 108)⟩,⟨(R u15 Z305 15),(R (R Z2029 u111 111) u119 119),Z3830,(R Z7528 u88 88)⟩,⟨(R (R Z591 u28 28) u44 44),Z2369,(R Z4897 u126 126),(R (R Z591 u28 28) u44 44)⟩,⟨Z989,(R u63 Z2815 63),(R (R (R Z5578 u26 26) u90 90) u120 120),Z989⟩⟩,⟨⟨(R u65 Z70 65),Z1765,Z3575,(R (R (R Z7029 u44 44) u108 108) u118 118)⟩,⟨Z365,Z2136,Z3881,(R (R Z7736 u44 44) u108 108)⟩,⟨(R u78 Z715 78),(R u113 Z2526 113),(R (R (R Z5226 u26 26) u90 90) u102 102),(R u78 Z715 78)⟩,⟨(R u86 Z1059 86),Z2965,(R (R Z5849 u112 112) u126 126),(R u86 Z1059 86)⟩⟩,⟨⟨Z153,(R (R u100 Z1868 100) u108 108),Z3661,(R Z7205 u88 88)⟩,⟨(R u65 Z440 65),Z2179,(R (R Z4400 u26 26) u90 90),(R (R Z7811 u44 44) u108 108)⟩,⟨(R u15 Z765 15),(R u49 Z2549 49),(R (R (R Z5429 u26 26) u90 90) u124 124),(R u15 Z765 15)⟩,⟨(R (R (R Z1180 u88 88) u95 95) u119 119),(R u63 Z3127 63),(R Z6163 u118 118),(R (R (R Z1180 u88 88) u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u92 Z1370 92),Z3359,(R (R Z6679 u44 44) u108 108)⟩,⟨Z247,Z1942,Z3762,(R (R (R Z7406 u44 44) u88 88) u108 108)⟩,⟨(R u15 Z531 15),(R Z2343 u111 111),(R (R Z4821 u26 26) u90 90),(R u15 Z531 15)⟩,⟨Z966,(R u49 Z2706 49),(R (R (R (R Z5556 u26 26) u90 90) u102 102) u120 120),Z966⟩⟩,⟨⟨(R u1 Z41 1),(R u49 (R u1 Z1679 1) 49),Z3496,Z6901⟩,⟨(R u79 Z328 79),Z2104,Z3847,(R Z7545 u88 88)⟩,⟨(R u15 Z634 15),(R u63 (R u15 Z2417 15) 63),(R (R (R Z4952 u26 26) u76 76) u90 90),(R u15 Z634 15)⟩,⟨Z1000,(R (R Z2880 u40 40) u64 64),(R (R (R (R Z5582 u26 26) u90 90) u112 112) u124 124),Z1000⟩⟩,⟨⟨(R u1 Z104 1),(R Z1788 u36 36),Z3620,(R Z7085 u88 88)⟩,⟨(R Z378 u40 40),Z2144,(R (R Z4120 u76 76) u126 126),(R (R Z7754 u44 44) u108 108)⟩,⟨(R (R (R u78 Z723 78) u80 80) u94 94),(R u113 Z2532 113),(R (R Z5230 u26 26) u90 90),(R (R (R u78 Z723 78) u80 80) u94 94)⟩,⟨(R (R (R (R u86 Z1124 86) u88 88) u94 94) u118 118),(R (R (R Z3013 u90 90) u124 124) u126 126),(R Z5975 u88 88),(R (R (R (R u86 Z1124 86) u88 88) u94 94) u118 118)⟩⟩,⟨⟨(R u100 Z174 100),Z1879,Z3682,(R (R Z7252 u44 44) u108 108)⟩,⟨(R u65 Z449 65),(R Z2183 u108 108),(R (R (R Z4411 u26 26) u90 90) u120 120),(R (R Z7836 u44 44) u108 108)⟩,⟨(R u49 (R u1 Z830 1) 49),(R u113 Z2575 113),(R (R Z5514 u26 26) u90 90),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1192,Z3195,(R (R Z6275 u44 44) u108 108),Z1192⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R u92 (R (R Z1444 u76 76) u90 90) 92) u124 124),Z3395,(R Z6729 u118 118)⟩,⟨(R Z270 u22 22),(R Z1948 u40 40),Z3771,(R (R Z7480 u44 44) u108 108)⟩,⟨(R u79 Z556 79),Z2348,(R (R (R Z4825 u26 26) u90 90) u126 126),(R u79 Z556 79)⟩,⟨Z971,Z2764,(R (R (R Z5565 u26 26) u90 90) u126 126),Z971⟩⟩,⟨⟨(R u1 Z45 1),(R u113 (R u65 Z1705 65) 113),Z3510,Z6993⟩,⟨(R u79 Z340 79),Z2110,Z3860,(R (R (R (R Z7559 u44 44) u88 88) u108 108) u118 118)⟩,⟨(R u79 (R u78 Z648 78) 79),(R (R Z2477 u44 44) u64 64),(R (R (R Z4972 u26 26) u76 76) u90 90),(R u79 (R u78 Z648 78) 79)⟩,⟨(R u92 Z1011 92),Z2912,(R (R (R (R Z5586 u26 26) u90 90) u124 124) u126 126),(R u92 Z1011 92)⟩⟩,⟨⟨(R u65 Z126 65),(R u100 Z1798 100),Z3637,(R Z7092 u88 88)⟩,⟨(R u104 Z392 104),Z2154,(R (R Z4314 u26 26) u90 90),(R (R Z7762 u44 44) u108 108)⟩,⟨(R u15 Z732 15),Z2541,(R (R (R Z5234 u26 26) u90 90) u126 126),(R u15 Z732 15)⟩,⟨Z1129,(R u63 Z3024 63),(R (R Z6011 u44 44) u108 108),Z1129⟩⟩,⟨⟨(R u1 Z200 1),Z1894,Z3706,(R Z7310 u88 88)⟩,⟨Z459,(R Z2188 u108 108),(R (R (R Z4415 u26 26) u90 90) u124 124),(R (R (R Z7846 u44 44) u108 108) u118 118)⟩,⟨(R u113 (R u65 Z856 65) 113),(R u49 Z2598 49),(R (R (R Z5518 u26 26) u90 90) u120 120),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1259 u26 26),(R u63 Z3237 63),Z6535,(R Z1259 u26 26)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z4 1),(R Z1285 u90 90),Z3320,(R (R Z6583 u44 44) u108 108)⟩,⟨(R u1 Z213 1),Z1929,Z3745,Z7359⟩,⟨(R u78 Z503 78),(R (R (R Z2238 u108 108) u111 111) u123 123),(R (R Z4770 u26 26) u90 90),(R u78 Z503 78)⟩,⟨(R u86 Z903 86),Z2652,(R (R (R Z5529 u26 26) u90 90) u120 120),(R u86 Z903 86)⟩⟩,⟨⟨(R u65 Z34 65),(R (R (R Z1497 u94 94) u95 95) u125 125),Z3434,Z6840⟩,⟨(R u86 (R u78 Z290 78) 86),(R u104 Z2004 104),Z3813,(R (R Z7518 u88 88) u94 94)⟩,⟨(R (R Z588 u28 28) u44 44),Z2360,(R Z4886 u120 120),(R (R Z588 u28 28) u44 44)⟩,⟨Z982,(R u63 Z2808 63),(R (R (R Z5574 u26 26) u90 90) u120 120),Z982⟩⟩,⟨⟨(R u65 Z67 65),(R Z1736 u36 36),Z3553,Z7012⟩,⟨Z349,Z2133,Z3874,(R (R Z7624 u44 44) u108 108)⟩,⟨(R u78 Z702 78),(R u49 Z2518 49),(R (R (R (R Z4978 u26 26) u76 76) u90 90) u126 126),(R u78 Z702 78)⟩,⟨(R u86 Z1051 86),(R u113 Z2947 113),(R (R Z5800 u102 102) u124 124),(R u86 Z1051 86)⟩⟩,⟨⟨Z141,(R u104 (R u100 Z1856 100) 104),Z3647,(R (R Z7166 u44 44) u108 108)⟩,⟨(R u1 Z426 1),Z2170,(R (R (R Z4387 u26 26) u90 90) u102 102),(R (R Z7808 u44 44) u108 108)⟩,⟨(R u79 Z751 79),(R u49 Z2546 49),(R (R Z5424 u26 26) u90 90),(R u79 Z751 79)⟩,⟨(R (R Z1176 u88 88) u95 95),(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R Z6083 u44 44) u108 108),(R (R Z1176 u88 88) u95 95)⟩⟩⟩,⟨⟨⟨(R u1 Z8 1),(R Z1362 u28 28),Z3325,Z6663⟩,⟨(R u65 Z233 65),Z1933,Z3759,(R (R (R Z7390 u44 44) u108 108) u118 118)⟩,⟨(R u15 Z517 15),Z2326,(R (R (R Z4817 u26 26) u90 90) u102 102),(R u15 Z517 15)⟩,⟨Z941,(R u100 Z2683 100),(R (R (R Z5553 u26 26) u90 90) u102 102),Z941⟩⟩,⟨⟨(R u1 Z38 1),(R u49 (R u1 Z1669 1) 49),Z3488,(R Z6861 u118 118)⟩,⟨(R u15 Z308 15),(R u104 (R u100 Z2063 100) 104),Z3831,(R Z7530 u88 88)⟩,⟨Z618,(R u78 Z2381 78),(R (R Z4900 u112 112) u126 126),Z618⟩,⟨(R Z991 u28 28),(R u63 Z2826 63),(R (R (R Z5579 u26 26) u90 90) u124 124),(R Z991 u28 28)⟩⟩,⟨⟨(R u65 Z71 65),Z1785,Z3579,(R Z7032 u118 118)⟩,⟨(R Z375 u40 40),Z2141,Z3883,(R (R Z7743 u44 44) u108 108)⟩,⟨(R (R (R u78 Z718 78) u80 80) u94 94),(R u113 Z2527 113),(R (R Z5227 u26 26) u90 90),(R (R (R u78 Z718 78) u80 80) u94 94)⟩,⟨Z1075,Z2976,(R (R Z5860 u120 120) u124 124),Z1075⟩⟩,⟨⟨Z158,Z1871,Z3665,(R Z7206 u88 88)⟩,⟨(R u65 Z441 65),Z2180,(R (R Z4404 u26 26) u90 90),(R Z7813 u118 118)⟩,⟨(R u15 Z767 15),(R u49 Z2550 49),(R (R (R Z5430 u26 26) u90 90) u126 126),(R u15 Z767 15)⟩,⟨(R (R Z1181 u95 95) u119 119),(R u63 Z3128 63),Z6195,(R (R Z1181 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u65 Z20 65),(R u92 Z1375 92),Z3372,(R (R (R Z6683 u44 44) u108 108) u118 118)⟩,⟨Z260,Z1943,Z3763,(R Z7407 u88 88)⟩,⟨(R u79 Z550 79),(R (R Z2344 u111 111) u125 125),(R (R (R Z4822 u26 26) u90 90) u112 112),(R u79 Z550 79)⟩,⟨Z967,(R u49 Z2707 49),(R (R (R (R Z5557 u26 26) u90 90) u102 102) u124 124),Z967⟩⟩,⟨⟨(R u1 Z42 1),(R u113 (R u65 Z1695 65) 113),Z3498,Z6914⟩,⟨(R u79 Z331 79),Z2105,Z3848,(R (R (R Z7552 u44 44) u88 88) u108 108)⟩,⟨(R u79 (R u78 Z645 78) 79),(R u63 (R u15 Z2420 15) 63),(R (R (R Z4967 u26 26) u76 76) u90 90),(R u79 (R u78 Z645 78) 79)⟩,⟨(R u92 Z1004 92),(R (R Z2883 u40 40) u64 64),(R (R (R (R Z5583 u26 26) u90 90) u112 112) u126 126),(R u92 Z1004 92)⟩⟩,⟨⟨(R u65 Z115 65),(R Z1789 u36 36),Z3632,(R Z7087 u88 88)⟩,⟨(R Z379 u40 40),Z2145,(R (R Z4197 u26 26) u90 90),(R (R Z7759 u44 44) u108 108)⟩,⟨(R u15 Z727 15),(R u113 Z2534 113),(R (R (R Z5231 u26 26) u90 90) u112 112),(R u15 Z727 15)⟩,⟨(R (R (R u86 Z1125 86) u88 88) u118 118),(R (R (R Z3014 u90 90) u124 124) u126 126),Z5991,(R (R (R u86 Z1125 86) u88 88) u118 118)⟩⟩,⟨⟨(R u100 Z180 100),Z1880,Z3697,Z7254⟩,⟨(R u65 Z450 65),(R Z2184 u108 108),(R (R (R Z4412 u26 26) u90 90) u120 120),(R (R Z7843 u44 44) u108 108)⟩,⟨(R u49 (R u1 Z831 1) 49),(R u113 Z2576 113),(R (R Z5515 u26 26) u90 90),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1201,(R Z3198 u64 64),(R (R Z6331 u44 44) u108 108),Z1201⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z1452,Z3399,(R (R Z6759 u44 44) u108 108)⟩,⟨(R (R Z272 u14 14) u22 22),(R Z1950 u40 40),Z3774,(R (R Z7482 u44 44) u108 108)⟩,⟨(R u79 Z557 79),Z2350,(R Z4869 u102 102),(R u79 Z557 79)⟩,⟨Z974,Z2765,(R (R Z5566 u26 26) u90 90),Z974⟩⟩,⟨⟨(R u65 Z62 65),Z1712,Z3517,(R (R Z6996 u44 44) u108 108)⟩,⟨(R u79 Z341 79),Z2112,Z3861,(R (R (R Z7560 u44 44) u88 88) u108 108)⟩,⟨(R u79 Z656 79),(R (R Z2478 u40 40) u64 64),(R (R (R Z4973 u26 26) u76 76) u90 90),(R u79 Z656 79)⟩,⟨(R Z1019 u88 88),(R u49 Z2920 49),(R Z5640 u120 120),(R Z1019 u88 88)⟩⟩,⟨⟨(R u65 Z127 65),(R u100 Z1800 100),Z3641,(R (R Z7093 u88 88) u118 118)⟩,⟨(R (R Z400 u80 80) u88 88),Z2156,(R (R Z4316 u26 26) u90 90),(R Z7764 u118 118)⟩,⟨(R u15 Z735 15),(R u49 Z2542 49),(R Z5278 u102 102),(R u15 Z735 15)⟩,⟨Z1130,(R u63 Z3025 63),Z6015,Z1130⟩⟩,⟨⟨(R u1 Z201 1),Z1911,Z3716,(R (R (R Z7315 u44 44) u88 88) u108 108)⟩,⟨Z463,Z2189,(R (R (R Z4416 u26 26) u90 90) u124 124),(R (R Z7847 u44 44) u108 108)⟩,⟨(R u113 (R u65 Z857 65) 113),(R u49 Z2610 49),(R (R (R Z5519 u26 26) u90 90) u124 124),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1260 u26 26),(R u63 Z3241 63),Z6539,(R Z1260 u26 26)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R Z1286 u90 90),Z3321,(R (R Z6611 u44 44) u108 108)⟩,⟨(R u65 Z221 65),Z1930,Z3746,(R (R Z7365 u44 44) u108 108)⟩,⟨(R (R Z509 u76 76) u90 90),(R (R (R Z2240 u108 108) u111 111) u123 123),(R (R Z4799 u26 26) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨(R Z914 u90 90),Z2665,(R (R (R Z5530 u26 26) u90 90) u124 124),(R Z914 u90 90)⟩⟩,⟨⟨Z35,(R u63 (R u15 Z1569 15) 63),Z3460,(R (R Z6843 u44 44) u108 108)⟩,⟨Z300,(R u104 Z2007 104),Z3823,(R Z7522 u88 88)⟩,⟨(R (R Z589 u28 28) u44 44),Z2362,(R Z4888 u126 126),(R (R Z589 u28 28) u44 44)⟩,⟨Z983,(R u63 Z2811 63),(R (R (R Z5575 u26 26) u90 90) u124 124),Z983⟩⟩,⟨⟨(R u65 Z68 65),Z1737,Z3559,(R Z7014 u118 118)⟩,⟨Z353,Z2134,Z3875,(R (R (R Z7723 u44 44) u94 94) u108 108)⟩,⟨(R u78 Z704 78),(R u49 Z2524 49),(R (R Z5208 u26 26) u90 90),(R u78 Z704 78)⟩,⟨(R u86 Z1052 86),(R u113 Z2958 113),(R (R Z5803 u102 102) u112 112),(R u86 Z1052 86)⟩⟩,⟨⟨Z146,(R u104 (R u100 Z1857 100) 104),Z3649,(R Z7174 u88 88)⟩,⟨(R u65 Z434 65),Z2171,(R (R (R Z4388 u26 26) u90 90) u102 102),(R (R Z7809 u44 44) u108 108)⟩,⟨(R (R (R (R u79 Z757 79) u80 80) u95 95) u111 111),(R u49 Z2547 49),(R (R (R Z5427 u26 26) u90 90) u112 112),(R (R (R (R u79 Z757 79) u80 80) u95 95) u111 111)⟩,⟨(R (R (R Z1177 u88 88) u95 95) u119 119),(R (R (R Z3096 u28 28) u44 44) u64 64),(R Z6115 u88 88),(R (R (R Z1177 u88 88) u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u1 Z12 1),(R Z1364 u28 28),Z3352,(R (R Z6675 u44 44) u108 108)⟩,⟨(R u65 Z238 65),Z1934,Z3760,(R (R Z7391 u44 44) u108 108)⟩,⟨(R u15 Z518 15),Z2328,(R (R Z4818 u26 26) u90 90),(R u15 Z518 15)⟩,⟨Z948,(R u100 Z2689 100),(R (R (R Z5554 u26 26) u90 90) u102 102),Z948⟩⟩,⟨⟨(R u1 Z39 1),(R u49 (R u1 Z1675 1) 49),Z3489,(R (R Z6875 u44 44) u108 108)⟩,⟨(R u15 Z309 15),(R (R (R u104 (R Z2080 u102 102) 104) u112 112) u120 120),Z3832,(R Z7536 u88 88)⟩,⟨(R u15 Z630 15),(R (R (R Z2395 u102 102) u112 112) u126 126),(R (R (R Z4923 u26 26) u76 76) u90 90),(R u15 Z630 15)⟩,⟨(R u92 Z998 92),Z2866,(R (R (R Z5580 u26 26) u90 90) u126 126),(R u92 Z998 92)⟩⟩,⟨⟨(R u1 Z91 1),(R Z1786 u36 36),Z3589,(R Z7039 u88 88)⟩,⟨(R Z376 u40 40),Z2142,(R (R Z3996 u26 26) u90 90),Z7744⟩,⟨(R (R (R u78 Z720 78) u80 80) u94 94),(R u113 Z2528 113),(R (R Z5228 u26 26) u90 90),(R (R (R u78 Z720 78) u80 80) u94 94)⟩,⟨(R u86 Z1108 86),Z2977,Z5959,(R u86 Z1108 86)⟩⟩,⟨⟨(R Z164 u36 36),Z1873,Z3672,(R (R (R Z7210 u44 44) u88 88) u108 108)⟩,⟨(R u65 Z446 65),Z2181,(R (R (R Z4408 u26 26) u90 90) u112 112),(R (R Z7833 u44 44) u108 108)⟩,⟨(R u49 (R u1 Z821 1) 49),(R u49 Z2551 49),(R (R Z5509 u26 26) u90 90),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1188,(R u63 Z3140 63),(R (R Z6215 u44 44) u108 108),Z1188⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R (R Z1393 u95 95) u123 123),Z3375,(R (R Z6687 u44 44) u108 108)⟩,⟨(R (R Z268 u14 14) u22 22),Z1944,Z3764,(R Z7410 u88 88)⟩,⟨(R u79 Z551 79),(R (R Z2345 u111 111) u125 125),(R (R (R Z4823 u26 26) u90 90) u120 120),(R u79 Z551 79)⟩,⟨Z969,(R u113 Z2745 113),(R (R (R (R Z5558 u26 26) u90 90) u102 102) u126 126),Z969⟩⟩,⟨⟨(R u1 Z43 1),(R u113 (R u65 Z1701 65) 113),Z3500,Z6929⟩,⟨(R u79 Z334 79),Z2107,Z3854,(R (R (R Z7557 u44 44) u88 88) u108 108)⟩,⟨(R u79 (R u78 Z646 78) 79),(R u63 (R u15 Z2421 15) 63),(R (R (R (R Z4970 u26 26) u76 76) u90 90) u102 102),(R u79 (R u78 Z646 78) 79)⟩,⟨Z1006,(R (R Z2884 u40 40) u64 64),(R (R (R (R Z5584 u26 26) u90 90) u120 120) u124 124),Z1006⟩⟩,⟨⟨(R u65 Z116 65),Z1791,Z3633,(R (R (R Z7090 u44 44) u88 88) u108 108)⟩,⟨(R u104 Z383 104),Z2146,(R (R Z4199 u26 26) u90 90),(R (R Z7760 u44 44) u108 108)⟩,⟨(R u15 Z728 15),(R u113 Z2537 113),(R (R (R Z5232 u26 26) u90 90) u120 120),(R u15 Z728 15)⟩,⟨(R (R (R (R u86 Z1126 86) u88 88) u94 94) u118 118),(R (R Z3015 u90 90) u124 124),Z5995,(R (R (R (R u86 Z1126 86) u88 88) u94 94) u118 118)⟩⟩,⟨⟨(R Z188 u76 76),Z1892,Z3699,(R (R Z7284 u44 44) u108 108)⟩,⟨(R u65 Z452 65),(R Z2185 u108 108),(R (R (R Z4413 u26 26) u90 90) u124 124),(R (R (R Z7844 u44 44) u108 108) u118 118)⟩,⟨(R u113 (R u65 Z847 65) 113),(R u113 Z2577 113),(R (R Z5516 u26 26) u90 90),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1235,(R Z3200 u64 64),(R Z6363 u88 88),Z1235⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1453,Z3412,(R (R Z6774 u44 44) u108 108)⟩,⟨(R u78 Z275 78),Z1977,Z3793,(R (R (R Z7496 u44 44) u88 88) u108 108)⟩,⟨(R Z562 u76 76),Z2351,(R Z4871 u102 102),(R Z562 u76 76)⟩,⟨Z976,Z2767,(R (R (R Z5568 u26 26) u90 90) u112 112),Z976⟩⟩,⟨⟨(R u65 Z63 65),(R Z1733 u36 36),Z3519,Z6997⟩,⟨(R u79 Z343 79),Z2113,Z3863,(R (R Z7562 u88 88) u118 118)⟩,⟨(R u79 Z657 79),(R (R (R Z2479 u40 40) u44 44) u64 64),(R (R (R (R Z4975 u26 26) u76 76) u90 90) u112 112),(R u79 Z657 79)⟩,⟨Z1023,(R u49 Z2921 49),(R (R Z5650 u120 120) u124 124),Z1023⟩⟩,⟨⟨(R u65 Z128 65),(R u104 (R u100 Z1845 100) 104),Z3642,(R (R Z7132 u44 44) u108 108)⟩,⟨Z406,Z2167,(R Z4356 u112 112),(R (R Z7771 u44 44) u108 108)⟩,⟨(R u15 Z741 15),(R u49 Z2543 49),(R (R Z5281 u102 102) u112 112),(R u15 Z741 15)⟩,⟨Z1153,(R u63 Z3035 63),Z6019,Z1153⟩⟩,⟨⟨(R u1 Z207 1),(R Z1919 u102 102),Z3719,(R Z7317 u88 88)⟩,⟨(R Z483 u26 26),(R Z2212 u44 44),(R (R (R Z4420 u26 26) u90 90) u126 126),(R (R (R Z7848 u44 44) u108 108) u118 118)⟩,⟨Z864,(R u113 Z2624 113),(R (R (R Z5520 u26 26) u90 90) u126 126),Z864⟩,⟨Z1280,(R (R u63 Z3247 63) u64 64),(R (R Z6551 u44 44) u108 108),Z1280⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),Z1287,Z3323,(R (R Z6655 u44 44) u108 108)⟩,⟨(R u65 Z225 65),Z1931,Z3756,(R (R Z7372 u44 44) u108 108)⟩,⟨Z512,Z2318,(R (R Z4813 u26 26) u90 90),Z512⟩,⟨Z917,(R Z2670 u36 36),(R (R (R Z5551 u26 26) u90 90) u102 102),Z917⟩⟩,⟨⟨(R u1 Z36 1),(R u63 (R u15 Z1572 15) 63),Z3463,(R Z6846 u118 118)⟩,⟨(R u15 Z302 15),(R u104 Z2010 104),Z3829,(R (R (R Z7526 u44 44) u88 88) u108 108)⟩,⟨(R (R Z590 u28 28) u44 44),Z2365,(R Z4894 u112 112),(R (R Z590 u28 28) u44 44)⟩,⟨Z986,(R u63 Z2814 63),(R (R (R Z5577 u26 26) u90 90) u112 112),Z986⟩⟩,⟨⟨(R u65 Z69 65),(R Z1763 u102 102),Z3572,(R (R Z7028 u44 44) u108 108)⟩,⟨Z359,Z2135,Z3880,(R (R (R Z7724 u44 44) u94 94) u108 108)⟩,⟨(R u78 Z706 78),(R u113 Z2525 113),(R (R Z5223 u26 26) u90 90),(R u78 Z706 78)⟩,⟨(R u86 Z1058 86),(R (R Z2961 u123 123) u125 125),(R (R Z5807 u102 102) u112 112),(R u86 Z1058 86)⟩⟩,⟨⟨Z152,(R u104 (R u100 Z1863 100) 104),Z3651,Z7178⟩,⟨(R u65 Z437 65),Z2172,(R (R Z4392 u26 26) u90 90),(R (R (R Z7810 u44 44) u108 108) u118 118)⟩,⟨(R u15 Z763 15),(R u49 Z2548 49),(R (R (R Z5428 u26 26) u90 90) u120 120),(R u15 Z763 15)⟩,⟨(R (R (R Z1179 u88 88) u95 95) u119 119),(R (R (R Z3097 u28 28) u44 44) u64 64),(R (R Z6151 u44 44) u108 108),(R (R (R Z1179 u88 88) u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u1 Z18 1),(R Z1366 u28 28),Z3357,(R (R Z6677 u44 44) u108 108)⟩,⟨(R u65 Z239 65),Z1941,Z3761,(R Z7401 u88 88)⟩,⟨(R u15 Z519 15),Z2339,(R (R Z4819 u26 26) u90 90),(R u15 Z519 15)⟩,⟨Z949,(R (R Z2695 u120 120) u124 124),(R (R (R (R Z5555 u26 26) u90 90) u102 102) u112 112),Z949⟩⟩,⟨⟨(R u1 Z40 1),(R u49 (R u1 Z1678 1) 49),Z3495,(R (R (R Z6876 u44 44) u108 108) u118 118)⟩,⟨(R u15 Z320 15),Z2083,Z3842,(R (R (R Z7541 u44 44) u88 88) u108 108)⟩,⟨(R u15 Z633 15),(R u63 (R u15 Z2411 15) 63),(R (R Z4928 u76 76) u102 102),(R u15 Z633 15)⟩,⟨Z999,Z2872,(R (R (R (R Z5581 u26 26) u90 90) u112 112) u120 120),Z999⟩⟩,⟨⟨(R u1 Z92 1),(R Z1787 u36 36),Z3613,(R Z7068 u88 88)⟩,⟨(R Z377 u40 40),Z2143,(R Z4036 u112 112),(R Z7746 u118 118)⟩,⟨(R (R (R u78 Z721 78) u80 80) u94 94),(R u113 Z2530 113),(R (R Z5229 u26 26) u90 90),(R (R (R u78 Z721 78) u80 80) u94 94)⟩,⟨(R (R (R u86 Z1123 86) u88 88) u94 94),(R Z2990 u26 26),Z5963,(R (R (R u86 Z1123 86) u88 88) u94 94)⟩⟩,⟨⟨(R Z165 u36 36),Z1875,Z3680,(R Z7212 u88 88)⟩,⟨(R u65 Z447 65),Z2182,(R (R (R Z4409 u26 26) u90 90) u120 120),(R (R Z7834 u44 44) u108 108)⟩,⟨(R u49 (R u1 Z827 1) 49),(R u113 Z2571 113),(R (R (R Z5512 u26 26) u90 90) u102 102),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1189,Z3194,Z6255,Z1189⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u96 (R u92 Z1425 92) 96),Z3380,Z6721⟩,⟨(R Z269 u14 14),(R Z1946 u40 40),Z3765,(R (R Z7479 u44 44) u108 108)⟩,⟨(R u79 Z555 79),(R (R Z2347 u111 111) u125 125),(R (R (R Z4824 u26 26) u90 90) u124 124),(R u79 Z555 79)⟩,⟨Z970,(R (R (R Z2750 u118 118) u119 119) u125 125),(R (R (R Z5564 u26 26) u90 90) u124 124),Z970⟩⟩,⟨⟨(R u1 Z44 1),(R u113 (R u65 Z1704 65) 113),Z3505,(R (R (R Z6954 u44 44) u88 88) u108 108)⟩,⟨(R u79 Z335 79),Z2108,Z3858,(R (R (R Z7558 u44 44) u88 88) u108 108)⟩,⟨(R u79 (R u78 Z647 78) 79),(R (R (R Z2475 u40 40) u44 44) u64 64),(R (R (R Z4971 u26 26) u76 76) u90 90),(R u79 (R u78 Z647 78) 79)⟩,⟨(R u92 Z1010 92),(R (R Z2885 u40 40) u64 64),(R (R (R (R Z5585 u26 26) u90 90) u120 120) u126 126),(R u92 Z1010 92)⟩⟩,⟨⟨(R u65 Z117 65),(R u100 Z1797 100),Z3635,(R Z7091 u88 88)⟩,⟨(R u104 Z386 104),Z2153,(R (R Z4200 u26 26) u90 90),(R (R (R Z7761 u44 44) u108 108) u118 118)⟩,⟨(R u15 Z731 15),(R u113 Z2540 113),(R (R (R Z5233 u26 26) u90 90) u124 124),(R u15 Z731 15)⟩,⟨(R (R (R (R u86 Z1128 86) u88 88) u94 94) u118 118),(R (R (R Z3017 u90 90) u124 124) u126 126),Z6007,(R (R (R (R u86 Z1128 86) u88 88) u94 94) u118 118)⟩⟩,⟨⟨Z194,Z1893,Z3703,(R (R Z7302 u44 44) u108 108)⟩,⟨Z455,(R Z2186 u108 108),(R (R (R Z4414 u26 26) u90 90) u124 124),(R (R Z7845 u44 44) u108 108)⟩,⟨(R u113 (R u65 Z853 65) 113),(R u49 Z2597 49),(R (R (R Z5517 u26 26) u90 90) u112 112),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1247,(R Z3201 u64 64),(R (R (R Z6383 u44 44) u88 88) u108 108),Z1247⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1473,Z3418,(R (R (R Z6801 u44 44) u88 88) u108 108)⟩,⟨(R u86 (R u78 Z281 78) 86),(R Z2001 u40 40),Z3794,(R Z7497 u88 88)⟩,⟨Z567,Z2356,(R (R Z4872 u102 102) u112 112),Z567⟩,⟨Z977,(R Z2776 u22 22),(R (R (R Z5569 u26 26) u90 90) u120 120),Z977⟩⟩,⟨⟨(R u65 Z64 65),(R Z1734 u36 36),Z3536,(R Z6999 u118 118)⟩,⟨(R u79 Z344 79),Z2115,Z3866,(R Z7563 u88 88)⟩,⟨(R u79 Z659 79),(R u49 Z2511 49),(R (R (R (R Z4976 u26 26) u76 76) u90 90) u120 120),(R u79 Z659 79)⟩,⟨(R Z1046 u22 22),(R u49 Z2932 49),(R Z5791 u102 102),(R Z1046 u22 22)⟩⟩,⟨⟨(R u65 Z129 65),(R u104 (R u100 Z1850 100) 104),Z3644,(R (R Z7158 u44 44) u108 108)⟩,⟨(R u1 Z414 1),Z2168,(R (R Z4369 u26 26) u90 90),(R (R Z7788 u44 44) u108 108)⟩,⟨(R u79 Z747 79),(R u49 Z2544 49),(R (R Z5418 u26 26) u90 90),(R u79 Z747 79)⟩,⟨Z1154,(R u63 Z3036 63),(R Z6023 u118 118),Z1154⟩⟩,⟨⟨(R u1 Z211 1),(R Z1920 u102 102),Z3733,(R (R (R Z7348 u44 44) u94 94) u108 108)⟩,⟨(R (R Z484 u14 14) u26 26),(R Z2214 u44 44),(R (R Z4608 u102 102) u112 112),(R (R Z484 u14 14) u26 26)⟩,⟨(R Z887 u22 22),(R (R Z2645 u119 119) u123 123),(R (R (R Z5523 u26 26) u90 90) u102 102),(R Z887 u22 22)⟩,⟨(R Z1282 u90 90),Z3317,Z6559,(R Z1282 u90 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p11705 ok11705)
