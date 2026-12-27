import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def s27706 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506553) (lf 57349) (lf 57349)) (node (lf 1269903) (lf 1004393985495842824) (lf 1269903) (lf 1269903)) (node (lf 50033618231379) (lf 134155384815696) (lf 50033618231379) (lf 50033618231379)) (node (lf 7852679219) (lf 107757508788272) (lf 7852679219) (lf 7852679219))) (node (node (lf 2885804043) (lf 6420169582758764707864) (lf 2885804043) (lf 2885804043)) (node (lf 61026184060943) (lf 1004396185324437524) (lf 61026184060943) (lf 61026184060943)) (node (lf 9076798001593970114710) (lf 828737103596027912) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 16846250171)) (node (node (lf 5570224147) (lf 116560447045686) (lf 5570224147) (lf 5570224147)) (node (lf 4362543159) (lf 134148203995172) (lf 4362543159) (lf 4362543159)) (node (lf 1843423) (lf 9002776801278559600660) (lf 1843423) (lf 1843423)) (lf 3195139)) (node (node (lf 10805780629) (lf 116562057658446) (lf 10805780629) (lf 10805780629)) (node (lf 1468229559387799623) (lf 1004423675128807474) (lf 1468229559387799623) (lf 1468229559387799623)) (node (lf 1925227) (lf 101160438923300) (lf 1925227) (lf 1925227)) (lf 3211591))) (node (node (node (lf 1409359877) (lf 83572547584016) (lf 1409359877) (lf 1409359877)) (node (lf 6509830169) (lf 1004423672310235144) (lf 6509830169) (lf 6509830169)) (node (lf 981902380739747986) (lf 1099005860212703327) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 2007157) (lf 120952453726256) (lf 2007157) (lf 2007157))) (node (node (lf 9887580933094851559428) (lf 8265006119719660945432) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 4362477585) (lf 1004413777510744084) (lf 4362477585) (lf 4362477585)) (node (lf 67626072694811) (lf 76971182948364) (lf 67626072694811) (lf 67626072694811)) (lf 17249050869)) (node (node (lf 1946361877) (lf 1753174) (lf 1946361877) (lf 1946361877)) (node (lf 12550824107) (lf 1098983323579875366) (lf 12550824107) (lf 12550824107)) (node (lf 876647) (lf 7748434233061047418900) (lf 876647) (lf 876647)) (lf 3277077)) (node (node (lf 14698127515) (lf 131956025983066) (lf 14698127515) (lf 14698127515)) (node (lf 1613961) (lf 1004413780731969604) (lf 1613961) (lf 1613961)) (node (lf 1941613) (lf 1062977062656868388) (lf 1941613) (lf 1941613)) (lf 3260753))) (node (node (node (lf 1105927) (lf 117657408552976) (lf 1105927) (lf 1105927)) (node (lf 1324114368627269638) (lf 105012756086796) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 12544308438262509879316) (lf 9002677715489687502856) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 974935) (lf 1098976173398556722) (lf 974935) (lf 974935))) (node (node (lf 9731956871) (lf 1277980) (lf 9731956871) (lf 9731956871)) (node (lf 3825623077) (lf 4228251684) (lf 3825623077) (lf 3825623077)) (node (lf 53332555816989) (lf 909804095509233676) (lf 53332555816989) (lf 53332555816989)) (lf 2105583)) (node (node (lf 954848893111279748) (lf 131956025983066) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 16913006748) (lf 105015708942384) (lf 16913006748) (lf 16913006748)) (node (lf 7852630117) (lf 1098959680724140052) (lf 7852630117) (lf 7852630117)) (lf 3211559)) (node (node (lf 10478164982626875768844) (lf 8855419056655101018196) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 128657491869899) (lf 108864469598278) (lf 128657491869899) (lf 128657491869899)) (node (lf 16175194347) (lf 891806189405732906) (lf 16175194347) (lf 16175194347)) (lf 3318163))) (node (node (node (lf 13355901063) (lf 119856431841296) (lf 13355901063) (lf 13355901063)) (node (lf 128654538793098) (lf 945832893937762316) (lf 128654538793098) (lf 128654538793098)) (node (lf 121510330671253) (lf 8707628889501600137224) (lf 121510330671253) (lf 121510330671253)) (node (lf 1693418338862825528) (lf 9002956965054864048184) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 44532435656717) (lf 138548935098396) (lf 44532435656717) (lf 44532435656717)) (node (lf 135802102669491) (lf 122609103093796) (lf 135802102669491) (lf 135802102669491)) (node (lf 121510733455517) (lf 9003074034455920082956) (lf 121510733455517) (lf 121510733455517)) (lf 8658067553)) (node (node (lf 13745439023113) (lf 113262180548666) (lf 13745439023113) (lf 13745439023113)) (node (lf 17248559289) (lf 127558314950704) (lf 17248559289) (lf 17248559289)) (node (lf 7047274535) (lf 107756703318052) (lf 7047274535) (lf 7047274535)) (lf 3506491)) (node (node (lf 270363) (lf 122609640030271) (lf 270363) (lf 270363)) (node (lf 131405532717199) (lf 945866978798223434) (lf 131405532717199) (lf 131405532717199)) (node (lf 70926084186193) (lf 97861903990832) (lf 70926084186193) (lf 70926084186193)) (lf 3309929)))) (node (node (node (node (lf 155655) (lf 3375485) (lf 155655) (lf 155655)) (node (lf 1564823) (lf 882810539452432392) (lf 1564823) (lf 1564823)) (node (lf 63227757748243) (lf 1044957723190165586) (lf 63227757748243) (lf 63227757748243)) (node (lf 8255332403) (lf 1062957271447273520) (lf 8255332403) (lf 8255332403))) (node (node (lf 9597722763) (lf 7822122132363240767512) (lf 9597722763) (lf 9597722763)) (node (lf 131403384971407) (lf 860285395295158292) (lf 131403384971407) (lf 131403384971407)) (node (lf 1761433) (lf 8117513223126915891208) (lf 1761433) (lf 1761433)) (lf 70926889558109)) (node (node (lf 10134659219) (lf 123157785346106) (lf 10134659219) (lf 10134659219)) (node (lf 466969) (lf 860285396503117862) (lf 466969) (lf 466969)) (node (lf 1843297) (lf 891794094777827348) (lf 1843297) (lf 1843297)) (lf 3326211)) (node (node (lf 10805780617) (lf 131955220676686) (lf 10805780617) (lf 10805780617)) (node (lf 14430101703) (lf 1098983324385181746) (lf 14430101703) (lf 14430101703)) (node (lf 8255266891) (lf 990899676335603748) (lf 8255266891) (lf 8255266891)) (lf 3342663))) (node (node (node (lf 2483134469) (lf 8264825971336519286800) (lf 2483134469) (lf 2483134469)) (node (lf 10805813401) (lf 1062954524547579912) (lf 10805813401) (lf 10805813401)) (node (lf 1744981) (lf 6272523563778688778248) (lf 1744981) (lf 1744981)) (node (lf 958565) (lf 990907372917112880) (lf 958565) (lf 958565))) (node (node (lf 702640716170477700) (lf 119856968712216) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 1466419) (lf 1004418175557320724) (lf 1466419) (lf 1466419)) (node (lf 121510733373595) (lf 1098955282677268492) (lf 121510733373595) (lf 121510733373595)) (lf 16980549869)) (node (node (lf 83418980732527781374738436) (lf 2064508) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 16845856939) (lf 1004403883382341674) (lf 16845856939) (lf 16845856939)) (node (lf 1892581) (lf 7231952420594004721684) (lf 1892581) (lf 1892581)) (lf 3424537)) (node (node (lf 14698373275) (lf 138554572243056) (lf 14698373275) (lf 14698373275)) (node (lf 1663051) (lf 990899676537126980) (lf 1663051) (lf 1663051)) (node (lf 139104396091621) (lf 828753594659766310) (lf 139104396091621) (lf 139104396091621)) (lf 3195219))) (node (node (node (lf 4764803079) (lf 138548129792016) (lf 4764803079) (lf 4764803079)) (node (lf 100067236438150) (lf 801717705861644300) (lf 100067236438150) (lf 100067236438150)) (node (lf 14295916693) (lf 909801896485879816) (lf 14295916693) (lf 14295916693)) (node (lf 7986667575) (lf 9003074055346641010738) (lf 7986667575) (lf 7986667575))) (node (node (lf 13892706443) (lf 119857237147676) (lf 13892706443) (lf 13892706443)) (node (lf 7852154917) (lf 105015306240036) (lf 7852154917) (lf 7852154917)) (node (lf 68725987057749) (lf 1062926485121531916) (lf 68725987057749) (lf 68725987057749)) (lf 2056431)) (node (node (lf 5838659603) (lf 8855301942174068244526) (lf 5838659603) (lf 5838659603)) (node (lf 516151) (lf 111063492804656) (lf 516151) (lf 516151)) (node (lf 7852564517) (lf 8707908119275567382548) (lf 7852564517) (lf 7852564517)) (lf 3457325)) (node (node (lf 121506572230797) (lf 9298239993616737894484) (lf 121506572230797) (lf 121506572230797)) (node (lf 1053962173398212746) (lf 990900782491205702) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 16040943823) (lf 1062942977795948586) (lf 16040943823) (lf 16040943823)) (lf 3473761))) (node (node (node (lf 1188959098322862084) (lf 7896134284241535614992) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 3288686605) (lf 1044912086343999500) (lf 3288686605) (lf 3288686605)) (node (lf 1761367) (lf 882780298319101960) (lf 1761367) (lf 1761367)) (node (lf 8389615731) (lf 8707854102468317904964) (lf 8389615731) (lf 8389615731))) (node (node (lf 82209907429036952849072140) (lf 9298113862040845713436) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 100617327796375) (lf 115455096930340) (lf 100617327796375) (lf 100617327796375)) (node (lf 139103053717661) (lf 882786895388770324) (lf 139103053717661) (lf 139103053717661)) (lf 1056833)) (node (node (lf 10330428900450345598996) (lf 116561118134336) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 178126521409540) (lf 134153237332016) (lf 178126521409540) (lf 178126521409540)) (node (lf 16577798375) (lf 115454224236580) (lf 16577798375) (lf 16577798375)) (lf 3440961)) (node (node (lf 221207) (lf 127556167467103) (lf 221207) (lf 221207)) (node (lf 1071978770998018190) (lf 1044946177043005514) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 111225898279995991998988336) (lf 1098976173398310960) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (lf 3244397)))) (node (node (node (node (lf 1138821) (lf 3539325) (lf 1138821) (lf 1138821)) (node (lf 8191210140627507527822) (lf 909801897895477256) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 12470512453668838203410) (lf 1044956066809110620) (lf 12470512453668838203410) (lf 12470512453668838203410)) (node (lf 16443662547) (lf 1044943972181000240) (lf 16443662547) (lf 16443662547))) (node (node (lf 11476787339) (lf 100065759117336) (lf 11476787339) (lf 11476787339)) (node (lf 1071961176664260750) (lf 882810540257738772) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 123159665344664) (lf 666609713080860684) (lf 123159665344664) (lf 123159665344664)) (lf 14020102025499227619420)) (node (node (lf 12013723795) (lf 116561118134336) (lf 12013723795) (lf 12013723795)) (node (lf 12886417590) (lf 1004410480183771174) (lf 12886417590) (lf 12886417590)) (node (lf 12986944728738600452128) (lf 990873288056373268) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3227913)) (node (node (lf 1269787) (lf 123159530176596) (lf 1269787) (lf 1269787)) (node (lf 1035945575865442438) (lf 1004423675531460664) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 16846266603) (lf 1098987168514752548) (lf 16846266603) (lf 16846266603)) (lf 3293515))) (node (node (node (lf 4630814725) (lf 8043483056850111528976) (lf 4630814725) (lf 4630814725)) (node (lf 10805780625) (lf 1099000913752653832) (lf 10805780625) (lf 10805780625)) (node (lf 64327135158341) (lf 8707493781512778776584) (lf 64327135158341) (lf 64327135158341)) (node (lf 139104664461525) (lf 1062970465587003440) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 85771571798148) (lf 7896134288639582126104) (lf 85771571798148) (lf 85771571798148)) (node (lf 102816619585683) (lf 1044957719029415956) (lf 102816619585683) (lf 102816619585683)) (node (lf 9224371956933029675210) (lf 6789167508031340363788) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 1056887)) (node (node (lf 86321931657349) (lf 138552290541646) (lf 86321931657349) (lf 86321931657349)) (node (lf 12953542813) (lf 105014769614890) (lf 12953542813) (lf 12953542813)) (node (lf 1990887) (lf 9002839851673342902292) (lf 1990887) (lf 1990887)) (lf 3440925)) (node (node (lf 51129237069837) (lf 8855392031758801862734) (lf 51129237069837) (lf 51129237069837)) (node (lf 58829979607051) (lf 1044957722250641476) (lf 58829979607051) (lf 58829979607051)) (node (lf 138554573168874) (lf 91264834207782) (lf 138554573168874) (lf 138554573168874)) (lf 3490133))) (node (node (node (lf 4765048839) (lf 100065222246416) (lf 4765048839) (lf 4765048839)) (node (lf 1035927981531652230) (lf 882782499154460684) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 117112149942421) (lf 1062924286098178056) (lf 117112149942421) (lf 117112149942421)) (node (lf 16577781943) (lf 9002893914660080746552) (lf 16577781943) (lf 16577781943))) (node (node (lf 7600842263877932630150) (lf 105563585773596) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 7852204053) (lf 107764957872164) (lf 7852204053) (lf 7852204053)) (node (lf 12839492374438441861204) (lf 828739302619283468) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 2023647)) (node (node (lf 12282175639) (lf 102266795671606) (lf 12282175639) (lf 12282175639)) (node (lf 1564855) (lf 6375997488) (lf 1564855) (lf 1564855)) (node (lf 15638241477) (lf 93461709930532) (lf 15638241477) (lf 15638241477)) (lf 3391797)) (node (node (lf 10805813389) (lf 9298240000213807661152) (lf 10805813389) (lf 10805813389)) (node (lf 61028331806791) (lf 1044957722384859206) (lf 61028331806791) (lf 61028331806791)) (node (lf 16040714415) (lf 9002839863767970807850) (lf 16040714415) (lf 16040714415)) (lf 3162467))) (node (node (node (lf 9731907717) (lf 8265096187314162008080) (lf 9731907717) (lf 9731907717)) (node (lf 7315218445) (lf 1098983321835044876) (lf 7315218445) (lf 7315218445)) (node (lf 12618104422856248573974) (lf 945830694041813000) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 8255135803) (lf 1062970465587003472) (lf 8255135803) (lf 8255135803))) (node (node (lf 720655664502898824) (lf 116559910174766) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 9076653869361651925142) (lf 122610311200804) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1135030266232520860) (lf 990873288056274964) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 17249050865)) (node (node (lf 84122774184073) (lf 131954281152576) (lf 84122774184073) (lf 84122774184073)) (node (lf 15369674949) (lf 1004403883919212594) (lf 15369674949) (lf 15369674949)) (node (lf 16577781959) (lf 134148203610148) (lf 16577781959) (lf 16577781959)) (lf 3547567)) (node (node (lf 778263) (lf 630578720997998600) (lf 778263) (lf 778263)) (node (lf 62127843434513) (lf 1062972121162809418) (lf 62127843434513) (lf 62127843434513)) (node (lf 1153054011731837160) (lf 101160438923312) (lf 1153054011731837160) (lf 1153054011731837160)) (lf 3482023)))) (node (node (node (node (lf 1204363) (lf 3441023) (lf 1204363) (lf 1204363)) (node (lf 4362346525) (lf 945830694914506760) (lf 4362346525) (lf 4362346525)) (node (lf 120410819158163) (lf 1099000919389798492) (lf 120410819158163) (lf 120410819158163)) (node (lf 16846315731) (lf 1044946171204288560) (lf 16846315731) (lf 16846315731))) (node (node (lf 13624500363) (lf 131951596797976) (lf 13624500363) (lf 13624500363)) (node (lf 7583703087) (lf 891794096455729172) (lf 7583703087) (lf 7583703087)) (node (lf 51133398278171) (lf 765688905285795852) (lf 51133398278171) (lf 51133398278171)) (lf 16980599029)) (node (node (lf 14161436819) (lf 131954281152576) (lf 14161436819) (lf 14161436819)) (node (lf 12886417560) (lf 1004418176765280294) (lf 12886417560) (lf 12886417560)) (node (lf 17248821469) (lf 6789203541226405904404) (lf 17248821469) (lf 17248821469)) (lf 3326221)) (node (node (lf 6107389979) (lf 123159664394326) (lf 6107389979) (lf 6107389979)) (node (lf 1908935) (lf 1099000916973879352) (lf 1908935) (lf 1908935)) (node (lf 16040943787) (lf 134148203872292) (lf 16040943787) (lf 16040943787)) (lf 3490127))) (node (node (node (lf 10000375941) (lf 105562780467216) (lf 10000375941) (lf 10000375941)) (node (lf 15100813457) (lf 105012755988492) (lf 15100813457) (lf 15100813457)) (node (lf 51132995510293) (lf 6567707497755597504520) (lf 51132995510293) (lf 51132995510293)) (node (lf 134706416615636) (lf 1099008059235991600) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 5301723147) (lf 8265096191712208519192) (lf 5301723147) (lf 5301723147)) (node (lf 133053390700723) (lf 105014500835364) (lf 133053390700723) (lf 133053390700723)) (node (lf 9224371956382669815962) (lf 801717702841729036) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 974943)) (node (node (lf 7822122132367603810436) (lf 131955623329876) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12886425756) (lf 1062942977796333610) (lf 12886425756) (lf 12886425756)) (node (lf 7315726437) (lf 9002902902068126203924) (lf 7315726437) (lf 7315726437)) (lf 3440927)) (node (node (lf 10477894764999764770828) (lf 8265123242996786741326) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 1486246157188947978) (lf 1098986069003329604) (lf 1486246157188947978) (lf 1486246157188947978)) (node (lf 7584211023) (lf 8707664934791293583398) (lf 7584211023) (lf 7584211023)) (lf 3490135))) (node (node (node (lf 13355786375) (lf 8855301925681393827856) (lf 13355786375) (lf 13355786375)) (node (lf 58827026554891) (lf 1004411577950584844) (lf 58827026554891) (lf 58827026554891)) (node (lf 16443416773) (lf 7231871349203642138632) (lf 16443416773) (lf 16443416773)) (node (lf 8658002025) (lf 1044936275599687736) (lf 8658002025) (lf 8658002025))) (node (node (lf 44531361898505) (lf 117658213859356) (lf 44531361898505) (lf 44531361898505)) (node (lf 93696104730989123407855638) (lf 108858027065380) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 123709890978005) (lf 8707745985290935238668) (lf 123709890978005) (lf 123709890978005)) (lf 1827007)) (node (node (lf 14429642887) (lf 123157516910646) (lf 14429642887) (lf 14429642887)) (node (lf 11806492703664705568800) (lf 120952655151152) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1099008067021611204) (lf 1062942977795899428) (lf 1099008067021611204) (lf 1099008067021611204)) (lf 3506487)) (node (node (lf 121506572181645) (lf 122608700391487) (lf 121506572181645) (lf 121506572181645)) (node (lf 100949364644900102929465358) (lf 1098987168514957382) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 62129856946257) (lf 9003001993354556440618) (lf 62129856946257) (lf 62129856946257)) (lf 3342691))) (node (node (node (lf 1138699) (lf 9298122862643030704144) (lf 1138699) (lf 1138699)) (node (lf 7315169293) (lf 122605478903828) (lf 7315169293) (lf 7315169293)) (node (lf 16577650887) (lf 1098953083654111240) (lf 16577650887) (lf 16577650887)) (node (lf 16980598971) (lf 9003074085033454960744) (lf 16980598971) (lf 16980598971))) (node (node (lf 87970662154376) (lf 131953073193006) (lf 87970662154376) (lf 87970662154376)) (node (lf 4362543159) (lf 129755190755364) (lf 4362543159) (lf 4362543159)) (node (lf 794719) (lf 747678905225494548) (lf 794719) (lf 794719)) (lf 17248952513)) (node (node (lf 10268893321) (lf 8855401031261475225664) (lf 10268893321) (lf 10268893321)) (node (lf 1630279) (lf 909824987639660594) (lf 1630279) (lf 1630279)) (node (lf 1621357445551800420) (lf 97861903990820) (lf 1621357445551800420) (lf 1621357445551800420)) (lf 3260741)) (node (node (lf 1319055) (lf 1004384089891045384) (lf 1319055) (lf 1319055)) (node (lf 1513271052884099088) (lf 120959097602128) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 140753663541480) (lf 1062950674377408560) (lf 140753663541480) (lf 140753663541480)) (lf 3375481))))) (node (node (node (node (node (lf 90117) (lf 3539321) (lf 90117) (lf 90117)) (node (lf 1564827) (lf 74771018940424) (lf 1564827) (lf 1564827)) (node (lf 63227757764691) (lf 990907373118521426) (lf 63227757764691) (lf 63227757764691)) (node (lf 7986896979) (lf 945863679390810160) (lf 7986896979) (lf 7986896979))) (node (node (lf 2885902347) (lf 7084252369413516525592) (lf 2885902347) (lf 2885902347)) (node (lf 91277957943850287122169870) (lf 105013292957716) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 15101255893) (lf 8560117987306438590472) (lf 15101255893) (lf 15101255893)) (lf 16846119099)) (node (node (lf 3422773267) (lf 123157516910646) (lf 3422773267) (lf 3422773267)) (node (lf 3825655833) (lf 134155384815652) (lf 3825655833) (lf 3825655833)) (node (lf 1827035) (lf 801722100888240148) (lf 1827035) (lf 1827035)) (lf 3219847)) (node (node (lf 101715094446217) (lf 117661569302606) (lf 101715094446217) (lf 101715094446217)) (node (lf 1468220762757849094) (lf 1044957721042681906) (lf 1468220762757849094) (lf 1468220762757849094)) (node (lf 7315742795) (lf 1062950674377408548) (lf 7315742795) (lf 7315742795)) (lf 3227975))) (node (node (node (lf 2483101701) (lf 6715299469142098378768) (lf 2483101701) (lf 2483101701)) (node (lf 4362346513) (lf 1044940126038065160) (lf 4362346513) (lf 4362346513)) (node (lf 1089988771796639890) (lf 1099005867393450088) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 958579) (lf 127550328799280) (lf 958579) (lf 958579))) (node (node (lf 86321394720907) (lf 113259898847256) (lf 86321394720907) (lf 86321394720907)) (node (lf 7583834161) (lf 105013293219860) (lf 7583834161) (lf 7583834161)) (node (lf 121510733439179) (lf 990868890009763852) (lf 121510733439179) (lf 121510733439179)) (lf 17249050861)) (node (node (lf 46731190542357) (lf 1785946) (lf 46731190542357) (lf 46731190542357)) (node (lf 12550824091) (lf 1099000915765919782) (lf 12550824091) (lf 12550824091)) (node (lf 942183) (lf 8560090972305744085012) (lf 942183) (lf 942183)) (lf 3326229)) (node (node (lf 12550627475) (lf 138553095848026) (lf 12550627475) (lf 12550627475)) (node (lf 15637979273) (lf 122608700489796) (lf 15637979273) (lf 15637979273)) (node (lf 8389533805) (lf 1099005860212703268) (lf 8389533805) (lf 8389533805)) (lf 3293521))) (node (node (node (lf 1006706695) (lf 119856431841296) (lf 1006706695) (lf 1006706695)) (node (lf 1324114369164140550) (lf 76972189679628) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 14832804051) (lf 765686706262540296) (lf 14832804051) (lf 14832804051)) (node (lf 974903) (lf 9002956961756329164850) (lf 974903) (lf 974903))) (node (node (lf 11745239183) (lf 113260167282716) (lf 11745239183) (lf 11745239183)) (node (lf 3825623061) (lf 12818186276) (lf 3825623061) (lf 3825623061)) (node (lf 68725718605909) (lf 76971183046668) (lf 68725718605909) (lf 68725718605909)) (lf 2105567)) (node (node (lf 1237015) (lf 131956428636256) (lf 1237015) (lf 1237015)) (node (lf 1564735) (lf 107758515421232) (lf 1564735) (lf 1564735)) (node (lf 7315693637) (lf 8117513229723985657876) (lf 7315693637) (lf 7315693637)) (lf 3326247)) (node (node (lf 86322065875085) (lf 9298140914424935563348) (lf 86322065875085) (lf 86322065875085)) (node (lf 119860593516682) (lf 945864786217418822) (lf 119860593516682) (lf 119860593516682)) (node (lf 16175194343) (lf 909820588183650346) (lf 16175194343) (lf 16175194343)) (lf 3375457))) (node (node (node (lf 13356032135) (lf 123154966773776) (lf 13356032135) (lf 13356032135)) (node (lf 128655344099466) (lf 1004418175020449804) (lf 128655344099466) (lf 128655344099466)) (node (lf 134705007206549) (lf 9002776794681489833992) (lf 134705007206549) (lf 134705007206549)) (node (lf 1693423836555182136) (lf 9003002001051137835064) (lf 1693423836555182136) (lf 1693423836555182136))) (node (node (lf 44533509398541) (lf 7896134290838605381660) (lf 44533509398541) (lf 44533509398541)) (node (lf 101717107859607) (lf 12818448420) (lf 101717107859607) (lf 101717107859607)) (node (lf 139103053766813) (lf 765693303332306964) (lf 139103053766813) (lf 139103053766813)) (lf 8658067521)) (node (node (lf 18143619751945) (lf 117660227125306) (lf 18143619751945) (lf 18143619751945)) (node (lf 1153027620231119008) (lf 129749620351024) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 7449927751) (lf 108856349163556) (lf 7449927751) (lf 7449927751)) (lf 3350935)) (node (node (lf 270359) (lf 122610311200831) (lf 270359) (lf 270359)) (node (lf 1071978770998051014) (lf 1004418179181199434) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 62129722499121) (lf 990889780730806320) (lf 62129722499121) (lf 62129722499121)) (lf 3342697)))) (node (node (node (node (lf 155659) (lf 3391869) (lf 155659) (lf 155659)) (node (lf 1826967) (lf 891817738707189768) (lf 1826967) (lf 1826967)) (node (lf 12470512453668972429395) (lf 1062964968028889170) (lf 12470512453668972429395) (lf 12470512453668972429395)) (node (lf 7718199347) (lf 1098986069003108400) (lf 7718199347) (lf 7718199347))) (node (node (lf 10403029131) (lf 8264843990133075312664) (lf 10403029131) (lf 10403029131)) (node (lf 131403384938639) (lf 1004400583371014164) (lf 131403384938639) (lf 131403384938639)) (node (lf 1843413) (lf 9002956938666584981512) (lf 1843413) (lf 1843413)) (lf 70926889492573)) (node (node (lf 10403094675) (lf 131953878499386) (lf 10403094675) (lf 10403094675)) (node (lf 4362543129) (lf 1004400584578973734) (lf 4362543129) (lf 4362543129)) (node (lf 70925010313297) (lf 909808493555744788) (lf 70925010313297) (lf 70925010313297)) (lf 3350935)) (node (node (lf 12416458905) (lf 138552290541646) (lf 12416458905) (lf 12416458905)) (node (lf 15503843527) (lf 1099000916571226162) (lf 15503843527) (lf 15503843527)) (node (lf 7181262891) (lf 1044942872669356068) (lf 7181262891) (lf 7181262891)) (lf 3162443))) (node (node (node (lf 4630618117) (lf 9297843639466133225488) (lf 4630618117) (lf 4630618117)) (node (lf 10805813393) (lf 1062924286098661384) (lf 10805813393) (lf 10805813393)) (node (lf 51132995625029) (lf 630578717843881992) (lf 51132995625029) (lf 51132995625029)) (node (lf 958549) (lf 1062964968028782640) (lf 958549) (lf 958549))) (node (node (lf 79174300680324) (lf 123155503644696) (lf 79174300680324) (lf 79174300680324)) (node (lf 3959873587) (lf 990873288258060308) (lf 3959873587) (lf 3959873587)) (node (lf 138003407855819) (lf 747674507178983436) (lf 138003407855819) (lf 138003407855819)) (lf 16980549853)) (node (node (lf 86321931657363) (lf 116562057658446) (lf 86321931657363) (lf 86321931657363)) (node (lf 102816351084699) (lf 882798991828877354) (lf 102816351084699) (lf 102816351084699)) (node (lf 1925349) (lf 828743700665794580) (lf 1925349) (lf 1925349)) (lf 3490073)) (node (node (lf 8043618171440365453450) (lf 7896161339924160348238) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 58829979639883) (lf 1004423676336767044) (lf 58829979639883) (lf 58829979639883)) (node (lf 1135039063399416036) (lf 882796790993518630) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3227987))) (node (node (node (lf 2617368583) (lf 7084333429808762830864) (lf 2617368583) (lf 2617368583)) (node (lf 126456052433063) (lf 1004400582834143244) (lf 126456052433063) (lf 126456052433063)) (node (lf 134705007206611) (lf 74772159692808) (lf 134705007206611) (lf 134705007206611)) (node (lf 16577880279) (lf 882806687403638840) (lf 16577880279) (lf 16577880279))) (node (node (lf 11745222791) (lf 131951865233436) (lf 11745222791) (lf 11745222791)) (node (lf 7852154901) (lf 122607492284452) (lf 7852154901) (lf 7852154901)) (node (lf 53332555767837) (lf 1098955282677366796) (lf 53332555767837) (lf 53332555767837)) (lf 2056415)) (node (node (lf 5838921751) (lf 113261375242286) (lf 5838921751) (lf 5838921751)) (node (lf 516143) (lf 111057050353712) (lf 516143) (lf 516143)) (node (lf 6778560549) (lf 9003056024455457079316) (lf 6778560549) (lf 6778560549)) (lf 3359023)) (node (node (lf 14832345243) (lf 8265123247394833252438) (lf 14832345243) (lf 14832345243)) (node (lf 1695823) (lf 990900776048754758) (lf 1695823) (lf 1695823)) (node (lf 16040943791) (lf 1098971775351783466) (lf 16040943791) (lf 16040943791)) (lf 3490145))) (node (node (node (lf 1188963496369373188) (lf 8043708236831480463376) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 7315267627) (lf 1044957718492545036) (lf 7315267627) (lf 7315267627)) (node (lf 65426781003847) (lf 891787497708060680) (lf 65426781003847) (lf 65426781003847)) (node (lf 8389615707) (lf 9003002007648207601732) (lf 8389615707) (lf 8389615707))) (node (node (lf 79724190736521) (lf 105564793733166) (lf 79724190736521) (lf 79724190736521)) (node (lf 135801968320663) (lf 122609640030244) (lf 135801968320663) (lf 135801968320663)) (node (lf 1135030266232520916) (lf 891794094777729044) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 8657969249)) (node (node (lf 10330428896601853558792) (lf 117660629778496) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 178127595151364) (lf 134148203995184) (lf 178127595151364) (lf 178127595151364)) (node (lf 15638257831) (lf 120952453464100) (lf 15638257831) (lf 15638257831)) (lf 3473729)) (node (node (lf 221199) (lf 129757338239039) (lf 221199) (lf 221199)) (node (lf 8781650092016033906830) (lf 1044946171204460618) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 111225898279995991730552880) (lf 882806686598234160) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (lf 3285391)))) (node (node (node (node (lf 1204357) (lf 3359103) (lf 1204357) (lf 1204357)) (node (lf 1318945) (lf 1004413776705437704) (lf 1318945) (lf 1318945)) (node (lf 12470512453668972421138) (lf 1044957723861254236) (lf 12470512453668972421138) (lf 12470512453668972421138)) (node (lf 16443662515) (lf 1062958370958917680) (lf 16443662515) (lf 16443662515))) (node (node (lf 13624270987) (lf 105563317338136) (lf 13624270987) (lf 13624270987)) (node (lf 1071961176664227982) (lf 882786897200971796) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1794139) (lf 666609713886167052) (lf 1794139) (lf 1794139)) (lf 14020102025499227553884)) (node (node (lf 14161207443) (lf 117660629778496) (lf 14161207443) (lf 14161207443)) (node (lf 105565532897432) (lf 1004411579695415334) (lf 105565532897432) (lf 105565532897432)) (node (lf 12987084341976450695200) (lf 1044916484390125588) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3293449)) (node (node (lf 3959660571) (lf 131955623329876) (lf 3959660571) (lf 3959660571)) (node (lf 1630405) (lf 1044957721445335096) (lf 1630405) (lf 1630405)) (node (lf 15906726091) (lf 120952453726244) (lf 15906726091) (lf 15906726091)) (lf 3342667))) (node (node (node (lf 9463472261) (lf 95667175669776) (lf 9463472261) (lf 9463472261)) (node (lf 12953329817) (lf 860268902083624972) (lf 12953329817) (lf 12953329817)) (node (lf 46734814781461) (lf 666607514057605128) (lf 46734814781461) (lf 46734814781461)) (node (lf 1135041812513980628) (lf 1098999263142838320) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 1171471) (lf 8043708241229526974488) (lf 1171471) (lf 1171471)) (node (lf 133603213631667) (lf 1062930883168428052) (lf 133603213631667) (lf 133603213631667)) (node (lf 8191345281055680184474) (lf 765688907835981836) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 1056863)) (node (node (lf 117108525703317) (lf 117661971955796) (lf 117108525703317) (lf 117108525703317)) (node (lf 16980123835) (lf 1004418177033715754) (lf 16980123835) (lf 16980123835)) (node (lf 1990891) (lf 7748515297854340235284) (lf 1990891) (lf 1990891)) (lf 3490077)) (node (node (lf 51129505521685) (lf 9298113889528636407886) (lf 51129505521685) (lf 51129505521685)) (node (lf 1486246157188972619) (lf 1062957277017636932) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 138554371817700) (lf 1044926379994775590) (lf 138554371817700) (lf 138554371817700)) (lf 3359063))) (node (node (node (lf 9597689991) (lf 8855256889685120040976) (lf 9597689991) (lf 9597689991)) (node (lf 1400875) (lf 1004410478438940684) (lf 1400875) (lf 1400875)) (node (lf 14832804037) (lf 1098953083654012936) (lf 14832804037) (lf 14832804037)) (node (lf 16577650871) (lf 8707755016679445807160) (lf 16577650871) (lf 16577650871))) (node (node (lf 1187857) (lf 8265006121918684200988) (lf 1187857) (lf 1187857)) (node (lf 7852040213) (lf 107758515421220) (lf 7852040213) (lf 7852040213)) (node (lf 12839366271999406669852) (lf 8560117989505461846028) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 2023615)) (node (node (lf 14429659287) (lf 113261912113206) (lf 14429659287) (lf 14429659287)) (node (lf 1564847) (lf 14965932080) (lf 1564847) (lf 1564847)) (node (lf 16443613413) (lf 828755793682972708) (lf 16443613413) (lf 16443613413)) (lf 3424565)) (node (node (lf 121506840682637) (lf 122604942254092) (lf 121506840682637) (lf 121506840682637)) (node (lf 44535523106831) (lf 1062958376529264710) (lf 44535523106831) (lf 44535523106831)) (node (lf 8855513644349823500462) (lf 9002893906963499352106) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3195235))) (node (node (node (lf 10268778629) (lf 8855391997673941401616) (lf 10268778629) (lf 10268778629)) (node (lf 3288637453) (lf 1099000914021089292) (lf 3288637453) (lf 3288637453)) (node (lf 14430134471) (lf 990866690986606600) (lf 14430134471) (lf 14430134471)) (node (lf 16980599027) (lf 1098999263142838352) (lf 16980599027) (lf 16980599027))) (node (node (lf 79724123619464) (lf 117659421818926) (lf 79724123619464) (lf 79724123619464)) (node (lf 9076653869361651826838) (lf 127556167467044) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1135028616763703452) (lf 1044916484390027284) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 17249050849)) (node (node (lf 101715094462613) (lf 138551351017536) (lf 101715094462613) (lf 101715094462613)) (node (lf 14295801989) (lf 1004410480989077554) (lf 14295801989) (lf 14295801989)) (node (lf 16577781927) (lf 828760191729549348) (lf 16577781927) (lf 16577781927)) (lf 3178821)) (node (node (lf 86441664369572614215221262) (lf 1004379691844468744) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 62128917192721) (lf 1099000918181838922) (lf 62128917192721) (lf 62128917192721)) (node (lf 1153054011731837160) (lf 945857082320945200) (lf 1153054011731837160) (lf 1153054011731837160)) (lf 3506545)))) (node (node (node (node (lf 80273610948740) (lf 3473791) (lf 80273610948740) (lf 80273610948740)) (node (lf 6509830173) (lf 1004418174752014344) (lf 6509830173) (lf 6509830173)) (node (lf 133605361377491) (lf 1062977068226936936) (lf 133605361377491) (lf 133605361377491)) (node (lf 16846315699) (lf 1062960569982206000) (lf 16846315699) (lf 16846315699))) (node (node (lf 1155085) (lf 7084369463003828371480) (lf 1155085) (lf 1155085)) (node (lf 35737416622097) (lf 1004411578487455764) (lf 35737416622097) (lf 35737416622097)) (node (lf 67626206978123) (lf 76969035464716) (lf 67626206978123) (lf 67626206978123)) (lf 16980599021)) (node (node (lf 7748434236364146507923) (lf 138551351017536) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11585104751532957909034) (lf 1004423674323501094) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 15101304993) (lf 7231925398996240449556) (lf 15101304993) (lf 15101304993)) (lf 3457297)) (node (node (lf 10537361555) (lf 131955757547606) (lf 10537361555) (lf 10537361555)) (node (lf 1630345) (lf 891820484734795844) (lf 1630345) (lf 1630345)) (node (lf 16846250187) (lf 990907372917112868) (lf 16846250187) (lf 16846250187)) (lf 3178833))) (node (node (node (lf 13221601413) (lf 1179664) (lf 13221601413) (lf 13221601413)) (node (lf 15101075617) (lf 76972189581324) (lf 15101075617) (lf 15101075617)) (node (lf 64327672045589) (lf 666607517010395144) (lf 64327672045589) (lf 64327672045589)) (node (lf 1135041812513980628) (lf 9002839868166017318962) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 5301723143) (lf 8265123213309972791320) (lf 5301723143) (lf 5301723143)) (node (lf 133053122240658) (lf 122606686879780) (lf 133053122240658) (lf 133053122240658)) (node (lf 1810525) (lf 828739301008605196) (lf 1810525) (lf 1810525)) (lf 115457138689183988937637950)) (node (node (lf 954848893111279762) (lf 138552693194836) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 16913006778) (lf 1062972119015325738) (lf 16913006778) (lf 16913006778)) (node (lf 7852597349) (lf 990873288056635412) (lf 7852597349) (lf 7852597349)) (lf 3490079)) (node (node (lf 10478164982626875818004) (lf 8855419053356566134862) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 12175328519692063694858) (lf 1099000917779185732) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 7584210991) (lf 828753596270444582) (lf 7584210991) (lf 7584210991)) (lf 3539287))) (node (node (node (lf 11208351879) (lf 113259361976336) (lf 11208351879) (lf 11208351879)) (node (lf 102816082649227) (lf 909804096918732812) (lf 102816082649227) (lf 102816082649227)) (node (lf 14295802005) (lf 7305658325498614562824) (lf 14295802005) (lf 14295802005)) (node (lf 7852597305) (lf 1062950674377605176) (lf 7852597305) (lf 7852597305))) (node (node (lf 18143082815497) (lf 119857237147676) (lf 18143082815497) (lf 18143082815497)) (node (lf 93696104730989123407757334) (lf 122608834625572) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 139103322218715) (lf 990868890010124300) (lf 139103322218715) (lf 139103322218715)) (lf 9445859000902036996286)) (node (node (lf 14429905047) (lf 131953610063926) (lf 14429905047) (lf 14429905047)) (node (lf 11806492703664705503264) (lf 122610311200816) (lf 11806492703664705503264) (lf 11806492703664705503264)) (node (lf 1892455) (lf 1098971775351734308) (lf 1892455) (lf 1892455)) (lf 3522871)) (node (node (lf 14832345237) (lf 107764958093380) (lf 14832345237) (lf 14832345237)) (node (lf 100949364644900102929432590) (lf 1099000917913403462) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 62129856913489) (lf 8707908131370195288106) (lf 62129856913489) (lf 62129856913489)) (lf 3178857))) (node (node (node (lf 1812045835) (lf 9298140877041540218896) (lf 1812045835) (lf 1812045835)) (node (lf 1351106279309082636) (lf 860278798225293332) (lf 1351106279309082636) (lf 1351106279309082636)) (node (lf 14430036119) (lf 8707664918298619166728) (lf 14430036119) (lf 14430036119)) (lf 16846315739)) (node (node (lf 1204243) (lf 138550143057966) (lf 1204243) (lf 1204243)) (node (lf 3825655833) (lf 129749620613156) (lf 3825655833) (lf 3825655833)) (node (lf 778331) (lf 8707610881700160389140) (lf 778331) (lf 778331)) (lf 17248821441)) (node (node (lf 12416393367) (lf 8855419045659984740416) (lf 12416393367) (lf 12416393367)) (node (lf 56630687948871) (lf 1004413779524010034) (lf 56630687948871) (lf 56630687948871)) (node (lf 16175145191) (lf 1044932977064558628) (lf 16175145191) (lf 16175145191)) (lf 3293509)) (node (node (lf 1564833) (lf 105012487553032) (lf 1564833) (lf 1564833)) (node (lf 12396716473473078771728) (lf 122610311200848) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 140753663525096) (lf 1098979471933243440) (lf 140753663525096) (lf 140753663525096)) (lf 3408249))))) (node (node (node (node (node (lf 155653) (lf 3187075) (lf 155653) (lf 155653)) (node (lf 1826971) (lf 105012487651336) (lf 1826971) (lf 1826971)) (node (lf 63228026216531) (lf 1004423677276291154) (lf 63228026216531) (lf 63228026216531)) (node (lf 7986896947) (lf 990899676335603760) (lf 7986896947) (lf 7986896947))) (node (node (lf 5033385995) (lf 85772107743256) (lf 5033385995) (lf 5033385995)) (node (lf 96218744414351) (lf 81370236190740) (lf 96218744414351) (lf 96218744414351)) (node (lf 1761493) (lf 990866690986868744) (lf 1761493) (lf 1761493)) (lf 9298289549712696230074)) (node (node (lf 5570256915) (lf 131953610063926) (lf 5570256915) (lf 5570256915)) (node (lf 4362543129) (lf 1004396186532397094) (lf 4362543129) (lf 4362543129)) (node (lf 1827031) (lf 828743699055116308) (lf 1827031) (lf 1827031)) (lf 3285391)) (node (node (lf 10268876937) (lf 119860592590926) (lf 10268876937) (lf 10268876937)) (node (lf 1468229558850871302) (lf 1062954527366152242) (lf 1468229558850871302) (lf 1468229558850871302)) (node (lf 7315742763) (lf 1098979471933243428) (lf 7315742763) (lf 7315742763)) (lf 3260743))) (node (node (node (lf 4630585349) (lf 7084234350616960499728) (lf 4630585349) (lf 4630585349)) (node (lf 6509830161) (lf 1044909887320743944) (lf 6509830161) (lf 6509830161)) (node (lf 1089990970819895442) (lf 5460866824533992112136) (lf 1089990970819895442) (lf 1089990970819895442)) (node (lf 8389566549) (lf 129749620490288) (lf 8389566549) (lf 8389566549))) (node (node (lf 86321394720901) (lf 116558433779736) (lf 86321394720901) (lf 86321394720901)) (node (lf 7583703057) (lf 122605479264276) (lf 7583703057) (lf 7583703057)) (node (lf 138003542139091) (lf 1044912086343516172) (lf 138003542139091) (lf 138003542139091)) (lf 17249050845)) (node (node (lf 5704458261) (lf 1835104) (lf 5704458261) (lf 5704458261)) (node (lf 16845856947) (lf 105014769352746) (lf 16845856947) (lf 16845856947)) (node (lf 942187) (lf 8707664924895688933396) (lf 942187) (lf 942187)) (lf 3375385)) (node (node (lf 14698111123) (lf 131956428636256) (lf 14698111123) (lf 14698111123)) (node (lf 1908873) (lf 945863680263340100) (lf 1908873) (lf 1908873)) (node (lf 13429788193594314408036) (lf 1099008059235991588) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3342673))) (node (node (node (lf 1543577607) (lf 123154966773776) (lf 1543577607) (lf 1543577607)) (node (lf 100617059360903) (lf 122604942131212) (lf 100617059360903) (lf 100617059360903)) (node (lf 14295916741) (lf 74770012209160) (lf 14295916741) (lf 14295916741)) (node (lf 7986896983) (lf 8707908135768241799218) (lf 7986896983) (lf 7986896983))) (node (node (lf 13892722831) (lf 116558702215196) (lf 13892722831) (lf 13892722831)) (node (lf 7852204083) (lf 6375735332) (lf 7852204083) (lf 7852204083)) (node (lf 51133398294557) (lf 990868890009862156) (lf 51133398294557) (lf 51133398294557)) (lf 2105535)) (node (node (lf 3691192343) (lf 138554572243056) (lf 3691192343) (lf 3691192343)) (node (lf 532543) (lf 108858027065392) (lf 532543) (lf 532543)) (node (lf 7315693605) (lf 9002956945263654748180) (lf 7315693605) (lf 7315693605)) (lf 3375405)) (node (node (lf 10537361557) (lf 8855446078252865290324) (lf 10537361557) (lf 10537361557)) (node (lf 128656686538890) (lf 945864779774967878) (lf 128656686538890) (lf 128656686538890)) (node (lf 16175194319) (lf 93463857463338) (lf 16175194319) (lf 16175194319)) (lf 3408225))) (node (node (node (lf 1122313) (lf 131951059927056) (lf 1122313) (lf 1122313)) (node (lf 1053944579064422538) (lf 990868890211549196) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 134704470204565) (lf 801715503818473480) (lf 134704470204565) (lf 134704470204565)) (node (lf 1693423836420964408) (lf 8117513256112264724548) (lf 1693423836420964408) (lf 1693423836420964408))) (node (node (lf 44532435656713) (lf 8043735265026314502172) (lf 44532435656713) (lf 44532435656713)) (node (lf 135802102669479) (lf 14965932068) (lf 135802102669479) (lf 135802102669479)) (node (lf 139103322218709) (lf 81367081975828) (lf 139103322218709) (lf 139103322218709)) (lf 1056881)) (node (node (lf 31337759285257) (lf 8043735281518988918842) (lf 31337759285257) (lf 31337759285257)) (node (lf 1613893) (lf 129755190755376) (lf 1613893) (lf 1613893)) (node (lf 6912794663) (lf 111055640854564) (lf 6912794663) (lf 6912794663)) (lf 3375425)) (node (node (lf 270351) (lf 120959097626716) (lf 270351) (lf 270351)) (node (lf 999912930287337614) (lf 990902975072010314) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 62129454063665) (lf 1044932977064558640) (lf 62129454063665) (lf 62129454063665)) (lf 3391851)))) (node (node (node (node (lf 1161938600137375748) (lf 3416479) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 1564815) (lf 1004411577682149384) (lf 1564815) (lf 1564815)) (node (lf 12470404365078758055954) (lf 1062972121699680338) (lf 12470404365078758055954) (lf 12470404365078758055954)) (node (lf 16577896691) (lf 108857020432432) (lf 16577896691) (lf 16577896691))) (node (node (lf 11476770955) (lf 8855139800492854706200) (lf 11476770955) (lf 11476770955)) (node (lf 855780147877691534) (lf 860288693830090772) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1745049) (lf 9003001974662858768392) (lf 1745049) (lf 1745049)) (lf 68727329366109)) (node (node (lf 12013707411) (lf 1572928) (lf 12013707411) (lf 12013707411)) (node (lf 106115288719513) (lf 860288695038050342) (lf 106115288719513) (lf 106115288719513)) (node (lf 53332555735073) (lf 81369229557780) (lf 53332555735073) (lf 53332555735073)) (lf 3178761)) (node (node (lf 12416393353) (lf 117661971955796) (lf 12416393353) (lf 12416393353)) (node (lf 13893165191) (lf 1004411580903374904) (lf 13893165191) (lf 13893165191)) (node (lf 109412288176133265261412394) (lf 1062957271447273508) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 3195211))) (node (node (node (lf 2483200005) (lf 85771570872336) (lf 2483200005) (lf 2483200005)) (node (lf 12953329821) (lf 1098983321566609416) (lf 12953329821) (lf 12953329821)) (node (lf 64327672045651) (lf 6789032397843495747592) (lf 64327672045651) (lf 64327672045651)) (node (lf 8389566549) (lf 1098993765584617520) (lf 8389566549) (lf 8389566549))) (node (node (lf 85771571798154) (lf 131951596797976) (lf 85771571798154) (lf 85771571798154)) (node (lf 7717969971) (lf 1004423673115541524) (lf 7717969971) (lf 7717969971)) (node (lf 120410684874907) (lf 6789149493632830849036) (lf 120410684874907) (lf 120410684874907)) (lf 16980484317)) (node (node (lf 117108257235091) (lf 123159127523406) (lf 117108257235091) (lf 117108257235091)) (node (lf 138001260109979) (lf 1004411579963850794) (lf 138001260109979) (lf 138001260109979)) (node (lf 1990885) (lf 7748461254658811691028) (lf 1990885) (lf 1990885)) (lf 3522841)) (node (node (lf 1286173) (lf 8043735292514105196622) (lf 1286173) (lf 1286173)) (node (lf 50033081278475) (lf 1044942878508122180) (lf 50033081278475) (lf 50033081278475)) (node (lf 1135039063399416036) (lf 891803990382477350) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3277139))) (node (node (node (lf 4764852231) (lf 95667175669776) (lf 4764852231) (lf 4764852231)) (node (lf 126455515504774) (lf 1004403881369075724) (lf 126455515504774) (lf 126455515504774)) (node (lf 121510330785941) (lf 990866690986508296) (lf 121510330785941) (lf 121510330785941)) (node (lf 16577880247) (lf 7748515317645549535288) (lf 16577880247) (lf 16577880247))) (node (node (lf 13892706439) (lf 138548935098396) (lf 13892706439) (lf 13892706439)) (node (lf 3825508373) (lf 105015708942372) (lf 3825508373) (lf 3825508373)) (node (lf 68725987057693) (lf 8707664920497642422284) (lf 68725987057693) (lf 68725987057693)) (lf 2056383)) (node (node (lf 10268893331) (lf 117659421818926) (lf 10268893331) (lf 10268893331)) (node (lf 1581247) (lf 122609103093808) (lf 1581247) (lf 1581247)) (node (lf 15906709733) (lf 9003074038853966594068) (lf 15906709733) (lf 15906709733)) (lf 3408175)) (node (node (lf 88521223348365) (lf 9298140915524447191126) (lf 88521223348365) (lf 88521223348365)) (node (lf 44535523139655) (lf 1004423676470984774) (lf 44535523139655) (lf 44535523139655)) (node (lf 16040911055) (lf 8707664936990316838954) (lf 16040911055) (lf 16040911055)) (lf 3514795))) (node (node (node (lf 1188963496839159812) (lf 8265069165716397735952) (lf 1188963496839159812) (lf 1188963496839159812)) (node (lf 2885984269) (lf 1062926485121916940) (lf 2885984269) (lf 2885984269)) (node (lf 47834326425623) (lf 909801896485978120) (lf 47834326425623) (lf 47834326425623)) (node (lf 8389615675) (lf 8707908145663846449220) (lf 8389615675) (lf 8389615675))) (node (node (lf 88520417976457) (lf 1425454) (lf 88520417976457) (lf 88520417976457)) (node (lf 7010591510958326464662) (lf 120959097602084) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1008927827197329564) (lf 81369229459476) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 8657969217)) (node (node (lf 10330428900450345598984) (lf 119859653066816) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1459221260487139332) (lf 134155384815664) (lf 1459221260487139332) (lf 1459221260487139332)) (node (lf 16040911047) (lf 127550328537124) (lf 16040911047) (lf 16040911047)) (lf 3506497)) (node (node (lf 778267) (lf 129755190755423) (lf 778267) (lf 778267)) (node (lf 62128917192783) (lf 1044957722653294666) (lf 62128917192783) (lf 62128917192783)) (node (lf 132507192107241) (lf 891813885987192880) (lf 132507192107241) (lf 132507192107241)) (lf 3441009)))) (node (node (node (node (lf 1138823) (lf 3383707) (lf 1138823) (lf 1138823)) (node (lf 2214830105) (lf 105012487913480) (lf 2214830105) (lf 2214830105)) (node (lf 120410953392339) (lf 1062970465587028060) (lf 120410953392339) (lf 120410953392339)) (node (lf 16577880275) (lf 1098987168514752560) (lf 16577880275) (lf 16577880275))) (node (node (lf 11476885643) (lf 1245208) (lf 11476885643) (lf 11476885643)) (node (lf 4362477615) (lf 1004410478975811604) (lf 4362477615) (lf 4362477615)) (node (lf 51133398278219) (lf 8707529812508821061644) (lf 51133398278219) (lf 51133398278219)) (lf 14020102025498824900700)) (node (node (lf 12013756563) (lf 119859653066816) (lf 12013756563) (lf 12013756563)) (node (lf 12416630936) (lf 1004413778718703654) (lf 12416630936) (lf 12416630936)) (node (lf 106390194929471084095471648) (lf 1062930883168043028) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (lf 3326217)) (node (node (lf 6107144219) (lf 138552693194836) (lf 6107144219) (lf 6107144219)) (node (lf 15637995717) (lf 1062972119954849848) (lf 15637995717) (lf 15637995717)) (node (lf 15906726059) (lf 127550328799268) (lf 15906726059) (lf 15906726059)) (lf 3359055))) (node (node (node (lf 10000343173) (lf 100065222246416) (lf 10000343173) (lf 10000343173)) (node (lf 15100813465) (lf 666609717040283660) (lf 15100813465) (lf 15100813465)) (node (lf 64327135158293) (lf 6272559592575707807752) (lf 64327135158293) (lf 64327135158293)) (node (lf 138554908754148) (lf 1062977062656868400) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 3154255887) (lf 8265069170114444247064) (lf 3154255887) (lf 3154255887)) (node (lf 133602945163411) (lf 1062972117538930708) (lf 133602945163411) (lf 133602945163411)) (node (lf 9224371956933029675162) (lf 8707628891700623392780) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 1007735)) (node (node (lf 117108257235077) (lf 119860995244116) (lf 117108257235077) (lf 117108257235077)) (node (lf 16980074653) (lf 1004423674591936554) (lf 16980074653) (lf 16980074653)) (node (lf 133056612319460) (lf 8117450179329202356244) (lf 133056612319460) (lf 133056612319460)) (lf 3522845)) (node (node (lf 51129505521677) (lf 8043744299713359953998) (lf 51129505521677) (lf 51129505521677)) (node (lf 1486237360290619402) (lf 1062957271447494724) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 138554573168868) (lf 1062940778772693030) (lf 138554573168868) (lf 138554573168868)) (lf 3408215))) (node (node (node (lf 10134560903) (lf 105562780467216) (lf 10134560903) (lf 10134560903)) (node (lf 3959808043) (lf 891817738975625228) (lf 3959808043) (lf 3959808043)) (node (lf 16443482325) (lf 747672308155727880) (lf 16443482325) (lf 16443482325)) (node (lf 1112522164304265398) (lf 8707773031077955321912) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 9346855575561) (lf 113260167282716) (lf 9346855575561) (lf 9346855575561)) (node (lf 1387172460662915092) (lf 122608700391460) (lf 1387172460662915092) (lf 1387172460662915092)) (node (lf 12839492374438441861148) (lf 8707691942095406694412) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 1958111)) (node (node (lf 12282159251) (lf 117659958689846) (lf 12282159251) (lf 12282159251)) (node (lf 11806208975238511067168) (lf 115455096930352) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 15906676933) (lf 93463857414180) (lf 15906676933) (lf 15906676933)) (lf 3359031)) (node (node (lf 14832378013) (lf 12818571300) (lf 14832378013) (lf 14832378013)) (node (lf 61028197556295) (lf 1062958370959122502) (lf 61028197556295) (lf 61028197556295)) (node (lf 1974385) (lf 990885382684540970) (lf 1974385) (lf 1974385)) (lf 3260771))) (node (node (node (lf 10268844169) (lf 9298113855443775946768) (lf 10268844169) (lf 10268844169)) (node (lf 7315267621) (lf 105013292859412) (lf 7315267621) (lf 7315267621)) (node (lf 16577650899) (lf 1044909887320358920) (lf 16577650899) (lf 16577650899)) (node (lf 16980599019) (lf 9003002015344788996178) (lf 16980599019) (lf 16980599019))) (node (node (lf 87970662170764) (lf 119858445107246) (lf 87970662170764) (lf 87970662170764)) (node (lf 9076653868811560468630) (lf 127550328922148) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1135030266232471708) (lf 1062930883167944724) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 17249050817)) (node (node (lf 10268893333) (lf 8855365002464456196160) (lf 10268893333) (lf 10268893333)) (node (lf 15369543813) (lf 1004411580500721714) (lf 15369543813) (lf 15369543813)) (node (lf 15503777959) (lf 882803388063301668) (lf 15503777959) (lf 15503777959)) (lf 3195205)) (node (node (lf 1319067) (lf 860268901815189512) (lf 1319067) (lf 1319067)) (node (lf 1513271053890756686) (lf 115461539381328) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 132507124990184) (lf 990893079265738800) (lf 132507124990184) (lf 132507124990184)) (lf 3539313)))) (node (node (node (node (lf 1089541) (lf 3506559) (lf 1089541) (lf 1089541)) (node (lf 2214797329) (lf 990896930509520904) (lf 2214797329) (lf 2214797329)) (node (lf 120410953375891) (lf 1062977062656868447) (lf 120410953375891) (lf 120410953375891)) (node (lf 16309182643) (lf 1098989367538040880) (lf 16309182643) (lf 16309182643))) (node (node (lf 1140957195) (lf 102264782405656) (lf 1140957195) (lf 1140957195)) (node (lf 62126769446959) (lf 909832138022010900) (lf 62126769446959) (lf 62126769446959)) (node (lf 51133398212635) (lf 828739301008506892) (lf 51133398212635) (lf 51133398212635)) (lf 16980599005)) (node (node (lf 1220629) (lf 1687630) (lf 1220629) (lf 1220629)) (node (lf 11585104751532957909018) (lf 1044957720237375526) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1153045214564941984) (lf 7305712375291212873748) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3490065)) (node (node (lf 10537361547) (lf 138552827412566) (lf 10537361547) (lf 10537361547)) (node (lf 15637995657) (lf 1004411581708681284) (lf 15637995657) (lf 15637995657)) (node (lf 16846250155) (lf 1062970465587003428) (lf 16846250155) (lf 16846250155)) (lf 3211601))) (node (node (node (lf 13221666949) (lf 113259361976336) (lf 13221666949) (lf 13221666949)) (node (lf 8265006124671490523280) (lf 122604942032908) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 64327135043605) (lf 8117233999950018412552) (lf 64327135043605) (lf 64327135043605)) (node (lf 138554908639444) (lf 9002893911361545863218) (lf 138554908639444) (lf 138554908639444))) (node (node (lf 5301985295) (lf 95667980976156) (lf 5301985295) (lf 5301985295)) (node (lf 133053390676114) (lf 105014769303588) (lf 133053390676114) (lf 133053390676114)) (node (lf 53332555817045) (lf 882782497342357516) (lf 53332555817045) (lf 53332555817045)) (lf 2105595)) (node (node (lf 954846693886673028) (lf 123159664394326) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 138551351525532) (lf 1099000916034355242) (lf 138551351525532) (lf 138551351525532)) (node (lf 7047258181) (lf 1044916484390387732) (lf 7047258181) (lf 7047258181)) (lf 3522847)) (node (node (lf 10478164982626875817996) (lf 8043744303011894837332) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 129207314800843) (lf 909835982755938374) (lf 129207314800843) (lf 129207314800843)) (node (lf 7449960527) (lf 828755793683021866) (lf 7449960527) (lf 7449960527)) (lf 3244381))) (node (node (node (lf 13355835527) (lf 116557896908816) (lf 13355835527) (lf 13355835527)) (node (lf 102266259726474) (lf 1004413776973873164) (lf 102266259726474) (lf 102266259726474)) (node (lf 16443416725) (lf 7453232278088559411208) (lf 16443416725) (lf 16443416725)) (node (lf 1693423836555280488) (lf 1098979471933440056) (lf 1693423836555280488) (lf 1693423836555280488))) (node (node (lf 26939175837705) (lf 123155772080156) (lf 26939175837705) (lf 26939175837705)) (node (lf 101717107957927) (lf 111063492804644) (lf 101717107957927) (lf 101717107957927)) (node (lf 123709890977949) (lf 1062926485121794060) (lf 123709890977949) (lf 123709890977949)) (lf 1056893)) (node (node (lf 7896026202252887867526) (lf 8265096208204882935862) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 96718788228421268019740704) (lf 127556167467056) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 7986815079) (lf 97859890708516) (lf 7986815079) (lf 7986815079)) (lf 3359035)) (node (node (lf 14832345229) (lf 122608834625599) (lf 14832345229) (lf 14832345229)) (node (lf 100949364644899552838074382) (lf 111063492853834) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 62129722695761) (lf 9003074050948594499626) (lf 62129722695761) (lf 62129722695761)) (lf 3211625))) (node (node (node (lf 2885787659) (lf 8855446040869469945872) (lf 2885787659) (lf 2885787659)) (node (lf 1351139265060618252) (lf 1004393986301149204) (lf 1351139265060618252) (lf 1351139265060618252)) (node (lf 16577650839) (lf 9002812823478508863496) (lf 16577650839) (lf 16577650839)) (lf 16846315707)) (node (node (lf 3422724115) (lf 105565330604086) (lf 3422724115) (lf 3422724115)) (node (lf 466999) (lf 129757338239012) (lf 466999) (lf 466999)) (node (lf 778327) (lf 765693303735009300) (lf 778327) (lf 778327)) (lf 3162371)) (node (node (lf 88520954912905) (lf 8855446067257749012544) (lf 88520954912905) (lf 88520954912905)) (node (lf 47834057990151) (lf 105015306485810) (lf 47834057990151) (lf 47834057990151)) (node (lf 16175145189) (lf 891813885987192868) (lf 16175145189) (lf 16175145189)) (lf 3342661)) (node (node (lf 1826977) (lf 74773166325768) (lf 1826977) (lf 1826977)) (node (lf 1513271053890756624) (lf 127556167467088) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 1990771) (lf 891820483057057840) (lf 1990771) (lf 1990771)) (lf 3424633))))) (node (node (node (node (node (lf 90119) (lf 3219847) (lf 90119) (lf 90119)) (node (lf 1237135) (lf 1004403881100640264) (lf 1237135) (lf 1237135)) (node (lf 50033618214931) (lf 1044950569250971730) (lf 50033618214931) (lf 50033618214931)) (node (lf 8255332435) (lf 1044942872669356080) (lf 8255332435) (lf 8255332435))) (node (node (lf 5033517067) (lf 7600761203478323494936) (lf 5033517067) (lf 5033517067)) (node (lf 131403384971431) (lf 122605479002132) (lf 131403384971431) (lf 131403384971431)) (node (lf 1843415) (lf 1098953083654373384) (lf 1843415) (lf 1843415)) (lf 2072701)) (node (node (lf 5570453523) (lf 105565599039546) (lf 5570453523) (lf 5570453523)) (node (lf 532537) (lf 122606686961702) (lf 532537) (lf 532537)) (node (lf 1827023) (lf 882786895388868628) (lf 1827023) (lf 1827023)) (lf 3318163)) (node (node (lf 12416393365) (lf 123159127523406) (lf 12416393365) (lf 12416393365)) (node (lf 1468229559387742214) (lf 1062947375842844722) (lf 1468229559387742214) (lf 1468229559387742214)) (node (lf 7449960523) (lf 945863679390810148) (lf 7449960523) (lf 7449960523)) (lf 3293511))) (node (node (node (lf 1409392645) (lf 83572547584016) (lf 1409392645) (lf 1409392645)) (node (lf 6510092321) (lf 1044957718224109576) (lf 6510092321) (lf 6510092321)) (node (lf 1089990970954113170) (lf 630578717038575624) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 1024117) (lf 134148203872304) (lf 1024117) (lf 1024117))) (node (node (lf 702640716170477700) (lf 117657945423896) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 62126769446929) (lf 945837291984273428) (lf 62126769446929) (lf 62126769446929)) (node (lf 138003542139083) (lf 1062926485121433612) (lf 138003542139083) (lf 138003542139083)) (lf 139104664527069)) (node (node (lf 5704491029) (lf 1966192) (lf 5704491029) (lf 5704491029)) (node (lf 12550758555) (lf 860285396771553322) (lf 12550758555) (lf 12550758555)) (node (lf 1594336947366314084) (lf 9002812830075578630164) (lf 1594336947366314084) (lf 1594336947366314084)) (lf 3408153)) (node (node (lf 14698111115) (lf 138553498501216) (lf 14698111115) (lf 14698111115)) (node (lf 127556637982856) (lf 1004418178778546244) (lf 127556637982856) (lf 127556637982856)) (node (lf 139104396091627) (lf 765703199339659302) (lf 139104396091627) (lf 139104396091627)) (lf 3162451))) (node (node (node (lf 2617319431) (lf 131951059927056) (lf 2617319431) (lf 2617319431)) (node (lf 127005875364007) (lf 860285394758287372) (lf 127005875364007) (lf 127005875364007)) (node (lf 16443416787) (lf 801715503818375176) (lf 16443416787) (lf 16443416787)) (node (lf 7986798679) (lf 9003056040948131495986) (lf 7986798679) (lf 7986798679))) (node (node (lf 11745222795) (lf 117658213859356) (lf 11745222795) (lf 11745222795)) (node (lf 3422855189) (lf 14965669924) (lf 3422855189) (lf 3422855189)) (node (lf 68725718605853) (lf 1044912086343614476) (lf 68725718605853) (lf 68725718605853)) (lf 2056439)) (node (node (lf 5838675991) (lf 105564793733166) (lf 5838675991) (lf 5838675991)) (node (lf 516155) (lf 122608834625584) (lf 516155) (lf 516155)) (node (lf 7852564549) (lf 9003001981259928535060) (lf 7852564549) (lf 7852564549)) (lf 3440941)) (node (node (lf 10537361549) (lf 9298167936022699835476) (lf 10537361549) (lf 10537361549)) (node (lf 128657491845258) (lf 1004418178912763974) (lf 128657491845258) (lf 128657491845258)) (node (lf 16175194287) (lf 1044928579018031146) (lf 16175194287) (lf 16175194287)) (lf 3440993))) (node (node (node (lf 9739988966106397196292) (lf 7822347307946563190800) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 3288686629) (lf 1004423672578670604) (lf 3288686629) (lf 3288686629)) (node (lf 9003002017000365523092) (lf 828737101985349640) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2056315) (lf 9002956971651933814852) (lf 2056315) (lf 2056315))) (node (node (lf 44533509398537) (lf 8855392004271011168284) (lf 44533509398537) (lf 44533509398537)) (node (lf 135802102669463) (lf 115461539381284) (lf 135802102669463) (lf 135802102669463)) (node (lf 139103322218653) (lf 828743699055018004) (lf 139103322218653) (lf 139103322218653)) (lf 1056865)) (node (node (lf 10330320810210796666888) (lf 113262583201856) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 178127595274309) (lf 129749620613168) (lf 178127595274309) (lf 178127595274309)) (node (lf 16040927463) (lf 5369102372) (lf 16040927463) (lf 16040927463)) (lf 3408193)) (node (node (lf 778273) (lf 127558314950719) (lf 778273) (lf 778273)) (node (lf 1071978770998050958) (lf 1004423676739420234) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 111225898279995991999184944) (lf 1062947375842476080) (lf 111225898279995991999184944) (lf 111225898279995991999184944)) (lf 3195245)))) (node (node (node (node (lf 1106053) (lf 3441021) (lf 1106053) (lf 1106053)) (node (lf 1826959) (lf 909832137216704520) (lf 1826959) (lf 1826959)) (node (lf 12470512451469814947858) (lf 1099000918718709842) (lf 12470512451469814947858) (lf 12470512451469814947858)) (node (lf 16846332147) (lf 990900775847247920) (lf 16846332147) (lf 16846332147))) (node (node (lf 13624254603) (lf 95667712540696) (lf 13624254603) (lf 13624254603)) (node (lf 1071961176664260774) (lf 1004403881905946644) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1843353) (lf 9003074032256896827400) (lf 1843353) (lf 1843353)) (lf 14020102025499227619436)) (node (node (lf 14161191059) (lf 113262583201856) (lf 14161191059) (lf 14161191059)) (node (lf 105565532897432) (lf 1004403883113906214) (lf 105565532897432) (lf 105565532897432)) (node (lf 12987084341976450695248) (lf 945837291111579668) (lf 12987084341976450695248) (lf 12987084341976450695248)) (lf 3211529)) (node (node (lf 6789122479188201341064) (lf 119860995244116) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 127008023109831) (lf 1004413779926663224) (lf 127008023109831) (lf 127008023109831)) (node (lf 16040960235) (lf 1098986069003108388) (lf 16040960235) (lf 16040960235)) (lf 3244363))) (node (node (node (lf 4630683653) (lf 85771570872336) (lf 4630683653) (lf 4630683653)) (node (lf 15100813469) (lf 1098953083654496264) (lf 15100813469) (lf 15100813469)) (node (lf 51132995624981) (lf 8117197971152999383048) (lf 51132995624981) (lf 51132995624981)) (node (lf 139104664576213) (lf 1044956066809086000) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 85771370446980) (lf 138548666662936) (lf 85771370446980) (lf 85771370446980)) (node (lf 7718002739) (lf 1044916484390510612) (lf 7718002739) (lf 7718002739)) (node (lf 138003407855771) (lf 765688905688498188) (lf 138003407855771) (lf 138003407855771)) (lf 9445872513900345131228)) (node (node (lf 117108525670547) (lf 131955220676686) (lf 117108525670547) (lf 117108525670547)) (node (lf 9224227823600260169882) (lf 909820589593149482) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1925351) (lf 8117396136133673811988) (lf 1925351) (lf 1925351)) (lf 3391773)) (node (node (lf 51129237069845) (lf 8265096221399022469198) (lf 51129237069845) (lf 51129237069845)) (node (lf 58829174300683) (lf 1044942872669577284) (lf 58829174300683) (lf 58829174300683)) (node (lf 131957302051044) (lf 909818389160394790) (lf 131957302051044) (lf 131957302051044)) (lf 3391829))) (node (node (node (lf 4764917767) (lf 8855220860888101011472) (lf 4764917767) (lf 4764917767)) (node (lf 126456052375686) (lf 882810539720867852) (lf 126456052375686) (lf 126456052375686)) (node (lf 134704470319301) (lf 1044909887320260616) (lf 134704470319301) (lf 134704470319301)) (node (lf 16577781975) (lf 8117450199120411656248) (lf 16577781975) (lf 16577781975))) (node (node (lf 13892968591) (lf 7822203199355556839452) (lf 13892968591) (lf 13892968591)) (node (lf 7852204069) (lf 122607894986788) (lf 7852204069) (lf 7852204069)) (node (lf 68725718556701) (lf 7231952416195958210572) (lf 68725718556701) (lf 68725718556701)) (lf 2023663)) (node (node (lf 10268893319) (lf 8043735274921919152174) (lf 10268893319) (lf 10268893319)) (node (lf 1564859) (lf 12818448432) (lf 1564859) (lf 1564859)) (node (lf 16443580645) (lf 91262686642212) (lf 16443580645) (lf 16443580645)) (lf 3522863)) (node (node (lf 10805813397) (lf 8855446081551400173658) (lf 10805813397) (lf 10805813397)) (node (lf 61028331806795) (lf 1044943972181205062) (lf 61028331806795) (lf 61028331806795)) (node (lf 16040911023) (lf 8707691958588081111082) (lf 16040911023) (lf 16040911023)) (lf 3539297))) (node (node (node (lf 9731907719) (lf 8855364976076177129488) (lf 9731907719) (lf 9731907719)) (node (lf 7315218469) (lf 1062972117002059788) (lf 7315218469) (lf 7315218469)) (node (lf 12618104422856248672278) (lf 74772159791112) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 8255266907) (lf 9003074065242245660740) (lf 8255266907) (lf 8255266907))) (node (node (lf 720655664502898824) (lf 113261375242286) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 9076653869361651925158) (lf 120952655151140) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9298167940976811344028) (lf 945837291111481364) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 8657838145)) (node (node (lf 10330428900450345582600) (lf 123158187999296) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 1459221260487139332) (lf 860288695843356722) (lf 1459221260487139332) (lf 1459221260487139332)) (node (lf 16040911015) (lf 129749620228132) (lf 16040911015) (lf 16040911015)) (lf 3522881)) (node (node (lf 188431) (lf 860264503768612872) (lf 188431) (lf 188431)) (node (lf 53331750412305) (lf 1062960569982378058) (lf 53331750412305) (lf 53331750412305)) (node (lf 141303419347177) (lf 909828284765110320) (lf 141303419347177) (lf 141303419347177)) (lf 3457393)))) (node (node (node (node (lf 1204359) (lf 3408255) (lf 1204359) (lf 1204359)) (node (lf 2214830097) (lf 945860934235734024) (lf 2214830097) (lf 2214830097)) (node (lf 133605361361107) (lf 1062972122370768988) (lf 133605361361107) (lf 133605361361107)) (node (lf 16577880243) (lf 111056043720752) (lf 16577880243) (lf 16577880243))) (node (node (lf 13624369291) (lf 113259898847256) (lf 13624369291) (lf 13624369291)) (node (lf 3288719377) (lf 891817739512496148) (lf 3288719377) (lf 3288719377)) (node (lf 67626206978131) (lf 9002677717688710758412) (lf 67626206978131) (lf 67626206978131)) (lf 139105067245805)) (node (node (lf 14161240211) (lf 123158187999296) (lf 14161240211) (lf 14161240211)) (node (lf 105565532897432) (lf 122606687223846) (lf 105565532897432) (lf 105565532897432)) (node (lf 12987084341976450596896) (lf 1098959680723877908) (lf 12987084341976450596896) (lf 12987084341976450596896)) (lf 3244301)) (node (node (lf 6107127819) (lf 119861129461846) (lf 6107127819) (lf 6107127819)) (node (lf 13356277897) (lf 1098983324787834936) (lf 13356277897) (lf 13356277897)) (node (lf 16040943819) (lf 129749620490276) (lf 16040943819) (lf 16040943819)) (lf 3457359))) (node (node (node (lf 13221568645) (lf 102264245534736) (lf 13221568645) (lf 13221568645)) (node (lf 12953329809) (lf 1004384090159480844) (lf 12953329809) (lf 12953329809)) (node (lf 64327672045637) (lf 666607514862911496) (lf 64327672045637) (lf 64327672045637)) (node (lf 138554908754132) (lf 1099005860212703280) (lf 138554908754132) (lf 138554908754132))) (node (node (lf 5301739535) (lf 8043735262827291246616) (lf 5301739535) (lf 5301739535)) (node (lf 102266796662930) (lf 1099000914557960212) (lf 102266796662930) (lf 102266796662930)) (node (lf 9224371956933029609626) (lf 9002776796880513089548) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 1007711)) (node (node (lf 702645114753925252) (lf 123159530176596) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 16980123805) (lf 1044957720505810986) (lf 16980123805) (lf 16980123805)) (node (lf 1876069) (lf 9002893894868871446548) (lf 1876069) (lf 1876069)) (lf 3359007)) (node (node (lf 51129237020685) (lf 9298122896727891165262) (lf 51129237020685) (lf 51129237020685)) (node (lf 1486246156383641610) (lf 1062972120760156228) (lf 1486246156383641610) (lf 1486246156383641610)) (node (lf 1957999) (lf 1098969576328527910) (lf 1957999) (lf 1957999)) (lf 3424599))) (node (node (node (lf 11208302727) (lf 7822284257551779889168) (lf 11208302727) (lf 11208302727)) (node (lf 3154468875) (lf 891789698409218060) (lf 3154468875) (lf 3154468875)) (node (lf 14832803989) (lf 6789149491433807593480) (lf 14832803989) (lf 14832803989)) (node (lf 7986913385) (lf 990893079265935416) (lf 7986913385) (lf 7986913385))) (node (node (lf 44531361898509) (lf 116558702215196) (lf 44531361898509) (lf 44531361898509)) (node (lf 1499191) (lf 108864469516324) (lf 1499191) (lf 1499191)) (node (lf 12839492372788973043740) (lf 9002839847275296391180) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 1958079)) (node (node (lf 12282159239) (lf 119858981978166) (lf 12282159239) (lf 12282159239)) (node (lf 11806492703664705568816) (lf 122609640030256) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 16443547845) (lf 990885382684229668) (lf 16443547845) (lf 16443547845)) (lf 3424567)) (node (node (lf 10537312397) (lf 122606687084582) (lf 10537312397) (lf 10537312397)) (node (lf 43435743043599) (lf 1062972120894373958) (lf 43435743043599) (lf 43435743043599)) (node (lf 62129856946281) (lf 1062942977796210730) (lf 62129856946281) (lf 62129856946281)) (lf 3309923))) (node (node (node (lf 684626317392527492) (lf 8855401004873196158992) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 7315267597) (lf 81370236092436) (lf 7315267597) (lf 7315267597)) (node (lf 14430134423) (lf 1062924286098276360) (lf 14430134423) (lf 14430134423)) (node (lf 16980599003) (lf 9003074078436385194076) (lf 16980599003) (lf 16980599003))) (node (node (lf 87970662170760) (lf 123156980039726) (lf 87970662170760) (lf 87970662170760)) (node (lf 1515577) (lf 127558314950692) (lf 1515577) (lf 1515577)) (node (lf 1826911) (lf 1098959680723779604) (lf 1826911) (lf 1826911)) (lf 17248952545)) (node (node (lf 101715094462601) (lf 8855392024062220468288) (lf 101715094462601) (lf 101715094462601)) (node (lf 125358554259588) (lf 909832140035276850) (lf 125358554259588) (lf 125358554259588)) (node (lf 1908841) (lf 891810587452260388) (lf 1908841) (lf 1908841)) (lf 3227973)) (node (node (lf 1319063) (lf 666607518017028104) (lf 1319063) (lf 1319063)) (node (lf 1513262256791076880) (lf 122609640030288) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 140753663541484) (lf 1044936275599491120) (lf 140753663541484) (lf 140753663541484)) (lf 3252619)))) (node (node (node (node (lf 872488965) (lf 3539327) (lf 872488965) (lf 872488965)) (node (lf 4362346521) (lf 990866691188293640) (lf 4362346521) (lf 4362346521)) (node (lf 1089990970954121427) (lf 1062977070374420584) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 9224480056519836713138) (lf 115454224498736) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1946296333) (lf 105563317338136) (lf 1946296333) (lf 1946296333)) (node (lf 62125695688721) (lf 909808494965243924) (lf 62125695688721) (lf 62125695688721)) (node (lf 50033349713947) (lf 882782497342259212) (lf 50033349713947) (lf 50033349713947)) (lf 141304224719085)) (node (node (lf 5704425491) (lf 1736788) (lf 5704425491) (lf 5704425491)) (node (lf 11585104751532957843482) (lf 1062972118746890278) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 843877) (lf 801722102901522452) (lf 843877) (lf 843877)) (lf 3522833)) (node (node (lf 12550643867) (lf 123159932829786) (lf 12550643867) (lf 12550643867)) (node (lf 1908933) (lf 909834883244310596) (lf 1908933) (lf 1908933)) (node (lf 15772246187) (lf 1098999263142838308) (lf 15772246187) (lf 15772246187)) (lf 3244369))) (node (node (node (lf 882786900221427845) (lf 116557896908816) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 1368103) (lf 1004393985764278284) (lf 1368103) (lf 1368103)) (node (lf 12544308438262509879364) (lf 8707529810309797806088) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 2023543) (lf 9002902918560800620594) (lf 2023543) (lf 2023543))) (node (node (lf 9731956875) (lf 105563585773596) (lf 9731956875) (lf 9731956875)) (node (lf 1089973376620322962) (lf 122606955348004) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 68725987057755) (lf 891789696731316236) (lf 68725987057755) (lf 68725987057755)) (lf 2105591)) (node (node (lf 954848892909928580) (lf 131955757547606) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 16912957596) (lf 105015306240048) (lf 16912957596) (lf 16912957596)) (node (lf 7047258149) (lf 1062930883168305172) (lf 7047258149) (lf 7047258149)) (lf 3162407)) (node (node (lf 10478164980977407000588) (lf 8265123246295321624660) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 120410416439435) (lf 1004413780866187334) (lf 120410416439435) (lf 120410416439435)) (node (lf 7449731119) (lf 882798990016774186) (lf 7449731119) (lf 7449731119)) (lf 3277149))) (node (node (node (lf 11208417415) (lf 117657408552976) (lf 11208417415) (lf 11208417415)) (node (lf 128655344124075) (lf 122604942393356) (lf 128655344124075) (lf 128655344124075)) (node (lf 134705007206597) (lf 765686706665242632) (lf 134705007206597) (lf 134705007206597)) (node (lf 1693423836555280440) (lf 8117513249515194957880) (lf 1693423836555280440) (lf 1693423836555280440))) (node (node (lf 44531361882121) (lf 131951865233436) (lf 44531361882121) (lf 44531361882121)) (node (lf 101717107957911) (lf 111057050353700) (lf 101717107957911) (lf 101717107957911)) (node (lf 139103053766869) (lf 8707908114877520871436) (lf 139103053766869) (lf 139103053766869)) (lf 8658067569)) (node (node (lf 1253401) (lf 8855301948771138011194) (lf 1253401) (lf 1253401)) (node (lf 12953526433) (lf 127550328922160) (lf 12953526433) (lf 12953526433)) (node (lf 7047274567) (lf 101158828245028) (lf 7047274567) (lf 7047274567)) (lf 3391803)) (node (node (lf 8117288054694580748428) (lf 122609103093823) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 131405532717255) (lf 122609103142986) (lf 131405532717255) (lf 131405532717255)) (node (lf 62129722695729) (lf 828760191729549360) (lf 62129722695729) (lf 62129722695729)) (lf 3228009))) (node (node (node (lf 5033271307) (lf 9298239956233342550032) (lf 5033271307) (lf 5033271307)) (node (lf 1433647) (lf 860280997248581652) (lf 1433647) (lf 1433647)) (node (lf 135804116164759) (lf 7231952413996934955016) (lf 135804116164759) (lf 135804116164759)) (lf 16846250203)) (node (node (lf 5570207763) (lf 1490998) (lf 5570207763) (lf 5570207763)) (node (lf 35737953558553) (lf 134153237332004) (lf 35737953558553) (lf 35737953558553)) (node (lf 778319) (lf 8707628896098669903892) (lf 778319) (lf 778319)) (lf 3187075)) (node (node (lf 101715631349909) (lf 9298239982621621616704) (lf 101715631349909) (lf 101715631349909)) (node (lf 56630687883271) (lf 1004418177570586674) (lf 56630687883271) (lf 56630687883271)) (node (lf 131957033582820) (lf 909828284765110308) (lf 131957033582820) (lf 131957033582820)) (lf 3162439)) (node (node (lf 1269911) (lf 122604673597448) (lf 1269911) (lf 1269911)) (node (lf 1728595) (lf 127558314950736) (lf 1728595) (lf 1728595)) (node (lf 7852679251) (lf 909834881834975280) (lf 7852679251) (lf 7852679251)) (lf 3449251))))))
set_option maxRecDepth 524288 in
private def p27706 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x20543ea4709902a1c223d9c8150f651e5640a87948ebb20543ae4755902a1d523dfc7eb0f7d1ef63fb87bc8f3f1fdc3cf478f8fee1e3a38bc7f70e2d1e76403879c8fa320143e846fd900a1bf23d3c8050f4d1aee40d86ba9027207c35d47e5902e1aea3ecc81d0d751f5e40c86ba8fab204c35d458d8fca1632293c7d50a4d1f4e3e985268fa31f44293473d8fb2149a39dc7d70a4d07ce39d81f28e731cf40f947378e7207ca384c73703e50036384800c8e031c0400646fd8dfa00327c6c03d08c20dda18fc347063d11be27e846e88e313f423843dd89fe0f721edc4ff07b53e2e27c85128a1f13e4287451189f214427aac2271ea90506281814086c708ec1b14f11844a3c427c4c6ef1dc13e1e11b8f129e0b1874782431d868e0c72772c5031dc93ade1a98eb69d33138c74c428f86a60a3a1f5c50707d512c628184b087cb141c1f243e38a0e0f8a1f4c50707d10bbe1a882ee85e70d4417942f586a20bd2197c34f065d1206282848085e30d4417844b98a0612e225ac503096912ce28184b2896f140c25b451d8a0214723c5c3510f151e4601e87909f0b153c31a4f838b8e17e27c0c0f71eff016c1264f7d82d23dee3e387298ffe1ca2148c249049e15bc1484f79851a032c06180769eef07141084f75805e0db2645cc8b06d93dce24686369ee3153c2bf8f6f8a6218d27b6c7590f731f343dc47578ffe1d5a7b5c05b04213da62e385f29ecf01d40618f65846203da7b1c18706313d8622b813a9ebf15541bb4f5d8b4e16a429a4f5b8db60a2c1084f5980c615d41c84f578196031c00d4f5589f21bbc2894f5386a6030c75b4e65886a39927a8c6e709963d2c10d87cf03761cd63b887349b0f08c40c74cef99de361c674842f1b11145e27c85169e9f170c2e0853485db0d440a882ec9e9b1f1c3fec7ff0ff93d2e27c821b0996144a4bdc97712f210044bd4f498ad615fa73ac057006a01da735cd471cd610cc73a4f478d7e1b1c3574f418c3a3d027a2cab7181e10cc5dd4f439c16345c2198e2c9e8304642114f3f8de23b7479685349e7b07d40ff818e9e7707f4105818e9e73043c2124f379e5a3cc279ac01700ed3cce282850109213cc602b824e9e5f140c282841e9e5b15cc2b786da9e5708a40c74cf1821e108a677cf2b19de10ac6784f2b887210cc6cd4edd8de23b72389c7e10f821c4a70ace151c3a0f347134f298ad6092a793c59f0132098a792c6dd0c4e1a42149c35305253c8e1478f218b9e172c29a43638df60d8a78fc53d06d93c7678e8c6701be32ea78ec0e301ce30b278dc9a1135212fc4d2436f8a860dba3bdc7c10ef53c6622e8187027618dc19b83189e2f154c3548634991b1aac22a863699171df4391c7630e453226644843b085e322a644cc89086a323274ac5751d290f9e28080c507cd3c562dd834b053e02d41414f13818603d2371c6e306b13c4627c86eb07e61452787c54306d53c3606f88629e17141c28283909e1308e405840f98b46269a079c0f903f203ca783c0c501e115062a085490a8a39ba2a0cd8d0a82363a782c119084d0b661a482d89e0700941b580670e1f1c3c3ba4ee1868a3b82780c02506d53bfe02e80cf07213bf604783c29df70fcc1f6885a9df31d943a5c8150e953bde0fd820d01e13bd63e2872f901a1cba779c6750ce719cc29a4ef1846e02c606180f6815b02b400880b09ddf023c1e24eed869a0d8a775c54f0afd3ba611b80f700ba03141c84ea98a0e033c7544ee7811e0f1a772c67b082e12d2771c76d0f971f343e54ee1844e0d7276fc0391d46006a18ec67103320c72340c34f0d023b762e086da9db7187408c82ba9db3030c11b80ee9daf12544cb4ed58c1a18e2769c56500a20e1a387c8070e1d3b462e385f69d9f19e436d4ecd8de21aba765c6ff0ee53b2619382108fd31fdc3f44ec7838e08423c5c65302b60bc20bec78b100a1dca0b8c17d02e20842762c547005e10f41b74ec38bde17b436d4ec18c361a0c15e47218fd61c8275fc72b0f9a200275ec45d02753aee2e285f69d7307e40fb82930d9e0bca75bc5c70525050633b84b482770504009813a98633adc13a827318613ade613827718a13ad604680a69d6715ac758c2e31d5f017c1274ead8bf605fc09b45fb9d4608440b981368beb17d436085fa9d57167c04c83c49d47042c08482108e7f3a8c39f4ea98ba20f9a753c35305211d0e28383e68e171c2c3a147878f821e1a3bfc8050f151bfe37f877e9d4b1dfc751c8050fb51eb63c0878c82a7054c10847058e0a1eb23eec55f07091c0e38187dc8f031c0c3c04ea18b060eda3a0c8070e811e462ab846506ed0a361a9828c8e0f1c1c3c84e9f830e04da38dc8050e7d16d63f8871a8b6316d429585b09d3b055c0aa801a9d37053c0a6801a9d3319dc0d084b49d2f17dc2a685f89d2b018c127463d8eba2054404435b868a0d6a31bc63d0a5a18da749c30705fa23f244dc30706120bf444d4e91996a32bc13c8dc8996b09d4139826719693a3e64d8d6f04e23542746cda51ae209dc6544e8b84f209d46654e89821a3a1e30982ba9d0b10dc2158e609d073a0c6f385e51c893a0e2f185dd1bc93a0636286c31cff016c02f82109cfb00ec1bb4c25807204fa013c027184a007c0118c90984b009c61980291849009e0108027005a309a73dc22706b1) (q (ReplayFast.packedGroup 6 0xf401d839f04a20fa477b8531057e291c84684870539213606f83cd10b50a7636b86c506a60d342fc8963109a218c4328efb10aa0a745a7508d90be258e06e80df169d255653d908904121b4c2228481114e0d441048a7b21121b4c222848112aa05141a6896b043e0d3c4b1908b132e06641a9894d0dae08341a183e91306423416d47858e0a1e12846c75916ef13fc05e81f2953b2a7456e82c716ed291e5198a47058e28e2845c6cd0406111422984b4a1130d441a9857500c60942843c35106a60f041e1852f002a0942842c5931dcd420e00a80a8a103157c1c0507f89463b9a83ec557161941ee2ab845f1cf941e61a783510232187415f50778aa239f283ac34f06a64192839c34f06a63f72838c1d7067141be30982b8a0db0d441a68187062541ae2a78638a0d3076461250678d4e18da832c08d04b9418e2af8049070d3db62398cf09643155c22c8b0d806e0dda584c6a906752ae67b6847094f729ec5848351069a2ae41608311161929ee1a78351057240643098a7b16420b4c55c506186a20d4c72ec05704911f262dd87c8868f0d1c33687d48c371bb411182a70e39185e30d86168d2719b43494d2b9a5639741698d80a0bf1bdc82ec2390a39416e31786311e41149e3828526a0b31afc36785f2a0af19040a384708f2f089405b87970a2d4156023802500d61c3c1b450538c82051c373822102d21c9439587b3100211c433183790aee0e9a828c1a90d0612d2348c6e10d21413e05f80c10035403e11d900e9d031b047408292a09b0cc47ea4fe184aa3f82825c1470c8211ba824cedd0d291d6e28b82db0eb61f3a76fc08d1dbd3bd610d819509823bd47c541178606045a16dc303028a190c16d4ca5994a09e413b8d6c994b331c13a8ca4a08f411c65d82751939411e13c82771abd411666a82731b05337e6d08e3504e6337a07cc0f91349410e320903910021f2c3dc85172083078c237503f8b461a5281ec15b090140ee110816ca073190432f4117828a40da089c117022608426cec2771b3940de3738fd784423f5a81ac00f002a02ba819c34f033e08427f5c0cd0b8a3faa818c5d1019e0fa2817c26d158540560a59014a05b0c7c816835a9f37095433881991f360c7c816c75f0ecd40ae04690298b2a098277ccef90505409e1308091011a03d2812c6130c713c563388f14848b052c32481f30eb20b6209ac0cb048a0a4a096c12d026a006a811c033014d40860238242a0171744805501f8b3a098a80ec1e9063d1f2614f85e88e631cc40e0479787b21e5c3e4501b899208843485019821a0ada348cf8b1dba1a4280bcf570525402e06782929e2b095478a900b063d405632482d8a0273aa47938f22a023005c09b4f939f2606e2807c6fb0a3940361008742a0171d7c3a650098e521cda803c1870275401639a8690a007080425b4f23819e3c8a800c7030ee93ffe1178fde9ffb00ec7af4ffb806a014c00d4ff987120f8a7fbc183006a3fd602980769fe73b747c54ff1840203da7f7c7290ed20d721c6c38d07c93fb629585330c713fae1c683e88e3f02dc38f44e78de6139a7f4c5f7011a17041304fe38f661f0c28b4f7b8336067400d45b58a2e3dec0b740e986f20f6a05ac5bb016a1f0c3e4874b0b6a1fbc78a8fe301d13f9e32586da8c2f185c36d4fe58b7e0a0a7f1c2710bd11c1e383873a8a2b133437085149fc3064c336831e9fbf1bdc28e4fdd8b2a097a659c2731965054e28281529fb71be42fc4fd9826204ac00d4fd78a2e3dec0b64fd5851a0a4c2e582629fa7081c0c74fd186b23e440b64fcf9d3a0bca7e6c68309713f2e11880ee9f9305441784fc7994232cc1338cc29f8b0a6c05a871c9f8700e4054471d86b61c740744811818203da398c7310e5205a239ac73510213f0606280f69f7f05441794fbd80ea3d927ddc05704993ee61378da69f6f03141f485f91f6b0e7407b4fb38ad60932273c22f09ce14727d8c1a1096d3ebe10080f09f5b0e6c07b4fab83521a0c25b4fa9824606ea7d3c2191f3d3e967cd8fa38eda3e863e585169f3f1bb41ad471d8e3a1db27cec0c31d4d3e6e377835a9deb3bd40de4f9981863d6a7cbc08f015d3e5633b84b68feb1dbc3fa4f938e5e1c9a7c8c72b0ed93e3e3e587f29eb7171c7534f238ba23a9a78fc7050ef13b763f587c486c70d341b14eb98eda1f2c7aa40559bf236f41388cba80a7014c02a82109cf715342bf481f84663bb240ec1f30fb11c7e07485e90e3e1fd240dc5c507d1206600a8076902f17142fc48159ac2151c6b8480d8862341a405c5c7051d201e08c861d057920160078017027d1ffe3f586948fef0d4c7ad47f186a63c8a289c6e70a251f360128f1e8ceb19d476e46e3868a1b8a3e0c6f90bed1ec60fd8eb886bb0d141ae428386960a0a28ac4f90a290b6e1a482da86370d1c18d4771868a39ea1acc34506b10d5e1a2835686ab0d141aa43d989fe0f6239cc7710e711dbe3b8876e8eb71dc43ad474f8ee21d3a396c7710e591c7e3b8871e83e71f340f947998f9a1ec2399c7cd0e651d8e3e687988e3b1f3438e472b8f9a1caa006c76300191c663b187188e2b1d8c38a47a38f821e8a3f7c7f10fdd1e5e3f887968e931fc43a447538ffe1d4a3dbc7ff0f6d1636406858c8fd7203440547af901a1eba3afc80d0ebd1d4640687508fab) (ReplayFast.packedGroup 6 0xdc16989ff086a0dd400883ff189a06dc5ae8b4f16de0f1c74c88d696df31341ff8c49092a263c33b84b0969f31341ff8b4e96bb31341ff85b3169f16442c98c49169312c4598c495131d2c9e2ca85b2961316542d74a2995ce0dd401b83ff18a62c24644826d145216546314b09806e00ec584464f8c9e14d2584cc8718f203cc57fc0e310b92be62c983c495cf0e7c573843505a600dc6288c4f15f217746254af98bea264a579c2610a5e0932576c59f078d2b9e01b8c8f04f2314a03dc07b0df92b8e0c58add82f6084256bc1a109712b4619082bc959b01fc7504ac98abe01241c249f58abe27d23c2c4110f0a1f7255ec2dd049d2ae62b090208e831d043804aa385ba0aea54ec65320792a5e01c813f152300640574a8d9e3e0db2544c4a31e7129fe3fc86629467006405542db94660b6c53f8a8d151129ee01980ae820f041c53d4a8d86a20d341608311151929fe1638351069a0b341888b6e94f7182c2084a758b2616ca52ac29f048128e63b7880294670b6c5648a39069e0d3419d833903ae077453a8a3315f21aa452a4a338d9a1b142d08a330d5d29c622b900694ab0b2c57f4a33869e0d3483a833b157a1aa457c826b1585012e040804b0019288e355863692cb1254208470b869e0d3483846718e161df216dc2db0ce228e24a7c4f3091613c2338d079069e0d441a9834d056e406415c80190a66184c1328abd06762b9c5688a7508661b341a786d90d8a0d4c1a6833903ba3a6457684670d5e421456e849512ca09544a742db942e0b6c3388a1d14e119c650b82db05a628ca16dc2db0ce20b4c5114a4f802a02aa523c013145b00640544a23869e0d441668a2285b70d3c1a882b9150614cc16d826714fd28a635685b2944741bc5cb4a1d869e0d448374a17869e0d4480c42db869e0d4c16d4a15892a0ee2507c55f009215e403483f1070927d602489f4941717742bc4a098abe27ea502c0690e2615e24fdc5e50af127d61e6838493df0a547cd4949852e0a844a449d58abe15e2437c5f901ea1794071886e8f5b1eb41db49638c22108a0a5ca7b06a20d4c794814a92c3075c05749578e1e0db23c3c02506da1c3c034473b8f0e1cea4aac0250efa1c54181806a855b14bc2d9414b82960ab44aa853f0a7a2b424aacbad0a962bca156c14b055a29ea2d5c52f0b55254e29985aa92a3051c81c894d9d7e05a24a5c5d50af10b162c98eee855b0b14156484d8d5218da3bdc04900d51d660af83128e7b16ac1a1c5330c690b161a1873d15920b143388acc858b0d3c1a682c516122bfa39ec34f069a1cf43ac82c1161219c45cb475986862e241a7834d16111cf61a182c9059e2dbc338c351069a0c42156c2ad06a20d4c1a18ac9170a0924338852f069e0d4c00a826504de2c9a338c35106a6092a1a1c34f06a20d4c157c2b9056e14c400b8250855b0ab415742db811a0992157caf3183609d45ae42ad85b60d0c156906114110ab6156906114510ab61568031055e1bfc2ebc77306d50abe844835106a609241259061008200542978a0b141e0f141e587dc855b00c42eb8583055a0abc39d45d7a1120d441a9855b0abe094402b8a0a855f1dec1b542ad869e0d4415782ad12a10d0e16d906113f50b6e844834f069a0b6c56b8bd3058e09e454b907114a90b6e1a1873d15a2275457c82db0bae2b7216dc0250abe01242c1836b0ee61df43ba86ff0fa21c5416d45d7804a27542af8049068619c455e85850eb21f8439d85790c16182430286e50bae1f643dc836b0ee61df437f8715070e412c03547598ef63c0239ec73d17660d3c1a682c715220ce413c81d7149d1cf678080230abe01241a8834d0efa1dd438a870300d601a42bc815f05820a941898b408ce30d3c1a984698b3e026413242db8e061f741c3860b0c12181403585790b72412c37282818f721f620a5ca7b06a20d4c0a585290495052e1cf8a7b05020d441a983a1029612341bb89fb001e00f412889f50a6218e41698a2c82970a041d08a23142a1b5c362814b06ee00ec77b89ef140a17e42f280e310c9052e1408a7b21120e84505820d0dae0fa42228453211612142458a17143a421c507814b1dad0afe2c583b6853b004c1bb428194f6422436b820d06a20d4c1f48281210e422c1bb800f0022094429783c4850329ec844820d0dae0fa41cf829d08d20194366834f04060d441a9828106ee003c0088013003a00f401d82511dee14bc298855b04ca0afc2118a4709722a7403f82db009221345518bfd17ea2b8c5988b7d01fe003429f858b0c161cf216dcbc11786037c42e840110c10a061cf8a7b21120d442228453091a422c245867102962f245e184951152255c0a382db0c822ae20a5ca7b2112083436b83e906a20d340a5896d1152267c4c289570dd2087c16d83cd1f421d620a5ca7b2112083436b83e90502052a338cbdd17d2019436b820d0d8a07ec2fc80f71692192607385e510c90a061e6894c829713f41a7834306a20d4c1a68967130e25844a9894b1146088437381990ce219240a5830105b61d643aa875703e61d943eb828106b925365fc849517e90a7653d895500ca422436b820d06a60d341cf848d0912123c1f4837712d625344c1899900761b9c1138ef710be0a741f78fc492ab019453d9089069e1b5c106835106a625541bb800f0026))) (q (q (ReplayFast.packedGroup 6 0x219c7818075144d1e4e5ee80d91762150c6318bed0b0606cc61a8c37156229646048401030a289c0128f010ee61df43bf87150772001c035444f887a10c44578ab081b31e4c06c844f1867140428181dd09d9113e36a8bdd0b421b0c2f88bff089e302461a8c8908021e4c6318bed041e14040fe8507186626bc4e283cd07e22f4477c887098671b545ee85a10d8617c45ff844f181230d464484010f26318c5f681b3041e07f461983cd07da0fbc5e888731df30e5c0784c33841e07f428389b107e630cc4334c8998c62fb4281850707262f445ff89c3879a26124e0c5070a0626b428089bf0daa1b0c5ff85f1138103663c9844f181203646118bdd0b42318c5f686cb0d86140c60986af085a125434689c28f27113c60480d91846318c5f68bdd0b421b2c361850308a6304c35784950d1a268a227c4450a061414072c4211e5e14b414e40d981b230242278a5481b3155c3108c6317da06cc61a89e709ee11645868a270f222ac479d80ff00420bdc1c98bff17a211b4235804919121e4c38a806701ca03640068661010a1ff439b4c8997fe318c5f6839317a20f345ee858307662b3424a8a6b20f6304a156c52905592f7677085050a062f7461dcc091e0a296452a8c8897bb307c5ee8bc318252f765ee8c2318c62fb424a842d1df127061f689c097bb307c5ee8c3b18252f76280850317b930ee6318bed092a3be4217842b18762ac277cc503131d3b8624681b29d9f037c1e6886a9d431b2c5a4445188a22962645c5030a0e02642cf83c889df1aac27748b78c260af21ebc46d08d60f5c1ea881c915f2964604488785962ac20d9c50303661404443868709e206b4275842908ae114c221845515622ec46048c23005e151c44ec0ff191604a2443c501115606cc75088af09d2221410d85031152065444388b7183e12ec3558c2308ae144455887c30f8a1d7439782cb037a2e0c18e889d04e20c8459b4ea1986a141428188a9114a10046048f2f1e8229643088c8997062ac41658c22990f140c28383c3078200442958376916f1b5436185010be222dc45588bb87da22b245bc507114502ee05c80bb0df922ce3fe8662910f22bc35681b399122bdc7508ab1182600b40d981ad066a221c3548c1f058e15145c1861311120af460480fb085e04a43908779116522d677e8bec91673ccc22c836d1761221e7508887156106ce7508ab10366221e1698c2283673a84558802d190e0bdc6098c3513ce140427b85030a0e18843548c1f058e15145c18889181203fc21788b7116a2f44236845917620db43b9877d0e4604a40d981af110e22ec459837d0dce199437e8801017207ca443cea115620b1c5c188891812304c4438ee0916f140428188b6916b304c7508ab1058e2e0c4448c09085e3b3a444c5050a063c12443cc13110e3a8455882c717061aa460f8545005a30d428085050a063c1460480ff0802101445a8bd111123b3e22c85070a0a3d6458e8bb10736415451348b58a021414281850706fa0dec248845917620db43b987d10dfa160403c83c8910f14042838887098222d2750cea11d7a3b3a770c49517d93b3e7508af718462d845358039026e04341648b8296c32d8457b4ea1866e3a8275fc03d08b604f2750c319190d2d861398b60990f321c6118c49172532266098501191222ac647c4bf115d322628188a8916f22dc444c8b909822222643cb93190e2bdc16682c115622e0c0eb8613021a29ac15e832104da2cda643caf717260b3475e8ab098c7140c2838efd1d562f4c5358b3704e2307a627c0bd1fc931362828503132e12fc4ce4c49859e2bda623c5030a02076c2764c35986a1b5436185f8987b1bbc77080bd0b7e3be261dc791176130e62808505133130d62808505133230d4282850717fe0fb44c14c37887a10cc6118a5518111c5e38b8710986b14144cd45eb8dd60fcc7888f8f0bd530ce03a80f098371bb41ab4bfd8a6616ca5fcc10f084d1c7e38f8a6a97bb1a9c2754a598a0a140c4f94a558c223cba4f9c10f08411c7e5ee853d06d61dcc3d3871f146e27cc53982d3147928262bc8a5500d127ce28185070d523c5c64686370a6618443098a670852298c5258107092a0f0452e471f97ba14f41b587750e061404282877d0e2a2fe4248845d14e6196428385a117fa28244f9871f14b23d6451f8a5f0ac215e42f28a448e3f1dd4381877d0e2a1dcc37f855f141e2b24024857900d216e4152821d0e3d2ff628085050a7a0dac3ba87030efa1c545fc849108522ff44f98a098736296452f8a0914892ff628285070ef641545facbf514b12fe6282850702be06144f9877b00d629640238bf59eb228fa5f4c45717852f760188a3c97a7140c2838bc98b260f025e1c5010a061ab42754bc18dc21a525d9c4f9099218942898f4d0cbd2eb63788ece972f40042bc4b8983ea3eba01bc373006d2e160288240942b01fc50a4b7d96fa0b241658c3296fb30e41698c4695ff16545a74ae786423c9a514c32105ba0ada01bc037007a28a46208037007a2b9c57f8c3e96df103c004838695ff00dc01e827918652b9e01b803d06ea2bfc2168c3d16de2b9c61a4b6f807a00dc6198267186d2bfe01e8037007630dc0798aff18752d261ff84bb16912d3e190826295cf1ab45934a2995ce28a45a786ad086a2d763138994969f) (ReplayFast.packedGroup 6 0x3d7a2ebca59180a001436a86c30a0a140c60b8bfb0be217744d0899b0802264a1bfc5050a0e15842af8b1b1eb22f320d7c0050c8e20c43c881af06fd0eae20383ab0ee61bf43e8804106fa1762227c77f0bad0dfe578827904da305c1b48b34835f113c52a86cb116a14f401588e506d61ddc1bf8c0d0aa62bac13681af16651e4e2808503098a1e4a472c42b169122d652a86cb0a02140c5d384951692267c26489a30d522edc13c8ad4889f29545f18be7174210ac2278bf10a02140c4c78991097e1aa44ca437f8f1e0dfa457cae504e62d4a418ca550136083c0fe82050a062ab455081df1552125445788e508562a5483e89f9154a03c406f8830915f2a845568a55155212543658b490a02140c3c9c4cb133d191e22e86468d172a041348a868c8f29e41398a868c07125408345e184f229e22ecc55b1e162f322b1c6130a17043415e444f84f22b821bfc583142a09e457543698aa606be3548b26800b00145b08a6a800b00145ff404b8a06141c77e40078a06141c4c24005915e2ec4003879308ba2ac40178455182610a41b487730f4e1dfc2238c0901fe012c0028bed092a0f342088525076500164578bb1000e1e4c22e8ab1005e1154609842906d2012c3ba879d0ee61e9c3be8005116a051c2238c0901fe279c27b8c8b166e113c0d7852306fe0dec208800d0932020439c8221043a0fda0d7c44f115e2ec42819085183e150c6458b370b0a1b5436185f10f26001c2238c09116a1174558802f08aa304c2148369009611ac3bc87bf0ee600140a380ff0c42279c28084f70a0e26cc3e886070ac6142c26989b9042a06bc05d87388a1713dc285865c8ac7140c28383d10bb1113e4578bb10a06421460f854319162cdc2c286d50d8617c43c98007088e302445a845d156200bc22a8c1308520da4025846b0eea1e743bc87bf0ee61e9c07f89e709ee141c2b189b30fa2181c2f0850b089e204c2ecc5d91375178628084f70a0613444e7868b0bb2204a2b1c46b0a46158c1bd8411092e204c28585e107e9012e3be8773000a22d40a38793000e1154609844718122f44301849513662fb4323804b0f7611c2301cbd10ef21efc3b987a70efe1df400288b5028e22bc5d880070f261174558802f08aa304c2238c0901fe10a44f384f708221494303860308e21eec3dc804b17da0ecc1dc80bb079e02143ec87390a160854269404b8a0e14147ac8b1d000a22d40a388af1762001c3c9845d156200bc2238c0901fe279c27b8c8b166e0e6c0258a2702c6011c39c8083001926ce45a8793000e11546098447181222bc5d88503092a10145f68c8b210a2cdc60f85850a861f4245ac5030a0e26cc45a465d8cba1ff43eb49b3800e1e4c22a8c13088e302428285031dad22be3c98459000d1c5e38b8068910f037c1e681b310cd13ae35584ea90d31aa431dcbfd0c75216e354863a8f270014344c15f1e65113e1e8850b1025039602885650709001e0038bb1089e1cdc60980e5088a30245ff85030a0e3bf45f684950d1103960038bb1089e1cdc60980e518461b5436586c30a02141c5ff8ffd183e1abc2f8868d138e26cc1f689c88e6f114c61946898a06141c3448984889f001c5d883a1000e2ec42278bed190e289c2298c1314d6083c0fe820508b62ac40ef81b717fe03c406f882e889f113c0038bb117fe1a261e6839317a1113e5138a6b041e07f42838bff01e2037c42d40e5984614142818429089e2ac421a80e51811113e2148c23041e07f42288c09085a304c6198393074229ac5ff80f117a2289c06f81b3079a321c5f641b38a0a140c2838869080221aa003cc23000e10a42274007800e00c457b40079846001c1698af681b33d343314007956206cc00380d9182612546318bec8367308c28285030365001e61185050a06001c0d9cc091e0a2e0c2f5888681af1edc39b40079846151c1b687730f4e00140af85ff082203fc558800701ae304a06cc00502be035e22b8f32800f0014611854706da1de42ff87730f4e102c20880ff1562041407d800b028e1efc3be871902be279c27b800700ca00d4624813702d606b439284d709a61a241108fd70e12075c53580d70141001e2a3836d0ee61e9c2ff841101fe001420587791892189c3df836520a61342002cc6317da2f742c180d91762001c60987931812125421588af0366308c2ff8411001600141dc817d06dd06ce0d98af6915f160c3d587050f1e1de41dc800306dd06ce0d98ab101b22ec40038c130f2630242158c6317da12545ee858300620dbc3b9877f0f4e0ee4083808717062cdc309810d15a106ce06c8bb1000e304c3c98c090856318c5f6849517ba160c0d9802f01fe0dbc3b9877d0efe1e9c39183b9020e10440948087170617f40d68b3706420ce415c8af7061a0b345c947938a0a140c7828b830bd62ac41638af68bd7112452c40079dc2001a1d6c0591e15001e25d8bdd0b421b5436185050a062ffc2f887931382001c61d8bdd01b22ec40d98c35080e10141d68a270bd61dcc1b7802f030a2ac22f5cbdd01b22ec42a18c6317da160c3bf83b7079a2f4402c8f0b0ab61f421d6cbdd01b22ec42a18c6317da160c2828507004a3c043b9877f076e0f345e88f59163a011c37e40078f262f7406c8bb10a86318c5f681b30a02141c00383ad135e26c42ec85e30bd6)) (q (ReplayFast.packedGroup 6 0x2952003c00717a60a021c0c44b14a90a061c08281000e322c1388abe87ab2cb47ac8b04870b18ac4e4438195fa0a060038c8b050209e41368b3a85032f4c00341b588ae311a004c3cd01c9001e0da8009188e001a0dac00708ae00220d9c0351e6a04f20d8c561008e09020d7cbd71eb22c7a0b3c1db0a02140c23184ee829316541314107889a2962082c5610abe040655d8f5915b5038611386ef1d720d72004caa100122a941e68aa50136001436a820f0d8607f4283886f150d02f6280850308be13aa004ca9b00120e4c54a4009800e00245e180b98bc22ad2004c005153614f428385051eb229f4214839b13f2011c3c380df1549001e0d78007155a2a840048ab7155a02f405c8ab7155a2a5421b850307fe119c4c740b98a0a140c05c40bd8a0a140c24a80b995523c14014c0291515013628285070ac2157c53e8f59153500a61648a78801300140048aa9092a2a9404d820f03fa140c283839307422a6c4fc80f11d9d002603f85050a06111479784210a6214b407d8017161a3c2c4fc8a9b154a007c1e680490e021e045644007835e026c107850103fa140c2838029000e1144004845b07260e84078804d17ee2f1c50d83cd01be219c43684bd10d501360d78029000e0024026842d1802026c10781fd07260e845ed80f11462013e1e680df036501360d78029000e002422d8ea0801300145f9865b171e061c22d8f32800f00a40d780050bd617a429e802b000e00245f18bf3085617fc1b687730fa2002e28285070ac2157c58a8f59177d002601580050a7a17ac28284f70a0e01fc02689e1181e002c21b87cd00121dcc3be87750dfe1c6c3bf87150e321c0c1dc83b701c2126c0278bc71eb22c642b080471572090482a85790c8616ec0a286590bad013e2af804907aa02e41c3404d805610ac50a817d06d9002e002853d0bd6303c50d843707360db45e387730efe02f41db4007805206bc2f4802b000a14f42f5850109ee140c283800713c22f8c607807f0b0e162421b836d0ee6002c50d818507362f1c080804d009e2fdc1e68985130e228c24e850d0e12196c392816c820317ac1cd8bc70dfe2f8c3ee80bd879a2fda005c5eb001603745ab40b980d6195c32c82812095002e21b8009005614f41b6877d0e3203844f084f7014206c43c386570cb2011440e40098a7a010c06a8786800f14942908029035e17a401580050a7a141427b850708560db43b987a70292277c5f98167142602e4083840b0822002c0048105000e02f458a8f59074d038601581b501b6028205ec7730e3600ac55c82410c8e255405e82448173277c015853d08560db43ba87030ee61c6c37f85210a0a13dc283866f093202e45648bbf1eb22c540238ab9048241543c385790c8616ec0a2865901aa036c40e40b9893219bc4ef802b0a7a10ac1b687750f3a1dcc3be850109ee02e40808c39080e0e0405d807d01c10e062828507080e0e140068bbf008e3d6458a40e18b7a277c27b86570cb21f643f2876303e616341ec80e10bba0ff2080c7a70a4a040420781471322123445540b98b7a1264337802b0a7a10ac1b6877d0e321dcc3d386ff0cae19643ea87d90f861d8c05c83dd08d611b438340b983ca02e41c0851688d71d8c0f9850d07b1059e0d7814917e6277c01485e90056001429e842b06da1dcc3d386ff0a4a148427b8065030a1e44337849907362efc0b385bd0e0e101c235846d01761cb432c87d903e614345ef472d8a0213dc455865b0cb205ac39688128e0f14942908b6e870b101c1be86fc870300ac260870682cf0e6c5df818500ca277c28084f70a0e0e041c2846d009a2f7c4c388a30a1a40240b34791805614f4215836d0efa1c643b987a70a06141c208800b01f626140c280350a02140c5ef8137133e06b4383c3ef0141052601481af0bd200ac002853d08560db43b987a70efe1494290807f092a0ed42058411001205243838a3107362f6c1e68c008e0f1dd4381877d0e2a00ac29e85790c8e01ac372830912a1052629281af005217a4215802b000a14f41b687730f4e1254208840b029200243bf807f076a1c1c29e836d0efa1c5432d879102be061c0358a068f23196c2808503133e414c45447078a02140c03281850cae196c4cf88a9206e05ac1e687250f6611c235dc31505ba2aea2f4c5eb000a2e845dd8ba70a7617fc24a86bb0e2e1c1c2f48ad48e0f1c1c50a47178a0a141c2b0855f16223d645ce46bb9742140c283839b173a270c5d145e989ee27642c380050cae19642c486bb0fde160c290842d092a17fc29d807f0e2e1ea43d587030f1e1ef42bc83b50c4e09cc26883ed0bd11c5e2c384f70b121f643dc8495081610440a4847106f20e9a323c1b501b61c5c05045d7893a126c40e449f8a0a141c5918f5917b50eae282850317f100a601485eb180900a60d7802917ce001460c83ab08b62eac29d842906da1dcc37f837f13c6140428284f70a06141c32d8b91030e175c1cd8bfb179a0f344518983130a261c1c28147044205a424f804d2011175e28081af0052001460c83ab08b6026c2148bab0a760db43ba870306fe083c0fe8507144215e45fd80f11df63c321d5c02b08b62eaa014c3ab00522bc21d5cc1914b230142ff80050a762f9c03f85d70bb22eac21885050a06141c4c6898f13020eac1b645d9807a) (ReplayFast.packedGroup 6 0x27141f78872801b15dc006800708c628fc55d803900962c8c16482cf1616175c587404b84161b442368b0f05e60b04435400d8086013c0068b110a7a02f41b6877d0e2a012c0428abb059a2c3c06b877b14010216344804b80962c6c22a8b2305a62aea025c04f0086003458880bd0a7a0db43b987a70efe041458c810113ae140c283804b162a322c5e98efd160a2c7c1388a3e8097140427b85030a0e1254206899f082226142928607091a0ee4454808504421b9c1eb400d820a2c6400684531636010c58b811f162a322c0258b05147e2f4c1388b1e823f140c28383cd092a2612006c1051632040402780430a06141c08f8b2114022c5c0108c87162a0f3400689ad0a72125458f8bc316350036024800b0a0a140c28383cd135626b456484050f121e0400683b10fa5047e0828b190086002c591853b0bfe2c5c6438b15079a0e84500811f1592160439d411f8042010c0248105163217fc29d8101009e002c2818507159226b43c48781001a1f4c03c83b107922c52082c5050a063c14585811f14aa041208fc5050a063c145858447020b0b2c59141018a0a140c07f80fd16323c1458540bd80622aea026c05705ba2af429882b905ba1b64107804c809f013c05e81010852295421c8433191a3012080c42914aa2e9c2178c8d1755035e2808505031a124205ec0bd009e035c1698bba81af02f4027811d0a0a140c21e8f451e0a041205ec04f017a2b5421e8b02817b02f42148a5515d502f6027843315a9013e02180bd085214b47978557035e30cc1d0804e817b10a458684290086141428180d71cfa013c14e8420809f013c50d8435017a28c2027c11d004e10a46438365041e07f40808a3d15c22bac078804f15c9040602484bb001614fc092877b0e1a1c5437f87e315920e1c2bc86410dca0b4c166811f0cbe1bf44008799087e100c3e883af191a2fca06bc429020206bc10b842f15d6286c5fb80230092035c38686ff15920f346438be2842f06bc00585010a062bc46028a2117f614fc0118049042e1c3438a86ff0fc62b241c3857908020fb44cf42179442012406bc0d700d506be0d78c19086a30120d7c43b085e303a080c4290a0a140c7828a55020210ec0b0cb03020b0b1c5c5410195e230641648b808087010c040c5050a0e0402021c081093e05842bb8275020a0b2416982cf008617ac38041058a0a141c0d740818aee02040038463020a19ba0b0c5050a0e2d1c7ac8b06820b117423681050e01020604082c70085020616687010c26141428380811eb20582040c6131e2e020458f416196262d1c16e82b90642099c596410580720b0402181d7021a04fa06bc15f0fb10206589827904de19bc582808d0642098c15e852f002e3c2a026c321052101160eb8fc2801715dc2ad85610abe002c38383ad009a118c082808100860114164870108da127a040c5770ab615842af800b0e0e0eb4026846301021c043f7858d08ba127a040c3ad0e5901362b0855f00161c1c2ad8b13020a0b1c16680430e4a1c02022c2c10209002e2af85610aee20c4005849f008a001c231866f020a061c01c82c90086043432340458abe158400587e5093d010e28285070e3d002e418855f0ac21e4438b80250ec6157428f85230a0a13dc283846d009a035c2148455088e0db41bf87090ee603fc3d3840f0822125424c800b191601140b1816108e21eec39c80430dfa02041ea40458ac2157c06b84470e1211541bf8523085220c4236804d01fe1e4438b80250a3e0db43b987a708221264207877d0e2a1c8c3b1855d09ee011409440d78abe1584418846d009a1e4438b80250ec6157428f85230a02141427b8a5509221c240af843301fe0db43b9877d0f4e1c8c38a840f082204a40ca804580da01ac10b80450086035c23848318abe158410585050da2141c2bb87010fde127c4188463020a1174160858d1eb20bcc435ce89161520c62af856110621c023c8c55f0ac20e4c3c887010fde127c22c858d10630b34082458d8abe15842bb800708c619bc08282c10b1a2dd23f7c2cf02091e463c883930abe15843f2849f08b2155c31c861316ea0b1c08247e585a604123ecc5010a0a116424847918abe15842bb800708c619bc22d81d7200d1d8e282850713ba3d644eb472d96261c9602b8abc8e3f2dd47ac8b0a8e1314142838b191eb22f1a383c5050a0e28347ac8a008e0314142838b8d1eb22c3a337c5050a0e2fd22f5c463030e17aa32cc71b0e1917ae231810d0bd6195e01c864783ae04da2f5c463000e1c7c75f8a528bd314cc29685b28bc302345a741058a0a141c08245d7821a075c74f45bd811a09822c6c10d0b13075c612450d8e2a1e2224ec42b166111b60c3845d1e65118e0038005146e29e42368ab5093a118a277c2dd0571127629f849d152a00c41b587750e06154c2868a8104ce2a1a24ec4591ff9118e55b8463000e28dc2368ab5000a29e429f804d154a127454a855509de1f4c3818a870b0f14fc4fd450d8a7e01342ca894b0b5d13be2368ab50daa1b0c2c085f90b5d12762318503210a2a8429f804d00620dac3b987d10b02162c540808d04c60b241908a8a893700c41b5446d94f211ae13a8a8688c7141428185ff0c022aa47828a8a88bf115c27644518bbe2912225c2bb065d101e18283dd82d23e441ac4281888e)))) (q (q (q (ReplayFast.packedGroup 6 0x143e15182a510ad0bfe1358d52837b1cfc28786c116ea0bfc1b189d9074a2c442e881bd125e211c4a183ef16590bfe1d28b1f135a1c5c5bb87ef0186252c07a82310f620bfa5a4c6e916911cfe2878b750e7d208e18482fd10451cfe5c086c113b20d8c58885d10e7e0a94422883d07da2cb25c0c9ad163e26ec11887170fde1ec444d8b77a08e360a5bac50f0d822cdc77689d914012dbe152883e96c3211c41e884f87da211217dc90505f62262425c84f05460a9414c884a96a7243c1f68916969f00e45224b37962e249a598c8990616246217fc89912320bfc4824b1b85462cc238bcb1b0e2d2cce1af86d70daa2ccc03b8a3d00a5143e28783a5166d278e29585291f0e278c07a4b49843e3f425a3cd9119d60b2c6bb4a7d811629f258ac08f0155177e6c68277193d06f63e985df03792c4658882a5053220ca4d6cb1513592cf60198a44967701d418c4b379296249a599c6c90daa1b043cc8057061a01da596cd9704ee3282287cb2d0a1d2cc62d1897293c313344f04b2d8a5614a459685d3018a03dc11b8b1f963e0a8c14c88ea965b030c77880f704620c62591c1a9065d2c7e48c829511f11c3e031824c80db1c3c0364b1785462432558c5a31251294e02389648e2f35641348ca68a1f14ac2878b1714a6153c558886501ce1c5c58f8c52956336645588b1f8666189c4a247178e2e039c1c38b1e9563365c5838277070e3282535c0e710c9294e2878b110e7e294c53583750156286e0638a1a94d7294c58b850f16220d7c2948559074e3c646468ab114d5294e58b850f0e7e2c442e8835f0a521b2436a86c10d9e2c8c1ba8a4501561fdc00a8a52964715641d38f19191a3d64558c473090a33bc49c473f9562211a0d8c56103621cfc2bc4b1f98a22c761358c42963709dc1358c9896332df46294b178a1e26b2583cd9704d63552582c21f144d143e17b82a50532252c2a78551162a20cc2e8883d0a1e20845828b07108a20fc807862b024a288467b4b15854a0a8c41c49dd8d921b044ee43858c4e0e1251ec201147a0a32589c1a903420cfa588c847052e23e2587c323057925261108b0e909f252442c8295109d2c3e32181450dce2c3a4d6c9ad108d2c3e28b87c716171ca43ab87fd16151966010865894d7174436b86d507223bfc00a8a6a96170b640b482cb0cbd1d463a885e50bc635223a8cd3f0bbe34f2287c6e5091e12242468845108220fc1f6862b06ca410c40087fb0f961d44287842f05a92c1e582848b10892c16372822107da145c3e387530ffa2bdc41f84851082414c81c86270242212419b882c95ef049431582d495a31b74313865e95933acc1084ab18e2e328406e8c4a9517003c8414a558dae1b2436a86c1093e29541274a8183ae02b253ec1c7014d270e01c89c2939314ac29489c894d701847ea8ec9051929560078a4494a70b8c127494b837a178c4a54a458116071c057494b8bbe36520dec94b1b41064e0c981bc947f039c3c34a3d864e02547ea4a2d864e098a513c359116722cc3b449df843e277a4e3c9c7137528860ed813a943702341464a159efa145a509c33305792836321865e941715842bc4a09866e02b2503c22713bd280611680ac93f73a8c09b49bb9376279e10380ee93933bc44e449e3818a174a4f0cf551dc61cb24efc6ef1f461cb2389c71300d1277627286ae93b308dc77649d79dda074405649cf8242414a4e3c52b0a52271c4e4cfc10ba5271e2958953070e023419880ae9387075c51681368e63085439849c183ba02b24ddc52b0a521b5c5c480ef08da030c2e949b38c86198a4b2c02512c926c60d484b8935b0a8448c496580d225563878f0092a7030c146494b8bca365a472c2870ba522d6061822b01ed21be04680aa8cb3011c0d8865900d121b601980aa90d72e5c1b547ef8a5614a43f74831808e1dcc3be87750e361c543818a088fdf0a1c126801504c11f96143825e8337066c08d424589fa09122dac2210b6902d615280b48e3b088c38e4405885610123f1c53914151f6636e8bb28f2f0fbc3cb47d3994a337a3ddc6df207d1eae370901a8f33418479b4105885e04123c8c53d1ee91e261a78bac8ef700ac1b6477186962dda3b1c0cb1d01144e27c85128937152c24d473b8df23bb239cc4491ed9145610d85148e5b1bbc3b84725818a206a391c5031d3100360068b1c8e3f07d410080f48e2f038c0738c268e1300ec7cb4707923a0fbc49247019faa097236cc035030a04f2368c5670ad21b6a16cc64305b11a2626e8ffe8cdf02340448ea68c8f068425a45eb8d9e1b2430f8f4e8baf07fc0fb81de8b1b0174108455d84560304108455b8ac20902292c525058e0b4c72045259a820b2468f45238a460b241638d388a4734741698e3e8a3f147c72382d31a45147e16482c71a95127e796824f029e3daa24cc617057911b628380c5042110fe10f8168881b15d47794405892a180c26b84038f7a1eaa1ebcd3b1b260b4c73943d58b9214d21dcc2a31f4d0ebe3098632875b025c25483c6870f0234131437f8d821b2435741bd843606f21b2c6e720710a765f98c8b1679085e37382211fc6412a105c2d305962b2a0d7c5050a0613044cb411f8a0a2362082c0ff12c90406309863481af24ac49b80bd87da24e2042d0390f661fe2027c5531e2e1aa44a9404b9362) (ReplayFast.packedGroup 6 0x1a56074857d0d29304e6eb82671b2d1fee36e87fb0cc91a56074880917ba17d42d086c113b2417c2e3852b191a121c24582f70dba12ec51086270d2a203c3fe9039126630260928bbf0b7a211a5eecbdd11292ff60078015045602ba5facbf511ed2f765ee8bfc980b12147ac4bfd81d22ff45ffc29512192ff62e388ec97f70c2c3714bdd924a202436080e913b20bdc294857d17da16842aa87ab0e4e247c5ee80652076051c242892097f33a3413585bd1ab52f8e3138be297ef223c14a889297eb0a5448b40ef8b7a098404880ee97db15f42fa4be79f763e025eec3a7090a3ba23ecc26718c11c5e65a87168f5708843ec86250d6a1eaa5ebc4e31f611fee3fd86949757253432f4b338642097a506c6e70a2d14467be851082d70c24373816a90672834419829510712836150829711d527260918625177d24160ad82f4901320240744853908a0a5c47b48098b8e20ec14b88ec8e4723ec14b88488a2b142438343a9842a1b742668ff3178105be03a8baa81d32cdc074823302de01d44e4416f81d2123c39186c1166e03a44a1816f04663bb458885d1061a154c2d0852d0752251419982b9030e202429243a98d8208cc77686271622174418685b709f2145446583310dba241448586430751145631386dd05ee133428a8bc10f2e203c42987fd141903a6074872311592c6614c888e93770a944104515899a412428a4723937605bc59b8723166526ee3608b37163208dc4ec80e90a5614a45998333112a01d45d5830d1376174c52a838712a52cce2d8816e96332cdc58c8b7717ae05ba58ccb110ba203a459b816f0d820a945a3883d10420fb41198eed163221243ddc6270f752c66186854d0aa614b419982b9030e2c62473c121024a239a423ccf704e6325a074c16f0b622cdc074816f0e471ab480746598cb22852074c723162203a4493480990ca1e5e1f7898881d3174407443a98cda0d1c404416b8442145c3e2872f024228542da81e901ba06e2074c16b02be2cdc36080e904270c54776416b8e462c4459b87230ba205ac10981f5045a03a40dfc6c90b6e211c4a1892f1196027c37383ef02423bd428b879712821f141d484b70e5e12ec0df40e9966e08b4109872302de15542a685b716ee1b945a3883d02420c241f685170b6a1f1c3e180650e521e54074816882d71c8c59b816f0aaa15342a9852d02d6249a4f1cd5b04d232a20b5c6c11dda0bdc2e885b70dca278c5a3883d07da145c3e387c30e521e540b58525023a16d40b4806501d307bc07483a682d71b0477682f702be1b5c36a85b705ba0b7c51e821101660f6c1bc83a700ca2ccc0b5801302420af41988b76907b0a9441e4b47854a21124f1c221043a2112391cb37046e05bc29585290dae1b545a385d3018a27244f1806f00e20e6c1f2808f210a006c2d880af02261c8a5a3c16f166e16c411b83370a52272418d89e2963314942f2851f8a3e2d1c5ee8da28a4b14946cc8ced059635e2286c04920c6143403447b18f622c62393c6270dba1c9c39587eb10022f8e34786b50cbd2f7e5ef8c9d04ce32c25efc27304d2354a5eec2cb05a635ea5ebc3370b612f4e092862b177d277e18589de97a3051416c47fb8fd61fea3adc2210eb52f363758516978f088444f4b478a3e33ca291c523168d2f0e10a8f9302d12efe680826719ed2ede26d84b6976728f41084bb180620db2389c0490e2627525d6c6430606198a5d5c0c51ec92e9e1c485d29747045410847ff8ffe1d9a5d0c3ed022d2e4e0d481a308492e4622b8a20970b06b41a049c78dae1b54007801500b6017c053822d1d8d06f62b28b8482df05bc0de8b37046e278a3f7c115161d06f60de89268383028c0e381c0837b2cdc0de826704ea05bc14c88ed0a521fbc019831b148a028c0e047ef8d8208dc4ec80d30a561fbc4a989c7070e0c8400e803917222e4c61f82c718f52e4e295804700d21c3438d855b1702153c72282c71a912e4667d82c71b711fbe29487ef170629140078039157a33fc1638dcc971b0a8c5a94b7d815e29140468b8312a51ec65be8c41058e31f218dc6c1046e276401980af148a01d40468b831ef1078e58984b6838308dc36089d901862e0c82641bf837e07840e0416f837a0c6c3d8416b82de078c0b547b1962226b43608b8d17262e8413a8cb504e61fbc51e8b911dda33543d8823305f52e4614486d70daa0d7c108817b119622640908b9097432e342a7827504e61f4c2f28cdc973b07a40dd4b93971a26b4296852b0d820cc41168eed04ea32d4139826300320af466682c717233c6464a4b8f891618da5c6c275196a09cc5c6832119c20b246664b8d8a5a14ac13a8cb504e6098c670801905920af4666431b935a1b044eb831b03792e0e36486d50d821b3c75887f686372c444d6835f17162e0c5c6827504ce02b4310852b066e0cc44a28387121633fc33682c706361d7436e880990121a3a5c6cb830c422c444d6835f171614ac13a8267054a2e3405647bb899a145476e87ba971b0cdc1988849070e20dc36f8cff0cda0b1c347863d06352e0e58889ad06be2e2c2958b8297171b5c36a89c303ae3f0c0b980c7011608425c1c27504ce2e065c082d3058e37742f08e489703353467f82c9070e0c846924b77854a20b25bac3a70912208e7ac8eff05191cfe41182a505f5)) (q (ReplayFast.packedGroup 6 0x168a2daceed045a0cfa2d1c82d107e20dc29a866d06f61a4425f88428a230a5c198882c83d30f6c10e80e90d8214444ec82f7037e168c0d686c1067e276417b86e7044204843da8b9d097613047a7899503d2268a2d1c6c113b20bdc37382210f6a26a2288c297043a1444184829701d206fc373822102421ed45ce8875097613047a78c4110f51446373822110fe0c243da43db817623b21bec37d19c50ea67728417160d0df61358cf4837f1b9c0df43478b32097a10ec0bb03830a6447640bb8b8e02ec1ed8898817703a40e0821d017608e406185cf0dae1b2436a86c10d9e122c2438f0909ce03d428e8071015e136c79080190116286c21082111e620ba4355861e81770f6c05d83a8838308741ed81c10176171c1a385c701d214442e3837d0542087c3748873090e16d443b437d8b8e25c21a3c97d054221f210ec1c107b6171c2d1821d068e0c2c2438f09127e01941be43478b8e172c2e886c90b6e25fc36e897509fe08e4061848b12ee121c07a8b310c4a25e47778641207220043fc87b9068e412c4af83ff136225ea10ec5a30b8e0f6c184821d054221fc10f8bfb0ed21ff4314848b10e518a637486252072121c43b421d8b46122c2e383db038225fc2d18977043a121c4bc421d90b2087436e85b5828e1904184875a8b470f6c0e080bb0b8e27444be86dd0616087c1ac87690ece1fac07c87fd0dba2f8a288c949136513a64a6866287b7070458b43d99b4a099c1398b8119c107060e08894876309d41398c948753171c4d241c18382085a0f4c41720a107061d481e90b9e07020f4c3a90176173c49281e91e110ea605d85c7168e0d8c17b86e5054a0ea419b8331178220dc2d186270cda1a3c40787fd2072121c42043a986c60bdc37282a516ee085424388410c82051c3ad848b16dd0df60a38b4886373bbc25c40bb8176085e2e3892683df411c82241e986363e1a0d5c27504ce33fa05dc2a3017607bc44f40bb8a1217440f78b8d017609fc2e880d3054606ac0f78216837f2fb40f481be86f713844ee4217844228343e387fd0dd6243c47e889b1742051432c41ef817631240d5c8950356088437582a318fa14242e385d101d22e3450683090f8e1f143fe872f0fd607bc45f837b066a241c1be821712210df61108a0d0f861d743e387fd0ea60c24315812515ee197c50a82670d6a40721bdc2a312362c6c5f141ef844204842888a150996051c4888485122506ae05d85cf035607060e08f86837f048c7a841ab817631f42e881bf035606e61f6891c83571b0411b833313b20bdc11086eb0186171c2e585cf01d21b2450687c30f8a1e5439781b903de40dc50a8065024a3b6446283870c5e25245be89530d5e00440098b8309be06aa0f7c5d111861b5c36a85b703de050c0a383db0422231c1bc8a3d090a2a7414388c5027618445e941b98442048450a85b503d201940dc809b1db106fe36089d905ee03a42e385670ba230e419f82b3037e0fb42f18e831296230c49882c9075106fe11086eb141a1f1c3e287fd0fd606fc46685a317c506fe3dd892882d70c0c11086e706f6318a05dc0bb02d6171c44c85090b8e08844d685c70ba21b0477681f5045a06fa05dc9bb061202ea1bdc1450c862c2a10bc94909d105ae2e382f7017622642e885c705ee02ec497821716de121443286e7135a1e5c630816b127e1f1c46586410ffa0cdc32f86271781085e37389ad05aa04945e0833718a6232a05dc5c70dce31f42fe85d10b6e0a9441e89bb07da088450687c70f861edc3fe8795192e2dbc24288410c82051c10b86b108e240e481b8a1501fe1c341bd837d0c5200843d380bb0fa21bf420883b107b1325e1108a0d0f8a1cbc4d682d517820cdc5bb84cb0a210366506864101b132264dd889898fb03a47904c7b96ee232a5e0c945054a212216ac2210dc213247c587c50fd61f1c3a981250c5a2f0413a82d496df2dbc49c4c638ed21cb2353c6a70b65318611283ef0a2d1cd61d280f2837706ec39a8f2498a7132c5ce42ef85e20bbc0ab824c9897081c07b4c498d82311e18a89d89887081c07a4c4196263b9261fc6dd04361ed2274c6c90d8213a431786ae987700e409b4c398b1e16b260fc5990b792e7610a8f8b0f8e1f14394872f173a05a23dac4cd0c4e1ebe60f8f8a8a23088409081bb03d21442220d04b08821ebc3da45678ace15fa4a4c58f0b5d1736181894887ab17341ea4c37860a0f724eec4170c8d26ce82d89dc87bb087c1ee475b824a18ac5d543dd82420f7232cc75b0cb226ca61ac61d0a692fb611081231efa3d2a53fc7b314fd295636089d9061a08dc06185cf0dae1b5403a8ed914aa28f456e46b1844228343e387b70e5219040a38471206e05a41be802100d1199633286b10cc12c1e25881a70789202632086628fff23c414a89108d2b1ffc58340e98d2a03a42e28bed101130ce068821097db14a42be8bed00ea12242aa8f65074e03041c84c2380ea03ca5aec62b16b9307e3e387c50ffa1fac32f86b51e49304e0488260981323ec14a891a97f324ec510862b18111a5634a80e917da16a44944bdd897207fc24047ff84ea304a34ac69511291fee3ff87fa8d2b03a42be86948fff09d45fc46958ffe1a545ff47ff81d220245ee86950bea168482f84bb0b8e122c478862511d61b7410f87ff17f5) (ReplayFast.packedGroup 6 0x257e02b897c8f7b1ef43bb480d92be20347a141b98372249a506cdcb04da332a504ca091a2e10dc6834a09887610e470549e784723c1a2b7c56f04952776222837691cb15bc47249c99d1e09bc74841b98372249215fc087057d271e2aa894893772254185890c936734a469884311a5926c62a1853d1b4126a629f85450a9639b24bec56f0499205640a85490a96382a4bdc97b087a10cc730497b9ca210d47264979807211343b3495f92be3d0a4bacd0b1a22341c24e8d0e92bf10d421e8e02929b004c54843b782fa0eda477c29511dd24fe63b8c4504de317a49ace2504de3712498c08b015d240e2e48ee70eb523a614382aa80db3c04012806c8e8303fc3a048d38092011c6d647c78c3a1f1a466c5430a812326596827519ba09cc59648c79ace09e466148c59ada371c1378e34918736fc1378d608d23358c1378dc08433086434848bf861622aa450c74b189d1ad6260898e8d231ad434848598dd221641ae488b82261082441cd43086234d243fc6ed06b921f6663865b199520364068d0e90f73e8c7c44877844e1fd63778fa48bcf1bb42f387f51f3d086635a821f0432222a43ac5530201214e2b68ba68dc7214c371486589be1aba42cca390cc9214e51c8ad0908f334406e8c8090870fbc451483d900e2a72121c051048520962678fa8901f13747d847fb8bca178c73c47eb947240e23ecc48512d1036637380d88f8f04642124731860e0c2441243018c860c0439847c58c4e18ac43a47b583ea14723d7c18b04791eae77681f705e51e5e36486cf17b91e5636b86d50d9e0bd41088b0f0dae1b540888ba286b31ba41ac4767821e04e23b0c56d07211d6e06283e48ea71b9c374897c8e67190453f904a8e631ba4513472f8dd22c12391c309187d1ad6113821b0442220a132c59904c91ac60fb89e6875314a41d4469383ee312a348c8a1042a234a1eec14707b919b6086904e8ba72d4c4b84597821a30921d4c52b0ba5085e2a1896482ef1b5c36486d50d820ea2077c597078902ee36080bb01de085c33685c70b9e26b41198eed061a05dc79885b7051a031c43685c701d2252438b468f81160224108466d81de02ec41982330d82085c2e5c18d1dd9145628a883a87b34134056421781d2085c2e385cb0b5e02ec077821701d2171c2b389ad04661b04776866d02f616dc24685cf061a1a3c50d8b8b0b9617441ec833716ea00ec053468f938e093a336c0bb01de085c2e386c1135a08cc77680e9091a061c0bd8b6f0c5616dc38b8c39066e1aa4423812718f516de36b86d5050e0a245d945b5927e0a94420421781de2c4436486d70daa1b3c07480bb106616d43368ec30aee08cc2e085bd0d823bb4419848f10a61b9c17b8489091a061c10b83d90c820cdc33185b710021f2c7a5829791e20a5c41f466d8b8217d4330ca090b65196636b86d5068e304c76445b581de2c4405d883304661b0477685c10dae1b2436a86cf0cb23b0c2da465981de2c442fa80bb106608cc3608eed061a17042e185c501d2061c33084e5002e16cc19986a90cb1198636080bb01de20cc1198eed030e1234588830d0b8203a42d9837706661aa40098659856e14943d880e7107518f6007801101a118a608a8323056d16de45e8297105916d638b834704c20c9c0488adc842f210414b88f281df03bc151821701de0a5447640ef8176123c05d80ef0382295448645118fb23142077c0ef124d0aae2cc826081df02ec61182310b8e01d42e080ef0d921b5c36a86cf02de170c07b80c1091a14447618577121a122405d86c113b20c3417b82010d9216d449e8903126e190431586610ff21d5480a82a905560cbc48445b581761b044ec82f70b82061c2da833707b318dc5ae83d904d609d46ad45b58dce2484320866310021f2c4608f4b123d14462fa8ffd09cb0e9c244839087b7025410843a99e5a094205dc0bb11290c6e0fa8ff0843b165c77740bb8176087216ac10f026d07a661a8466837717042d940bb817606ec19b81e8817702ec0f4cbff07b506fe00c8138817706ec16a80bb0d8227640df82f70666417c272813b068e12ec35584db0d5a1c5c04d848703d204843988bbf028e18ac49941e9918a23241d488c683770f6c5ff81bb091606fa0ddc1bb0b820b5405d80e903d208dc0df905f204e2884646831b0a222f4c474431b8636417a288c6c113b2417c64684bb0b820bdc07486270b6617d42bb87fa83d302ec60485c105aa02ec07481e90472417c8138341063716cc0ee871683d30f6c14a896901762fd418487aa837707a424582d503d2417c11c80bb0b82409c5108c8d17f2417c64681ad0b82170c2e280e90d9227240dd831b126906ee10a8121037507a60f48b84863716cc19f8b13065e1c5c61a831a89cb139482f444183ee310a0c9c4cd1fc211043b082770e66064a220cfe10c7a1a4a1d4c62b024a100422041bf924a07a416a821d0d82276417b833701d2230437381bf02422e7425d84c1123e3d3c2e285c10d920ea449142d587b60a5c41d421d843a249a0f4c1e9124906ee33584c7032a06ea0f4c0bb043a0f6c0f489270b82170c16a8511067e03a449486c113b20bdc3d585c30b82088436485a3097612fc48f853513ba248a2d1c6270dce1eba288c33111810b5607486c90d8214442da82f704420a5c39182d50c4e))) (q (q (ReplayFast.packedGroup 6 0x14b41b58b7d0ee6038c3bf838316960b4c5aa8a8915090e0e27f84fb174d00061cb852d00020e0c2a686d90ee6134c3bf84d1145627f4580803116d6284450c84a3171a0b4c4fb44d18eea1e743b9877f0a5614dc27f84f9004a2bd42688b0107ee037c5128a3b15d241fc56f4a2581a61dcc3bf8b010a6e009457a852d0a5609bc1698a2514c229a451a4a25944a2a7c83f8aa6944b2894047808d165d29a65448a5a944b07647e149e994c228d439c8a568db314dc7808a2b13fa00c478744d38ef21efc2698a2b143e10dc5bb44d38ee61bfc296853709fe13f40128af509a610dc21e8c0315561ce45c58bca89a71de43df853709a22ddc5dc80e716b113462688b7d01ce2d9a1c1c537144a0e0c60884371772039c5af43838a6e009457a8c070a5a0e0c5c68aaf087a110c02c438389fe13ec27c84a317d63c043b987750efe1e7458083b507ee0fd460e807f01a6175453480ad09c616c2000c001072d016627d84fd09f226f424389be8003134c296853709fe13f4000804100b21b641b387730ef21bfc3bf87a70f7e0e0c5808bd316ee2f145de8bcb151227a25c6c44d1e711b6600080590082134c27f84fd086e10f42188b8d0ee61bfc1c18ad90db22f125c6c49b1e1e2bbc53b8ae9005606144bc8a3a800300044f48035030a01da544c44d151127a626984ff09f227a453b8ec50eea1e741fa85e315892dde27d84f9171927a626986790bc60b4c54244d3800214dc268803115ea126c3b9877f0dfe134c2a68c0b13d22ddc1698ab296ef27b427f84fb09ee00d4087801b00f20ed45f78097012605c403b49e989fe13f4020805907062f52269c4d109361dcc37f84ff09fa0b4c55784d3008201641c18bce89a714dc0188af5180e043c01a89e909361de43df87730efe13fc27d84f709f22ddc00d8c1100f20ed45f58097012610dc2698171035a0b525bbc52d09fe13ec01a844d021e3ce400d84a300f20ed45f54af588622f5a268cbd115e90006069852d09fe13f427c8bd9087a10c42688b7d07ee1e6c3ce86ff0eea3c3c000838315b229dc39c8ae889a3034c29b84ff09f213445bb836a97b3034c29b8bb897af0db478f8bd389f613f42ff840a89a300c42688bd18a9a2bea5dcc4ff09f20fdc28b836689a300c457a441385a62a4a0a7c5ff13b613ec27e8413081603ec07f8429152600e40ec801b015204e40a7818108d9100e27d84fd0bfe10b426884030815134627d84f90d1a10b42684bb7811e006a5d5c5e316852dae27d84fd086217fc5b5836e8db30b4c54c8449021e1b625c6c68d09a12dd60c2897896d73c7c2054a2f8112023c3a14397945e0e5a580c4ff09f6160c1d94397872e2dac6104a2f872e30843cd86ff17662f64580839317711e9603487150f490e5e1cb8a2f09fe13e45c687830f3e2dd41fb4b8d872e28bc5808bb909fe13f45c6439796022ee41cb83a318410e5e5d5879b0dfe2c045dc8bb3072e2f625d9c4ff09fa42025d5cb6b074a30825b5c4f909fe2daa5d3c07f07692e361ca8b8c96d70fd42f28b6a9747043c00d4b9d86162eaa5c6cbd9171701241c14b8388b617625c0c1d71f2d2df627f84f909362dde28b83f696032dac58084ff09f2126c33c87750f3a0a941fb467989fe13e433c4b7581ce2daa39ec5530e7911a61a384690e852bb604c8aec96a71bdc2e2851d03f20fa25a3c0e91d2d278e4f1827304ce32da598c0131465094673f825096372c6c16982c91a352cb6194901e963733a41658d748edb171c75b876d051d2c5e30b82b895932b2475b4b0f851e3a9c065824e96170054063824f1d6d2c1e30c86150db52c1632586db0c3212023f5c4370862366a3c2caf91d56031c753476d818e098a33cc49b0a2e0fd2307c5910b65181e69b82c71c79176e2b5824e8a2f1e7c3bb443f8c1e183436d435d84461ba43f5835c86b719e4197434584460a841ad40e18dde089c1ae87690ffa1904331876d0f96145c32f8147160a0c2c32086ef044e13e41a283ed0bca176c070835d0ed21d9439487b70faa10fc82b904b0c0e125c07f80490f092c1618586ef044e40dc81d85e51fdd1f763b4876d0f6e1f2c82b8c6113aa3a943ee487f854e21fa57bc6f70bf1197e0a386410dd20d743b487290f6e1ff421f904b086a197a568c6eb15a12b761c4903095a308941f985168ee30c2c7c444a18b7e0d2c27d87690eda1d943db87710faa12842374a098b8a1bc41158fb68f7b1be42e280c51d2e17dc53a874289af1ef426b45718ae21b6a4bbc13102560d4c7ab8211033a3f6243dc01b1eae015c1494873858e34c242bc151031d1d7e308841e8a1f1d7c150850e8ebf215c15188728a1f143c4bb474d94123814719843d1a211d2e21c8e028b5714a42d545bb87e2186a18fce051c5210cc68842838d921af42f94255844e21ea0f5c6c90d7a17da0f2c1510631078614a82550dda16ec0f0828303ca07ac81641e18e9a1d2c3af8765063e07847cf4a918a9a14bc2bf4287850e257a4bfc6eb0dc225fa53fccc704da371a4f7c22713dd272638b89c891cb166447249b18a9626c24bcc1d912f123362d088cc8ea71b943a94a558cee2eda51ec30317a11f962cc87e486f719ec1bd4a398cee2f5a387c5750e1d289e1d285f493933a3c4e48e9104da332250dc54d0b5d05b60b68f9106a9) (ReplayFast.packedGroup 6 0x26f2001c003003a01621d9c3d507c60fa4047814f819a006a036c5930a6900761cb806d08523ff42ec801d029e28d200ec06d08520e4c0008b0d09fe13e400e89fd15b2037c5d983f707071e7c3c1401d80da10a42ec8001161a0ddc00e839307060b4c1cb438389fa27dc54c80df0a1901b600084fd09f201b41bb848b090a26620a7c2d3147501b61b983b280b3000c000839700b230540a7806d0f521e045d984d4829f10a421d8377007a2aca036c39717a6302c22283b280b3000c00084531cfa2c3457d84a914da037c5154003872e14ec27d84fd00b2000c036802b029e2bd41b58bef18161dcc1c186ff182a2ecc2518bd508e6265a036c05900060e5c29d806d08622bd45e980250f5228ac3c08bb307362f52036ca6d13da14ec27b8c0b0706305422183b3087a2acc01c81d912f2057c0c2818102ea28ac34780a901a601b21d9c4f90cf228921c1c53b097610dc2ac8366829f00ac2278382800700041cb84ff09fa13e40a7800307ee0fd406985d50b5e25242c085330b260eec05683b3013e23547fc88d8877713ec27c84e71472267a1d9c53b09fe13ec52d83b30f1a1dfc3c0877309a5000e29d84ff09f61e6c3ce86ff0efe1dd45d9836b1e023b141b3801d000600ac21b8431076a0eec2d783e707f63e5c0478eef141202aa1fdca57073627c21f3ca5b17ca2f845088b75153d0eee299859317c22ef439c8a9e829f0e5c29d800109fe13ec27c85b30b62160429985930baa0fd43cd879d0dfe1dfc3ba8bb307663b141b38bbd153e10c439c8be080b32ed402c8a51168609cc56940598aee00041cb8059029e16bc2d986f10776205c27f84fb09f23bbc51c89b8877717542bb84ff09f202b406983fb0f361dfc7c1902b16560eec5cf8f970072104c56943bb89fe13ec043858b0775053e27f84fb09f216042c98595173e2cac04383bb0f1a1e043ce8bb317360f9c05680d3029d0f9e2688a3907cd134627f84fb09fa13e44e5838913710f9e27f84f90b6217541fa405980020e5c27f84fb09fa13442c0852f0b22163c2c98595173e2cac04383bb0f1a1e045d98b9b07ce139c407848b00b2121c31289cc87cf02b481a83e70af3121c1c844d189fe13ec27e85af0b66139c056905f090e136c4da90850b8a0f9a230c5af0b66171437886770db6100e325864e86eb14bc2d7400180020e5c201858709a22b1429b83750b0e13442bc85dd0f7e0b24169846103ba1c22230cb79153e077423085968af31b645ac45218bba13fc27c83f50f3a1e8c3f387e10af2189c29085a48f7f13fc27c8b0107ea1e863ce878c8db3177427f84f90d1a0fd43ce87a30fce1f842d285210fc513462ee84ff09f20e8413a89fd01ce13441fd458786ea15542958afb16ce0b241338b870bc22ce22a8c0170271138e086813c895313f41d0839314562f54011850c86eb15541ba85dd0bca2d9a1bac3750aaa13fc27c83f50f361bfc5d984a909ab0e4c5ea44a989fe13e41fa879b0dfe2ecc3d087bf035a12a426a84e28953154413c84a88aa328ec16981db1469135627d84f904f2135453244e389f613e457d8aef09ab1a3426a43758aaa13fc27c837515f617741fa84d18f361bfc5d984a987262b621bac4a906e20dd41698a35059204fc0868a4889531554139827916cd100e00085510aaa30742fa8b5f09f2178c27e899b090e26920a7c4d107f500062018001072e12a43568ad309fe13e42718b9f0b6217541fa879b0f4e1fac295808f210a41fc0a78eee89c72b4c2a684e3175d12a62018001072e13fc27c8bb50b0e12a43cd8bab07e912a6295877f0f4e2c045cf808f20fe3bbc1e3814f974a12a40a74587800229440008bb504f22b4a201c00108062ebc2a68bb515a609d45a144038002100c1cb440b80722e02201cba909fe13ec27e84f908062e942ff842d08161ea43ce83f509a317945a144038a5a2ea42018bb515a613442c386d90fd729441398b428db313e48428a25082a19e624389908b0f2b4c5cf84e3968613fc27d84f90bca0fd43cd87a30efe1f841d985210b0d13462968ba915a610ec54987391736157c5d986ff0fb6161c5a1440389fe13e42ee840307ea2e943cd87a10dfe1efc5d98b77173610ec39c8a9280030e5c00084d109c515663b987750dfe1e745d98559182a302c5ea843708e628922acc4ff09f217741fa44e38a6e15643b986ff1766138a2acc49b06ce10dc57744e389c62b6433c85e51689138e29b8a4309c61b643f5855915d11b66018867915ea17945aa44e387fe14dc29684ff09f2138c2398f010eea1e741fb80d313d21b64598842293d328ec16989e8944b13f45124a438a6e13fc27c802b15ea0dac3ba879d07ee037c07184e316a9289636c898c89c711cc36c84e28e0b122c4e546d989fa13e4245899889c711cc27e839b131a10dc50f44d180020e5c296853709a2138c0158af506d61dcc37f877f17660e0c5748ad915be128c2398443083d138e1cb853709c610c42accbd30e0a1de41b344e3872e00042688a3b0a5a14ac29b84ff09f62ba483f8adf0886138c56c8bb30f061bfc3c78773076a000c1b544e389fa1ce42398a77087a2632269cbb31d8a0d9c21889e889a300042bb83970ab213445be867901a617542f285b109a602b452144d389f613e427184e7133d134629b803115ea)) (q (ReplayFast.packedGroup 6 0x24a2451c68f1865223e447829f104122364d6887f817619fa35cc5c70d7120f6150890c90531afc77648259e4214d42ca8ea6902f239c093888c90133dec115821101ea028c74e47eb8b1e16547ce43438a560d0a3f3cb2d06c21b6a3eec92f07de250a153c82111260a9c44c47bf8c2210923dac9a91362363429c8d8a8f53360413a8e5a8f3f19bc811479b924a225448e88ff1742249a3cbc02b06d51e360c18a208f031afc17a477b85263adc3b0c0e918711ac62ca86b08eab00bc1b5472b818a02fc1e2472980561c1629e856110d51b662fa80bb0b661ae637885f88d6f19bc057406d8c2201b2359c6bf0d9e17e2358c14904be0244149468d8b8a1d8233fc0c3052505a606281688cf715ac32546798b2a0e1a32fc6f11ed1192e0a88eae8c5b194c48246079bd20b1c68b44038806363a2f8c23310ad129e2cd84a7078d173e1278f2900b63a9a2e5c83d0f1511a612e80c908d116ee11985ca8b2f14147f34587885204ec3a6441986321e2a0d2c1a5083212ca2b3c55706ed04f6751813d027e05d47bb45598856152c3bd4521806a2e8a286c8ab1176228a27fc0b70b7513f6326844e89f70b2c6b844e98b5639ea26ec6f913b1134e12e825f0032134a26cc0c312a63a9c10885cf1d5d0f6e12e809107b502d63758ad107e602d2252c4a5083d13564bd89b289a714bc29982bd05dd13465ae84ad93c6332c254cdcb04da35c2241c80d123d113e18c82f2883b1b3c4af82f28837164c1e34415843e197a201cb1b0c0d0f7e297852b0afd0ede1e683b686cb0d4c37b85c70db5088e10f82231051079e3b487fd0f6e1ca4185822703ce1b9c82b814710120d9481d853b00921f721cbc8d7132a13344c8436995e20e5c201836907be100e59a826716b50ede1db849a87bf30641698aad16b609cc533808d007225821cbcc1704ea2d6a16cc2d91a4e10c469042d9887a10cc72141f19132048446541ed8df217ca0f3cad11dc621fa091c3530b9e1b6a00ecf4f0bf1000627f8001003a13ec16c84fd090e26d2000c2d909160b64000812309ce18da091c3df05b2403c00e80010c421ae427f81e703e21acc0f686f30a3a08d446a88a31302048c4b341ed85b2007400086210d6e13fc0f681e70d6613f41cb43df85b2007400086210d6e13fc0f681e70d6613f426c84dd09b60e5e243848f136e238c4d583df1161069e0d3839687c300cc5db438f8d5216ca16cc01d09fe13e44c3401d89f2249400e86f3171e000200ec4830836000400e84550805007627d848309f2007420e841b090a26fa00ec41d05b20074239838e85b3107416c820107c2113c363847509690b6620e82d90d920e241f442d98906106c27c8991083a13dc20a84b503fe080c16c86db08f20fa21dec3b30a6a0ef425b4483890e1076512841b883a106c24184e70952120c00086ab083a106c28e8235201e07c435984fd12d630dc45344a989fa2362230c4610c65120e2148637000111862a9854f0be1113e106820709ee1b6c1c4848109560f8a20ec487083713e449243df899e4014412412382462e72036c55300d90e5e0d2801a871f0f8c1f286c92005007625884b30d924032001c1a91f9900061cb862b003a000c0008a2509fe13ec27c8485135e26fc1c4838f0f2e106c1ea401d890e0e5c00e848b090e000c1cb84fd07be104e37984db0f6a29521c7c3e30e8611cc1c7820109720ece33d867f0a6905a62e287428007104c243841302d2000c1cb84f90766304420e8baf086e113a20ec16900060ecc6088001072e13e420e8c07088a26441bb843b007a2aba20ec4f902d2000c1d98c1108260e5c216844e87670e7c000841309f205a41cb846107661074241444f890a264220ec4ff09f2261c27d899f077e104c0b48001072e13dc239841d095a105420d899107aa113c21b83e91556279453281f9018a3c347fd8a1e876713fc27c898709f6267c2548473083a105420d89910766113c21b8039155512a627c8483890a26442188437180511861cb8169082613fc27c898709f6267c1de8ba908c22ed434689a70cee1abc3788bab134911864ed84ff09f2261c27d899f000213dc230441389fa13e44cc8169201e000c1cb84fd091e25ac51288a70616104c21d844f073e3042227c43d08762ea2209c6b903ce07c435984e887f703141f4416982d20e5c27e84f907f618ac20984d91279104e27e893287f705a41cb801d8c5600721efc98d0c5a26720b4c39702d213ec27c8485090e18ac4df43bb812e0f1a16cc6cf07be12020b4c487090a0fec1cb800100060eec0b484a3080610f42188aa7180e113c53082d909060e241d28412890713e478683a51431113e0ec84891ec1100e27c899087cf077427a41bf802206fa0b4c39707ce100c1cb80010006128c0b484830776113a241cf8d073e301c21a8aae889f0e240018001175e0b6424082070ace0fa2209c6b10901100e1dd8001072e0f9c25183891036081c201848082d3128c243848502d10b662b4864b0a6905a627f84f9135e000c1cb81e703e21acc244838911722a744ae8bad060620043fc872b0eaa05a416582d887770eec1de83fb87ce0e5a1fac6f10bed0f9e27f84f9130e120c26d89810c4a262a1ddc48709f613e44cf400380060e5c29d852080b300ec04780a8803b13ec27e84f90e0a) (ReplayFast.packedGroup 6 0x1c377811f189a051c281850701f2262c24b897281f3088425f840712d9001e2d8811d0a02141c4c3896f01f222ac2dc82a3043e179c0eb8577000e29ba097c5010a060a044cf89a70986264205ec105025e02e4099820b06b2141c1d58993017a13344b443ab8a06141c25e89a1130a25b415183ed10ed04be08280b908d6117425d80b9020a11ac22d812f08521a1c36586c30a06141c3578bc9153e075c19a83ab057a12545758acb15aa10145704495892a0b246078bbb0c062fca24aca4b16fe2dec5b98559092a135a235c0b904160d6408e85050a06141c23584bd13422614454896d092f0fb411087f488d7264c4c688a512d21bac0a38221080d0d6608e8501134a25bc1ac84518a0222ac10f85051332051c376840686b314041518503133e14144cc813314b2272c4c8420b8a02082c4d28507130e16e405c811d066e16c407c89a713d61b7c0eb8a6f000e15dc2808503133e19ac282899909ee1904313865c8417140c28383590416261425f833713150d662808503066e3c6a105c6eb07da082a140c281099212f44d14281932a12fc4c7420b81721b0c0fe8eed05ee140c19b8c4d023a08140c3811e840b051c4db411f991e22a2082c0b9023a140428188d50d6a237446f8793020a123444241058a022374375811f028e26dc0db84cd11a102e625d81fd040a04140ef80b9118106de36181fd137102e625d820503fa04140ef81b70a0602e435a84c10242123445441b7897608140fe810503be082c05c85010a06141c4cf88dd036e0a045e486a914ba29cc24a8a6311120b2c5254281817212ec10281fd020a077c28088dd036e23544d285b904161b2c36186af14de1b94140845100090a062828501133212ec10281fd03be1ad4320862113a6140c4cf84f70aee111c32e849714c5082e280850302c305844d3899f098e23720b0c35911c212fc46d40b9820a28dc23180b90a9a16bc2ca868a820b05840828a7908d62ad20b0c20b050222240b044cd854621da1acc4c1099a268a105c20b0a06141c77e810517e22b8428185071dfa09d45a6420b820a082c24a85031245082e6068aeb04ea2d5a082c5030a0e3bf4282804f00523c140828ffd041612741ac8bf305a62b8224ecc0f05a62baa1acc495085e263a105c50315422aa424e8a94805305840148ab682c3082c0b041058b6212ec0278aa7066e140c2838efd0a02119c2aa839f091a16bc0028463153214342c0800b1512174c3a9821f060e0d643b487fd15560b4c3118ae115d6149c0824aab8a0a140c5f98c0f20723b5a553c6b5009e12ec4a685030a0a2a7c2138467074202b410781fd01ed1e4e1f688df0982268235ac5030f26132e55384cb0d692a9e46d84bd11ad2a7e299852d0b5d2a66549846291ab14042818507130a261c26088d4952730041698ae4951b15542d74043808e01240214a898a7614fc58147938a0223742808793132106be0d7811e950b03147da83e894ef136c82e49c587de0fc44e24a6d80663fd2534cbe717fa0932533c34d0df22c1a532c2f709ba226a530c1d11d69195e0868656881f03fc219840e94b7153c08041e583ca0bd252bc2d31a3129566f08e270592359a528cc9b19720b24665416d828a05b2524cdfb1abe290e1648dde937f345c68182c919c9216e2a9885a8b1b01842c6471d85421c722cfcf7b03bd026604c859f04c1213e1978211050a3dfa3eac3f1109d1f0e047803b01561c242aa85930b6628242d7441181fe10422b8c66b097e1f543e189be889b113467845138ada15c2200c641097a100482085128dc70c1c371426984d2099c65942699aaa09a46504a35946a3a3251dc27304ea336251ac27304ea338227dc4fb1ab928ae2a18f0282db087c0b6499d8f3a0fe2432c317113626aa32cc6c90bf1080e101899c8c0710ac301417d8a8605f230cc67710c90f7637483dc8b6f16dc32c42b183460ac2252c619094925fe37c8ed08be30c342f84223844e088a1b2c50106c91bbe377897e944b0234596490380022d42397c90307f50f7618583dc8cb3166432c434986161cba0c9c6e1032509161a4824490473c8c4114a1f926a359a50cc3a518bd06660cc8f148e8703143a14a15846a14723c7c78f057d284636081f91dd927f67388d9304de37524fbcd151ade0b1c6f349f18dde02dc38e49ed8b4227224f4c48d0c7102f605e898085630ac419749e5887210cc72f44618dee139c23049e39c4e34344f0c2d31acd2276017889c93b712e4259867709e927362a3836c84ab1bbc12a49cb88022d5a3fac2a30fe926fe3708f8a92ab00944aa49bd874a03da4dcc2f71dd926de1108a14936b0c2c5a449b38dea27624d5cbdf135526c66de8d5f04de37e205ac225016926ae6de8d5f04da32ea1a2c6e1068a3b8c63049a9849e0a4a4cec2050db5180e018854b151a180a0bec3cd0f2e05f456649979d8212c24aac95500d5090e2b2824292f70c84414497985ca093a414c233061a054441482f08b4708842d149618b8a0f8a46cc8d9124922c6458884492bb08a4819493d84661be41868eec89571b6c25588e2922f154c41245178a2e0fe2482c6f90b75238e583842491b323044f0892891771bc4156417182e2077a201cb1b080522e62c785910db522364468b1e86070514181903a91630a8448b48a78992))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2da35dc01710f5145e2a185171e01074e01d85c70cde1aea0e4c1d3039202da35dc0ab116a02ba35ac4731eb11a9e2c18cec87070e0c1fc46918aa61a9a347c83d10751a2e3ba83cd13391a062aa85b28abf157c32e46758d3e0a72335c03b0155197629e886a8c4714f45cb879681eb08dc07a4617808e15845024189806621ba0bcc179031202da303c8ef121d180618280aa8abb043400d44fb8aba13ea2ffc2cd05a235c22fdc2cd1acd179e6b88e8b1c71174e46488c71c4916e66518d9d1ad516b60d384b48b371a6c12b458d8d7e1b3c2fb4583859a0b446cc455d85a6181a135c27504d6355a2adc6911c2515660f790471bf1152634a8a1e84d33f1c04d82691ace09b46e2452784220aea257c4af0405144e1d984b68a0f0d3437c82568a0b03d438f811b209d140e12c90348a0307e47e944f786a2054405b44eb8456083a26cc231018602da26bc321100d13362a58bb08993017c02d80b6898f046430e8aa2898700cc03a886e88d700d423544bf897e130c6a284371a65130e215842d1a6d12fe4418d46897b033c40d44bb869a0b94171840f0957025405b44a1878a0f0c2cd84b4800b0014427449f800a299a24ec0050b1912660028a6c892f00142894495800a2c5a235c00513f5118e00288a282e300140b84455800a22e2228c005095510fe00288e2882300144ae440f800a1f9a203c005101104f6002813c880b001457143db800a0f6a1e4c00509b1048e00281228773001444543ab800a2c121c0c00509310da6002897686b300145644305800a1a3a151c005160d0a76002843e84a300141284281800a127a12cc0050ab9095e00286d0848b00143c44211800a185a107c0052065082e0028ede8227001408941fd800a3fda029c00500a506f600287f6836b001433a41af800a3cfa0cbc0051e590656002879882c70014761412f800a1a02083c0051d59041600285fa81c3001436d40b7800a084204ec08f0f862be2040c3cd00921e941fc40798a6218547dd82f4809b3b2c004404386160382016c0571f6500a61f9892c801b14b42bf400b8a6218e2003c2d705450016140800706d2086c10581af001a29e407f8b03086a04bc02180290a06141c01683a5074201340028ad515ca2aec0058a89005e1e4402887730dfa1f4437f80790b0200241e48ae0805b003453c820b035e2c0c21a8043000e0da44ff804900422b1c01680810e1a1c5437f877d139a2b54229839f190e001457289f515c1020603380e715c900b60068a7913fe0084021820b035e03fc5818435025e00a41408105036a001c1b485010a0a057c0b1849108a62b542a3836d0ee61df43d387150822103c35d871b0dfe01242b280e50dfa01a481080b7032e0912006c20b035e00341698463073e0d642188549074a010c1c08049060a28fc543400d8416001c1b4800d08a6321c5f9873714e6010c0d7820f03fa141c1d08381060a03c4443400d84162adc01681af01fe010c083800706d20d647a2854b001a0e941c0804906da1dcc37e878701a602744e08a72801b082c1ac800500862adc0838f450f221dcc3be87150eea1c0c0408a310e361bfc01681af01fe00a40268305001a002402881bd053a095c37e40818dfe010c2a5820b156e00b450783048087041c10585050a0e010c1d58f5907320e6c006800508c60e040058a8905a600b41c983591e8a1f344188b6c8087082c0d78b03025e2b6c0408a7907320e6c21a80ff000a27fc5448043004206543b987cd07262b520cac6fd00f2002c38d87d10dfa156c0ca825904fe2bf48148abe8757082c54d82d317b50e061058a3105a627e21acc20b17760b4c54a4305954a082c549404d809a0a020dbc553036d01ae011804700d5041e003836907fe0e0408381ae8547057c18a4281836a0c145ca82a316520a041388a4c850306d4567810516e2082c5cc82d3151e0434003828106d10c160da800706d2082c5cc8acf05a62fa454742a3836a082c5cc8acf05a62a3c0828b710642001c1b481db0d8607f477683388503115c83441058552001c1b48105191a00a20b3c00f20210416003836902ce06d4140810517310a0600383690437076c538420b800e0da4280850308aa13aa0dac1b5000e0da4646820b16060b4453c420b859a0b3c55b41b5800e06d41b44205806a04da0dbc5950d5216b20d7c5030a0a00a4782849d155104be2ff8601025e2baa0cac5830b0a2b846458abe825f2224565411f938a26ba05ec2270c821b8a003c0070a022492003c5031246001c05e88d509821b5410786c303fa17e44de882f015a0fbc4578a5e817b04bc0038503032a06bc08f82f703fa140c182873b017906be0ca812f066e26ea0cac505025e1b9c00385030a0e248c48e8921112a02e4320814704420cdc4868a070e5a145425088ed041e1b0c0fe89bd1f0504be2468503123e12f449140f9855a093a05ec96d097e25ca05cc929097e248a003c007035a1ad424680b9023a140405e89a501f211444b740f9817a001c05c811d01f104161648ace81f3140445581b70a0a14044cc81470a06267c0ca820f03fa2f0c04d809f01ea218a05ec007035a235405c811d0d8607f42818793035e130410d89a111521bac1028bcd05ee1f3c3b783b91dda25b2003c0b9023a14042818105041602f478d812f0266) (ReplayFast.packedGroup 6 0x6ac090812518f62dbc198866b090a21ba123c5c706a6169c37885a90d3606be23c80e0826f1b1c19282f081f300d407c8f990d1d03e601a8053135902f601a80f901760a3c753805b017a1be40f681af048d02f605e803501f202ec753828f00b6093c2948531018e081c119813706a6062438b8045031e06ac1b0848d16de18e4315812718f60cc424a87b10d2a1fec535418983121bd40d7c69b079103e605e8035026e26b47ad880b00b6093c29485730a620d4c20c8717035e00d405e8137135a202c7ad805b01f1106605e8035026e26b47ad80c7040e07e40228311031d04de1a980c312a608c409b8fca87930d4c1478ea700b621220c4c5ab0ec22c3a05ec035017a02ec1478ea703f2016c109824f048e16ac0c48716848f03e40f64189879200d405d828f1d4e016c12785290a6202f40fc8213048e2f0431a82b90c4e06221e4c035017a091c1c2c3310159091e1a980c312a608dc76c813785220f2400781c70dbd02f601a80bd135a202c7ad805b049e15cc2988529026e0cec01a880b06a61b540d7c69b035d04de05e89ad0b8e00d44058f5b00b6093c2b98245108a226c18b85310a5218d409ac6270f3102f601a805381763e7201ac135026e00d405d80bd03da01d4029833709860e12029c135006a01d409b80bb0f3e02f40f68053067e1bd42dd405380ea0ccc1c24035826a04dc05e8053017612640f780bb03da01dc0088033006a09dc1238331066e098c5e083430c4e28d2123cc89024231ea0f7c0bb09320d4c061823700e20a4c22189d90d7a1bd40f78407067d07be12383530642096c1938e9d0009014e09a8419026e08b41988053017a109c0f74499802a1aea213c137026a106411683311e26014e1a9808d038e0e1c24c80530a5e16640618427052510663248419017a07bc09b464988323e1c09b44bb912a04844604419826a023453d43d99b0a35cc1658ce6826b04dc1ec8233017610644bd830d0be2054409a8eed06d220c220cc137017a0f6405d81ed08323b6425d8337070912ee09b80bd07b202ec0f684191db231ec11984bb0dea3bb4246818716de049c13b44bb9db20e1624683848833023420c8045144a04dc1ec80bb04660d4c25d8331038e0e1c297853309121954070840f0ec614044d444bb883202b21ecc13707b23b6405e84ba83df02ec0f6873f062a07ba2dacc89054a2f043918c7a897717d43e98c310c9223221ecc419011a19ac1d383d9144a04dc05d84bb040e0a142da86bf06c20bca2dac35301c2194c40444bb883202ec09b8353052602b41168331038e21bc23d80b688870d7c25d4427814a1b0a1ecc137017a110c1ec81f9051207b410980ad17820cc41c386270a660d0c15c818884271bd410943d9884e110c04683d9026d110e43f8427826e0d4c1428e950832109c01d83a6884f3ad45308331038e0e1c05b852f1d5d1066778813680070cf427a84f10886000a09bcb37017a17d2074c1c7014a1c7a05ec3530b2a1e2405e86a30d361ab4354841906660cdc7938149096e004400a801911722a7c5848a1301d2155407086b110921b6c414865306c604dc21387e6883302f435c8b368607253461d42a186a6038414984790ae6093a05ec0bd0b6209ce2e38fda842b322409082150dba189c39183090312254415286fb01c2194c2da41898e7e0c543d28d851c76270c43940bd8f120d0419d825b0b620ab42e68321017a123c1a0878906760c8412d85b1055a173405e822911620a8435f876306060cec12d83411fb21e242d882ad0b9a0c44749824f20161dec28a8501031209ca150cf830b6105ae2448654817b21142d885c715ee1684458816b0832243415080bd108117361a980c304563d4c05b84c9049e3a740528440860713dc0a8828505e905ae44d816b1072224c47e87270b9a039c181416b854220840b5883491730d4c2e385a911521db2457c8b10a2a243415089df104121260cb824e908b246c1508848854b21141528942915303840cb8479049d228e6c08d7d079a35fa21cc439087a37623fac7f51b1210ec6c747f5887210f46cf426b84d610ec21c8e6f04ea363a135c26b0fea39da445c439097d222625f843d1cd5221e07180e7184e099c61442d9880633bc25f82c705b122162c8867d8cfa14d235dc00f0d75193e2cb864e910714cc131487187de259a437c3a710d7404c7ac48678546119a427cf9d0d822762418c6f5067d20261a984971dfd0fb643383ed10e11ff608984228d4b1a9407047f783ba3ad2293c327038e0cf21adc33906821a8c293835a88f319443268534870b18dc1c28a34834f069c25b437d88f23d620d5c1ab06f9057659880ab02ba0c122efce5304ea35f21d8ca3b0bbd09de1d88c9104ee33d23fac43d087639a23f3c467092109ce66882731b0105c611481708f9f195407047c38d620a3a3d3c01902b91e9666b82731b091e666c282671ba11e5e070832f042219521c2c7c5054a0e123c9c3531d4e10143c4c327012a05223b4c327016d1d4e473881711491cde34d86a301c11c7e1a98e9b09b11bbe0fd820d01ed1bb604880d08ce719cc2d946eb82ea060405b4193921623e446589430326251223dc47b074d1b8e1d3847309211b7e4988b888db715cc4bc46d58de21b4605d85f28d97121423b89db09d91b0e1278f7b1d3a)) (q (ReplayFast.packedGroup 6 0x2ec4a68275163e0d341b083df0b7a0c0c07c8333070206ac093848b074a094207ccb1f046e02ec01a8a8509d206ac093848b01f115c62cd8e7a89f3095c775432980de204213ac03504ea15340c482f7065207740e38fff06320cdc3de82ad058a144c261c9250747225449480b90b450ca601a82750bda17bc815854d031206541a683150e2e15ec1a5833f0d360ca21a5c88508320b841974275832a07be05d87c0832b0c640c4c03504ea0d3411b84dd13b21b041ef8189032a030c42782930cde098c2b5864b0ed1065601a8275031201d426e83df1366276435e85bd1eca0c6c280803903ae0cfc336832e831300d413a84dd07be27643608237069a0624061884f052619bc131856b064e02dc75781ef1de1062601a827509ba0f7c2de823713b21b0454289b309d20d8c34a818903ae1b7c2864189806a0e9401a827509ba26cc27483df0b7a276435e83630636065436f8657065e062213ac27501860d4c01a834b0456028c0e380a507463d4c59b434b806a0d2c2a6827509863e747cc8948898709d41a587eb006a15342d7834b144a09d43f580350a9a030c2e385ef206a0a821a5cb37069609d21d1c56b09921b0a1a5c5bb1da109d613a807506933ef4096c0c1017e14047ec812d152d0a564798295122509d636c8bf7163e00d404d86dd0456028c0ee81c7014a417c5fa82750bde17b42a6857b150a29a43038af90a260d2c604869b06920e8c070434997ee00d42bb863f069224321a5c34b0c7e190c7e788fe86971b9c11084f9006a15dc1a48947069616fc2b8891484eb2c7c36e80a5014608ac5fb80350af602ec53485f7150a1afc3038fcf0dbe299404c87a90732228c2ef827509851b7658f8035129a1b742f6854d2056091638b824506710e8e37783a305b509161a782448e2f2cf418d46dd97ee1b7436fc035074a059236ecb1f183e16ec2fb46d983ae0c0a192c6e50cc50a6637386dd13a1049e3a98299024e0c944524127824a049c44045478a8e152c4668da48dab0a7431c8699090a1f3a1f5c08f07d51a0e0ba81c08cfb11542d741bb84d606aa0b2c073037605940d541138a420b6c08944c3879a395220cc34f01c204bc33e43298b4e0ca21adc88505621e5a194c47902c50bfe3b483da8287167419441358d062c8a01ac035026a050c2fa8b10841f1bc42f941bb8376373c1338d82837709d417f4143806a050c09a835b162105760e8815c828704d401a85b1026f02ec7ed8832826b04d40a185f5037600d458f807100de01d41998237069a00d409b89c908820f6a09bc13501d608dc1a6839b006a04dc051833103ba006c12e849902260fa439786c90c8d04de01a8195015e0c0c09b808d098506ee09a8035163e06ec07a80bb07360fec0a189c91192304c29585330c6a06e451a848b16b906ee05d8135006a2c7c0a1839b00e201d41fd81bb06c6083c051833103ba097424c420f806a03e60dc80f8837704d40758237069a291405b83151d3a023420c8926828702ec0a186a303763f6c05d8143026a1a8c0dd833300de276434d834d01c21b6c3588075046e084c17383370d5a0e6c03881c107f641740dc826883830c1405741bb806a17e458f41438376050c26e85b08347068c05b8111065d050e05d813500e201d401a8b1f17ee15cc2fc86c5028611041a0833b0456083c05f904f20520ac44324143826a03ac0768065148a02dc0a189b5121906ee05d81bb1fb616c20ddcb3b026b07042fa81c10376169c01a813510660ccc12f8337015a1aee1348887107506ee0e08035026a06ec41946a5802a1e9a34ec0b70cb30b9c070416b8b6614cc0b584548c9302b42f8c1c7060a118c00780aa8bc712741c843298652097a151c2a3084504d60e085f501e6178c0e08135066e06ea09ac1c10bc608ac0e380f7014a00d4815904f06b615cc01a833b18120cbc158831110ea3a4c09a45e585620cea2f1c1c10bea07041ad81c10bc606ee37c8fdb168e06ea2f1c1c106820d6e2d485a70db109161a0833906b6169c23c82448b771bc41a045738d7a19620e0c927006a0702288c94d0d2608dc1a6831b08da02ec0dc80f906660e0412844c383e206aa24cd00f088706e42a444198a92252c2f185e504ce376a09bc035053204dc3a843258242233a068c01901a109ce0078a7d0991094619b894d066608dc1a68693063603dc1ed846d209e06e401c86950d5a1aa480781b90a49065658c88988327132412441898382064a09bc121117903e64938299117a23dc3dd88fa817b065c12840738a2209d458e40538d3a1a9201ac0bd006a014c2e3880b01f204dc7ed8072826f1bc4123869b032903e62fa805280e7014c2e380351f323d6c0638207017a03e40c4833b04e601cc43d82b1031a04da139c319135620f43984189817a00d4029880b055a3cc207cc03500a63d6c06380bd1f3221b2029cb3701f202ec05e8337006a014c3cf87170832062207cc0bb006a02f42d88ea7018e014c4368716817b03e413980bb017a03e41928419066e1bd401a8f9d1d4e31ec0fc80c71dda0c346448121084f1c5c02281aa88331bd401a83530d3602ec1478ea701c207e41728eec864b03e405e80350b620c9441485f1017604347538f5700721c5a192c03501763e7464480bb006a0a3c07c8ea71f3a031c2d88717008a) (ReplayFast.packedGroup 6 0x1e743f483fd0b4a1b8411083990dfe0004002855b0aca0f4c1e88ed30fa2051c3228669103a1f5c04187b70dfa102423743b1809a0e161d282a08707013406983b7000a01341378a18809b013408983a5081e0e647a98099000a17540698d611ac60e146b2408180120f341c1404d822601341cc8f53013200142ea80d3004610641d88dfd010237fa20ccdab1b5a0e146d7404d82260e941cc8f53013200142ea80d3083231a46368c6b00620134787441998b2316c62e80310d163c3a089c5490e6a3d4c83285bd0b02044c00280d318de106402382171c010d86486830706c110660028db08227023404d8005006603b4075839d00de359c7008db11c1a006c24d85450aca0c8408987730fa237843058e1e881f001462244018b16021c1e687ad00110ede13780051b4e09d41d8c047042d09d6002827487570d4429a847904220bba1c2c3cd0a2d0d864868925123a30f447643598a660a5a16cc00514822d9413c8ac2854b0a941a88143064e1a72152c35104be0f6c2ce865884eb09d470442a1800a24fa14bc5690ca9049e8398126852b169c2d48ef3035d09de34d860e84eb0014461426b8b160eda128c005136107ee37885a90039049e0028b25205e2902039c53d0a72382202ac00500a900d644f905712d5000e002816900063d643a687d8800b00d40398005024d06563538583059e35020b2c3050089001601a83a502ca065400286ba82cb01cc01a826b0a9a0d340b282510f120d7c1ac809103f605220b2c25100e61654135834d006a17b42f7854d0e7607dc0fc8eb70ad614d4108816504cf11e4178416584d6094401a80730a9a16540fd816484a301cc13580350a9a3f740fdc333164d07be23c8fc8837715342d9419580e600d42f685ef0a9a00140fd866f0cd601140f7825103760654119893d0e761e4c06585db070a1f0a0cac3991382403c2f781ef06a617b42a6819514023d6c405873b0402081c06585130bb61b6c123834b02c6115414a868483df15a42b581ee84a3001403980350a9a17bc2f681fb042a099c337804504ea3d6c405820104a2032c2ed824706960cea13ac00500e600d42a685ef0bda07ec10a8267074a19bc0228595029214d420c864d0622289412882750542003c530421593820852133c00503f600d41cc84bd115d06562ca8a250a6a165c0ca849083df07bc09142159ffe02b20fdc00500e6270401a85ed0bde15348158215069a09dc119893d1dda061c2bd839f091a07ec14b862b177e1fd413384391ba509de00289c3006a001410a8073073e0e644e0900f0bda17bc5008eed054a127c13b8491153a0c52152c03500e617bc10a80051382403c2bd8a011dda0bdc2a681bb1eba14d405685911f62130a14ac2770756124213bc34d093e0a742334215800a20ca0f7ca25101506ee2c9866080e7001401a807303de2c440dd83a5091e0e644648c312062039c5b041bb806a07bc0398005135a0f7c05d8233162215dc3378045074a123c1cf848d042a2dbc373827505ee18ac33288010f963d2c63d81dd066e0cc431b8387037509d6128818f0cf60a4a139c095145909461d2850080e709ac0398005006a07bc1cf83b104a2122c8078b6f1442323413b843d146909460398005006a0e9461881ef1192039c13a839920622d8210ac00505490596131876d0ad62c2a039c035000a02ec1d2826b069a09d4337804502ca0d7c10a828f00e6109c2b5827307322af40f78c890afe3bac1cf85370a4a148c201812501ce01243c341ef83de09aa10ac26b02ca0d8405d8275069a00d40028a2504ae25fc1ef8eeb070e0c84198833318f608545e04165800a02ec13a866f008a09ac01a83a504a23a9c0b281f90e763222128c03504d60d8c002825107be0e1c19883330b6909d600280bb16221f04135c0050d1d094637c89d683f718dc35086d4832b0a744334189845a1cea0b5c1fb0412063a093c54d09d23d24351888d069a09aa002c035074a001407940f9812a098a002c035031203e41188005069a0c3405d812701860a4c337856b1d66176c128800f0381049e01a8005069a06241b080f902d609ac0b783df0b7a049c0ca426b8ae213a20cac0f9031200140b58361091e01d4288416b81f23d9c0c480f9000a0c341b0834d006a06542a6857b04d60cdc0b5426b832a03e40b782c5006a01d4349831b0af615340c48005061a02ec1b0834d046209ac35486ad066607044a68513092a00e401d848d087e0b6448f426b832a03e401a8075063640ac2a68189000a0c3419f82458b6625342998591089506560f7800581f208c40c48035032a2c7c1a980bb07be22347ce83870ad63acc5128327064200120cac0f91ece00d40ca854d01f2062417b8577048a07740e38fff17ea15ec0b7848d0dce122416287ff052a144c32086631002200c3e587b90ede10043968914848b06548158035035717b42a6894d0489065607c8231031200d40ca835301863e641ac85270de23b420cac0bb07ea02ec07c8231031200d41a080a303ba075c0528e9b032a06ac246839f0ffe18dc13541958b7a4194190852f062217dc5f3878081f3062407c8195017619bc061835301760c541498f9d05ca103a128c22b038e029412c86c281f309d458f8237006a02ec1ef8a850b7a286c07c812783ba126207cc0350312))) (q (q (ReplayFast.packedGroup 6 0xa6e41f829b11e10d6e44a890d12420f7446042f19d3a0bc2183c30712190d5e217888b1ccd0d5600a824c867b18745c98806865312e42268512858b045405b42b59c6e35c46db83851c150ac673588891cca12fa13ecf4f01c100762f4801c84ef193c070421986a21bc414a85f6832f047427d416f899209320b4c34109d60cea097c29d20d503c633b80e08173190437488b306ad02060a58196809b14bc2998655025d00b605c892480073ff416d4001805a02040018001009a0ab4079816f046200040b483a709ca03047d6404d800608c4040802d00021bc434d80f1069a0cdc7e080f30d26070401d804c81e3000434d86f10006020401680f106a203cc0b4816f009905a62468ffc81e30004001808101e20c440b441d38996267c4c884c511b905a63498b831b0d03c60788311010200b41d3809b0de2000434d86ad0b52169c00181d302d217141c5840b210a0b6c79e81410a6a185407041d3809a1c2c0b5404d874e08c4026800f04ee1272078c02d0de2000434d80030462020477b80f11e0e0304026c3a7092e1392001c2b1010200b4026808105620d44001800120be1ab4156802d090e0e9c1ad81dd206a0e443de834080070ac4040802d00060136000855506a203cc359831b0d26074c01d8503009a0bd422786f9046e007405b82b5209d0136000897d14d222ec2fc4003856202040168001000a000c37c89d9046e0bdc7e083a71fb63bc42b986b301e60c6c34983290e1e1a3416282f5090a11cc32b84b909861ab419b8035897625d2001c2b1010200b41d383790002168400286b301e61a4c04d844f0e1e15d402686b91f32171c06186b704320cf42f48253064200e448b827d05e21d1c3a482f70f6e1dac1aa8003058a2b7401a42b185621be4623435b84722e244f385e286b32254492905312410ac618b8a65010200b400285d501a6319c6fb8d5f0a7e008c1c186171bda3a546d44277948a2e22122c1471369078e2e3895e835737ac6f78df51bbe37cc3018d5e820b32ec6fb8deb0e5236a2040c1ab01d61c5c0408105035603ac38b8081005a17e43628178820b1b5c0bc4081874206ac0378717005a15cc07580ed0066000413b86c10dae171c2e28c1f12be02dc16281e302b61a3404084070682276416f832f067d020638b80b7005a000400285d501a61aa415889d9066e0b7c0828525048a0d646fe80811bfd0d6628f84fb0ac20edc67242b1863226ec0fd41e3873609dc2e186c1005a311c0f14277835601bc01680eb0066000400285d51fb617e436286f1055a09dc5328f31062e07ee6d48df71abe0e146f541e3800a17545328f31062e36a46f68df71abe37ac2b283b68357308c1d08071000206ac22085c712be17142e086c90d9e00142ea80d303f616cc29b855303c6107422782f505ee03d4599904f0e5609a41e882b1021a046419f8ad7101a0d9c3ba879d07460ff20f1c1ab0d82311c0d585c3005a0e6c0f141fb805a000400286ad20be07ec53283151976357c26e826d06c107ee2208001089e0bd407a904f056a07ea0d5c39b000200b435984411fb617e43788c2303561554038806f055a049c0f1844f1f76030c13bc4070681084e46c890c83c700142ea8a651e620c5c6fb8cbb1bda37ac6d485650c4506ae15685b3164e1fac7dd83d2822f225447f8117124900b600085ef0a9a06ac016834d13b2078c18682770b6612241ac816283c7000439a81ab005a1ef416285ef13b20bdc2a6821303ba09dc82f81e3098509166d78dad0082369a109c0010e6a00b40d583a51de240ac18d85ef13b217b42a682ad067e0d2c122402d83561cd400085ed0bde1534016807506361a4c3778f6509b240ac10980a5055a1224827835b06750d3e1a780b6805b06ac39a80010a9a084c05180a50456071c13b85b3055a2c9c2e6859314d20ca400d802d0bca00140698a65062e103c6338d5f1b520e541ce402d8e6a084c05181ab000215342d982ad038e17342c98b27000a00b2109c34103571cd400085ed0bde001435485a70d5a1a6c38b81ab069a08dc19983370a0e2a144a68eef07020a547ae84b70426127c7de904f007600e424684fb12e906ae000869b0e6a17b42f781ab03ae0fe403a86930dde3cac12b829506210fe600085a70e6a06ac5048eef07f23e6438b800501a60c6401686930dde140c7d9839f1376319c6af8da9073b01446f5402d86320e7401689bb0811103e002831714ca10266de8df11b5237bc2008dec83571cd41fc81ab00010fe6000867920560cd41238f53206a176a1e9c44f10c90f460028cbd1ac209b46df4001800217d21dbc0310cb90ec60028fb91a9d0e160188704870714fc01187128443012451540838a5214c4319400187320002028c54b14a501061e683f90f420afa000c0050002384c392839f000a00046b78e250baa034c704849b0eea1e741fc83cd1c3601440208eab1f31010600280011ade152c069802d1f6631dc020896480a300140008e2501a617546b7849b0eea1e741fc83cd1c361df438a80311ea636d404c805100d20e12000c0010af61cd40418f9914d1044e0028934810700041d28735011a23a43e0857b0bee1bc41a0804d916a29a2000c39f07620e0c02681130baa034c0028d5104ea353c56085850a86009428b8f01008e1dcc3ba87771e06) (ReplayFast.packedGroup 6 0x25c44568245133509c636184070a5e098c148420586a2226c5a0407780ee00aa0f8c9ad1d6e20ca0d9c2b1097e10ec1ab417d8612225208acd070856343a085c33d153904167d5880681eb0454088834f057103961ce82be80e334146fd82cb1bbd015e19089c880570e84015403183e2223c090882d053e22f2015c00501ca01c40188cc300563e1c07a82b5017e02646e28af904e23892015c071005606cc6f8402b80e20e6c7068e0100ae38942a18cc300560dac3b9871b02f9015e038810501ca0e6c7068e011ace00c42c983d3078a0f1c1e5903100ae0f0c6d840e5850e26ec03883191be101c61d083a500e2039408582b506c60812085c0e500e20d8c018810500523aac28680f5061202fc57c805481cb0a1c072810b00e20fdc220839b20620fec20e889a87ef0394085807107360f2c81883fb12be0fc2085c9bb00e200c475589aa81cb01c41cd8401079604140859031137637ac65d8df71bda00ac29e836b0ee61bfc0728da91cea3eec1fb85311e2e0afa200c07107a600c457c83f7937615621f8cdeb1abe37b46d483c389f6126a1dacd5f08de341202bc34d00ae1b6c7dd895f0b5603c637a80f082170e6c818884a80e3001418c807102160ad606280f482170e8418c8031096e042c102900f090e122c15a8c8d0905042e25b810a80e30e8418a8319069a00c41da900f0df608ec243848b191a1e341f8807101ea02fc22083c3094e128c170850487e30c64807878d006212dc15a8482876b0ed418c80f5017e00c47558af913910ed6082802886c302ec7ce8b1e856b128c210407f923a249c1f8883a80630e94002803100fe0d8415a81b39ace0b341678d0d1c4e11740d9436180fe00c417b839b04860d8c0828360873b17fc67282cf1a2d0d86184850c84870f9450883e2806301fc0188df104860ad67c380f5017e174c814826884870e847008cc30056388c29e836b0ee61c6c1cd8e0d02fb0c546b382d702fa090c6d8417d9cea0b7403ccd0d058e3782018c3a1073601fc08283b508821d6c7c38031073a05f4249848b090e403c18a891f0f1a32344068f4100f2144420f85dd082626245ae8e1480630ed403f80f5017e3e1c06983a1073613a425285090916403c833878d205220541b0803106d61dcc3ba877f0f3a0ad41fb8401079a34241698d6289d303d405f8f870ab512961da849387361d6c08281b8880335941698d0a876b0e841cd807f020a12dc1da839d02fa124c2458487201e147c48f8a23101a3d0425284210a22104c40785dd16ba100468b449387360c541ee83e507c640c410386cf0b92257c17a8b33139105f67038cc71c3238440be8e34876b01fc102848b201e147c35683d30736419c1da83e32062257c814839116ba28321dacb5d1c2a345c44b81251255081608284c282170d34102822d02150a1e0828b3680ff041459b89bb00fd09ae2fd8d0c80ff01fc1d0839b06320e720dbc80d1e82140a03fc3a100fd048e1678e268143048c75881bc80ff041418c89bb1bd6357c65d8def006201fc24d877d0e3214dc13580d3014226ac0d681b7067237ec1908a4284d70c644dd8d5f1bd637c424d87730efe1bfc65d8def00fe2d0425b839b1bda09ac1e68009076a36a42498e75050e0f8c28a848b0de610fc274892a8a6f26ec18c853701a637ac6af8cbb1bde00c403f849b0efa1c645c280a08a6f0c641e9839b0a6e14541f283e32062081c20e889b0ab740a413545378632122c28f8637060e0afa28ac319060e1452293cd0d05a6389a28fc48b0365145e6848d0b001233e2281c197137d13162818098835f0d440d744a781de129c07040b5907e24e449b80b511e100c601884c48a2b0f746f845119c7234541658de68a0f37e46f885dd1bed140e8188eaa89f73b2c072400d8a620032275cdfb1a0a10f46f544e99bd634142198df289bb264442e83f313251366093873689972a4450d402996c21f745b087d5005113160158c9a8987249c41d83f3124912e62a9869f0cf90dd629483748523418402b8e5d01860a4225bc0131e69127e3878575104507f66898d6d058e3792085c10b038a07f209bc001026d12666af8d05064211be1638dde889b28d42f3444b800a156a21cc43311390da61148368884f001446240e9814603a220cc00510ed01e630e807884f7001413d42998dca0a62207c6f314ed020611f8080880310a440b42bf9a0a357c1698dfa83c7078c67242b59c3a385415f8dca83c733f41368c92820b00041e9886d07420e940828fdb03c61be43598a27069a11542ea80bb0802403c24586ad0d222d7415a440180020f4c1d281051fb617142e382ab07f30f7413441058632041208bc85510e225ba082c3a1074a1acc0008065020a1be41b18eed1fb607dc2e281e305e6045a1eec515124904161d280010baa0f742e381e3106626ec08243dd944e0e942fc86f1055a17a400083d30baa26ec00289ab020a40a40a482850642245c524411790761c1c08b410b840a042c0fe426b9abe32ec6f58ded1be236f46f7807d04d50f4e008881887a33584704827919790ede0028ce51a2a09e464940778066293c03b43a3932226041f7885c873b32ec6f88deb1bda37e40be8dee8723358c6b28d4f1ace10046a8438b8df2207a1b0ce0b1ac20b4c683429b853624420cac1951a55)) (q (ReplayFast.packedGroup 6 0xcb67018e0b085a3812191c31f085e1d2a157c2dd055d0bd61f283e3019a25f215dc18709c50ac63388ab8840707fc19182f482a73d5c753409381262be20a7c2df05c2054c10180b6819303240a7425589760d6211ac3e90192106a112c48d063107960f2831083e3095c73d4153816e0cb4088413d9182133c4944137801e154207ac93704aa2442055c5930775022607a82ba808b01141588089066e0d9c2d485a701563a4c04483670b4e0ac419b80450452000409b812b026204cc0ba81530c0204f47ab8c131355054e1a98833168104de02282b11e560534000808906ce16a42d380ab0a020cd415b833703e20ed2044c04501120e2c1834089808a054c04482b1026604c409580010b120e2c1128833026d054e0a98045056208a442b82351d2505ae49288a7123d054e022816b056208a479e850102a60d9c11a81ad0112057c00081f10bd237dc6f58d05091a14f421c87fd1be50ac611a82b1078601141b585a90b4e02ac74943ab802a05221b5c089046a0ac41d5804485630ac404480010baa0daa1e1c04507160d021dcc863013e23721b5c20506d50eae82c8fbf1d250d9e04485f4846b0e2c02241d9846a215a055c4791f7d022604480450716000418381d8811301141c58001015a2cc4114836702ea2d3c01c80ab044a0224182883309ee3a4c5a04367808a1404000838b03e21404000848f0732206c1ee826b84d637c217fc09109550a6e60982fe84330c147e14215821a0e02022c219008a08541b34223921a2254243848b1242105448f408b86c626ea022c04506c626ec000808b03b30afc41d408b808a022c2458399090e088c1b1854d000202b4598868909ce3ffc21090850b6607642ca84d510160a6c20442238bda000405684e70bd2118210cc2191375022e10c89bb008a1bdc76882230432000424388330116247a1aec83f12220d744994301817617da10ac0450002085213fc47508a1090e7a785f68447122c022421986c601120aec0ad015600540ae42059182027c41d41fb88aa06ea0d8c08907d5011602289bb03621be402286b30f5608120d8c1fb073206c402289bb0af617bc2a685ed00023bb40fc8eb710360fe42ca83ab040907ee0d88045137617bc00089d6836301141cc81b1000227242e989bb098a090c1ee41b1808a00040d8854907ba3aec37c89ba836326ec37c897f1fd1011610c804506cd04de2ea8deb18ce36a46fb8cbb003e1c12022c219008a202c2ea813703f5011610c804500021754815827f20160f740d842198af608644d5857b0432202c02285ef000202b40e883991dda20cc6f883dd07960fc210cc0450a9a17b42bb800106020afc59386b104320ccc11143018b2a15340008679015a0cd42d9422390aa088c4284045808a1562111c223060101161dc800107861bc40028251011a011424c833a878717dc7688c1f04a10ee637c8eed03f23adc2ea80051bd6319c6d4802507721c146fb43b99bf2150c2be83990bee37c46f68f4f1e1e15942fe87730dfe1f4400485851bde02646de436b86d6334a1b3c0010baa0d9c41d83b906d6037c63f872918ad0dae6168ccf004a0dac65643b99906037c66943b1812602da1b5c56119a6197466741b19cb2392c6dd8c810a7a06c21b3ce591c9636ec3948cd086af115c27a434f917e25ba1a2c93b122224dc41f834512550cf624e868c865f18bc318853486130c1405442258b8e405a06cc83b124a0f74490822501b100de615803718e10bee46b809f10b90be6040816e85c711fc3fe42c592020be448842c387d203347d942bf9e3a211c6f842b584ae14d2158c00101590a7e2b585ce85230bbc794428798ee311413c8c2a80cf0094033427190d61c3a102c30905fa22420e5c3d50e85068e2648fb282db030c609411182220af2076cab1124d022e4868895082a248203bc1d5039602da00dc3a5003501be1d88db480cb000443f8b1e805707440e380b680370e8403b801b00de0194002831513b21b0435e802b13660d8c1a680eb01da022c0b6846b067e03941a182051e6219fc14385bd034508162948f6e82db000417d831513b21b0401589b306c60d3407580ed03ae16c4143811104d607f42ee8e8305863452045c31513b21b040158363069a03ac076808b08d60a1c08883b4811726cc1a680eb01da000401980a3066216c4138870104a10196002802b00360c544dd8b4100ee03ac076803300ca11ac1a080af011a022c1284065805626ec03b801b062a37c46fb800100ca075c0b685dd1bf2022c2d8415b891613cc807401b800a006c0158351006601dc000806f01d6056c1b189d913661b041228407015e0234517844282b70d4401580eb01da00cc203846b00020d04102808b8d52039200dc00506a200ac03b80ed01d6006c0eb846a803701dc037802b006603ac1a88407129a0c6403b806f005600cc0758351080e03b4000801b07c2023418282df05c6056c17382910a92022c14f891f0922403c2078a230772203214fc54904ea1ed421483670ee61bfc1cd84bb0a2d022e015808d01160cfc09a832f0d9228bc14f891f0c6e13cc3a6429f8002122c0dc42918b6212e42814287805600040198065003628bc3cd411182220b12122c0010b6105b64ad897102da22b2102c205005600cc03281c102b609144dd8506848b) (ReplayFast.packedGroup 6 0x41cf804c852f1a0402642659e4209920cdc12b033509c600980171662167a0a3c14716620af2130c38704c101c64dd807084c309cc0ef40bd800202f4231817b0089096619680b506a1079e596828901c1053e0f387708113053c04442558de2153c34b85a70bda19d415a40dd8002037211dc003003603ca118c003003603da116c6e70dca250a113c2b705720064441421f844e25bc10f88aa844f089c5e3420987e23f02055c3e307d2081c05541fb81c20b8424a41cb9d36098c1308f570821058626486da81eb2d7422640e98b5e164c0e540b1828616dc07040958176140a03ac2df012a02da033c4770ff9000e00181850162000c03381d71ded000e03a806701621234074809b014a03d40338209041a0d34058848d0006058207ac56705b5000e04d800281d33bdc033cc2300ea0d240588c23000207ec0bd80e9038e09647d9823108da077400684cb030e12242478399091a41dc17b8075040606bc07a830d06620ae403380050e9903d6246800100ca03d2101c00d20d507ee03a80f31eca02c4052848d0002030c062848f04063ff41bb852b03f5080e06280c301820004272852f06ea07ee6098442816301d405841b780020d82096c93708322442058c0b1046203dc09680f2833f18dc07240b184621bbc0bd818701e6070401d80b1091e001411880f7018a03042468001037213946b3800b0a4d02c6079894d046203dc06280bf063602c42468001001a0f7c265848f0912108c60983c5033d03d60db80f483d300e434141af8a8e1502033c15f01a6100c3d880670a4503d606b80f4833f276c0dc84ed03a627f20b4ce4f13ca34ba04bc0970789002e294800a8217042c3c54095812a0cac441811082c3077401581690d8a1b3435740678092019c012895681bb0374224848d009a0c6418a86f912fe17d42fb857d0bd63d3c15983471386272206ec48d01ba0c64026833312fe1bc42fb8337068e038e05689c881bb123402685f50b1a07ac2bd857d063202844bf86f901c2170406e833106020d1c0f489c1139103760cf804d091a17d41d2848b090a058427880ad05ee0374071419f809a17d42be848d06321be40f5858d014203847a78315082e0dec30f82b3067d049e09383da832f0d1c4e4418394fe35b206cc375153e252432a8736816b10dc2158e2c81430d34187404d809a1aa406c404d87ee013406c80a10d821b2436b80bb03e20e9c2b68183091e12340c38489031605ec35685b70e9a208c05a4183809a028436b86c10d9207c41d380bb01b20c643568337201e161c0c18485071204ec02589e283070c6480782f704a9028602684cb009a060c0c58489030e123424780d9074e1a8c356869b0142065c588874d0169065e404829281431c3c031849f0db61e24050418381b2013418c83150d461ab434d834d201e03840f8865105ca194c1d38367032d03662d8804d809a1aa42a985e90c6901361fb804d0baa1ab406c85c50b8e02ec2f683a70e1e060c1ee8e011ace388c1c28db08307123c807831881b3013437885f907320134378869b0b52169c0d783110bf215dc1a682770e6e0a5c30a831506be0cdc05686ad201e0bdc0bd8187007e0f4405583e301b101760c1801a809b0fdc0fd85ed0bde15ec2a6804d06820cec188819f164e0d2a026c05d03f6061c24485ed0bde0d34186804d06621254068404d8bde013419f41fb80ba0e9c0c3848d0912062c0bd82f70d6607ec10181e51e8200144068b5d06b9080e1a68fdb061a02ec346849d0c52140a0fdc5751d2a1c3c138830d06823bfc208404d809a06ea02ec05d0bde0c6418a834d0406194c0fd420380ba0c6418a85ef05ee06ec20a85770376164c2f6839907c603648078b9101a30014281406187ba149202ec3a706320c54101822d06623f6c2e285c70e1e0174346847b0c5a17a415e80d10f290176030805d0bd21e52101c319074e080c8038167090a0daa101c3190df20d3418a83a70476403c10184910ca611cc22a81b3015a0e5c2d98b4705f5080e18c834d062a0e9c242835f067e1acc7ed85c50d1a3d64101849c84770c641a683a7067a13d4279823b16260d6219ec319069a0e9c242848b09e20d7c589833d1fb5047e08f8e3286b312741c6419796220c5417b82e10ca6065c1ac42fb85f63312203c3a500890fb618b804487a312d42d684b1012e3fac1e243b38f1607bc248436b8d1a3f6a071c82f06d6218a06ec0dd01c6101a1c6caf7090e1a321a8ce29086238ca194c2850dd90b661d3870f0089078e00281e2859700141e840e786a2039a066c0cd071903c61a680f0824f049c16c42898b320a2214ac3b3065107fe0ff86ca81cf1bc414a404b8096039c1f6411f9a220b2c6f140e787e6047a071c0e701c630ba084c10909010ec67428e5085130a2460940ab81560ec420d42ef8a621934177413d827a0e5a20ecf49001a1fc20cac02903290eee1f183e50d820eea20ac35105c2115217acea90e1e0bd20a3c7ef03bd02163208147010a11c2207ccf905a6353a204cc5f195e037c6e2440798e6037c66244019c52344421a8e3287c303241f083e483d307a428143f7831a006a1f8c07500350fae379905c8787123c18c43bb83f214721b5cc3f10f2273c415428d9eae0a3206ece2119b6037464243679dfe0a4a187c351061d)))) (q (q (q (ReplayFast.packedGroup 6 0x3cc00085b101810b0e00280e48407080c378812e856b100415a8d0f085a0d720f4c3d905860d7416381e885870b2452b42b7853a2cb215ac401085e10ec71642a7925624e448884ff107d02fe15a850f017e0a9a15ac62b0a1d0a8e1348aff0ba50196032830c8433019410c429d80ca0bfa14dc0650be109560328254852f019415a40ab80ca02aa0fdc06503f501d6032807481130194044406780ca019a0b7c06502dd0576032815c8523019418441f180ca07c20b2c06502c90a0603284f8842b019410a412f80ca04ba053c065014d09fe03282f8834701940d1427d80ca0a8a088c065022101de032807684f701943fe402b80ca00aa13bc0650e6d09be032827680a7019402941c180ca070212fc0650dd505e60328178832701940c9425780ca1322129c065092d05c60328170847f019422a421780ca10fa105c06507b507f60328380836b0194182416d80ca0a720b1c06508d9052e0328256824b01940b140e180ca038205bc065016d043e03288a8820f019476681b5065d03e636486471dcd03a603284f90d323dc2063c06504c6097c07c80110032031c08340c1801203da05fc12506b902662fa802880d312247a0404980ca1802011d031013203a2010c5c520620b0a004c001004200241ef816c80430024002809b0042359c6b78d6d0bba030c1298005018a000413d874511f222844974021800a008c05f80c301d600240b68581013209741298903018a00040698021140631dc63a8c6f18da177419080c118ca315447c892f0ac2282c62783cf0fb61f843ef874f0fa21e8c3f486090c0a0ff42d286e11025008e2a2853f1c69008600480050092043c0108047018236d2010c005001201240878e250046034c03480210e19043e06180bf04ba001400180d3021e0c840608de11b62294c1638a551c0234340eb84650275043e2ee8001124d03060b6852f03f2082a024c0bf018600240b6852f04ba00140fc8e3506420124023820b1b6501266f2800301a6085c0fe82c91c0e075c09d84651c6d008637f8023001205b4299852b0b02030c04c800501a601a438887150fd21df401080491c3627d41c98e128093008c0b685330a56160406180c1017e034c2ee86170b4a001434386270c6a2bcc6db4021893638242ee85a50d0e189c31a8e0a8013001407580c5018607e4069854905420024213802104161c3c297844b0092043c011838300d2177438686ff13ea3bbc70d410f81860084387844b03f2082c29785490012109c00280c5017e034c6b78d510bba01041e28d64804303ac15085490012109c002800301a601bc2b08047029635bc6a882170bba14e43f1858504ea185c3ed803b0fa2413c0108ce50cae043c6ae860b1ad1052e023800301a6008c034870d0e362ae416b82fd062a0942004c06501d60a842a48005018a030c05f81f90402000406981a300de011c0a58395089608fc1c8802300d21c3437f80091b8609bc70d406f800a01ba0a5c06501d60a8413a80c303f208040d180d307320014469814a847f0f7c1e2414b842e25942a58d6e80cb0194561814b150608fc5b48a1d058e2cfa11fcac302960b4c541414b829641b45a0414b82962cfc50e814b167e285c54182d116d1052e1608ac280cb052c11f8353069a0192139c56b0521083616e8e8684170cac5f341ab841a06aa0bfc70b02fd05ce385817282c31b4c0b040a783ee029a0cdc70b041505360a6819a8467016c19441ff847e052c378827c83db00cc1f0416584fe0a8a071c4d9139102f624381fe81631c2c0b240a7840e0b8a04ac23304e602541c5817b03da171482c86f91ed20d3400080b10c92272204ac6f9012a09cc2fb83331da20d1c19b800101c502564828f73073e09cc37c85f70716029c0c38094814f24f431482730df217dc2e081eb1d763b441c58233069a00040bd84050c7a0a6c4e48305017a029c00b8331056d09ce139838b0df20acc2fc4273871609cc2e08001052d09ce37c80010d5a1a6c2d38337066602b41398fdd0502171450a83f885030ccc34d83370df2000405686a907160d340fd8005040a2942139c6f9127a08cc1a685c707921db41398280870b389c6b382e5859e37c2108c38509961bc42bd85ed073e3d7407383a5008a08fc172814b04aa084419980051d2629221c2c2b309950dae63a80df1c450d9e2aa8a7480f301e46b343619dca0ef21aec0051a2d0d660198b14839308fc0a58a8b00b6017c0e44351873e01121a5c34b0762398a1a5c34b1cbe10c4727434b9d0a10b4726434988ae06fa19fcffd00990cf600285b9198a09e4718432b818608c20f3c03b162906ae04881e681d30f8c14483e481b3000c18c40a181d2000c05086d90aaa0fc4242800112921bbc39b80d905c20342074c0a100022a7c2aa80e91612122c00189b3137606e40db8df08143121419581ab00060284351869b06320fc41d384971dd106ae00286ad067a0ccc00189bb01ca195c224840b03550cf633c89b3000606dc196c6d901c90cae00084ca81d30004074408984220222187c59315190c3635282fe846b08d45e442fb8b2219ca172c5db07560a7a10cc003030205d4184405181be01420f4c0051bd105fe0c081e882e7270c0eb817f02e60862032c06510650b6e37a86f113590ae635f86f903c90ad626485da8567) (ReplayFast.packedGroup 6 0x17dc17c87e5020e025c4e4402b8d420c044d6400b891a035c013806d066e002c05d89ad05b6080c368400b80ee009c036800b066a2cc445b400b80ee009c19a8033001601dc070822901ae009c19b86a10d32071c025802b0769012e17b8070805705ec044400b804e00ac00585571da9002e03b81dd004e183400580e1045201b403c80a7018a063a015c077038e0774013860d00160384114833702c20c4431c862d0aae01e4138896280170cd403b822901ae009c036833709ce002c308804b00560c4483581510d421a640e3808920b21374096408981120792025c02700673fb41c3402b81c20cdc01582c5076900ae013800b0c22038411480d700da139c7e4878b10ae0bb4328906b0d9e09ec7dd820f019e012a005c337066a01dc0708229004e053400583b5058a3f2442b82ed0ca23fb436780331f760e1c0a9400b866e01dc04d822901ae009c03684e70622054401580b300161afc367812f0be6137441f8911045a1c72005c201001607940b7828b014901de01386ab01c201dc11480eb0822035c4e48fed04c103ae10086ab03bd038609881d7066a05d4095822901ae071405b8f570416272206bc6a9004d032e34b869f04aa07c2062c0330091030e18281f2814b1a8434c80e08147075c4e4409783ae026c05d802700da0cdc2738b31043a28e43df8079074626044b4899113e2217203bc6ab0bad012e025854880df08a414e81ca80cb1574178402780de009c19b8077012e0cd40eb81cf038a09dc05180b708fa097c06181490d620bac03240a3866a009c03781d700ee0cdc04889ab137604ac051409181220522051c335012e009c03786a3042a1a6c0e281cf00ee0cdc4dd81311eae09fc1768e92812f01bc03b802700da0cdc273833503ae073c0e28097016e028c0a880a5018726ec4d540a58b1e1b3c00284d30fca1db480580290709028e00290191492097c44d4097804e07140e781d70d921b043678077066e081c144808913560bcc7494089837a09fa03bc3370632061c013406f804e01bc19b8f6280df009c0ed8f47038a073c19a81d7066e27242ac89bb1d26054427b84d301960da2013c00501ca0cdc18c848d004e01bc03b86ad073e11341db82cb00fb10f448f407780de08a4013833500da077c1cf819d009a272459682611d9a0f7a037c229066e071c03784f7062101be013833500ee4194036833f0452071c0d1806f040e0e7c0d7827500fa0f2c14d407d874a0e64150844b09f63c0203bc1dd00da009c19a8337000a0cfc1bf83f507be0c441c3841d0a9a0dfc055828e80e301c4128402780da009c37884e7000a130c4f1407193763f247494027814a001419a806d066e139c013807700fa3f7412380710ba200a44f140718292006400a82770d6207f436d807080fb01f401380a5000a0dfc35780ab014501f603b80270112029419a806d066e139c0ea86ad00fa049c1a3820702aa0a940fe809680fb197c26185d280ef009c04480a5066a01b4273822902a20adc105829d0b6e01dc0a4900b0be600a42e940278112029400284ad0306078c01382d107ee26aa013c1e3095a0b5c0028335004e140c05582d3081e201c64d8d51188a15846b4807d008e1d048104077866a0a74142814900ee1aba044c005014a139c19b806d066a07440ee80890157140c16e80e48113026c00280ab06fe1abc2f986670cee2894147850301ca0e7415480890166030c41c8907123224540cc88ea8187030c4a08943121627bc47c40c3800a306c3b2875d0186242441b83f30c35030e0f0831d11e902ae002850301ca0b7c0da866b00990296002833706220392051c6c7028606ac149408784ae093a03cc323022a0c7a036c23b01ae0cdc0db806d01ee01e4052830c80f3031403680ab0146001403c8e1715f2002203cc06d018a0294827820101ae0cd400280eb03ae37146378e010186081c04380fb023201e207dcd0d004a03ec70f811b0866359c26682cd0ee637c437e82af008e36c207bc0f703ae343207bc9e11c4d035e06280c3066a4192062c22b046102ae115820880db08ac11d83f101ee001400484e7045608ec0018001066a1aa43568a9f0db20284281874d100e044423380c501ad00fe0558001007e0d642c981bb00da0e6c11a8179034205c47f583bf07d207e40ef852120a23f6c19d41718b26000403683c5007e0d641cd823502f20684055809302e20f4a12dc34f022e0c2c421882682f3164c0dd806d02f102ae2c981bb00da02ac0bccfdb068102ae01f839b0b260eb4000836703760ca403681db03aa02ac25184e11fb6006c0bc8093019e20cc241403f86ce164c0dd82ad0bd201b41d38001009a0114031859306521acc2b98fdb15ee0934127878520262b74791825b064e2bb419082f11f92124401f84b50e72025e4dd81e8807f270422b803e80db164c00085c50b8e17b40778097012601b41b38329009a0b64000804d017605e407281db06910cae2e382ef0ade0112036c0010b861b242c985c50782025c25a806d1dde3aac2f68367017601344d581830cb612a443e40ab81562f22194c553071d02c60018175030202c218ac03b061b11642b3430983ae0b52182c005120502860508ffc85c7000c00d822b05c50bfe7b880e98d4203a2138c229000604ac13842f987320e7c010840685c7)) (q (ReplayFast.packedGroup 6 0x136c5a9401381de001403a85550b620dd44a48b09001600b405680230aaa00142ec837710ba004c07186bf0d5a1aa401a82b481df000441d40eb874a0d42070c33b00160ce2062c0010189035e35683ea818f171c2e185c506aa03ba05fc00518cd02f63af89f31e0a0342057c00500e902460d2899680eb02bc03a8e2708ba02f203acd670c42149c6b382cf1be218840c38a550cae174c13485950642031c0489019039e01d2057c0af1ace149c0578a55015e389c6b380bf00720aec17240bf870a0a8c00882ba815f02fc6868f19015d02fe08e80bd9ace34341638de10c26006478b83430ba6178408940bb830a006a057cdf104d6359c16082cf1bc2389c086845d0c26162442d85d28143002c04085b0813b0ac43e6409b8032296a02ac18700a9025e1608de6811f35bc046c2c91bcd019e09083b680c30064080405f80ce15ac02f824f05d23acc030808d0ad6192c09d800b0c6d01862b5806700be093c1748eb300c207a2033c56b00be093c1748eb3011e019c0f4408f8ad6017c12782e91d661174046c0050769019e030856b00be093c1748eb3000a117452440618ad6192c02f824f05d23acc09d800b000a18dc5244059838a073c05b4055821a3afa024c7c5074618944c583ef134d008e0118453088a0e4c1cf837306e2012440d89610b8a080402a82350be901567f585ad02820d8415682828093008c245803b80020f72014c14f1305008e1c9802d091600a4018800900462722018c30f138e0f8a016c009074203ca004c3a100aa075c02a803b061a00c401683630092123c0e38059045e00241c989bb0916121c28e8e7d0d7a14ac0308f4103d1018604d84b51dce0eec15380bf05690166016805500923ffa02ac0090159012600489c0805b00244e0803b073e01242fa855513ba02742b9802c809300240f3800900760154016844513ba14b402481a71f622a2a024c03b14661092016c393001200c41cf80cf00760c34258802d0092075c0548219037d00b61c98009019e00c401d830d08b6035c019802c80ab0e4c01d803100aa116c5c1805903ae086202cc6bd0d8e12441848a9d090207dc10381591dda066c44d825080ab1b24004839307c600ec1868031032901267fe804902d6035a024c03b00160dfc054820f03620652004c049001200c401d830d072601540058001007600140578709011a1d6c12881b90246359a02ac031073e00ec18680490002001407680891bf1012601d830d017500c60188049001308e4118848b1ffa0022029c00504450126024845307ce00c4349803b00c10126024803100760c3402980a11e8e0dfc07880d880a70154024803b061a00c400182f707261a4c18d8059088a0b54000813d00a6058c11b821280b312d425986c9011e0fec250405585c600c2024c0310006015418c803b201e1a4c0ee804902b5015602c855500a9016601d80310d260164030c04901b101661c980310e5e00040dc800501da389202ac0310d2600ec1868003072639f422d845306320124016872f0002014e0dc83d6809308dc00581c0806300c401d805900a61234245805503a2012202cc35f0091014e1cf8ffd0bea00ec0188053061a016400581d7078605ac26183d680b300ec018829103160c62029c1dd0522146c1af87ae806300ec186839f072607dc103817b1386018473e8ffd0a5214b42fa8eb100ce03840ee87f700b2291c054828d07ca02f41d486a505ce0b7c02985030062025a070ce7d0a563ff405680e101d60f9407c83e881d7026c153800505690386005900f02d600140768e3080c305ec01d830d0726122c24289c3040e00ec0f3815d07ca0b7c03040d79a76395c1688e72819f0f744b084c2818b002c2d840bb800202842d840b3986a099a053c0051a0902964fa83cd0f1e1e0a04bc63716ba04ec1ae40899c72196c71a401d8dee00742fa408185ee06244dd407785660be2038c10d145101b67c2854f0de209541214055847a0a4201ac16504fa085c2898475095d009e002828680331a8402a802700da000c00c80a505c2194c4ec835a80331a84355802720ba1a64354805500da006418a80031d7a000430987ef07e200d4295854f0c620e9c371849110a60504778891f063226ec0e98168806b0fc4001861307aa00d4812848500e20e9c18c82531dd101c60008280806b0fc434986cf000600044ec82f311ca26ec1284019804e006459080f28033001430987ef0d561aa400c803502822bb44e440358d52015c40340198c261fbc3558f950032111c3e340198d52015c355802700da000c75e86130fde3e5401a80550d4201c4170801880e3276419c40198c2618c405282bd0032099435489c8804f002c35080710672009c17b881f02f9009e35586a9001601c419c900f0c260af400c856300661a8434c89c91e4e09741318ea912fe166401481fb004e360413c8cd080e31aa403840558d5201dc040906f06660c8435480030626015483783330006226a040d06f06660c8435480330006226c001831304a101de83780718066015a025c6130aae116431c4033801602b2015c0810499009e6cb8e5b059a34fa005c00b01ae009c036833709ce0cd40198319005617d44dd8df100520944809846880670cdc01380d700160c6435586990d420cd400d854f02960e7c2bf80450b1a) (ReplayFast.packedGroup 6 0x2662042c00b0061000e00280c5007e000a040c03d1b69000e0048031001607740eb80030c6e1d3448f4003891a121424580c5001200c400581dd03ae013417b80750132025444a80030532031c3108343010a3b9c1bc80cd014a02040f640c7812a190402682f708ce0ffc782904b0a22047c3d98f1b0ff2177419240c5801200c400581dd03ae0bdc2bb80130e9a031403a891f091612142468467012a22541ff82990e65031601881d700120774009874d01ba247a003c00715710006000825a812b000404a409980020262060c001040902f600081c8815b000454040a9800205ca050c0010465027600083b8812700041ee408b8002045a041c0011f8502060008b3080ff00044e04049800202a2021c001107500b6000886080070004001803103a20dec0eb8225066200b40684031800202b2001c001015a00042238013007e074432386bd0a3a001404540018002000c18c83f1046e00040268030800308ec0008013000a000c196400187e203cc000892707e2001402480af000606e4052838900fe08dc44a89251242010c486407f809202bc1f880011f8206e2024c23b07e2012411c80c0805f00bc09487210ef21e441b78e3480ef00fc493405380a61bc400b8ed080a70ccc01986f1002e065c2fb404182a2010406340498002035c2d84041874a00fe00b85f4807b0b5c04e4037807a02f2014c5b1002f00dc057803f00a600140268017091a02840248ded0002122c0c48117090a002c2ea85b3164e164c6de8def079a22540208029130d014e02980378afa00da029c01700160ab42f4804d03120bec5938f4f006e0e94075805f024a0a7c06386530142014c2484037802200da00bc011002e17b401bc0490105005e01f80af0002005c57b83dc802f01dc15685e9015e001401b8001009201342a685ef073e06ec07588250b2608fc12680170916033a00bc0170026020448f848304b204dc247835680ef1bc410885f8806f013410081f9006e1bc403b85f90af603ac073829680ef01242f68011010500de02485e9006e17b47a78555010500de15685e9007e024c0fc8201015e0124026800500ee1bdc1b1848f090e122c7ef8e97002200dc4a7891f13760a5427540778002033a01fc0490b8a258403b85f90de200fa012ce2f1c0a31cc0128e0f0abe3812031c39b0195012606480c50002013403f800507260ab402280630af20122065c393180a0112064c39b018a01341c98045007e0bd2062c04d0b521bc42d38393018a17141cd804500c6103408740c587260134062839b008903161c985a70de216a4026857500c60df420681ff1eb21ad42bc826f090a12242e3800b02ee0ecc356813b0c260312041c07f074d020635f847504f901e668a806d9ade0b346fc4061804a0db201dc1390ece0424248401380f2020401d8013137500ee036803b0102032c1d2839f0a9e03a4022897f00c23ca417789e902f90206036803b074a0e7c2a780cb010203a4022897f00c216341394081810201e431085770026001410f88591219020603c848f201e02da03cc6ab00db00ec03683a5073e153c24580830c660ebc37b832b02d901b601d80af1ee2000417c83dc80773c6402680af000a0e641cf82ff000201b43088c8d00f2247c246848b0076033a02fc56b0c96020402f40c780de3caa062c1b3123d02ce2fc82b30bed02564cd885f07e62662024c3dd00e9004e246839f000a247c06380130e9a184403c4013891e1234002891f018e14b4299800307320e7c1d2818702ea060402480b3018a3a4c04a8eed0dea004a059c2110b65012629685330a6201240598258818f0014244848d073e031c678906b04b1031e002848d073e41ac3a640c582be0014037817f030e37b46f58c671bf20afc110403b8afa0e7c1d2804f00761bdc8078fdf0bee07dc7a780c709fa0fb2027c58d07320be425e881b009e3aec10386f9089e0c5a027c70f00410136008804f009901a62468068816f26ec029404f8002013c00085b100160fc406280f3000a02dc07240c58476091406c8001153e03140648005129a02dc509850281931aa4000873c8107020c775405980b2059a05ec10d08b63afc037813e816f000c18140a580120e9a051c009008901be09581330262123c001817500de002c05184110c6e03241988345014a075c22640a380de05d409581310452071405b8f570416028a037c13300de002c31b81d709a101be0ba812b0262165403740138c6e01d40098b5d05fa37ea019c001006501262968048814b10a45ae407f87ee001403f801b030a0392045c4c300e901fe00d8553091a21a2024c5330c2607ba01bc5530c7500d643e8cba80630304079402d8a16051a011c39f0022001403a85f5005a130c24783a1005a00442fa800500ea20ec261800901160afa00ec39f002217d2009c85112b20fcc4ad4011800a01d400980d307260074008803100fd0076002807500462132008c013073e175400280750aaa0e84004839300460ddc008801d006a17141f185f90de20d9a01ac0d3000a2be401a809f01be230463c800b009100d66608c2b198e32fc665853b13aa3a944fa401d8aaa001403a802306ee00441c9800907420e7c2b986b300262bdc2438365003a00d41558413081202f401b80df1982331c0528cbe806b164c1b38af9078e))) (q (q (ReplayFast.packedGroup 5 0x3722003cd6f059e0b0471c809b1bcd000e0018e35002638e40038d14800734540018e39000f0b4c6b740038036382468a857700f227dc3098003000e131c27782dd041a38ac00e894d086606b41988759005d001e68a801718ee006c0398e090eaa1df438a87730e3601e46da800700c9000e001801b00f2005c63b8cc900ae003c2778db4800701e468a8d6f05a638e44fb86130006007c02b84ee8007000c03c401f803601cc00b8e0918ee294c6da401d81fe03f47158edb1bcd006e6b78d1505a627dc0258e38802f006c68a818d00d9005604780711b69003e2b080d501b6037c00f804716c601cc7048f010e0a255437287730e362ae412081450f921fb43f98757018628f4081807a8003007401f80130002005c0078015089a0b2c1db80dd00f9005601080af002a0d8c04940158046001400a89bb007e004c0008039091613ac48f4015804202bc2478092801f00fc1d28003001e1234002801500260cb200ac0050012003c21480170baa0084031817d017e37ac6fc8df71bda150c03087750e062752007c009008a009402c805b00761bdc1b2802b001e005402480bd1ffd009603b80b11e7a0104004804500a601dc0588009008a1c3c79e8041000a00cc2ea90350492076427a813d0049010602082290326028a03bc5c70cde01dc0028033033d01de0378082807700ec248406b8bba01da032cc771ade01ac6da405f99ca0b046814001802e000202dc0170b19016600b81ea806b00a43548035002e132a01ac04d000a00a400580e5015a030401a404f820a024201dc4870073008404980ae804300fc17c80130076001401c85c5091a0e7c1cc802101660ae403484828077005c027803e8073005c2fa800180763d8c1d2839f008a00e4000858d00bd000617c80af0002122c049400181160be401d80af00b2121c0004059816e124201cc3a5073e01142bd808b0072122c37b81371da2093201cc08b00720be401d80af000300042ac4039874a0e7c022857b0072016435f86c1206a0934127866f00c901661d2839f008a3b44029d0351f6500ee2bd808b074a0e7c4bf803b008a092c7d9805b02ae016201dc01300a60e7c06e80f50436403c009839f01ba0e6404581d70072163401d405f807215ac0e681c300be021c0da825700c9022e0c382f9091a02c41d2839f030e01142b5818100de004c402824f07321cec04a808b021606a44f98307123e0d2c247845e8117061c1d2839f008a02c4045809584be02844e4408b874a0e7c0c380450ad601bc402824f0732172c0c0824d0e76001408e8577015e0644183891f1182022c7ef85191da1022e0458f510172) (ReplayFast.packedGroup 4 0x140c28007193601bc0604011876e10f4165400d801a002c25d400d802a003400280a700220b0c006c04d001a02141db400d80163c64006401580163af4006c00d0275004600c805e80030004076400f8742003c0088009198d00461b58042801f0004493807500221774001400d800a122c00b800b0062003c00d821b001a35ac00a8c9a8037122c00b800b001e006c246817c803700c465d845f002a37d200bc00b091a00d401888c100ce225200ac8c1013a130404f802c801f001400a8449001d005633b84df20a212d407081f50dea3bb40268618801f137c007850315ce013a007c00f009a0392007c4df0c321bd40709051026a3b6c7a380e501560b7c034844e801b017402680a9000f000c13c8007089a3c6400b8cbb058232e2003c00304f2001c1678cba800f18840018007194a009c13c8a5104360cf400189ed006e015c26b8071197a089c05a803d1955001e0018279002611341678a51001a411a001c00718ee02ec0014007802a37e40078007011235bc0018097002f015c2b14015801e001c71a80031e3238e44e4821b1c6200547048437011e015c0388081044d00560018f191c7235bc02a808c801f02b4001400d800202a402b800d0a15001e00180ad073e382403a80031992001c6fc80131ade38e41368051002a)) (q (ReplayFast.packedGroup 1 0xd4005844d00220e7c007400b806a002400987d3000a000c035807480130024246891e801300240038005085200c403f800b0c6e1d32003c0ad006a) (ReplayFast.packedGroup 0 0x7001a00a40038005000600340004007891a00240038005123e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27706 : (runProg 6 (evenMask 217) (s27706,get4 s27706 0) p27706).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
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
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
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
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4217 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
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
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [30, 46] 0 1 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5946 := (m.poolC false [53] [30, 46] 0 1 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5973 := (m.poolC false [3, 23] [30] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6177 := (m.poolC false [17, 23] [30] 0 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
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
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6393 := (m.poolC false [23, 53] [30] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6419 := (m.poolC false [24, 36] [46] 0 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h26 h38 h82 h84 h86 h88 h90 h94 h100 h102 h104 h108 h124
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u30 := (R u94 Z1500 94)
  have u36 := (R u100 Z1818 100)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R (R (R (R Z4217 u20 20) u38 38) u84 84) u102 102)
  have u81 := (R (R (R (R Z4218 u20 20) u38 38) u84 84) u102 102)
  have u33 := (R (R (R (R Z4219 u20 20) u38 38) u84 84) u102 102)
  have u97 := (R (R (R (R Z4220 u20 20) u38 38) u84 84) u102 102)
  have u22 := (R (R (R (R (R Z5199 u20 20) u38 38) u84 84) u86 86) u102 102)
  have u60 := (R (R (R (R (R Z5283 u20 20) u38 38) u84 84) u102 102) u124 124)
  have good : Claims4 f s27706 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3863,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u79 Z748 79),Z5968,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2084,(R Z6652 u104 104),Z2084,Z2084⟩,⟨(R u49 Z2921 49),(R (R Z7524 u88 88) u104 104),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u1 Z206 1),Z4906,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1139,Z6112,Z1139,Z1139⟩,⟨Z2241,(R Z6822 u104 104),Z2241,Z2241⟩,(R u127 Z3165 127)⟩,⟨⟨(R u1 Z421 1),(R (R Z5240 u20 20) u84 84),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u60 Z1401 60),(R Z6231 u82 82),(R u60 Z1401 60),(R u60 Z1401 60)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z7081,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3319⟩,⟨⟨(R u108 Z604 108),(R (R Z5789 u38 38) u102 102),(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R (R Z1786 u33 33) u36 36),Z6436,(R (R Z1786 u33 33) u36 36),(R (R Z1786 u33 33) u36 36)⟩,⟨Z2700,(R (R Z7231 u82 82) u104 104),Z2700,Z2700⟩,Z3644⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4734 u20 20) u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u15 Z765 15),Z6016,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R Z2131 u97 97),Z6707,(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨Z2965,(R (R Z7548 u88 88) u104 104),Z2965,Z2965⟩⟩,⟨⟨(R Z269 u38 38),Z5008,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u22 Z1196 22),Z6140,(R u22 Z1196 22),(R u22 Z1196 22)⟩,⟨Z2314,(R (R Z6910 u82 82) u104 104),Z2314,Z2314⟩,(R u94 Z3216 94)⟩,⟨⟨(R u26 Z471 26),(R (R (R (R Z5279 u20 20) u38 38) u84 84) u102 102),(R u26 Z471 26),(R u26 Z471 26)⟩,⟨(R u94 Z1478 94),Z6290,(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R u49 Z2514 49),Z7101,(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3417⟩,⟨⟨(R u79 Z648 79),(R (R Z5808 u38 38) u102 102),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u108 (R u100 Z1859 100) 108),Z6540,(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,⟨Z2753,(R Z7290 u82 82),Z2753,Z2753⟩,Z3692⟩⟩,⟨⟨⟨Z88,(R (R Z4778 u20 20) u84 84),Z88,Z88⟩,⟨(R (R Z940 u17 17) u20 20),(R Z6046 u88 88),(R (R Z940 u17 17) u20 20),(R (R Z940 u17 17) u20 20)⟩,⟨(R Z2159 u44 44),Z6747,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u63 (R u60 Z3024 60) 63),(R Z7617 u104 104),(R u63 (R u60 Z3024 60) 63),(R u63 (R u60 Z3024 60) 63)⟩⟩,⟨⟨(R u79 Z331 79),(R (R (R (R Z5064 u20 20) u38 38) u84 84) u102 102),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u26 Z1290 26),(R (R Z6177 u82 82) u88 88),(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨Z2352,(R Z6951 u88 88),Z2352,Z2352⟩,(R u127 Z3250 127)⟩,⟨⟨(R Z511 u90 90),(R (R Z5304 u20 20) u84 84),(R Z511 u90 90),(R Z511 u90 90)⟩,⟨(R u94 (R (R Z1552 u86 86) u90 90) 94),(R Z6354 u88 88),(R u94 (R (R Z1552 u86 86) u90 90) 94),(R u94 (R (R Z1552 u86 86) u90 90) 94)⟩,⟨(R u49 Z2546 49),(R Z7157 u104 104),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3500⟩,⟨⟨(R Z697 u30 30),Z5844,(R Z697 u30 30),(R Z697 u30 30)⟩,⟨(R (R Z1918 u97 97) u102 102),(R Z6574 u104 104),(R (R Z1918 u97 97) u102 102),(R (R Z1918 u97 97) u102 102)⟩,⟨(R u127 Z2834 127),(R Z7402 u88 88),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4871 u38 38) u102 102),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R Z1072 u81 81) u86 86),Z6079,(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,⟨Z2180,Z6791,Z2180,Z2180⟩,⟨(R u60 (R Z3095 u44 44) 60),Z7677,(R u60 (R Z3095 u44 44) 60),(R u60 (R Z3095 u44 44) 60)⟩⟩,⟨⟨Z368,(R (R Z5164 u38 38) u102 102),Z368,Z368⟩,⟨Z1371,(R Z6204 u82 82),Z1371,Z1371⟩,⟨Z2381,Z7036,Z2381,Z2381⟩,(R u63 Z3267 63)⟩,⟨⟨Z567,(R (R Z5672 u38 38) u102 102),Z567,Z567⟩,⟨(R u94 Z1645 94),(R Z6392 u88 88),(R u94 Z1645 94),(R u94 Z1645 94)⟩,⟨(R u49 Z2598 49),(R (R Z7205 u82 82) u88 88),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3595⟩,⟨⟨(R u15 Z726 15),Z5930,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z2019,Z6607,Z2019,Z2019⟩,⟨Z2873,(R (R Z7494 u88 88) u104 104),Z2873,Z2873⟩,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3873,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u79 Z752 79),Z5990,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z2099,Z6664,Z2099,Z2099⟩,⟨(R u49 Z2930 49),(R Z7529 u88 88),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u65 Z221 65),Z4914,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1171,Z6118,Z1171,Z1171⟩,⟨(R u108 (R u100 Z2277 100) 108),Z6870,(R u108 (R u100 Z2277 100) 108),(R u108 (R u100 Z2277 100) 108)⟩,Z3189⟩,⟨⟨(R u65 Z434 65),(R (R Z5254 u20 20) u84 84),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u60 (R u26 Z1410 26) 60),Z6242,(R u60 (R u26 Z1410 26) 60),(R u60 (R u26 Z1410 26) 60)⟩,⟨Z2454,(R Z7086 u88 88),Z2454,Z2454⟩,Z3327⟩,⟨⟨(R u108 Z609 108),(R (R Z5793 u38 38) u102 102),(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R u100 Z1796 100),Z6446,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u49 Z2717 49),(R Z7253 u82 82),(R u49 Z2717 49),(R u49 Z2717 49)⟩,Z3651⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4747,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u79 Z785 79),Z6022,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z2136,Z6716,Z2136,Z2136⟩,⟨(R u60 (R u26 Z2980 26) 60),(R Z7553 u88 88),(R u60 (R u26 Z2980 26) 60),(R u60 (R u26 Z2980 26) 60)⟩⟩,⟨⟨(R Z295 u102 102),(R (R Z5024 u38 38) u102 102),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1235,Z6148,Z1235,Z1235⟩,⟨Z2330,(R Z6916 u82 82),Z2330,Z2330⟩,(R u94 Z3221 94)⟩,⟨⟨Z481,(R (R (R (R Z5284 u20 20) u38 38) u84 84) u102 102),Z481,Z481⟩,⟨(R u94 Z1482 94),Z6304,(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R u113 Z2525 113),Z7108,(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3434⟩,⟨⟨(R u79 Z660 79),(R (R Z5815 u38 38) u102 102),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1871,Z6555,Z1871,Z1871⟩,⟨Z2790,(R Z7308 u88 88),Z2790,Z2790⟩,Z3699⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4783 u20 20) u84 84),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R Z964 u81 81) u84 84),Z6051,(R (R Z964 u81 81) u84 84),(R (R Z964 u81 81) u84 84)⟩,⟨(R u108 Z2166 108),(R Z6756 u82 82),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u63 Z3037 63),Z7632,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z5068 u20 20) u84 84),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u26 Z1297 26),(R Z6182 u82 82),(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨Z2360,(R Z6957 u88 88),Z2360,Z2360⟩,(R u127 Z3254 127)⟩,⟨⟨(R u15 Z525 15),Z5461,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z6370 u88 88),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2550 49),Z7170,(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3531⟩,⟨⟨Z706,Z5851,Z706,Z706⟩,⟨(R Z1923 u97 97),Z6586,(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨(R u127 Z2846 127),(R Z7409 u88 88),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3761⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z4877,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R u22 Z1079 22),Z6091,(R u22 Z1079 22),(R u22 Z1079 22)⟩,⟨Z2189,(R Z6796 u88 88),Z2189,Z2189⟩,⟨(R u63 Z3125 63),Z7764,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z377,Z5177,Z377,Z377⟩,⟨Z1381,(R Z6211 u82 82),Z1381,Z1381⟩,⟨Z2393,(R Z7043 u82 82),Z2393,Z2393⟩,(R u63 (R u60 Z3271 60) 63)⟩,⟨⟨(R Z588 u44 44),(R (R Z5718 u38 38) u102 102),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R (R (R Z1734 u33 33) u36 36) u38 38),(R Z6398 u88 88),(R (R (R Z1734 u33 33) u36 36) u38 38),(R (R (R Z1734 u33 33) u36 36) u38 38)⟩,⟨(R u113 Z2622 113),(R (R Z7209 u82 82) u88 88),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3616⟩,⟨⟨(R u15 Z731 15),Z5943,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z2028 u104 104),Z6618,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z2883,(R Z7500 u88 88),Z2883,Z2883⟩,Z3813⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3879,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u79 Z757 79),Z5999,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z2108 u33 33),Z6691,(R Z2108 u33 33),(R Z2108 u33 33)⟩,⟨(R u113 Z2946 113),(R Z7536 u88 88),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4924 u20 20) u84 84),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1179 u88 88),Z6130,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R (R u108 Z2291 108) u124 124),(R Z6884 u82 82),(R (R u108 Z2291 108) u124 124),(R (R u108 Z2291 108) u124 124)⟩,(R Z3200 u30 30)⟩,⟨⟨(R u65 Z446 65),(R (R Z5261 u20 20) u84 84),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u124 124),Z6256,(R (R (R Z1442 u84 84) u90 90) u124 124),(R (R (R Z1442 u84 84) u90 90) u124 124)⟩,⟨(R Z2476 u44 44),(R Z7091 u88 88),(R Z2476 u44 44),(R Z2476 u44 44)⟩,Z3353⟩,⟨⟨Z618,(R (R Z5798 u38 38) u102 102),Z618,Z618⟩,⟨(R Z1817 u97 97),Z6480,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R u113 Z2731 113),(R Z7264 u82 82),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3668⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4763,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u79 Z789 79),Z6028,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z2144,Z6729,Z2144,Z2144⟩,⟨Z3008,(R Z7562 u88 88),Z3008,Z3008⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z5030,(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨Z1273,Z6160,Z1273,Z1273⟩,⟨Z2342,Z6934,Z2342,Z2342⟩,(R u63 Z3233 63)⟩,⟨⟨Z496,(R (R Z5291 u20 20) u84 84),Z496,Z496⟩,⟨(R u94 Z1529 94),(R Z6322 u104 104),(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨(R u113 Z2531 113),Z7117,(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3454⟩,⟨⟨Z680,Z5820,Z680,Z680⟩,⟨Z1891,Z6560,Z1891,Z1891⟩,⟨(R (R Z2803 u86 86) u102 102),(R (R Z7313 u88 88) u104 104),(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩,Z3713⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4829 u38 38) u102 102),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z969 u81 81),Z6063,(R Z969 u81 81),(R Z969 u81 81)⟩,⟨Z2171,(R Z6762 u82 82),Z2171,Z2171⟩,⟨(R u127 Z3062 127),Z7651,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z349,(R (R Z5139 u38 38) u102 102),Z349,Z349⟩,⟨(R u26 Z1304 26),(R Z6194 u82 82),(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨(R Z2369 u38 38),(R Z6975 u104 104),(R Z2369 u38 38),(R Z2369 u38 38)⟩,(R u127 Z3258 127)⟩,⟨⟨(R u79 Z544 79),(R (R Z5589 u38 38) u102 102),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z6375 u88 88) u104 104),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2570 113),(R (R Z7188 u82 82) u88 88),(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3564⟩,⟨⟨(R u94 Z711 94),Z5870,(R u94 Z711 94),(R u94 Z711 94)⟩,⟨Z1983,Z6592,Z1983,Z1983⟩,⟨(R u127 Z2852 127),Z7433,(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3765⟩⟩,⟨⟨⟨(R u100 Z180 100),Z4885,(R u100 Z180 100),(R u100 Z180 100)⟩,⟨(R u22 Z1086 22),Z6098,(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨(R Z2214 u44 44),(R Z6800 u88 88),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u63 Z3140 63),(R Z7828 u104 104),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R Z401 u104 104),(R (R Z5215 u20 20) u84 84),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1390,(R Z6220 u82 82),Z1390,Z1390⟩,⟨(R Z2398 u102 102),(R Z7049 u82 82),(R Z2398 u102 102),(R Z2398 u102 102)⟩,(R u127 Z3292 127)⟩,⟨⟨Z593,(R (R Z5722 u38 38) u102 102),Z593,Z593⟩,⟨(R u100 Z1752 100),Z6404,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u113 Z2634 113),(R (R Z7214 u82 82) u88 88),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3620⟩,⟨⟨(R u15 Z737 15),Z5955,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z2040,Z6624,Z2040,Z2040⟩,⟨(R Z2906 u104 104),(R (R Z7505 u88 88) u104 104),(R Z2906 u104 104),(R Z2906 u104 104)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3883,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u15 Z761 15),Z6007,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2116,Z6700,Z2116,Z2116⟩,⟨(R u113 Z2955 113),(R Z7543 u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4934 u20 20) u84 84),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u22 Z1186 22),Z6135,(R u22 Z1186 22),(R u22 Z1186 22)⟩,⟨Z2302,(R Z6902 u82 82),Z2302,Z2302⟩,(R u94 Z3210 94)⟩,⟨⟨(R u65 Z452 65),(R (R Z5265 u20 20) u84 84),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R (R (R Z1446 u84 84) u90 90) u124 124),Z6272,(R (R (R Z1446 u84 84) u90 90) u124 124),(R (R (R Z1446 u84 84) u90 90) u124 124)⟩,⟨(R u108 Z2492 108),Z7095,(R u108 Z2492 108),(R u108 Z2492 108)⟩,Z3380⟩,⟨⟨(R u15 Z634 15),(R (R Z5803 u38 38) u102 102),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u108 (R u100 Z1852 100) 108),Z6492,(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,⟨(R u113 Z2739 113),(R (R Z7277 u82 82) u104 104),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3686⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4773 u20 20) u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u79 Z793 79),(R Z6034 u82 82),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2154,Z6735,Z2154,Z2154⟩,⟨(R (R Z3015 u90 90) u124 124),(R Z7566 u88 88),(R (R Z3015 u90 90) u124 124),(R (R Z3015 u90 90) u124 124)⟩⟩,⟨⟨(R u15 Z315 15),Z5038,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R (R Z1283 u81 81) u90 90),(R Z6170 u82 82),(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨Z2347,(R Z6946 u88 88),Z2347,Z2347⟩,(R u63 Z3242 63)⟩,⟨⟨Z507,(R (R Z5295 u20 20) u84 84),Z507,Z507⟩,⟨(R u94 (R (R Z1547 u86 86) u90 90) 94),Z6343,(R u94 (R (R Z1547 u86 86) u90 90) 94),(R u94 (R (R Z1547 u86 86) u90 90) 94)⟩,⟨(R u49 Z2542 49),Z7144,(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3463⟩,⟨⟨(R Z692 u30 30),Z5828,(R Z692 u30 30),(R Z692 u30 30)⟩,⟨(R (R Z1896 u33 33) u38 38),Z6567,(R (R Z1896 u33 33) u38 38),(R (R Z1896 u33 33) u38 38)⟩,⟨(R u63 Z2814 63),Z7330,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3722⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4856,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1039,Z6068,Z1039,Z1039⟩,⟨(R u108 Z2176 108),Z6769,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R u60 Z3082 60),(R Z7670 u104 104),(R u60 Z3082 60),(R u60 Z3082 60)⟩⟩,⟨⟨Z360,(R (R Z5159 u38 38) u102 102),Z360,Z360⟩,⟨Z1364,(R Z6199 u82 82),Z1364,Z1364⟩,⟨Z2375,Z6999,Z2375,Z2375⟩,(R u127 Z3262 127)⟩,⟨⟨(R u79 Z556 79),(R (R Z5621 u38 38) u102 102),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z1629 u30 30),(R Z6387 u88 88),(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R Z2593 u82 82),(R Z7200 u82 82),(R Z2593 u82 82),(R Z2593 u82 82)⟩,Z3578⟩,⟨⟨Z715,Z5914,Z715,Z715⟩,⟨Z2001,Z6599,Z2001,Z2001⟩,⟨Z2862,Z7485,Z2862,Z2862⟩,Z3774⟩⟩,⟨⟨⟨Z194,Z4893,Z194,Z194⟩,⟨(R u22 Z1095 22),(R Z6104 u82 82),(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨(R u108 Z2223 108),(R Z6805 u88 88),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u127 Z3154 127),Z7852,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),(R (R Z5219 u20 20) u84 84),(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨(R u26 Z1395 26),(R Z6226 u82 82),(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z7054 u88 88),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,(R u127 Z3299 127)⟩,⟨⟨(R u108 Z600 108),Z5740,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1765,Z6419,Z1765,Z1765⟩,⟨(R (R Z2670 u20 20) u36 36),(R (R Z7220 u82 82) u104 104),(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,Z3637⟩,⟨⟨(R u79 Z744 79),Z5960,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R (R Z2053 u36 36) u38 38),(R Z6638 u104 104),(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R (R Z2910 u88 88) u104 104),(R Z7510 u88 88),(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3864,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u79 Z749 79),(R Z5973 u88 88),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z2086,Z6659,Z2086,Z2086⟩,⟨(R u49 Z2926 49),(R Z7525 u88 88),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u1 Z211 1),Z4910,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1153,(R Z6114 u88 88),Z1153,Z1153⟩,⟨(R u108 Z2269 108),Z6826,(R u108 Z2269 108),(R u108 Z2269 108)⟩,(R u127 Z3166 127)⟩,⟨⟨(R u1 Z423 1),(R (R Z5243 u20 20) u84 84),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R u60 Z1404 60),(R Z6232 u82 82),(R u60 Z1404 60),(R u60 Z1404 60)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z7082 u88 88),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3320⟩,⟨⟨Z605,(R (R Z5790 u38 38) u102 102),Z605,Z605⟩,⟨(R (R Z1787 u33 33) u36 36),Z6440,(R (R Z1787 u33 33) u36 36),(R (R Z1787 u33 33) u36 36)⟩,⟨(R u49 Z2706 49),(R Z7236 u82 82),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3645⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4738,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u15 Z766 15),Z6018,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z2133 u97 97),Z6708,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨(R u60 (R u26 Z2969 26) 60),(R (R Z7549 u88 88) u104 104),(R u60 (R u26 Z2969 26) 60),(R u60 (R u26 Z2969 26) 60)⟩⟩,⟨⟨Z275,(R (R Z5021 u38 38) u102 102),Z275,Z275⟩,⟨(R u22 Z1197 22),(R Z6142 u104 104),(R u22 Z1197 22),(R u22 Z1197 22)⟩,⟨Z2326,(R Z6913 u82 82),Z2326,Z2326⟩,(R u94 Z3218 94)⟩,⟨⟨Z472,(R (R (R (R Z5280 u20 20) u38 38) u84 84) u102 102),Z472,Z472⟩,⟨(R u94 Z1479 94),Z6292,(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R u49 Z2515 49),Z7104,(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3420⟩,⟨⟨(R u79 Z656 79),(R (R Z5810 u38 38) u102 102),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u100 Z1860 100),(R Z6544 u104 104),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u22 Z2768 22),(R Z7291 u82 82),(R u22 Z2768 22),(R u22 Z2768 22)⟩,Z3694⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4779 u20 20) u84 84),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R Z941 u17 17) u20 20),(R Z6047 u88 88),(R (R Z941 u17 17) u20 20),(R (R Z941 u17 17) u20 20)⟩,⟨(R u108 Z2163 108),(R Z6749 u82 82),(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨(R u63 (R u60 Z3025 60) 63),Z7622,(R u63 (R u60 Z3025 60) 63),(R u63 (R u60 Z3025 60) 63)⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z5065 u20 20) u84 84),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u26 Z1291 26),(R (R Z6178 u82 82) u88 88),(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨Z2354,(R (R Z6952 u88 88) u104 104),Z2354,Z2354⟩,(R u127 Z3251 127)⟩,⟨⟨Z512,(R (R Z5307 u20 20) u84 84),Z512,Z512⟩,⟨Z1553,(R Z6363 u88 88),Z1553,Z1553⟩,⟨(R u49 Z2547 49),Z7159,(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3506⟩,⟨⟨Z702,Z5846,Z702,Z702⟩,⟨(R (R Z1919 u97 97) u102 102),Z6578,(R (R Z1919 u97 97) u102 102),(R (R Z1919 u97 97) u102 102)⟩,⟨(R u127 Z2837 127),(R Z7403 u88 88),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4872 u38 38) u102 102),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z1074 u81 81) u86 86),Z6080,(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,⟨Z2181,Z6792,Z2181,Z2181⟩,⟨(R u60 (R Z3096 u44 44) 60),Z7684,(R u60 (R Z3096 u44 44) 60),(R u60 (R Z3096 u44 44) 60)⟩⟩,⟨⟨Z369,Z5166,Z369,Z369⟩,⟨Z1375,(R (R Z6206 u82 82) u104 104),Z1375,Z1375⟩,⟨Z2384,(R Z7038 u82 82),Z2384,Z2384⟩,(R u63 Z3268 63)⟩,⟨⟨Z576,(R (R Z5674 u38 38) u102 102),Z576,Z576⟩,⟨(R Z1657 u88 88),(R Z6393 u88 88),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u49 Z2606 49),(R (R Z7206 u82 82) u88 88),(R u49 Z2606 49),(R u49 Z2606 49)⟩,Z3613⟩,⟨⟨(R u15 Z727 15),Z5938,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z2024 u104 104),Z6608,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2875,(R Z7497 u88 88),Z2875,Z2875⟩,Z3800⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3874,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u79 Z753 79),Z5994,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z2104 u33 33),Z6667,(R Z2104 u33 33),(R Z2104 u33 33)⟩,⟨(R u49 Z2932 49),(R Z7530 u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z225 65),Z4917,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1174,Z6120,Z1174,Z1174⟩,⟨(R u108 (R u100 Z2279 100) 108),Z6873,(R u108 (R u100 Z2279 100) 108),(R u108 (R u100 Z2279 100) 108)⟩,Z3191⟩,⟨⟨(R u65 Z437 65),(R (R Z5255 u20 20) u84 84),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u60 Z1413 60),Z6244,(R u60 Z1413 60),(R u60 Z1413 60)⟩,⟨Z2468,(R Z7087 u88 88),Z2468,Z2468⟩,Z3328⟩,⟨⟨(R u108 Z610 108),(R (R Z5795 u38 38) u102 102),(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u100 Z1797 100),Z6448,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u49 Z2719 49),(R Z7254 u82 82),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3661⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4750,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u79 Z786 79),Z6023,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2141,(R Z6717 u88 88),Z2141,Z2141⟩,⟨(R u60 (R u26 Z2981 26) 60),(R Z7555 u88 88),(R u60 (R u26 Z2981 26) 60),(R u60 (R u26 Z2981 26) 60)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),(R (R Z5025 u38 38) u102 102),(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨(R u26 Z1236 26),Z6155,(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2338,(R Z6918 u88 88),Z2338,Z2338⟩,(R u94 Z3222 94)⟩,⟨⟨Z486,(R (R Z5285 u20 20) u84 84),Z486,Z486⟩,⟨Z1490,Z6311,Z1490,Z1490⟩,⟨(R u113 Z2526 113),(R Z7111 u104 104),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3437⟩,⟨⟨Z669,Z5817,Z669,Z669⟩,⟨Z1885,Z6556,Z1885,Z1885⟩,⟨(R Z2800 u102 102),(R Z7310 u88 88),(R Z2800 u102 102),(R Z2800 u102 102)⟩,Z3701⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4802,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R (R Z965 u81 81) u84 84),Z6052,(R (R Z965 u81 81) u84 84),(R (R Z965 u81 81) u84 84)⟩,⟨Z2168,(R (R Z6757 u82 82) u104 104),Z2168,Z2168⟩,⟨(R u127 Z3056 127),(R Z7645 u104 104),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z5070 u20 20) u84 84),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u26 Z1298 26),(R Z6184 u82 82),(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨Z2361,(R Z6958 u88 88),Z2361,Z2361⟩,(R u127 Z3255 127)⟩,⟨⟨(R u15 Z531 15),(R (R Z5473 u38 38) u102 102),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z6371 u88 88),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2551 49),Z7171,(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3536⟩,⟨⟨(R u94 Z707 94),Z5853,(R u94 Z707 94),(R u94 Z707 94)⟩,⟨Z1977,Z6587,Z1977,Z1977⟩,⟨(R u127 Z2847 127),(R Z7410 u88 88),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3762⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z4878,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R u22 Z1080 22),Z6092,(R u22 Z1080 22),(R u22 Z1080 22)⟩,⟨Z2203,(R Z6797 u88 88),Z2203,Z2203⟩,⟨(R u63 Z3127 63),Z7765,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z380,(R (R Z5211 u20 20) u84 84),Z380,Z380⟩,⟨Z1387,(R Z6212 u82 82),Z1387,Z1387⟩,⟨(R Z2395 u102 102),(R Z7044 u82 82),(R Z2395 u102 102),(R Z2395 u102 102)⟩,(R u63 Z3272 63)⟩,⟨⟨(R Z589 u44 44),(R (R Z5719 u38 38) u102 102),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R (R (R Z1735 u33 33) u36 36) u38 38),(R Z6399 u88 88),(R (R (R Z1735 u33 33) u36 36) u38 38),(R (R (R Z1735 u33 33) u36 36) u38 38)⟩,⟨(R u113 Z2624 113),(R (R Z7211 u82 82) u88 88),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3617⟩,⟨⟨(R u15 Z732 15),Z5946,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z2029,Z6619,Z2029,Z2029⟩,⟨Z2884,(R Z7502 u88 88),Z2884,Z2884⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3880,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z758,Z6000,Z758,Z758⟩,⟨(R Z2109 u33 33),Z6692,(R Z2109 u33 33),(R Z2109 u33 33)⟩,⟨(R u113 Z2947 113),(R Z7537 u88 88),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4926 u20 20) u84 84),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1180 u88 88),Z6131,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2295,(R Z6887 u88 88),Z2295,Z2295⟩,(R Z3201 u30 30)⟩,⟨⟨(R u65 Z447 65),(R (R Z5262 u20 20) u84 84),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R Z1443 u90 90) u124 124),Z6260,(R (R Z1443 u90 90) u124 124),(R (R Z1443 u90 90) u124 124)⟩,⟨(R Z2477 u44 44),(R Z7092 u88 88),(R Z2477 u44 44),(R Z2477 u44 44)⟩,Z3357⟩,⟨⟨(R u15 Z621 15),(R (R Z5799 u38 38) u102 102),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u108 (R u100 Z1846 100) 108),Z6484,(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,⟨(R u113 Z2732 113),(R (R Z7274 u82 82) u104 104),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3670⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4769 u20 20) u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u79 Z790 79),Z6030,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z2145,(R Z6731 u82 82),Z2145,Z2145⟩,⟨(R Z3012 u124 124),(R Z7563 u88 88),(R Z3012 u124 124),(R Z3012 u124 124)⟩⟩,⟨⟨Z300,Z5031,Z300,Z300⟩,⟨Z1274,Z6163,Z1274,Z1274⟩,⟨Z2343,(R Z6939 u104 104),Z2343,Z2343⟩,(R u63 Z3235 63)⟩,⟨⟨Z498,(R (R Z5292 u20 20) u84 84),Z498,Z498⟩,⟨(R u94 Z1530 94),Z6328,(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨(R u113 Z2534 113),Z7131,(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3456⟩,⟨⟨Z684,Z5822,Z684,Z684⟩,⟨(R (R Z1892 u33 33) u38 38),Z6562,(R (R Z1892 u33 33) u38 38),(R (R Z1892 u33 33) u38 38)⟩,⟨(R (R Z2804 u86 86) u102 102),(R Z7317 u88 88),(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4835,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1023,Z6064,Z1023,Z1023⟩,⟨(R u108 Z2173 108),(R Z6763 u82 82),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u127 Z3063 127),Z7658,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z353,Z5144,Z353,Z353⟩,⟨(R u26 Z1308 26),(R Z6195 u82 82),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨(R Z2370 u38 38),Z6979,(R Z2370 u38 38),(R Z2370 u38 38)⟩,(R u127 Z3259 127)⟩,⟨⟨(R u79 Z545 79),(R (R Z5617 u38 38) u102 102),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z6376 u88 88) u104 104),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2572 113),(R Z7190 u82 82),(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3566⟩,⟨⟨Z712,Z5878,Z712,Z712⟩,⟨Z1984,Z6594,Z1984,Z1984⟩,⟨Z2855,Z7452,Z2855,Z2855⟩,Z3767⟩⟩,⟨⟨⟨(R u100 Z182 100),Z4886,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨(R u22 Z1088 22),Z6100,(R u22 Z1088 22),(R u22 Z1088 22)⟩,⟨(R u108 Z2217 108),(R Z6802 u88 88),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u127 Z3151 127),(R Z7829 u104 104),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R (R Z5216 u20 20) u84 84),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1392,(R Z6222 u82 82),Z1392,Z1392⟩,⟨(R Z2399 u102 102),(R Z7050 u82 82),(R Z2399 u102 102),(R Z2399 u102 102)⟩,(R u127 Z3293 127)⟩,⟨⟨Z594,(R (R Z5724 u38 38) u102 102),Z594,Z594⟩,⟨(R u100 Z1753 100),Z6412,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u113 Z2635 113),(R Z7215 u82 82),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3632⟩,⟨⟨(R u15 Z741 15),Z5956,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z2050,Z6628,Z2050,Z2050⟩,⟨(R Z2907 u88 88),(R Z7506 u88 88),(R Z2907 u88 88),(R Z2907 u88 88)⟩,Z3831⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3884,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R u15 Z762 15),Z6008,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2121,Z6702,Z2121,Z2121⟩,⟨(R u113 Z2956 113),(R Z7544 u88 88),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z247,Z4980,Z247,Z247⟩,⟨Z1190,Z6136,Z1190,Z1190⟩,⟨Z2303,(R (R Z6903 u82 82) u88 88),Z2303,Z2303⟩,(R u94 Z3212 94)⟩,⟨⟨Z455,(R (R Z5267 u20 20) u84 84),Z455,Z455⟩,⟨(R Z1469 u30 30),Z6280,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u108 Z2493 108),Z7097,(R u108 Z2493 108),(R u108 Z2493 108)⟩,Z3395⟩,⟨⟨(R u79 Z645 79),(R (R Z5804 u38 38) u102 102),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u108 (R u100 Z1853 100) 108),Z6535,(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,⟨(R u113 Z2743 113),(R Z7279 u82 82),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3689⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R (R Z4775 u20 20) u38 38) u84 84) u102 102),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u79 Z794 79),(R Z6035 u82 82),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z2155,(R Z6741 u104 104),Z2155,Z2155⟩,⟨(R Z3016 u90 90),Z7577,(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R u15 Z318 15),Z5047,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R (R Z1285 u81 81) u90 90),(R Z6172 u82 82),(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨Z2348,(R Z6947 u88 88),Z2348,Z2348⟩,(R u63 Z3247 63)⟩,⟨⟨(R Z508 u90 90),(R (R Z5297 u20 20) u84 84),(R Z508 u90 90),(R Z508 u90 90)⟩,⟨(R u94 (R (R Z1548 u86 86) u90 90) 94),Z6344,(R u94 (R (R Z1548 u86 86) u90 90) 94),(R u94 (R (R Z1548 u86 86) u90 90) 94)⟩,⟨(R u49 Z2543 49),(R Z7154 u104 104),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3465⟩,⟨⟨(R Z694 u30 30),Z5829,(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R Z1897 u33 33),Z6568,(R Z1897 u33 33),(R Z1897 u33 33)⟩,⟨(R u63 Z2815 63),(R Z7336 u104 104),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3724⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4868 u38 38) u102 102),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1063,Z6071,Z1063,Z1063⟩,⟨(R u108 Z2177 108),Z6770,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u60 Z3086 60),(R Z7671 u104 104),(R u60 Z3086 60),(R u60 Z3086 60)⟩⟩,⟨⟨Z364,(R (R Z5160 u38 38) u102 102),Z364,Z364⟩,⟨Z1366,(R Z6200 u82 82),Z1366,Z1366⟩,⟨Z2377,(R Z7018 u104 104),Z2377,Z2377⟩,(R u127 Z3263 127)⟩,⟨⟨(R u79 Z557 79),(R (R Z5622 u38 38) u102 102),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1630 u30 30),(R Z6388 u88 88),(R Z1630 u30 30),(R Z1630 u30 30)⟩,⟨Z2594,(R Z7201 u82 82),Z2594,Z2594⟩,Z3579⟩,⟨⟨(R u94 Z716 94),Z5915,(R u94 Z716 94),(R u94 Z716 94)⟩,⟨Z2002,Z6600,Z2002,Z2002⟩,⟨Z2865,Z7486,Z2865,Z2865⟩,Z3793⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4897,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R (R u22 Z1097 22) u30 30),Z6106,(R (R u22 Z1097 22) u30 30),(R (R u22 Z1097 22) u30 30)⟩,⟨(R u108 Z2224 108),Z6816,(R u108 Z2224 108),(R u108 Z2224 108)⟩,(R u127 Z3162 127)⟩,⟨⟨Z406,(R (R Z5221 u20 20) u84 84),Z406,Z406⟩,⟨(R u26 Z1397 26),(R Z6227 u82 82),(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z7066,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,(R u127 Z3300 127)⟩,⟨⟨(R u108 Z601 108),Z5744,(R u108 Z601 108),(R u108 Z601 108)⟩,⟨Z1782,Z6420,Z1782,Z1782⟩,⟨(R u100 Z2679 100),(R Z7224 u82 82),(R u100 Z2679 100),(R u100 Z2679 100)⟩,Z3639⟩,⟨⟨(R u79 Z745 79),(R Z5962 u82 82),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z2055 u36 36),(R Z6640 u104 104),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R (R Z2911 u88 88) u104 104),(R Z7511 u88 88),(R (R Z2911 u88 88) u104 104),(R (R Z2911 u88 88) u104 104)⟩,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3866,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u79 Z750 79),(R Z5974 u88 88),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z2095,Z6660,Z2095,Z2095⟩,⟨(R u49 Z2927 49),(R Z7527 u88 88),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u1 Z212 1),(R (R Z4912 u38 38) u102 102),(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1167,(R Z6115 u88 88),Z1167,Z1167⟩,⟨(R u108 (R u100 Z2270 100) 108),(R Z6865 u104 104),(R u108 (R u100 Z2270 100) 108),(R u108 (R u100 Z2270 100) 108)⟩,Z3175⟩,⟨⟨(R u1 Z424 1),(R (R Z5244 u20 20) u84 84),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u26 Z1406 26),Z6236,(R u26 Z1406 26),(R u26 Z1406 26)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z7083 u88 88),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3324⟩,⟨⟨(R u108 Z606 108),(R (R Z5791 u38 38) u102 102),(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R (R Z1788 u33 33) u36 36),Z6442,(R (R Z1788 u33 33) u36 36),(R (R Z1788 u33 33) u36 36)⟩,⟨(R u49 Z2707 49),(R Z7237 u82 82),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3647⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4740,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u15 Z767 15),Z6019,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z2134 u97 97),Z6713,(R Z2134 u97 97),(R Z2134 u97 97)⟩,⟨(R u60 Z2977 60),(R (R Z7550 u88 88) u104 104),(R u60 Z2977 60),(R u60 Z2977 60)⟩⟩,⟨⟨Z284,(R (R Z5022 u38 38) u102 102),Z284,Z284⟩,⟨(R u22 Z1198 22),(R Z6144 u104 104),(R u22 Z1198 22),(R u22 Z1198 22)⟩,⟨Z2327,(R Z6914 u82 82),Z2327,Z2327⟩,(R u94 Z3219 94)⟩,⟨⟨(R u26 Z475 26),(R (R (R (R Z5281 u20 20) u38 38) u84 84) u102 102),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨(R u94 Z1480 94),(R Z6294 u88 88),(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R u49 Z2518 49),Z7105,(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3432⟩,⟨⟨(R u79 Z657 79),(R (R Z5811 u38 38) u102 102),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u108 (R u100 Z1864 100) 108),Z6547,(R u108 (R u100 Z1864 100) 108),(R u108 (R u100 Z1864 100) 108)⟩,⟨(R Z2774 u38 38),(R Z7292 u82 82),(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3696⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4780 u20 20) u84 84),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z960,(R Z6048 u88 88),Z960,Z960⟩,⟨(R u108 Z2164 108),(R (R Z6750 u82 82) u88 88),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u63 Z3030 63),Z7630,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z5066 u20 20) u84 84),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u26 Z1292 26),(R (R Z6179 u82 82) u88 88),(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨Z2355,(R Z6955 u88 88),Z2355,Z2355⟩,(R u127 Z3252 127)⟩,⟨⟨(R u15 Z518 15),(R (R Z5311 u20 20) u84 84),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z6367 u88 88),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2548 49),Z7162,(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3527⟩,⟨⟨(R u94 Z703 94),Z5847,(R u94 Z703 94),(R u94 Z703 94)⟩,⟨(R (R Z1920 u97 97) u102 102),Z6579,(R (R Z1920 u97 97) u102 102),(R (R Z1920 u97 97) u102 102)⟩,⟨(R u127 Z2840 127),(R (R Z7404 u88 88) u104 104),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3759⟩⟩,⟨⟨⟨Z141,(R (R Z4873 u38 38) u102 102),Z141,Z141⟩,⟨(R Z1075 u81 81),Z6087,(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2182,(R Z6793 u88 88),Z2182,Z2182⟩,⟨(R u60 (R Z3097 u44 44) 60),Z7755,(R u60 (R Z3097 u44 44) 60),(R u60 (R Z3097 u44 44) 60)⟩⟩,⟨⟨Z371,Z5173,Z371,Z371⟩,⟨Z1376,(R (R Z6208 u82 82) u104 104),Z1376,Z1376⟩,⟨Z2386,(R (R Z7039 u82 82) u88 88),Z2386,Z2386⟩,(R u63 (R u60 Z3269 60) 63)⟩,⟨⟨Z579,Z5688,Z579,Z579⟩,⟨Z1712,(R Z6394 u88 88),Z1712,Z1712⟩,⟨(R u49 Z2610 49),(R (R Z7207 u82 82) u88 88),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3614⟩,⟨⟨(R u15 Z728 15),Z5939,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z2025 u104 104),Z6615,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z2878,(R Z7498 u88 88),Z2878,Z2878⟩,Z3803⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3875,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R u79 Z754 79),Z5996,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z2105 u33 33),Z6668,(R Z2105 u33 33),(R Z2105 u33 33)⟩,⟨(R u113 Z2940 113),(R (R Z7532 u88 88) u104 104),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u65 Z226 65),Z4918,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1176 u88 88),Z6122,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u108 (R u100 Z2283 100) 108),Z6880,(R u108 (R u100 Z2283 100) 108),(R u108 (R u100 Z2283 100) 108)⟩,Z3194⟩,⟨⟨(R u65 Z440 65),(R (R (R (R Z5259 u20 20) u38 38) u84 84) u102 102),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1426,Z6246,Z1426,Z1426⟩,⟨Z2469,(R (R Z7088 u88 88) u104 104),Z2469,Z2469⟩,Z3351⟩,⟨⟨(R u108 Z611 108),(R (R Z5796 u38 38) u102 102),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u100 Z1798 100),Z6460,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨Z2724,(R Z7255 u82 82),Z2724,Z2724⟩,Z3663⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4751 u20 20) u84 84),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u79 Z787 79),Z6026,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z2142,Z6719,Z2142,Z2142⟩,⟨(R u26 Z2984 26),(R Z7556 u88 88),(R u26 Z2984 26),(R u26 Z2984 26)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),(R (R Z5026 u38 38) u102 102),(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨(R u26 Z1239 26),Z6156,(R u26 Z1239 26),(R u26 Z1239 26)⟩,⟨Z2339,Z6920,Z2339,Z2339⟩,(R u94 Z3223 94)⟩,⟨⟨Z489,(R (R Z5288 u20 20) u84 84),Z489,Z489⟩,⟨Z1492,Z6316,Z1492,Z1492⟩,⟨(R u113 Z2527 113),Z7112,(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3439⟩,⟨⟨Z671,Z5818,Z671,Z671⟩,⟨Z1886,Z6558,Z1886,Z1886⟩,⟨(R Z2801 u86 86),(R Z7311 u88 88),(R Z2801 u86 86),(R Z2801 u86 86)⟩,Z3703⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4804 u38 38) u102 102),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R (R Z966 u81 81) u84 84),Z6056,(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,⟨Z2169,(R Z6760 u82 82),Z2169,Z2169⟩,⟨(R u127 Z3057 127),Z7646,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z5072 u20 20) u84 84),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u26 Z1302 26),(R Z6186 u82 82),(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨Z2364,Z6969,Z2364,Z2364⟩,(R u127 Z3256 127)⟩,⟨⟨(R u79 Z539 79),(R (R Z5475 u38 38) u102 102),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z6372 u88 88),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2568 113),Z7172,(R u113 Z2568 113),(R u113 Z2568 113)⟩,Z3538⟩,⟨⟨Z708,Z5856,Z708,Z708⟩,⟨Z1978,Z6588,Z1978,Z1978⟩,⟨(R u127 Z2849 127),Z7421,(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3763⟩⟩,⟨⟨⟨(R (R Z167 u20 20) u36 36),Z4879,(R (R Z167 u20 20) u36 36),(R (R Z167 u20 20) u36 36)⟩,⟨(R u22 Z1082 22),Z6095,(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨Z2204,(R Z6798 u88 88),Z2204,Z2204⟩,⟨(R u63 Z3128 63),Z7766,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z390,(R (R (R (R Z5213 u20 20) u38 38) u84 84) u102 102),Z390,Z390⟩,⟨Z1388,(R Z6218 u82 82),Z1388,Z1388⟩,⟨(R Z2396 u102 102),(R (R Z7046 u82 82) u104 104),(R Z2396 u102 102),(R Z2396 u102 102)⟩,(R u63 Z3273 63)⟩,⟨⟨(R Z590 u44 44),(R (R Z5720 u38 38) u102 102),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R (R Z1736 u33 33) u36 36),(R Z6400 u88 88),(R (R Z1736 u33 33) u36 36),(R (R Z1736 u33 33) u36 36)⟩,⟨(R u113 Z2632 113),(R (R Z7212 u82 82) u88 88),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3618⟩,⟨⟨(R u15 Z734 15),Z5947,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z2038,Z6620,Z2038,Z2038⟩,⟨Z2886,(R Z7503 u88 88),Z2886,Z2886⟩,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3881,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u15 Z759 15),(R Z6002 u104 104),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2110,Z6695,Z2110,Z2110⟩,⟨(R u113 Z2952 113),(R Z7538 u88 88),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z237 65),(R (R (R (R Z4928 u20 20) u38 38) u84 84) u102 102),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u22 Z1184 22),Z6132,(R u22 Z1184 22),(R u22 Z1184 22)⟩,⟨Z2300,Z6899,Z2300,Z2300⟩,(R Z3203 u30 30)⟩,⟨⟨(R u65 Z449 65),(R (R Z5263 u20 20) u84 84),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R (R Z1444 u84 84) u90 90) u124 124),Z6264,(R (R (R Z1444 u84 84) u90 90) u124 124),(R (R (R Z1444 u84 84) u90 90) u124 124)⟩,⟨Z2478,(R Z7093 u88 88),Z2478,Z2478⟩,Z3359⟩,⟨⟨(R u15 Z622 15),(R (R Z5801 u38 38) u102 102),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u100 Z1847 100),Z6488,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u113 Z2733 113),(R (R Z7275 u82 82) u104 104),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3680⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4771 u20 20) u84 84),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u79 Z791 79),Z6031,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z2146,Z6733,Z2146,Z2146⟩,⟨(R (R Z3013 u90 90) u124 124),(R Z7564 u88 88),(R (R Z3013 u90 90) u124 124),(R (R Z3013 u90 90) u124 124)⟩⟩,⟨⟨(R u15 Z308 15),Z5032,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1277,Z6164,Z1277,Z1277⟩,⟨Z2344,Z6944,Z2344,Z2344⟩,(R u63 Z3237 63)⟩,⟨⟨Z500,(R (R Z5293 u20 20) u84 84),Z500,Z500⟩,⟨(R u94 Z1536 94),Z6336,(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u113 (R (R Z2540 u81 81) u97 97) 113),Z7133,(R u113 (R (R Z2540 u81 81) u97 97) 113),(R u113 (R (R Z2540 u81 81) u97 97) 113)⟩,Z3458⟩,⟨⟨Z686,Z5823,Z686,Z686⟩,⟨(R (R Z1893 u33 33) u38 38),Z6563,(R (R Z1893 u33 33) u38 38),(R (R Z1893 u33 33) u38 38)⟩,⟨(R (R Z2805 u86 86) u102 102),(R Z7318 u88 88),(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩,Z3718⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4850 u38 38) u102 102),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u22 Z1025 22),Z6066,(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨(R u108 Z2174 108),(R Z6765 u88 88),(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨(R Z3068 u124 124),Z7665,(R Z3068 u124 124),(R Z3068 u124 124)⟩⟩,⟨⟨Z354,(R (R Z5157 u38 38) u102 102),Z354,Z354⟩,⟨(R (R u26 Z1314 26) u30 30),(R Z6196 u82 82),(R (R u26 Z1314 26) u30 30),(R (R u26 Z1314 26) u30 30)⟩,⟨(R Z2372 u38 38),Z6980,(R Z2372 u38 38),(R Z2372 u38 38)⟩,(R u127 Z3260 127)⟩,⟨⟨(R u79 Z550 79),(R (R Z5619 u38 38) u102 102),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z1627 u30 30),(R Z6379 u88 88),(R Z1627 u30 30),(R Z1627 u30 30)⟩,⟨(R u113 Z2573 113),(R (R Z7195 u82 82) u104 104),(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3572⟩,⟨⟨(R u94 Z713 94),(R Z5887 u82 82),(R u94 Z713 94),(R u94 Z713 94)⟩,⟨Z1989,Z6595,Z1989,Z1989⟩,⟨Z2859,(R Z7470 u104 104),Z2859,Z2859⟩,Z3771⟩⟩,⟨⟨⟨(R u100 Z185 100),Z4888,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨(R u22 Z1089 22),(R Z6102 u82 82),(R u22 Z1089 22),(R u22 Z1089 22)⟩,⟨(R u108 Z2218 108),(R Z6803 u88 88),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u127 Z3152 127),Z7839,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),(R (R Z5217 u20 20) u84 84),(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨Z1393,(R Z6223 u82 82),Z1393,Z1393⟩,⟨(R Z2400 u102 102),(R Z7051 u82 82),(R Z2400 u102 102),(R Z2400 u102 102)⟩,(R u127 Z3294 127)⟩,⟨⟨(R u108 Z595 108),Z5729,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u100 Z1754 100),Z6416,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u113 Z2636 113),(R Z7217 u82 82),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3633⟩,⟨⟨(R u79 Z742 79),Z5958,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R (R Z2051 u36 36) u38 38),(R Z6630 u104 104),(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨(R (R Z2908 u88 88) u104 104),(R Z7508 u88 88),(R (R Z2908 u88 88) u104 104),(R (R Z2908 u88 88) u104 104)⟩,Z3832⟩⟩⟩,⟨⟨⟨⟨Z35,Z3885,Z35,Z35⟩,⟨(R u15 Z763 15),Z6014,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2122,Z6703,Z2122,Z2122⟩,⟨(R u113 Z2958 113),(R Z7545 u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u22 Z250 22),(R (R Z4993 u38 38) u102 102),(R u22 Z250 22),(R u22 Z250 22)⟩,⟨Z1191,Z6138,Z1191,Z1191⟩,⟨Z2304,(R Z6905 u82 82),Z2304,Z2304⟩,(R u94 Z3213 94)⟩,⟨⟨Z459,(R (R (R (R Z5277 u20 20) u38 38) u84 84) u102 102),Z459,Z459⟩,⟨(R Z1470 u30 30),Z6284,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R Z2504 u104 104),Z7098,(R Z2504 u104 104),(R Z2504 u104 104)⟩,Z3397⟩,⟨⟨(R u79 Z646 79),(R (R Z5806 u38 38) u102 102),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u100 Z1854 100),Z6536,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u113 Z2744 113),(R Z7288 u82 82),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3690⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4776 u20 20) u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z810,(R Z6036 u82 82),Z810,Z810⟩,⟨Z2156,Z6744,Z2156,Z2156⟩,⟨(R (R Z3017 u90 90) u124 124),Z7596,(R (R Z3017 u90 90) u124 124),(R (R Z3017 u90 90) u124 124)⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z5058 u20 20) u84 84),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R (R Z1286 u81 81) u90 90),(R Z6174 u82 82),(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨Z2349,(R Z6949 u88 88),Z2349,Z2349⟩,(R u127 Z3248 127)⟩,⟨⟨(R Z509 u90 90),(R (R Z5299 u20 20) u84 84),(R Z509 u90 90),(R Z509 u90 90)⟩,⟨(R u94 (R Z1550 u86 86) 94),Z6348,(R u94 (R Z1550 u86 86) 94),(R u94 (R Z1550 u86 86) 94)⟩,⟨(R u49 Z2544 49),(R Z7155 u104 104),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3467⟩,⟨⟨(R Z695 u30 30),Z5838,(R Z695 u30 30),(R Z695 u30 30)⟩,⟨Z1911,Z6571,Z1911,Z1911⟩,⟨(R u63 Z2820 63),(R Z7399 u88 88),(R u63 Z2820 63),(R u63 Z2820 63)⟩,Z3745⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4869 u38 38) u102 102),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R Z1070 u81 81) u86 86),Z6072,(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,⟨(R u108 Z2178 108),Z6771,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R u60 (R Z3092 u44 44) 60),(R Z7672 u104 104),(R u60 (R Z3092 u44 44) 60),(R u60 (R Z3092 u44 44) 60)⟩⟩,⟨⟨Z365,(R (R Z5161 u38 38) u102 102),Z365,Z365⟩,⟨Z1369,(R Z6202 u82 82),Z1369,Z1369⟩,⟨Z2378,(R Z7020 u104 104),Z2378,Z2378⟩,(R u63 (R u60 Z3265 60) 63)⟩,⟨⟨Z562,Z5634,Z562,Z562⟩,⟨Z1631,(R Z6390 u88 88),Z1631,Z1631⟩,⟨(R u49 Z2596 49),(R (R Z7202 u82 82) u88 88),(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3589⟩,⟨⟨(R u94 Z717 94),Z5918,(R u94 Z717 94),(R u94 Z717 94)⟩,⟨Z2003,(R Z6602 u104 104),Z2003,Z2003⟩,⟨Z2871,Z7488,Z2871,Z2871⟩,Z3794⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4898,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R (R u22 Z1100 22) u30 30),Z6108,(R (R u22 Z1100 22) u30 30),(R (R u22 Z1100 22) u30 30)⟩,⟨(R u108 Z2225 108),Z6817,(R u108 Z2225 108),(R u108 Z2225 108)⟩,(R u127 Z3163 127)⟩,⟨⟨(R u1 Z414 1),(R (R Z5236 u20 20) u84 84),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u60 (R u26 Z1398 26) 60),(R Z6228 u82 82),(R u60 (R u26 Z1398 26) 60),(R u60 (R u26 Z1398 26) 60)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z7068 u88 88),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3317⟩,⟨⟨Z602,Z5747,Z602,Z602⟩,⟨Z1783,(R Z6422 u104 104),Z1783,Z1783⟩,⟨(R u100 Z2685 100),(R Z7229 u82 82),(R u100 Z2685 100),(R u100 Z2685 100)⟩,Z3641⟩,⟨⟨(R u79 Z746 79),(R Z5963 u82 82),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R (R Z2056 u36 36) u38 38),(R Z6642 u104 104),(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,⟨Z2912,(R Z7522 u88 88),Z2912,Z2912⟩,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3868,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u79 Z751 79),Z5984,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2096,Z6663,Z2096,Z2096⟩,⟨(R u49 Z2929 49),(R Z7528 u88 88),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u1 Z213 1),Z4913,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1168,(R Z6116 u88 88),Z1168,Z1168⟩,⟨(R u108 (R u100 Z2273 100) 108),(R Z6868 u104 104),(R u108 (R u100 Z2273 100) 108),(R u108 (R u100 Z2273 100) 108)⟩,Z3177⟩,⟨⟨(R u1 Z426 1),(R (R Z5247 u20 20) u84 84),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u60 (R u26 Z1407 26) 60),(R Z6240 u88 88),(R u60 (R u26 Z1407 26) 60),(R u60 (R u26 Z1407 26) 60)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z7085 u88 88),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3326⟩,⟨⟨(R u108 Z607 108),(R (R Z5792 u38 38) u102 102),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R (R Z1789 u33 33) u36 36),Z6443,(R (R Z1789 u33 33) u36 36),(R (R Z1789 u33 33) u36 36)⟩,⟨(R u49 Z2712 49),(R Z7251 u82 82),(R u49 Z2712 49),(R u49 Z2712 49)⟩,Z3649⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4742 u38 38) u102 102),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u15 Z768 15),Z6020,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z2135 u97 97),(R Z6714 u82 82),(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨(R u60 (R u26 Z2978 26) 60),(R (R Z7551 u88 88) u104 104),(R u60 (R u26 Z2978 26) 60),(R u60 (R u26 Z2978 26) 60)⟩⟩,⟨⟨(R Z294 u86 86),(R (R Z5023 u38 38) u102 102),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1202,Z6147,Z1202,Z1202⟩,⟨Z2329,(R Z6915 u82 82),Z2329,Z2329⟩,Z3220⟩,⟨⟨(R u26 Z478 26),(R (R (R (R Z5282 u20 20) u38 38) u84 84) u102 102),(R u26 Z478 26),(R u26 Z478 26)⟩,⟨(R u94 Z1481 94),Z6298,(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u49 (R (R Z2524 u17 17) u33 33) 49),Z7106,(R u49 (R (R Z2524 u17 17) u33 33) 49),(R u49 (R (R Z2524 u17 17) u33 33) 49)⟩,Z3433⟩,⟨⟨(R u79 Z659 79),(R (R Z5813 u38 38) u102 102),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R (R u100 Z1867 100) u104 104),Z6548,(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,⟨Z2781,(R Z7293 u88 88),Z2781,Z2781⟩,Z3697⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4781 u20 20) u84 84),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z961,Z6050,Z961,Z961⟩,⟨(R u108 Z2165 108),(R Z6751 u82 82),(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R u63 Z3035 63),Z7631,(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z5067 u20 20) u84 84),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u26 Z1296 26),(R (R Z6180 u82 82) u88 88),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2358,(R Z6956 u88 88),Z2358,Z2358⟩,(R u127 Z3253 127)⟩,⟨⟨(R u15 Z519 15),(R (R Z5455 u38 38) u102 102),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6368 u88 88),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2549 49),Z7169,(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3530⟩,⟨⟨(R u94 Z705 94),Z5849,(R u94 Z705 94),(R u94 Z705 94)⟩,⟨(R (R Z1922 u97 97) u102 102),Z6580,(R (R Z1922 u97 97) u102 102),(R (R Z1922 u97 97) u102 102)⟩,⟨(R u127 Z2841 127),(R Z7408 u88 88),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3760⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4876,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u22 Z1077 22),Z6088,(R u22 Z1077 22),(R u22 Z1077 22)⟩,⟨Z2187,(R Z6794 u88 88),Z2187,Z2187⟩,⟨Z3124,Z7758,Z3124,Z3124⟩⟩,⟨⟨Z372,Z5175,Z372,Z372⟩,⟨Z1377,(R Z6210 u82 82),Z1377,Z1377⟩,⟨Z2390,(R Z7041 u82 82),Z2390,Z2390⟩,(R u63 (R u60 Z3270 60) 63)⟩,⟨⟨(R Z587 u44 44),(R (R Z5717 u38 38) u102 102),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R (R (R Z1733 u33 33) u36 36) u38 38),(R Z6395 u88 88),(R (R (R Z1733 u33 33) u36 36) u38 38),(R (R (R Z1733 u33 33) u36 36) u38 38)⟩,⟨(R u113 Z2621 113),(R (R (R Z7208 u82 82) u88 88) u104 104),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3615⟩,⟨⟨(R u15 Z730 15),Z5942,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z2027 u104 104),Z6616,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z2881,(R Z7499 u88 88),Z2881,Z2881⟩,Z3811⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3876,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u79 Z755 79),Z5998,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z2107 u33 33),Z6672,(R Z2107 u33 33),(R Z2107 u33 33)⟩,⟨(R u113 Z2943 113),(R Z7535 u88 88),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4922 u20 20) u84 84),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1177 u88 88),Z6124,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u108 (R u100 Z2286 100) 108),Z6883,(R u108 (R u100 Z2286 100) 108),(R u108 (R u100 Z2286 100) 108)⟩,(R Z3199 u30 30)⟩,⟨⟨(R u65 Z441 65),(R (R Z5260 u20 20) u84 84),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R (R Z1441 u84 84) u90 90),Z6248,(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨(R Z2475 u44 44),(R Z7089 u88 88),(R Z2475 u44 44),(R Z2475 u44 44)⟩,Z3352⟩,⟨⟨Z612,(R (R Z5797 u38 38) u102 102),Z612,Z612⟩,⟨Z1808,Z6464,Z1808,Z1808⟩,⟨(R u113 Z2727 113),(R Z7256 u82 82),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3665⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4759 u38 38) u102 102),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u79 Z788 79),Z6027,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z2143,Z6727,Z2143,Z2143⟩,⟨Z2997,(R Z7561 u88 88),Z2997,Z2997⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),(R (R Z5028 u38 38) u102 102),(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨(R u26 Z1242 26),Z6159,(R u26 Z1242 26),(R u26 Z1242 26)⟩,⟨Z2340,(R Z6932 u88 88),Z2340,Z2340⟩,Z3224⟩,⟨⟨Z492,(R (R Z5289 u20 20) u84 84),Z492,Z492⟩,⟨Z1499,Z6319,Z1499,Z1499⟩,⟨(R u113 Z2530 113),Z7114,(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3452⟩,⟨⟨Z678,Z5819,Z678,Z678⟩,⟨Z1887,Z6559,Z1887,Z1887⟩,⟨(R (R Z2802 u86 86) u102 102),(R Z7312 u88 88),(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩,Z3708⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4810,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R (R Z967 u81 81) u84 84),Z6062,(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,⟨Z2170,(R Z6761 u82 82),Z2170,Z2170⟩,⟨(R u127 Z3061 127),Z7648,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z346 79),Z5095,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u26 Z1303 26),(R Z6188 u82 82),(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨Z2367,Z6972,Z2367,Z2367⟩,(R u127 Z3257 127)⟩,⟨⟨(R u79 Z543 79),Z5489,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z6374 u88 88) u104 104),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2569 113),(R (R Z7174 u82 82) u88 88),(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3543⟩,⟨⟨(R u94 Z709 94),Z5863,(R u94 Z709 94),(R u94 Z709 94)⟩,⟨Z1980,Z6591,Z1980,Z1980⟩,⟨(R u127 Z2850 127),Z7432,(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3764⟩⟩,⟨⟨⟨(R u100 Z174 100),Z4880,(R u100 Z174 100),(R u100 Z174 100)⟩,⟨(R u22 Z1083 22),Z6096,(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨(R Z2212 u44 44),(R (R Z6799 u88 88) u104 104),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u63 Z3138 63),Z7768,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R Z400 u88 88),(R (R Z5214 u20 20) u84 84),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1389,(R Z6219 u82 82),Z1389,Z1389⟩,⟨Z2397,(R Z7047 u82 82),Z2397,Z2397⟩,(R u63 Z3274 63)⟩,⟨⟨(R Z591 u44 44),(R (R Z5721 u38 38) u102 102),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R (R Z1737 u33 33) u38 38),Z6402,(R (R Z1737 u33 33) u38 38),(R (R Z1737 u33 33) u38 38)⟩,⟨(R u113 Z2633 113),(R (R Z7213 u82 82) u88 88),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3619⟩,⟨⟨(R u15 Z735 15),Z5954,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z2039,Z6623,Z2039,Z2039⟩,⟨Z2896,(R Z7504 u88 88),Z2896,Z2896⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3882,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u15 Z760 15),Z6006,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2115,Z6696,Z2115,Z2115⟩,⟨(R u113 Z2953 113),(R (R Z7539 u88 88) u104 104),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z4929 u20 20) u84 84),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u22 Z1185 22),Z6134,(R u22 Z1185 22),(R u22 Z1185 22)⟩,⟨Z2301,Z6900,Z2301,Z2301⟩,Z3208⟩,⟨⟨(R u65 Z450 65),(R (R Z5264 u20 20) u84 84),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R (R Z1445 u84 84) u124 124),(R Z6268 u104 104),(R (R Z1445 u84 84) u124 124),(R (R Z1445 u84 84) u124 124)⟩,⟨(R Z2479 u44 44),(R Z7094 u88 88),(R Z2479 u44 44),(R Z2479 u44 44)⟩,Z3375⟩,⟨⟨(R u15 Z633 15),(R (R Z5802 u38 38) u102 102),(R u15 Z633 15),(R u15 Z633 15)⟩,⟨(R u100 Z1848 100),Z6490,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u113 Z2738 113),(R (R Z7276 u82 82) u104 104),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3684⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4772 u20 20) u84 84),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u79 Z792 79),Z6032,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z2153,(R Z6734 u88 88),Z2153,Z2153⟩,⟨(R (R Z3014 u90 90) u124 124),(R Z7565 u88 88),(R (R Z3014 u90 90) u124 124),(R (R Z3014 u90 90) u124 124)⟩⟩,⟨⟨(R u15 Z309 15),Z5037,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R (R Z1282 u81 81) u90 90),Z6168,(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨Z2345,Z6945,Z2345,Z2345⟩,(R u63 Z3239 63)⟩,⟨⟨(R Z506 u90 90),(R (R Z5294 u20 20) u84 84),(R Z506 u90 90),(R Z506 u90 90)⟩,⟨(R u94 Z1542 94),Z6340,(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨Z2541,Z7136,Z2541,Z2541⟩,Z3460⟩,⟨⟨Z689,Z5827,Z689,Z689⟩,⟨(R (R Z1894 u33 33) u38 38),Z6564,(R (R Z1894 u33 33) u38 38),(R (R Z1894 u33 33) u38 38)⟩,⟨Z2806,(R Z7319 u88 88),Z2806,Z2806⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4852,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u22 Z1026 22),Z6067,(R u22 Z1026 22),(R u22 Z1026 22)⟩,⟨(R u108 Z2175 108),Z6767,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u60 Z3073 60),(R Z7669 u104 104),(R u60 Z3073 60),(R u60 Z3073 60)⟩⟩,⟨⟨Z357,(R (R Z5158 u38 38) u102 102),Z357,Z357⟩,⟨Z1341,(R Z6198 u82 82),Z1341,Z1341⟩,⟨(R Z2373 u38 38),Z6981,(R Z2373 u38 38),(R Z2373 u38 38)⟩,(R u127 Z3261 127)⟩,⟨⟨(R u79 Z555 79),(R (R Z5620 u38 38) u102 102),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R Z1628 u30 30),(R Z6380 u88 88),(R Z1628 u30 30),(R Z1628 u30 30)⟩,⟨(R u113 Z2575 113),(R Z7198 u82 82),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3575⟩,⟨⟨(R u94 Z714 94),Z5890,(R u94 Z714 94),(R u94 Z714 94)⟩,⟨Z1990,Z6596,Z1990,Z1990⟩,⟨Z2860,(R Z7472 u104 104),Z2860,Z2860⟩,Z3773⟩⟩,⟨⟨⟨(R Z188 u84 84),Z4891,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u22 Z1092 22),(R Z6103 u82 82),(R u22 Z1092 22),(R u22 Z1092 22)⟩,⟨(R u108 Z2219 108),(R Z6804 u88 88),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u127 Z3153 127),Z7851,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),(R (R Z5218 u20 20) u84 84),(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨Z1394,(R Z6224 u82 82),Z1394,Z1394⟩,⟨Z2401,(R Z7052 u82 82),Z2401,Z2401⟩,(R u127 Z3298 127)⟩,⟨⟨Z599,Z5735,Z599,Z599⟩,⟨(R (R Z1763 u97 97) u102 102),Z6418,(R (R Z1763 u97 97) u102 102),(R (R Z1763 u97 97) u102 102)⟩,⟨Z2647,(R Z7218 u82 82),Z2647,Z2647⟩,Z3635⟩,⟨⟨(R u79 Z743 79),Z5959,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R (R Z2052 u36 36) u38 38),(R Z6632 u104 104),(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R (R Z2909 u88 88) u104 104),(R Z7509 u88 88),(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3886,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u15 Z764 15),Z6015,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R Z2130 u97 97),Z6704,(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨Z2961,(R (R Z7546 u88 88) u104 104),Z2961,Z2961⟩⟩,⟨⟨(R u22 Z261 22),(R (R Z5003 u38 38) u102 102),(R u22 Z261 22),(R u22 Z261 22)⟩,⟨Z1192,Z6139,Z1192,Z1192⟩,⟨Z2313,(R Z6907 u82 82),Z2313,Z2313⟩,Z3214⟩,⟨⟨(R u26 Z469 26),(R (R (R (R Z5278 u20 20) u38 38) u84 84) u102 102),(R u26 Z469 26),(R u26 Z469 26)⟩,⟨(R Z1471 u30 30),Z6288,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u49 Z2509 49),(R Z7100 u104 104),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3399⟩,⟨⟨(R u79 Z647 79),(R (R Z5807 u38 38) u102 102),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u108 (R u100 Z1858 100) 108),Z6539,(R u108 (R u100 Z1858 100) 108),(R u108 (R u100 Z1858 100) 108)⟩,⟨(R u113 Z2745 113),(R Z7289 u82 82),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3691⟩⟩,⟨⟨⟨(R Z87 u82 82),(R (R Z4777 u20 20) u84 84),(R Z87 u82 82),(R Z87 u82 82)⟩,⟨Z917,Z6040,Z917,Z917⟩,⟨(R Z2157 u44 44),Z6746,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z3018,Z7604,Z3018,Z3018⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z5062 u20 20) u84 84),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R Z1287 u81 81),(R Z6176 u82 82),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2351,(R Z6950 u88 88),Z2351,Z2351⟩,(R u127 Z3249 127)⟩,⟨⟨(R Z510 u90 90),(R (R Z5300 u20 20) u84 84),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨(R u94 (R (R Z1551 u86 86) u90 90) 94),(R Z6350 u88 88),(R u94 (R (R Z1551 u86 86) u90 90) 94),(R u94 (R (R Z1551 u86 86) u90 90) 94)⟩,⟨(R u49 Z2545 49),(R Z7156 u104 104),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3498⟩,⟨⟨(R Z696 u30 30),Z5843,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1912,Z6572,Z1912,Z1912⟩,⟨(R u63 Z2826 63),(R Z7401 u88 88),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3746⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4870 u38 38) u102 102),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R Z1071 u81 81) u86 86),(R Z6076 u104 104),(R (R Z1071 u81 81) u86 86),(R (R Z1071 u81 81) u86 86)⟩,⟨Z2179,(R Z6779 u88 88),Z2179,Z2179⟩,⟨(R u60 (R Z3094 u44 44) 60),Z7674,(R u60 (R Z3094 u44 44) 60),(R u60 (R Z3094 u44 44) 60)⟩⟩,⟨⟨Z366,(R (R Z5162 u38 38) u102 102),Z366,Z366⟩,⟨Z1370,(R Z6203 u82 82),Z1370,Z1370⟩,⟨Z2380,Z7034,Z2380,Z2380⟩,(R u63 Z3266 63)⟩,⟨⟨Z565,Z5660,Z565,Z565⟩,⟨(R u94 Z1644 94),(R Z6391 u88 88),(R u94 Z1644 94),(R u94 Z1644 94)⟩,⟨(R u49 Z2597 49),(R (R Z7203 u82 82) u88 88),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3591⟩,⟨⟨Z719,Z5922,Z719,Z719⟩,⟨Z2015,(R Z6604 u104 104),Z2015,Z2015⟩,⟨Z2872,(R Z7489 u88 88),Z2872,Z2872⟩,Z3795⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4902,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1129,Z6110,Z1129,Z1129⟩,⟨Z2231,Z6819,Z2231,Z2231⟩,(R u127 Z3164 127)⟩,⟨⟨(R u1 Z415 1),(R (R (R (R Z5238 u20 20) u38 38) u84 84) u102 102),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1400,(R Z6230 u82 82),Z1400,Z1400⟩,⟨(R u63 (R u15 Z2421 15) 63),Z7080,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3318⟩,⟨⟨Z603,Z5751,Z603,Z603⟩,⟨Z1785,Z6428,Z1785,Z1785⟩,⟨(R (R Z2695 u84 84) u124 124),(R Z7230 u82 82),(R (R Z2695 u84 84) u124 124),(R (R Z2695 u84 84) u124 124)⟩,Z3642⟩,⟨⟨(R u79 Z747 79),(R Z5964 u82 82),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2083,(R Z6644 u104 104),Z2083,Z2083⟩,⟨(R u49 Z2920 49),(R Z7523 u88 88),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3861⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27706 ok27706)
