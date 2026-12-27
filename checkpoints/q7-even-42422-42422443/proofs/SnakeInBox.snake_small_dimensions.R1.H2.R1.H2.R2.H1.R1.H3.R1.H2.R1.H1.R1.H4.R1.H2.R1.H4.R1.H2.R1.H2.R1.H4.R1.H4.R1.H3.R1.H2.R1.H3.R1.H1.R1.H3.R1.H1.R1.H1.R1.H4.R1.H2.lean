import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1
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
private def s27673 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195245) (lf 57349) (lf 57349)) (node (lf 127005875364007) (lf 963883575726948376) (lf 127005875364007) (lf 127005875364007)) (node (lf 120410416439435) (lf 9127583752) (lf 120410416439435) (lf 120410416439435)) (node (lf 1974385) (lf 882803388063383602) (lf 1974385) (lf 1974385))) (node (node (lf 1006739467) (lf 112161126055964) (lf 1006739467) (lf 1006739467)) (node (lf 8929043885775664726162) (lf 6863008546213539004462) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 6241820741) (lf 8117197971152999383048) (lf 6241820741) (lf 6241820741)) (lf 8389615723)) (node (node (lf 5570207763) (lf 117660831383638) (lf 5570207763) (lf 5570207763)) (node (lf 12886417590) (lf 8855274924974350483510) (lf 12886417590) (lf 12886417590)) (node (lf 16980353229) (lf 115458116829196) (lf 16980353229) (lf 16980353229)) (lf 17249050865)) (node (node (lf 1286173) (lf 981863891657768976) (lf 1286173) (lf 1286173)) (node (lf 918844288368394372) (lf 112163608789064) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 66528037642313) (lf 11945869362) (lf 66528037642313) (lf 66528037642313)) (lf 3391803))) (node (node (node (lf 1335435) (lf 3309941) (lf 1335435) (lf 1335435)) (node (lf 10994736874783047434250) (lf 6862999529118679597084) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 990904631520952460) (lf 945837291984273428) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 7852679251) (lf 8560172056890246201400) (lf 7852679251) (lf 7852679251))) (node (node (lf 9887580933094851559428) (lf 837769597188259894) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 134702322573461) (lf 1080959576134516782) (lf 134702322573461) (lf 134702322573461)) (node (lf 118211661586583) (lf 111059801817096) (lf 118211661586583) (lf 118211661586583)) (lf 68727732084797)) (node (node (lf 46732801155093) (lf 1080943082922508304) (lf 46732801155093) (lf 46732801155093)) (node (lf 35738222026805) (lf 864793391090106426) (lf 35738222026805) (lf 35738222026805)) (node (lf 942183) (lf 101165002326036) (lf 942183) (lf 942183)) (lf 3244301)) (node (node (lf 121506840682645) (lf 112161863352344) (lf 121506840682645) (lf 121506840682645)) (node (lf 8486466157489772093634) (lf 1135017065582624840) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7315742763) (lf 13556596796) (lf 7315742763) (lf 7315742763)) (lf 3227973))) (node (node (node (lf 13221666949) (lf 3539327) (lf 13221666949) (lf 13221666949)) (node (lf 11142328850567594852390) (lf 7379562406379015110684) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 130855776862350) (lf 1044926379995160614) (lf 130855776862350) (lf 130855776862350)) (node (lf 68727597867093) (lf 9003074058645175894072) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 13758472325) (lf 112163072270400) (lf 13758472325) (lf 13758472325)) (node (lf 135802102669463) (lf 9298023803242437673012) (lf 135802102669463) (lf 135802102669463)) (node (lf 1549304248285167688) (lf 7305739390291907379208) (lf 1549304248285167688) (lf 1549304248285167688)) (lf 139104664527069)) (node (node (lf 1237015) (lf 918833289694183440) (lf 1237015) (lf 1237015)) (node (lf 1581247) (lf 900825484228100160) (lf 1581247) (lf 1581247)) (node (lf 1990819) (lf 8707691946493453205524) (lf 1990819) (lf 1990819)) (lf 3490073)) (node (node (lf 1319063) (lf 864791188308672536) (lf 1319063) (lf 1319063)) (node (lf 5436416069) (lf 1080983771027472474) (lf 5436416069) (lf 5436416069)) (node (lf 1639371844329750628) (lf 13556645962) (lf 1639371844329750628) (lf 1639371844329750628)) (lf 3457359))) (node (node (node (lf 1122313) (lf 100066497314840) (lf 1122313) (lf 1122313)) (node (lf 1581201) (lf 1080976071224852508) (lf 1581201) (lf 1581201)) (node (lf 133605092909203) (lf 1044943972181205062) (lf 133605092909203) (lf 133605092909203)) (node (lf 138554908639412) (lf 1062957271447371844) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 9346855575561) (lf 117661435715670) (lf 9346855575561) (lf 9346855575561)) (node (lf 8120639543) (lf 8855364995867386429492) (lf 8120639543) (lf 8120639543)) (node (lf 1126020317460381850) (lf 1044909887320621064) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 2105583)) (node (node (lf 84626873552489231146975240) (lf 900799095949033488) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 680003) (lf 963875879145603136) (lf 680003) (lf 680003)) (node (lf 7047274567) (lf 97867675353126) (lf 7047274567) (lf 7047274567)) (lf 3309867)) (node (node (lf 4362346513) (lf 112163608395800) (lf 4362346513) (lf 4362346513)) (node (lf 1044945627757707400) (lf 981902372551442516) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16980484301) (lf 8560054953404329705510) (lf 16980484301) (lf 16980484301)) (lf 3277145)))) (node (node (node (node (lf 90119) (lf 3342701) (lf 90119) (lf 90119)) (node (lf 1035927981061849222) (lf 117653516222488) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8634004080183119200394) (lf 990866691188293640) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 13577312605488510992464) (lf 891813885987225656) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 2885804043) (lf 1080953531236483100) (lf 2885804043) (lf 2885804043)) (node (lf 33538930286643) (lf 918839888777314350) (lf 33538930286643) (lf 33538930286643)) (node (lf 5704818709) (lf 7305577260705321746440) (lf 5704818709) (lf 5704818709)) (lf 16980599027)) (node (node (lf 12013707411) (lf 138549404860536) (lf 12013707411) (lf 12013707411)) (node (lf 94905178124558541550665770) (lf 918844287360761910) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1135028616763637916) (lf 6789149493632830849036) (lf 1135028616763637916) (lf 1135028616763637916)) (lf 17248952513)) (node (node (lf 51129237020685) (lf 810733698323546136) (lf 51129237020685) (lf 51129237020685)) (node (lf 1630279) (lf 927851482454802504) (lf 1630279) (lf 1630279)) (node (lf 108807751488355205487820872) (lf 12348522552) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3309885))) (node (node (node (lf 1089541) (lf 3449251) (lf 1089541) (lf 1089541)) (node (lf 15772016811) (lf 7600869292068403839004) (lf 15772016811) (lf 15772016811)) (node (lf 1695823) (lf 12348547128) (lf 1695823) (lf 1695823)) (node (lf 16577896691) (lf 8560181064089500958776) (lf 16577896691) (lf 16577896691))) (node (node (lf 1206980094371930116) (lf 981884785264377910) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 1098979476296319124) (lf 7084387492795500675124) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 135254360244374) (lf 127552476479496) (lf 135254360244374) (lf 135254360244374)) (lf 68726792364093)) (node (node (lf 83418980840616371656237074) (lf 6862891436130552741904) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 68723570860085) (lf 112162668970042) (lf 68723570860085) (lf 68723570860085)) (node (lf 1925349) (lf 115458653700116) (lf 1925349) (lf 1925349)) (lf 3375377)) (node (node (lf 990879889489084564) (lf 819754091852234776) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 8486466157489704943750) (lf 1080977173957705806) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15906726091) (lf 15570108476) (lf 15906726091) (lf 15906726091)) (lf 3162439))) (node (node (node (lf 2617368583) (lf 819744752043212816) (lf 2617368583) (lf 2617368583)) (node (lf 11745452175) (lf 8855301932278463594524) (lf 11745452175) (lf 11745452175)) (node (lf 62127843385361) (lf 909832140437930040) (lf 62127843385361) (lf 62127843385361)) (node (lf 112434676557187077582389300) (lf 1098986069003108412) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 3154255887) (lf 1080969474624847936) (lf 3154255887) (lf 3154255887)) (node (lf 9076653869361651925158) (lf 8043681235024925491252) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1794139) (lf 891787497708158984) (lf 1794139) (lf 1794139)) (lf 1139548161054703836)) (node (node (lf 12282159251) (lf 810727105817378832) (lf 12282159251) (lf 12282159251)) (node (lf 1581121) (lf 9298059838636526469184) (lf 1581121) (lf 1581121)) (node (lf 7852597349) (lf 882786896194338836) (lf 7852597349) (lf 7852597349)) (lf 3490077)) (node (node (lf 1269903) (lf 112162668757016) (lf 1269903) (lf 1269903)) (node (lf 4899512329) (lf 138552156323960) (lf 4899512329) (lf 4899512329)) (node (lf 139104396091627) (lf 15570108496) (lf 139104396091627) (lf 139104396091627)) (lf 3244369))) (node (node (node (lf 1677860873) (lf 13691805720) (lf 1677860873) (lf 1677860873)) (node (lf 1466419) (lf 7896134290838605381660) (lf 1466419) (lf 1466419)) (node (lf 1089990970752647314) (lf 1062960569982378058) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16577880279) (lf 9002956971651933814852) (lf 16577880279) (lf 16577880279))) (node (node (lf 10035389081661512728588) (lf 138552156643452) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 66524816023605) (lf 981883680853753908) (lf 66524816023605) (lf 66524816023605)) (node (lf 68725718605853) (lf 8560280116893024223240) (lf 68725718605853) (lf 68725718605853)) (lf 2056383)) (node (node (lf 6107144219) (lf 963882480107700240) (lf 6107144219) (lf 6107144219)) (node (lf 1728707) (lf 8043744292016778559552) (lf 1728707) (lf 1728707)) (node (lf 15638257863) (lf 111061815083046) (lf 15638257863) (lf 15638257863)) (lf 3506479)) (node (node (lf 1319057) (lf 981894675969933336) (lf 1319057) (lf 1319057)) (node (lf 1663051) (lf 1080983764853276756) (lf 1663051) (lf 1663051)) (node (lf 7584210991) (lf 8707691956389057855526) (lf 7584210991) (lf 7584210991)) (lf 3490139)))) (node (node (node (node (lf 1106053) (lf 3441009) (lf 1106053) (lf 1106053)) (node (lf 7046750217) (lf 981902372551442456) (lf 7046750217) (lf 7046750217)) (node (lf 130305886871749) (lf 765688908842614796) (lf 130305886871749) (lf 130305886871749)) (node (lf 132507192107241) (lf 990893079265771576) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 13624254603) (lf 95668451049518) (lf 13624254603) (lf 13624254603)) (node (lf 64325524299827) (lf 900815588623450158) (lf 64325524299827) (lf 64325524299827)) (node (lf 64327672045589) (lf 9002677715489687502856) (lf 64327672045589) (lf 64327672045589)) (lf 16846315739)) (node (node (lf 12013756563) (lf 819734300642705424) (lf 12013756563) (lf 12013756563)) (node (lf 138001260109995) (lf 1080963973643927606) (lf 138001260109995) (lf 138001260109995)) (node (lf 17248788641) (lf 7453313345080875483148) (lf 17248788641) (lf 17248788641)) (lf 3219847)) (node (node (lf 85837127663781805736280084) (lf 112160655245336) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 98531217821732469624815622) (lf 1080973869248577608) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 131957033582820) (lf 12348686392) (lf 131957033582820) (lf 131957033582820)) (lf 3408193))) (node (node (node (lf 1409392645) (lf 3375485) (lf 1409392645) (lf 1409392645)) (node (lf 8633913991695749628042) (lf 810733702887145500) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 100949364644899552838074382) (lf 13288333382) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16577880275) (lf 1044936275599687736) (lf 16577880275) (lf 16577880275))) (node (node (lf 13758472331) (lf 864793393975787578) (lf 13758472331) (lf 13758472331)) (node (lf 1499191) (lf 9297996781644673400884) (lf 1499191) (lf 1499191)) (node (lf 5839167513) (lf 6567788562548890320904) (lf 5839167513) (lf 5839167513)) (lf 114852565098911132447113276)) (node (node (lf 99516339626131) (lf 8855139796094808195088) (lf 99516339626131) (lf 99516339626131)) (node (lf 68723839311901) (lf 9298086856935755857978) (lf 68723839311901) (lf 68723839311901)) (node (lf 1925351) (lf 6789203541226405904404) (lf 1925351) (lf 1925351)) (lf 3490065)) (node (node (lf 270363) (lf 927840484519739416) (lf 270363) (lf 270363)) (node (lf 57729259987013) (lf 119860458373204) (lf 57729259987013) (lf 57729259987013)) (node (lf 16846250187) (lf 13153992772) (lf 16846250187) (lf 16846250187)) (lf 3293511))) (node (node (node (lf 11208302727) (lf 112161125957648) (lf 11208302727) (lf 11208302727)) (node (lf 16040452239) (lf 7600959364060951412764) (lf 16040452239) (lf 16040452239)) (node (lf 1513271052884049936) (lf 909834883244310596) (lf 1513271052884049936) (lf 1513271052884049936)) (node (lf 112434676557187076642734132) (lf 129749620490300) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 9731956871) (lf 1135012670153392192) (lf 9731956871) (lf 9731956871)) (node (lf 1515577) (lf 112162266316852) (lf 1515577) (lf 1515577)) (node (lf 104576584825608357357895706) (lf 1044909887320457224) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 1056863)) (node (node (lf 14429905047) (lf 837748701165731856) (lf 14429905047) (lf 14429905047)) (node (lf 11806492703664705601568) (lf 1080976073640771648) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7852564549) (lf 9002893894868871446548) (lf 7852564549) (lf 7852564549)) (lf 3440927)) (node (node (lf 1564815) (lf 900825483422728216) (lf 1564815) (lf 1564815)) (node (lf 57729796874249) (lf 113257751412814) (lf 57729796874249) (lf 57729796874249)) (node (lf 15906726093) (lf 127557442535506) (lf 15906726093) (lf 15906726093)) (lf 3162451))) (node (node (node (lf 110510650499207) (lf 131952334995480) (lf 110510650499207) (lf 110510650499207)) (node (lf 102816619602099) (lf 1080949679992766492) (lf 102816619602099) (lf 102816619602099)) (node (lf 7852433491) (lf 1062970465587028060) (lf 7852433491) (lf 7852433491)) (node (lf 16577650871) (lf 1098999263142838352) (lf 16577650871) (lf 16577650871))) (node (node (lf 9731956873) (lf 1135020366734786638) (lf 9731956873) (lf 9731956873)) (node (lf 4362543129) (lf 8043744285419708792884) (lf 4362543129) (lf 4362543129)) (node (lf 1567320846287716380) (lf 7231790286609372577804) (lf 1567320846287716380) (lf 1567320846287716380)) (lf 1153058960071049406)) (node (node (lf 12550643867) (lf 1135019265948090384) (lf 12550643867) (lf 12550643867)) (node (lf 11953940559313576148996) (lf 1080969471739166784) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16577781959) (lf 129753513033766) (lf 16577781959) (lf 16577781959)) (lf 3277107)) (node (node (lf 352291) (lf 113263388508184) (lf 352291) (lf 352291)) (node (lf 12175328519691862294538) (lf 138546787582036) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16175194319) (lf 7231952432688632627242) (lf 16175194319) (lf 16175194319)) (lf 3318163)))) (node (node (node (node (lf 1138823) (lf 3539313) (lf 1138823) (lf 1138823)) (node (lf 1333122668064718856) (lf 131949449314328) (lf 1333122668064718856) (lf 1333122668064718856)) (node (lf 130306960629957) (lf 990868890211549196) (lf 130306960629957) (lf 130306960629957)) (node (lf 17248952557) (lf 7305793459875714990136) (lf 17248952557) (lf 17248952557))) (node (node (lf 13624500363) (lf 98966985932852) (lf 13624500363) (lf 13624500363)) (node (lf 64325255864341) (lf 981880382318870574) (lf 64325255864341) (lf 64325255864341)) (node (lf 5839151127) (lf 101164197019656) (lf 5839151127) (lf 5839151127)) (lf 16846119099)) (node (node (lf 1220629) (lf 112159849906192) (lf 1220629) (lf 1220629)) (node (lf 1126004372998078634) (lf 7379562422871689527354) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 2097312) (lf 882782497342455820) (lf 2097312) (lf 2097312)) (lf 3326211)) (node (node (lf 86322065875085) (lf 85769960259608) (lf 86322065875085) (lf 86322065875085)) (node (lf 127008023060679) (lf 8855419050058031251528) (lf 127008023060679) (lf 127008023060679)) (node (lf 131957033566408) (lf 129754720993336) (lf 131957033566408) (lf 131957033566408)) (lf 3522881))) (node (node (node (lf 10000343173) (lf 3359103) (lf 10000343173) (lf 10000343173)) (node (lf 15839084684) (lf 837755298235498524) (lf 15839084684) (lf 15839084684)) (node (lf 131405532684431) (lf 14764728412) (lf 131405532684431) (lf 131405532684431)) (node (lf 16309182643) (lf 9002956965054864048184) (lf 16309182643) (lf 16309182643))) (node (node (lf 10537279629) (lf 981886984287633466) (lf 10537279629) (lf 10537279629)) (node (lf 101717107957911) (lf 864790090139303988) (lf 101717107957911) (lf 101717107957911)) (node (lf 8120868937) (lf 8560090965708674318344) (lf 8120868937) (lf 8120868937)) (lf 139105067180253)) (node (node (lf 98966516703378) (lf 783705505637187600) (lf 98966516703378) (lf 98966516703378)) (node (lf 532543) (lf 1080966173204283450) (lf 532543) (lf 532543)) (node (lf 1990891) (lf 828743700665794580) (lf 1990891) (lf 1990891)) (lf 3277077)) (node (node (lf 778267) (lf 1080962874132037656) (lf 778267) (lf 778267)) (node (lf 44535120453641) (lf 981902380201885782) (lf 44535120453641) (lf 44535120453641)) (node (lf 1941613) (lf 134153572876356) (lf 1941613) (lf 1941613)) (lf 3260747))) (node (node (node (lf 11208417415) (lf 1134996725959720976) (lf 11208417415) (lf 11208417415)) (node (lf 1581231) (lf 9298059818845317169180) (lf 1581231) (lf 1581231)) (node (lf 102158438002440724053245970) (lf 1062957271447494724) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 1135041812513980596) (lf 1099005860212703292) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 11745222791) (lf 1080973872671359048) (lf 11745222791) (lf 11745222791)) (node (lf 4362543159) (lf 1135019268364009524) (lf 4362543159) (lf 4362543159)) (node (lf 121510733373595) (lf 891787498379329544) (lf 121510733373595) (lf 121510733373595)) (lf 974943)) (node (node (lf 2214797333) (lf 864770298930003984) (lf 2214797333) (lf 2214797333)) (node (lf 1153027620231119008) (lf 7896134310629814681664) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16443613413) (lf 9002956945263654748180) (lf 16443613413) (lf 16443613413)) (lf 3424553)) (node (node (lf 2214830097) (lf 963875879145439256) (lf 2214830097) (lf 2214830097)) (node (lf 128106595147913) (lf 8855419053356566134862) (lf 128106595147913) (lf 128106595147913)) (node (lf 16175177933) (lf 129757942218856) (lf 16175177933) (lf 16175177933)) (lf 3342675))) (node (node (node (lf 109960357789828) (lf 810737553593761820) (lf 109960357789828) (lf 109960357789828)) (node (lf 133603213631667) (lf 1080949680529866780) (lf 133603213631667) (lf 133603213631667)) (node (lf 51132995624981) (lf 6124949611188743929864) (lf 51132995624981) (lf 51132995624981)) (node (lf 8121131065) (lf 9003056058540317540434) (lf 8121131065) (lf 8121131065))) (node (node (lf 720655664502898824) (lf 10939727956) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 106115288719541) (lf 1080962874669400116) (lf 106115288719541) (lf 106115288719541)) (node (lf 14832853149) (lf 101164465455116) (lf 14832853149) (lf 14832853149)) (lf 8658067521)) (node (node (lf 12550627467) (lf 1080943082922999824) (lf 12550627467) (lf 12550627467)) (node (lf 112713432342661) (lf 112163608494152) (lf 112713432342661) (lf 112713432342661)) (node (lf 1908841) (lf 111062083518506) (lf 1908841) (lf 1908841)) (lf 3424567)) (node (node (lf 1466531) (lf 131955086458904) (lf 1466531) (lf 1466531)) (node (lf 113813212455051) (lf 1135024762164019286) (lf 113813212455051) (lf 113813212455051)) (node (lf 16040911055) (lf 8707691958588081111082) (lf 16040911055) (lf 16040911055)) (lf 3342691))))) (node (node (node (node (node (lf 90117) (lf 3244397) (lf 90117) (lf 90117)) (node (lf 819750800901554310) (lf 981897974504865816) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 129207314768011) (lf 747672311309844488) (lf 129207314768011) (lf 129207314768011)) (node (lf 62129856946257) (lf 97861904072754) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1812045835) (lf 927831143905607708) (lf 1812045835) (lf 1812045835)) (node (lf 8929061900174174208146) (lf 7084387489496965791790) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 7852499029) (lf 8559919828922833928200) (lf 7852499029) (lf 7852499029)) (lf 8389615707)) (node (node (lf 5570453523) (lf 1080983768276009050) (lf 5570453523) (lf 5570453523)) (node (lf 12886417588) (lf 837769594302578742) (lf 12886417588) (lf 12886417588)) (node (lf 14832738461) (lf 127552744914956) (lf 14832738461) (lf 14832738461)) (lf 2105597)) (node (node (lf 15944730714125) (lf 9298140877041540218896) (lf 15944730714125) (lf 15944730714125)) (node (lf 8412634141899923931268) (lf 1135019269706186824) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 8121098345) (lf 11946033202) (lf 8121098345) (lf 8121098345)) (lf 3506491))) (node (node (node (lf 1597579) (lf 3342709) (lf 1597579) (lf 1597579)) (node (lf 10994736881380117200906) (lf 7084360458003596869660) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1062962225558880396) (lf 990873288258060308) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 7852679219) (lf 8707746009480191049784) (lf 7852679219) (lf 7852679219))) (node (node (lf 1206973497100812292) (lf 864791194952532022) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 134702591025301) (lf 1135002771931463726) (lf 134702591025301) (lf 134702591025301)) (node (lf 135254360342726) (lf 9127460872) (lf 135254360342726) (lf 135254360342726)) (lf 68727329366109)) (node (node (lf 46732801187861) (lf 79172890460176) (lf 46732801187861) (lf 46732801187861)) (node (lf 35738222026781) (lf 9298023806540972556346) (lf 35738222026781) (lf 35738222026781)) (node (lf 942187) (lf 9932603412) (lf 942187) (lf 942187)) (lf 3260685)) (node (node (lf 121506840682637) (lf 95663149137944) (lf 121506840682637) (lf 121506840682637)) (node (lf 7896134315035445444742) (lf 113263388557390) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7181262891) (lf 655420) (lf 7181262891) (lf 7181262891)) (lf 3260741))) (node (node (node (lf 882786900221427845) (lf 89619861536784) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 11142328850567594852366) (lf 918839887569354780) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 62127843434569) (lf 860288695306485802) (lf 62127843434569) (lf 62127843434569)) (node (lf 68727597867061) (lf 945863679390810172) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 13758603405) (lf 927847087293972544) (lf 13758603405) (lf 13758603405)) (node (lf 100617327796375) (lf 918844287226544180) (lf 100617327796375) (lf 100617327796375)) (node (lf 1549285556453179416) (lf 828737103596027912) (lf 1549285556453179416) (lf 1549285556453179416)) (lf 1153060609606975724)) (node (node (lf 3691192343) (lf 7600869285471334072336) (lf 3691192343) (lf 3691192343)) (node (lf 1564859) (lf 8043681241621995257920) (lf 1564859) (lf 1564859)) (node (lf 8929278100447367282850) (lf 9002839851673342902292) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3375389)) (node (node (lf 1319055) (lf 112162400288792) (lf 1319055) (lf 1319055)) (node (lf 57729796874309) (lf 119860458618970) (lf 57729796874309) (lf 57729796874309)) (node (lf 1639378441600868458) (lf 127556905664586) (lf 1639378441600868458) (lf 1639378441600868458)) (lf 3490127))) (node (node (node (lf 1140924423) (lf 102265520603160) (lf 1140924423) (lf 1140924423)) (node (lf 1974465) (lf 112160655999004) (lf 1974465) (lf 1974465)) (node (lf 1089990970954113218) (lf 1062958370959122502) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 2023543) (lf 1098986069003206724) (lf 2023543) (lf 2023543))) (node (node (lf 44531361882121) (lf 119860458971226) (lf 44531361882121) (lf 44531361882121)) (node (lf 66524279136281) (lf 927840487338524724) (lf 66524279136281) (lf 66524279136281)) (node (lf 1810525) (lf 1062924286098538504) (lf 1810525) (lf 1810525)) (lf 2105535)) (node (node (lf 1269787) (lf 900799098364952592) (lf 1269787) (lf 1269787)) (node (lf 1614019) (lf 1080969471202066496) (lf 1614019) (lf 1614019)) (node (lf 6912794663) (lf 101166210285606) (lf 6912794663) (lf 6912794663)) (lf 3359023)) (node (node (lf 10805813393) (lf 927851479636181016) (lf 10805813393) (lf 10805813393)) (node (lf 1044945627757707400) (lf 1080981565829988436) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 9298240007368016167116) (lf 8560090982201348735014) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3359067)))) (node (node (node (node (lf 155655) (lf 3285391) (lf 155655) (lf 155655)) (node (lf 8486322024707295297670) (lf 131948912214040) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8634058123378647646346) (lf 1044909887320743944) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 13577380161132323242064) (lf 909828284765143096) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 5033517067) (lf 89620667629596) (lf 5033517067) (lf 5033517067)) (node (lf 31339638579221) (lf 864786791604420654) (lf 31339638579221) (lf 31339638579221)) (node (lf 7852433429) (lf 666607517010395144) (lf 7852433429) (lf 7852433429)) (lf 16980599019)) (node (node (lf 14161191059) (lf 702640708586242064) (lf 14161191059) (lf 14161191059)) (node (lf 94905178124558541550665754) (lf 900819986669961270) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 778331) (lf 8560036924712169029644) (lf 778331) (lf 778331)) (lf 2105537)) (node (node (lf 51131384569877) (lf 837755296490422296) (lf 51131384569877) (lf 51131384569877)) (node (lf 98531217821735768226848834) (lf 9298086864632337252424) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 132506789404873) (lf 107764488110136) (lf 132506789404873) (lf 132506789404873)) (lf 3326269))) (node (node (node (lf 872488965) (lf 3539321) (lf 872488965) (lf 872488965)) (node (lf 12550758539) (lf 810733700471226396) (lf 12550758539) (lf 12550758539)) (node (lf 44535523139655) (lf 12819300408) (lf 44535523139655) (lf 44535523139655)) (node (lf 16846332147) (lf 8707755016679445807160) (lf 16846332147) (lf 16846332147))) (node (node (lf 9731940491) (lf 1080963977066709046) (lf 9731940491) (lf 9731940491)) (node (lf 1098979476296319124) (lf 7379535397975390371892) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1108003719927611542) (lf 129751499767816) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 114852675792889672658419772)) (node (node (lf 83418980840614172431630340) (lf 7084252365015470014480) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 68723570860061) (lf 1080976073238118458) (lf 68723570860061) (lf 68723570860061)) (node (lf 1990885) (lf 120956211920916) (lf 1990885) (lf 1990885)) (lf 3408145)) (node (node (lf 990879889489084556) (lf 864790088797028376) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1646665) (lf 113263388852302) (lf 1646665) (lf 1646665)) (node (lf 15906726059) (lf 15838576700) (lf 15906726059) (lf 15906726059)) (lf 3211591))) (node (node (node (lf 4765048839) (lf 837759150552727568) (lf 4765048839) (lf 4765048839)) (node (lf 16040452267) (lf 864776898415689756) (lf 16040452267) (lf 16040452267)) (node (lf 1513271052884099144) (lf 107758515421244) (lf 1513271052884099144) (lf 1513271052884099144)) (node (lf 112434676557187077582258228) (lf 108857020432444) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 5301739535) (lf 105561169854499) (lf 5301739535) (lf 5301739535)) (node (lf 9076653869361651925142) (lf 8855337974269622157364) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 51133398278219) (lf 909801896486076424) (lf 51133398278219) (lf 51133398278219)) (lf 1153060609204256988)) (node (node (lf 14429642899) (lf 9297969740255699828752) (lf 14429642899) (lf 14429642899)) (node (lf 11806208975238779568160) (lf 927853686309896256) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 7047258181) (lf 7748515297854340235284) (lf 7047258181) (lf 7047258181)) (lf 3522845)) (node (node (lf 1564827) (lf 102260219002904) (lf 1564827) (lf 1564827)) (node (lf 57729259970569) (lf 963883575726997582) (lf 57729259970569) (lf 57729259970569)) (node (lf 16175177963) (lf 15838576720) (lf 16175177963) (lf 16175177963)) (lf 3260753))) (node (node (node (lf 4899086345) (lf 13086916632) (lf 4899086345) (lf 4899086345)) (node (lf 92484965266054652776169490) (lf 8043708243428550230044) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 8929206034056095482002) (lf 1044950569250971730) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577880247) (lf 9003002007648207601732) (lf 16577880247) (lf 16577880247))) (node (node (lf 10035389081661512728584) (lf 113260637093966) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 3825639449) (lf 1080962874132299828) (lf 3825639449) (lf 3825639449)) (node (lf 68725718556701) (lf 8707908112678497615880) (lf 68725718556701) (lf 68725718556701)) (lf 2023663)) (node (node (lf 6107389979) (lf 981896878617214992) (lf 6107389979) (lf 6107389979)) (node (lf 1613893) (lf 963875881427320896) (lf 1613893) (lf 1613893)) (node (lf 15638257831) (lf 11140726822) (lf 15638257831) (lf 15638257831)) (lf 3522863)) (node (node (lf 1581217) (lf 1080973869248479256) (lf 1581217) (lf 1581217)) (node (lf 12175328519692063694914) (lf 1135026961187029076) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 7449731119) (lf 909818389160493094) (lf 7449731119) (lf 7449731119)) (lf 3539291)))) (node (node (node (node (lf 1138821) (lf 3457393) (lf 1138821) (lf 1138821)) (node (lf 7046897673) (lf 117655797940248) (lf 7046897673) (lf 7046897673)) (node (lf 112713566560397) (lf 860288693293219852) (lf 112713566560397) (lf 112713566560397)) (node (lf 16175194349) (lf 1044936275599523896) (lf 16175194349) (lf 16175194349))) (node (node (lf 11476787339) (lf 95668451344430) (lf 11476787339) (lf 11476787339)) (node (lf 64324987412501) (lf 112161863663662) (lf 64324987412501) (lf 64324987412501)) (node (lf 64327135043605) (lf 91268592222216) (lf 64327135043605) (lf 64327135043605)) (lf 16846315707)) (node (node (lf 14161240211) (lf 837748699420622864) (lf 14161240211) (lf 14161240211)) (node (lf 138001260109979) (lf 1135007169977679926) (lf 138001260109979) (lf 138001260109979)) (node (lf 2097372) (lf 828739302619283468) (lf 2097372) (lf 2097372)) (lf 3285391)) (node (node (lf 85837127663781805736280076) (lf 927827290380009496) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 118211393167559) (lf 109959216529480) (lf 118211393167559) (lf 118211393167559)) (node (lf 1080992019110461640) (lf 115461069619256) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3440961))) (node (node (node (lf 4630618117) (lf 3391869) (lf 4630618117) (lf 4630618117)) (node (lf 1400973) (lf 9297969746852769595420) (lf 1400973) (lf 1400973)) (node (lf 131405532717255) (lf 13556768842) (lf 131405532717255) (lf 131405532717255)) (node (lf 16577880243) (lf 1062950674377605176) (lf 16577880243) (lf 16577880243))) (node (node (lf 86321394720901) (lf 112162669617210) (lf 86321394720901) (lf 86321394720901)) (node (lf 93696104730989123407855638) (lf 7379562419573154644020) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8120885321) (lf 8560036922513145774088) (lf 8120885321) (lf 8120885321)) (lf 114852675792886373586534460)) (node (node (lf 99516339626117) (lf 702640714760290320) (lf 99516339626117) (lf 99516339626117)) (node (lf 68723570810909) (lf 102262635135034) (lf 68723570810909) (lf 68723570810909)) (node (lf 1990887) (lf 801722101559345172) (lf 1990887) (lf 1990887)) (lf 3522833)) (node (node (lf 270351) (lf 98961684070424) (lf 270351) (lf 270351)) (node (lf 40136939708425) (lf 131955086458964) (lf 40136939708425) (lf 40136939708425)) (node (lf 16846250155) (lf 115461874925636) (lf 16846250155) (lf 16846250155)) (lf 3162443))) (node (node (node (lf 13355786375) (lf 89619862028304) (lf 13355786375) (lf 13355786375)) (node (lf 96218744414351) (lf 900805693018800156) (lf 96218744414351) (lf 96218744414351)) (node (lf 1728595) (lf 945863680263340100) (lf 1728595) (lf 1728595)) (node (lf 139104664576181) (lf 134148203872316) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 13892722831) (lf 112163609141320) (lf 13892722831) (lf 13892722831)) (node (lf 35737953558581) (lf 963882482523619380) (lf 35737953558581) (lf 35737953558581)) (node (lf 121510733439179) (lf 7305793433487435923464) (lf 121510733439179) (lf 121510733439179)) (lf 1007735)) (node (node (lf 963870385950048390) (lf 837748703581650960) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 11806492703664705568800) (lf 112163071918144) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 15906709733) (lf 8117513229723985657876) (lf 15906709733) (lf 15906709733)) (lf 3473695)) (node (node (lf 855771900466610318) (lf 112163071459352) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 7047028745) (lf 1135020364117213262) (lf 7047028745) (lf 7047028745)) (node (lf 16175177957) (lf 134154512400466) (lf 16175177957) (lf 16175177957)) (lf 3227987))) (node (node (node (lf 110510650499205) (lf 10939727896) (lf 110510650499205) (lf 110510650499205)) (node (lf 100617462112403) (lf 85769960718364) (lf 100617462112403) (lf 100617462112403)) (node (lf 5704933397) (lf 1062977062656868447) (lf 5704933397) (lf 5704933397)) (node (lf 8121147509) (lf 1099005860212703312) (lf 8121147509) (lf 8121147509))) (node (node (lf 9731940489) (lf 117660831105108) (lf 9731940489) (lf 9731940489)) (node (lf 8120705081) (lf 9298122882434240004148) (lf 8120705081) (lf 8120705081)) (node (lf 1567320846287667228) (lf 91268860657676) (lf 1567320846287667228) (lf 1567320846287667228)) (lf 2105473)) (node (node (lf 14698127515) (lf 927820693713305616) (lf 14698127515) (lf 14698127515)) (node (lf 97926681115941660810297348) (lf 9298239982621621616704) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16577781927) (lf 134151559610406) (lf 16577781927) (lf 16577781927)) (lf 3309875)) (node (node (lf 417827) (lf 13690896408) (lf 417827) (lf 417827)) (node (lf 99740291233317385788735498) (lf 8855419057754612645974) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16175194287) (lf 7453313361573549899818) (lf 16175194287) (lf 16175194287)) (lf 3514795)))) (node (node (node (node (lf 1204359) (lf 3178869) (lf 1204359) (lf 1204359)) (node (lf 162734700691464) (lf 1135039055815114776) (lf 162734700691464) (lf 162734700691464)) (node (lf 121509793800333) (lf 1062926485121916940) (lf 121509793800333) (lf 121509793800333)) (node (lf 17248952553) (lf 882806687403638840) (lf 17248952553) (lf 17248952553))) (node (node (lf 7453250302387237781643) (lf 963869287243235380) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 64325524299797) (lf 1080959575597416494) (lf 64325524299797) (lf 64325524299797)) (node (lf 65426781003799) (lf 9127297032) (lf 65426781003799) (lf 65426781003799)) (lf 9298289549712696230074)) (node (node (lf 15944596496389) (lf 79170474541072) (lf 15944596496389) (lf 15944596496389)) (node (lf 1126004372998078618) (lf 7600923351756606799930) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 876645) (lf 8117450174931155845132) (lf 876645) (lf 876645)) (lf 3326217)) (node (node (lf 121506572230805) (lf 1134992876326060056) (lf 121506572230805) (lf 121506572230805)) (node (lf 118210990497927) (lf 981894677983346760) (lf 118210990497927) (lf 118210990497927)) (node (lf 1925227) (lf 134152767569976) (lf 1925227) (lf 1925227)) (lf 3547567))) (node (node (node (lf 13221568645) (lf 3383707) (lf 13221568645) (lf 13221568645)) (node (lf 1433647) (lf 8855274910680699322396) (lf 1433647) (lf 1433647)) (node (lf 130855776895174) (lf 15570108511) (lf 130855776895174) (lf 130855776895174)) (node (lf 9224480056519836713138) (lf 8707854095871248138296) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 112710479126669) (lf 1080966176089964602) (lf 112710479126669) (lf 112710479126669)) (node (lf 135802102669491) (lf 7896071253637961613364) (lf 135802102669491) (lf 135802102669491)) (node (lf 5704851481) (lf 9002812823478508863496) (lf 5704851481) (lf 5704851481)) (lf 141304224719085)) (node (node (lf 98966046916740) (lf 783705508053106704) (lf 98966046916740) (lf 98966046916740)) (node (lf 516155) (lf 9298239979323086733370) (lf 516155) (lf 516155)) (node (lf 1925315) (lf 7748461254658811691028) (lf 1925315) (lf 1925315)) (lf 3293461)) (node (node (lf 188431) (lf 98964099989528) (lf 188431) (lf 188431)) (node (lf 7047028807) (lf 1080981572004216918) (lf 7047028807) (lf 7047028807)) (node (lf 68727060930667) (lf 13288210502) (lf 68727060930667) (lf 68727060930667)) (lf 3293515))) (node (node (node (lf 13355901063) (lf 89620666875928) (lf 13355901063) (lf 13355901063)) (node (lf 1433745) (lf 927853683893977116) (lf 1433745) (lf 1433745)) (node (lf 102158438020455122562727954) (lf 909835982755938374) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 138554908754100) (lf 891820483728162884) (lf 138554908754100) (lf 138554908754100))) (node (node (lf 13892706439) (lf 113263389204558) (lf 13892706439) (lf 13892706439)) (node (lf 35737953558553) (lf 927840484922605620) (lf 35737953558553) (lf 35737953558553)) (node (lf 120410684874907) (lf 8560181037701221892104) (lf 120410684874907) (lf 120410684874907)) (lf 115457138689183988937637950)) (node (node (lf 1677893641) (lf 864770301345923088) (lf 1677893641) (lf 1677893641)) (node (lf 565315) (lf 8043708263219759530048) (lf 565315) (lf 565315)) (node (lf 15906676933) (lf 9003001981259928535060) (lf 15906676933) (lf 15906676933)) (lf 3162411)) (node (node (lf 4362346525) (lf 1080969471201902616) (lf 4362346525) (lf 4362346525)) (node (lf 128106595131529) (lf 981897976518230094) (lf 128106595131529) (lf 128106595131529)) (node (lf 139104127590605) (lf 134155988795496) (lf 139104127590605) (lf 139104127590605)) (lf 3178841))) (node (node (node (lf 109960827576454) (lf 819744752848519196) (lf 109960827576454) (lf 109960827576454)) (node (lf 133603213598867) (lf 9298239962830412316700) (lf 133603213598867) (lf 133603213598867)) (node (lf 64327135158341) (lf 6789032397843495747592) (lf 64327135158341) (lf 64327135158341)) (lf 8121032761)) (node (node (lf 1204243) (lf 13087211604) (lf 1204243) (lf 1204243)) (node (lf 105565532897460) (lf 9298239976024551850036) (lf 105565532897460) (lf 105565532897460)) (node (lf 139103053766861) (lf 9395732492) (lf 139103053766861) (lf 139103053766861)) (lf 8658034801)) (node (node (lf 14698111115) (lf 79172890951696) (lf 14698111115) (lf 14698111115)) (node (lf 125907571875973) (lf 963882483865796680) (lf 125907571875973) (lf 125907571875973)) (node (lf 7584161895) (lf 11409162282) (lf 7584161895) (lf 7584161895)) (lf 3506487)) (node (node (lf 1368103) (lf 13691191320) (lf 1368103) (lf 1368103)) (node (lf 129207314784459) (lf 1080983765390327898) (lf 129207314784459) (lf 129207314784459)) (node (lf 16040911023) (lf 828760191998033970) (lf 16040911023) (lf 16040911023)) (lf 3178857))))) (node (node (node (node (node (lf 155653) (lf 3260781) (lf 155653) (lf 155653)) (node (lf 1035927981531652258) (lf 113257751363608) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 8634058124478226456770) (lf 882780300131205128) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 62129722695761) (lf 1098976173398392882) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 2885787659) (lf 89620667334684) (lf 2885787659) (lf 2885787659)) (node (lf 8929061901273685835922) (lf 837765193840148526) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 6241820693) (lf 81372987424776) (lf 6241820693) (lf 6241820693)) (lf 8389615675)) (node (node (lf 10134659219) (lf 1135026963804553306) (lf 10134659219) (lf 10134659219)) (node (lf 1531963) (lf 918839889314185270) (lf 1531963) (lf 1531963)) (node (lf 16980353181) (lf 129751768203276) (lf 16980353181) (lf 16980353181)) (lf 17249050817)) (node (node (lf 33537051025421) (lf 1080943083460100112) (lf 33537051025421) (lf 33537051025421)) (node (lf 1026930679425286276) (lf 927851480038883400) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7584161865) (lf 127555295051826) (lf 7584161865) (lf 7584161865)) (lf 3522875))) (node (node (node (lf 1335443) (lf 3252619) (lf 1335443) (lf 1335443)) (node (lf 12550791339) (lf 7379508363183486566428) (lf 12550791339) (lf 12550791339)) (node (lf 1062970472097464460) (lf 1044916484390510612) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 8255332403) (lf 9002893914660080746552) (lf 8255332403) (lf 8255332403))) (node (node (lf 1206980094371930122) (lf 112162401181750) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 101167217918100) (lf 7084369478396991160372) (lf 101167217918100) (lf 101167217918100)) (node (lf 118211594469526) (lf 115457848393736) (lf 118211594469526) (lf 118211594469526)) (lf 68727329366077)) (node (node (lf 83417800140907063963435012) (lf 1134986279256260624) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 68723839311931) (lf 918844287629197370) (lf 68723839311931) (lf 68723839311931)) (node (lf 106994141370981130044981282) (lf 107762072190996) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3293453)) (node (node (lf 121506572181645) (lf 95665565057048) (lf 121506572181645) (lf 121506572181645)) (node (lf 8486430125394151096454) (lf 963883583645859918) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16040960235) (lf 14093533244) (lf 16040960235) (lf 16040960235)) (lf 3293509))) (node (node (node (lf 1105927) (lf 734172510832263184) (lf 1105927) (lf 1105927)) (node (lf 11142328850567594819598) (lf 7600923335263932383260) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 44535523123217) (lf 1062942977796333610) (lf 44535523123217) (lf 44535523123217)) (node (lf 66528305913909) (lf 990899676335603772) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 7526974222789667537028) (lf 105564055699520) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 135801968418983) (lf 7600959377255090946100) (lf 135801968418983) (lf 135801968418983)) (node (lf 12691900401952093700120) (lf 8560117987306438590472) (lf 12691900401952093700120) (lf 12691900401952093700120)) (lf 1153060609606975708)) (node (node (lf 5838675991) (lf 810727103401459728) (lf 5838675991) (lf 5838675991)) (node (lf 1564855) (lf 8855337980866691924032) (lf 1564855) (lf 1564855)) (node (lf 1876069) (lf 882786895388966932) (lf 1876069) (lf 1876069)) (lf 3391773)) (node (node (lf 1564833) (lf 100063611633688) (lf 1564833) (lf 1564833)) (node (lf 44535120437257) (lf 131955086524528) (lf 44535120437257) (lf 44535120437257)) (node (lf 1639378441399517284) (lf 14093533264) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3178833))) (node (node (node (lf 1677795335) (lf 105564055535640) (lf 1677795335) (lf 1677795335)) (node (lf 1974417) (lf 1135019266753396764) (lf 1974417) (lf 1974417)) (node (lf 981902380672499858) (lf 990902975072010314) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 8121147479) (lf 8117513256112264724548) (lf 8121147479) (lf 8121147479))) (node (node (lf 10035172900632860393480) (lf 131955086876784) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 4362543157) (lf 9298086853637220974644) (lf 4362543157) (lf 4362543157)) (node (lf 68725718605909) (lf 1098953083654373384) (lf 68725718605909) (lf 68725718605909)) (lf 2056439)) (node (node (lf 1946378259) (lf 927853683088670736) (lf 1946378259) (lf 1946378259)) (node (lf 1630403) (lf 105561170018368) (lf 1630403) (lf 1630403)) (node (lf 16040927463) (lf 11140562982) (lf 16040927463) (lf 16040927463)) (lf 3440943)) (node (node (lf 12953329821) (lf 109956800512024) (lf 12953329821) (lf 12953329821)) (node (lf 127556839325832) (lf 117655797940308) (lf 127556839325832) (lf 127556839325832)) (node (lf 1957999) (lf 7231952430489609371686) (lf 1957999) (lf 1957999)) (lf 3391835)))) (node (node (node (node (lf 155659) (lf 3375473) (lf 155659) (lf 155659)) (node (lf 3825524745) (lf 8053751832) (lf 3825524745) (lf 3825524745)) (node (lf 8634058124478159274122) (lf 1062924286098661384) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 13577380161132323209296) (lf 101160438956088) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 9597722763) (lf 1134996726765027356) (lf 9597722763) (lf 9597722763)) (node (lf 64325255864371) (lf 864786794020339758) (lf 64325255864371) (lf 64325255864371)) (node (lf 64327672045637) (lf 8117233999950018412552) (lf 64327672045637) (lf 64327672045637)) (lf 16980599003)) (node (node (lf 12013723795) (lf 783705503086870544) (lf 12013723795) (lf 12013723795)) (node (lf 94905178124558541550600218) (lf 112162400534582) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 778327) (lf 828739301277106188) (lf 778327) (lf 778327)) (lf 3162371)) (node (node (lf 51131384569869) (lf 864776894657298456) (lf 51131384569869) (lf 51131384569869)) (node (lf 98530627489893313900199942) (lf 963880277192114248) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 132506789388489) (lf 108863999754296) (lf 132506789388489) (lf 132506789388489)) (lf 3350935))) (node (node (node (lf 1409359877) (lf 3187075) (lf 1409359877) (lf 1409359877)) (node (lf 15772115115) (lf 7896017197248293535772) (lf 15772115115) (lf 15772115115)) (node (lf 100949364644900102929465358) (lf 778300) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16443662547) (lf 8707773031077955321912) (lf 16443662547) (lf 16443662547))) (node (node (lf 112709673787531) (lf 100066497855542) (lf 112709673787531) (lf 112709673787531)) (node (lf 134152566751380) (lf 918836590645035060) (lf 134152566751380) (lf 134152566751380)) (node (lf 5839167561) (lf 134149546344456) (lf 5839167561) (lf 5839167561)) (lf 114852675792889672658288700)) (node (node (lf 83418980840616371454885892) (lf 7379400270195359711248) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 35738221977629) (lf 112162669264954) (lf 35738221977629) (lf 35738221977629)) (node (lf 1876163) (lf 127553281785876) (lf 1876163) (lf 1876163)) (lf 3440913)) (node (node (lf 990878240020267148) (lf 900818886352863256) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 44535120453701) (lf 1135020369486250062) (lf 44535120453701) (lf 44535120453701)) (node (lf 16040943819) (lf 16375513148) (lf 16040943819) (lf 16040943819)) (lf 3227975))) (node (node (node (lf 9597689991) (lf 864780748316999696) (lf 9597689991) (lf 9597689991)) (node (lf 11745419407) (lf 9298023790048298139676) (lf 11745419407) (lf 11745419407)) (node (lf 1513254010252492816) (lf 127550328922172) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 112434528969722038816768052) (lf 990902974870536252) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 5301985295) (lf 105564055994432) (lf 5301985295) (lf 5301985295)) (node (lf 9076653869361651826838) (lf 9298059832039456702516) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 104575551798932480008470554) (lf 74772159889416) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (lf 1056891)) (node (node (lf 12282159239) (lf 819734305072136208) (lf 12282159239) (lf 12282159239)) (node (lf 11806492703664705601592) (lf 112163071623232) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7852630117) (lf 8117450179329202356244) (lf 7852630117) (lf 7852630117)) (lf 3359007)) (node (node (lf 1237135) (lf 102262634922008) (lf 1237135) (lf 1237135)) (node (lf 7047094345) (lf 981897974504915022) (lf 7047094345) (lf 7047094345)) (node (lf 139104127639757) (lf 16375513168) (lf 139104127639757) (lf 139104127639757)) (lf 3293521))) (node (node (node (lf 4899151881) (lf 117658683621400) (lf 4899151881) (lf 4899151881)) (node (lf 92487031301390908245950482) (lf 927827293198991388) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 6241820755) (lf 1062964968028889170) (lf 6241820755) (lf 6241820755)) (node (lf 16577781975) (lf 1044943972181082182) (lf 16577781975) (lf 16577781975))) (node (node (lf 10035389081661512712200) (lf 1080977171206242382) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 8120639541) (lf 98964100251700) (lf 8120639541) (lf 8120639541)) (node (lf 1567320846287716436) (lf 9003056017858387312648) (lf 1567320846287716436) (lf 1567320846287716436)) (lf 2023615)) (node (node (lf 10537361555) (lf 1080976070419546128) (lf 10537361555) (lf 10537361555)) (node (lf 11953940565910847266882) (lf 9298122889031309770816) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 16040911047) (lf 120957419880486) (lf 16040911047) (lf 16040911047)) (lf 3162419)) (node (node (lf 1335331) (lf 109959216431128) (lf 1335331) (lf 1335331)) (node (lf 12175256455500754599946) (lf 131949449314388) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16175194347) (lf 9003056034351061729318) (lf 16175194347) (lf 16175194347)) (lf 3244381)))) (node (node (node (node (lf 1204357) (lf 3482023) (lf 1204357) (lf 1204357)) (node (lf 162734700691494) (lf 1135024762163740696) (lf 162734700691494) (lf 162734700691494)) (node (lf 130306960629963) (lf 882782499154460684) (lf 130306960629963) (lf 130306960629963)) (node (lf 16175194345) (lf 1062950674377441336) (lf 16175194345) (lf 16175194345))) (node (node (lf 11476885643) (lf 837768497676632116) (lf 11476885643) (lf 11476885643)) (node (lf 33538930286613) (lf 927837186387722286) (lf 33538930286613) (lf 33538930286613)) (node (lf 1761367) (lf 93467615510536) (lf 1761367) (lf 1761367)) (lf 16846250203)) (node (node (lf 14161436819) (lf 864770297587499024) (lf 14161436819) (lf 14161436819)) (node (lf 138001260044443) (lf 1080963974181027894) (lf 138001260044443) (lf 138001260044443)) (node (lf 1802400) (lf 8560117989505461846028) (lf 1802400) (lf 1802400)) (lf 3293443)) (node (node (lf 85837127663780156267462668) (lf 85767544340504) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 127007486189767) (lf 1135017065582329928) (lf 127007486189767) (lf 127007486189767)) (node (lf 128108541542600) (lf 120958627840056) (lf 128108541542600) (lf 128108541542600)) (lf 3473729))) (node (node (node (lf 4630683653) (lf 3416479) (lf 4630683653) (lf 4630683653)) (node (lf 1941675) (lf 7084387479601361141788) (lf 1941675) (lf 1941675)) (node (lf 113813078204559) (lf 778320) (lf 113813078204559) (lf 113813078204559)) (node (lf 16846315731) (lf 1098979471933440056) (lf 16846315731) (lf 16846315731))) (node (node (lf 9731940485) (lf 102265520816186) (lf 9731940485) (lf 9731940485)) (node (lf 93696104730989123407757334) (lf 918839889179967540) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 5839069209) (lf 8560054936911655288840) (lf 5839069209) (lf 5839069209)) (lf 139105067245805)) (node (node (lf 810733704834072708) (lf 9297861653864642740240) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 11658900736126696767540) (lf 1135009369000935482) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 1892547) (lf 828743699323617300) (lf 1892547) (lf 1892547)) (lf 3178773)) (node (node (lf 778273) (lf 963869282075574296) (lf 778273) (lf 778273)) (node (lf 5436416071) (lf 13691191380) (lf 5436416071) (lf 5436416071)) (node (lf 15772246187) (lf 127556503011396) (lf 15772246187) (lf 15772246187)) (lf 3195211))) (node (node (node (lf 11208351879) (lf 1080953530431176720) (lf 11208351879) (lf 11208351879)) (node (lf 131403384971431) (lf 8855337961075482624028) (lf 131403384971431) (lf 131403384971431)) (node (lf 50033618231379) (lf 990899676537126980) (lf 50033618231379) (lf 50033618231379)) (node (lf 139104664461493) (lf 1098993765584617532) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 11745222795) (lf 927851485340483656) (lf 11745222795) (lf 11745222795)) (node (lf 31339772813337) (lf 1080976072835465268) (lf 31339772813337) (lf 31339772813337)) (node (lf 138003542139091) (lf 882780299124572168) (lf 138003542139091) (lf 138003542139091)) (lf 1007711)) (node (node (lf 1677910037) (lf 9297996761853464100880) (lf 1677910037) (lf 1677910037)) (node (lf 12953526433) (lf 1135019269169315904) (lf 12953526433) (lf 12953526433)) (node (lf 16443580645) (lf 8560235087493820203028) (lf 16443580645) (lf 16443580645)) (lf 3490079)) (node (node (lf 1318945) (lf 927847081589604376) (lf 1318945) (lf 1318945)) (node (lf 128106595147973) (lf 963883578008715342) (lf 128106595147973) (lf 128106595147973)) (node (lf 139104396091597) (lf 127558113624156) (lf 139104396091597) (lf 139104396091597)) (lf 3277139))) (node (node (node (lf 79174032212100) (lf 13087211544) (lf 79174032212100) (lf 79174032212100)) (node (lf 133602945179827) (lf 1134992876326518812) (lf 133602945179827) (lf 133602945179827)) (node (lf 51132995625029) (lf 5460866824533992112136) (lf 51132995625029) (lf 51132995625029)) (node (lf 8121131113) (lf 1099008059235991632) (lf 8121131113) (lf 8121131113))) (node (node (lf 10805715085) (lf 119857706909780) (lf 10805715085) (lf 10805715085)) (node (lf 66524816023577) (lf 8855419039062914973748) (lf 66524816023577) (lf 66524816023577)) (node (lf 14832853197) (lf 93467883945996) (lf 14832853197) (lf 14832853197)) (lf 8658067577)) (node (node (lf 12550627475) (lf 963849490866536464) (lf 12550627475) (lf 12550627475)) (node (lf 11953940565910645915652) (lf 1135012667536113728) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15503777959) (lf 101166478721066) (lf 15503777959) (lf 15503777959)) (lf 3326259)) (node (node (lf 1368227) (lf 117661435084824) (lf 1368227) (lf 1368227)) (node (lf 120410416455883) (lf 981902374564741206) (lf 120410416455883) (lf 120410416455883)) (node (lf 16040943823) (lf 828755795293700138) (lf 16040943823) (lf 16040943823)) (lf 3162467)))) (node (node (node (node (lf 1335431) (lf 3195253) (lf 1335431) (lf 1335431)) (node (lf 1400875) (lf 138546787581976) (lf 1400875) (lf 1400875)) (node (lf 130305886822541) (lf 9932890132) (lf 130305886822541) (lf 130305886822541)) (node (lf 1153054011731837160) (lf 7748515317645549535288) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 1155085) (lf 1080962877555081268) (lf 1155085) (lf 1155085)) (node (lf 101716973740181) (lf 95665565368366) (lf 101716973740181) (lf 101716973740181)) (node (lf 65426780905495) (lf 107761266884616) (lf 65426780905495) (lf 65426780905495)) (lf 2072701)) (node (node (lf 29139004497941) (lf 963849490866044944) (lf 29139004497941) (lf 29139004497941)) (node (lf 1126004372998013082) (lf 864793388674187322) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 942181) (lf 91269397528596) (lf 942181) (lf 942181)) (lf 3178765)) (node (node (lf 121506572230797) (lf 837765192095219736) (lf 121506572230797) (lf 121506572230797)) (node (lf 127008023109831) (lf 9298140907827865796680) (lf 127008023109831) (lf 127008023109831)) (node (lf 7449976939) (lf 13153894460) (lf 7449976939) (lf 7449976939)) (lf 3178821))) (node (node (node (lf 10000375941) (lf 3473791) (lf 10000375941) (lf 10000375941)) (node (lf 25841409253391) (lf 837755300651417628) (lf 25841409253391) (lf 25841409253391)) (node (lf 113813011087502) (lf 15838576735) (lf 113813011087502) (lf 113813011087502)) (node (lf 2007157) (lf 9003002001051137835064) (lf 2007157) (lf 2007157))) (node (node (lf 13758505101) (lf 102265521111098) (lf 13758505101) (lf 13758505101)) (node (lf 101717107859607) (lf 8855301945472603127860) (lf 101717107859607) (lf 101717107859607)) (node (lf 8120868889) (lf 828737102253850632) (lf 8120868889) (lf 8120868889)) (lf 141304224719069)) (node (node (lf 810733704834072708) (lf 7084360451406527102992) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 516151) (lf 1135009369001230394) (lf 516151) (lf 516151)) (node (lf 1925283) (lf 8117396136133673811988) (lf 1925283) (lf 1925283)) (lf 3326229)) (node (node (lf 86441664369572614215221262) (lf 1135006070465789976) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 4899528713) (lf 117661435363414) (lf 4899528713) (lf 4899528713)) (node (lf 68727060930661) (lf 127556637229126) (lf 68727060930661) (lf 68727060930661)) (lf 3359055))) (node (node (node (lf 13356032135) (lf 95668450738200) (lf 13356032135) (lf 13356032135)) (node (lf 1974447) (lf 112160655704092) (lf 1974447) (lf 1974447)) (node (lf 133605361377491) (lf 945864779774967878) (lf 133605361377491) (lf 133605361377491)) (node (lf 134706416615604) (lf 8560181070686570725444) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 13892968591) (lf 13691543636) (lf 13892968591) (lf 13892968591)) (node (lf 66524816023607) (lf 7896134304032744914996) (lf 66524816023607) (lf 66524816023607)) (node (lf 1126020867820241050) (lf 9002902895471056437256) (lf 1126020867820241050) (lf 1126020867820241050)) (lf 2105595)) (node (node (lf 3825410069) (lf 9298023783451228373008) (lf 3825410069) (lf 3825410069)) (node (lf 581699) (lf 927847084408291392) (lf 581699) (lf 581699)) (node (lf 16443547845) (lf 9003056024455457079316) (lf 16443547845) (lf 16443547845)) (lf 3244331)) (node (node (lf 2214797329) (lf 105561169854488) (lf 2214797329) (lf 2214797329)) (node (lf 127556839325892) (lf 9298140911126400680014) (lf 127556839325892) (lf 127556839325892)) (node (lf 16980484325) (lf 134156257230956) (lf 16980484325) (lf 16980484325)) (lf 3211609))) (node (node (node (lf 109960827576452) (lf 837759151358033948) (lf 109960827576452) (lf 109960827576452)) (node (lf 6863008549520194945170) (lf 1134992876326813724) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 46734814781461) (lf 630578718649188360) (lf 46734814781461) (lf 46734814781461)) (lf 113643749955258445950943288)) (node (node (lf 1543675923) (lf 138549404860500) (lf 1543675923) (lf 1543675923)) (node (lf 105565532897460) (lf 1135006070466347060) (lf 105565532897460) (lf 105565532897460)) (node (lf 121510733389981) (lf 107761535320076) (lf 121510733389981) (lf 121510733389981)) (lf 8658034753)) (node (node (lf 14698373275) (lf 1134986279256752144) (lf 14698373275) (lf 14698373275)) (node (lf 125907840311429) (lf 981896882375311432) (lf 125907840311429) (lf 125907840311429)) (node (lf 8121032807) (lf 127554758180906) (lf 8121032807) (lf 8121032807)) (lf 3522871)) (node (node (lf 3691372583) (lf 138552156323864) (lf 3691372583) (lf 3691372583)) (node (lf 120410282221707) (lf 9298239996915272777818) (lf 120410282221707) (lf 120410282221707)) (node (lf 16040714415) (lf 7231952437086679138354) (lf 16040714415) (lf 16040714415)) (lf 3309929))))) (node (node (node (node (node (lf 286725) (lf 3309933) (lf 286725) (lf 286725)) (node (lf 1035923583015338118) (lf 1135020364117164056) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8043708269824413548682) (lf 909801897895477256) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 13577380161132323242088) (lf 882806686598266936) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 5033271307) (lf 981874339434151964) (lf 5033271307) (lf 5033271307)) (node (lf 1482805) (lf 8855274920576303972398) (lf 1482805) (lf 1482805)) (node (lf 7852433477) (lf 666607515668217864) (lf 7852433477) (lf 7852433477)) (lf 8255135803)) (node (node (lf 10403094675) (lf 1135039058432458864) (lf 10403094675) (lf 10403094675)) (node (lf 33539064487979) (lf 864791192066850870) (lf 33539064487979) (lf 33539064487979)) (node (lf 139103053652125) (lf 134149814779916) (lf 139103053652125) (lf 139103053652125)) (lf 2105585)) (node (node (lf 33537050976269) (lf 1134986279257047056) (lf 33537050976269) (lf 33537050976269)) (node (lf 1026932878448541828) (lf 8855365006862502707272) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 8121032777) (lf 134152364916786) (lf 8121032777) (lf 8121032777)) (lf 3277117))) (node (node (node (lf 7158066364012550996100) (lf 3424633) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11745452171) (lf 918833290499489820) (lf 11745452171) (lf 11745452171)) (node (lf 1062970472097415308) (lf 1062930883168428052) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 7718199347) (lf 891813886658396216) (lf 7718199347) (lf 7718199347))) (node (node (lf 1206980094170578948) (lf 100066497560630) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 134152768102578) (lf 819754096281436212) (lf 134152768102578) (lf 134152768102578)) (node (lf 135254360342678) (lf 120955406614536) (lf 135254360342678) (lf 135254360342678)) (lf 68727329235005)) (node (node (lf 83418980732527781374738436) (lf 6641530507245635469328) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 33539064504349) (lf 9298059835337991585850) (lf 33539064504349) (lf 33539064504349)) (node (lf 1892581) (lf 9932767252) (lf 1892581) (lf 1892581)) (lf 3326221)) (node (node (lf 720662262378037388) (lf 1135002771930857496) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 8486466154191170060422) (lf 981897982155374670) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16846266603) (lf 14764703804) (lf 16846266603) (lf 16846266603)) (lf 3342661))) (node (node (node (lf 4764803079) (lf 810737552788455440) (lf 4764803079) (lf 4764803079)) (node (lf 11745452199) (lf 864776895999770652) (lf 11745452199) (lf 11745452199)) (node (lf 62127843434513) (lf 97862910869554) (lf 62127843434513) (lf 62127843434513)) (node (lf 68727329169461) (lf 1044942872669356092) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1171471) (lf 981890282822516800) (lf 1171471) (lf 1171471)) (node (lf 7010591510958326464662) (lf 900818887158333492) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1549304248285069336) (lf 882780298319200264) (lf 1549304248285069336) (lf 1549304248285069336)) (lf 1153060609606910172)) (node (node (lf 5838659591) (lf 8855247882485865283600) (lf 5838659591) (lf 5838659591)) (node (lf 1564847) (lf 900825486644019264) (lf 1564847) (lf 1564847)) (node (lf 7315726437) (lf 1098959680723976212) (lf 7315726437) (lf 7315726437)) (lf 3473693)) (node (node (lf 1269911) (lf 864793387331960856) (lf 1269911) (lf 1269911)) (node (lf 7047028805) (lf 1135039061183922288) (lf 7047028805) (lf 7047028805)) (node (lf 1639378441600868452) (lf 14764703824) (lf 1639378441600868452) (lf 1639378441600868452)) (lf 3211601))) (node (node (node (lf 1677795333) (lf 13691543576) (lf 1677795333) (lf 1677795333)) (node (lf 131954281660560) (lf 927827290783072284) (lf 131954281660560) (lf 131954281660560)) (node (lf 1089988771729391762) (lf 1044946171204460618) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 8121147447) (lf 8707809066472044118084) (lf 8121147447) (lf 8121147447))) (node (node (lf 10035389073414974177288) (lf 13691543672) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 35737953542169) (lf 963869282075836468) (lf 35737953542169) (lf 35737953542169)) (node (lf 51133398294557) (lf 9002956938666584981512) (lf 51133398294557) (lf 51133398294557)) (lf 2056431)) (node (node (lf 3959660571) (lf 112159850397712) (lf 3959660571) (lf 3959660571)) (node (lf 1663171) (lf 1135012667535818816) (lf 1663171) (lf 1663171)) (node (lf 16577798375) (lf 107763280150566) (lf 16577798375) (lf 16577798375)) (lf 3457327)) (node (node (lf 1319069) (lf 963880277192015896) (lf 1319069) (lf 1319069)) (node (lf 127556839309448) (lf 1135024762163740756) (lf 127556839309448) (lf 127556839309448)) (node (lf 7584211023) (lf 8560118003799113007142) (lf 7584211023) (lf 7584211023)) (lf 3440987)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408241) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 7046897703) (lf 138546787287064) (lf 7046897703) (lf 7046897703)) (node (lf 121509793849541) (lf 9396019212) (lf 121509793849541) (lf 121509793849541)) (node (lf 13577380161132188991568) (lf 945857082320977976) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 11476770955) (lf 95663149137955) (lf 11476770955) (lf 11476770955)) (node (lf 33538661834773) (lf 918844286823890990) (lf 33538661834773) (lf 33538661834773)) (node (lf 51132995510293) (lf 8559955857719852957704) (lf 51132995510293) (lf 51132995510293)) (lf 16980598971)) (node (node (lf 14161207443) (lf 810727101253746704) (lf 14161207443) (lf 14161207443)) (node (lf 102816351084699) (lf 112162400829494) (lf 102816351084699) (lf 102816351084699)) (node (lf 778319) (lf 7305739392490930634764) (lf 778319) (lf 778319)) (lf 3187075)) (node (node (lf 85835946946058649289785356) (lf 900805692213133336) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 98531217785703672605851654) (lf 981894675970031688) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1080992019110461640) (lf 111063023042616) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3375425))) (node (node (node (lf 4630585349) (lf 3219847) (lf 4630585349) (lf 4630585349)) (node (lf 15771984011) (lf 8855247889082935050268) (lf 15771984011) (lf 15771984011)) (node (lf 100949364644900102929432590) (lf 13154115652) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16443662515) (lf 945857082321141816) (lf 16443662515) (lf 16443662515))) (node (node (lf 10537246859) (lf 1135007172595253302) (lf 10537246859) (lf 10537246859)) (node (lf 134152768102548) (lf 837768494790950964) (lf 134152768102548) (lf 134152768102548)) (node (lf 8120885333) (lf 6272640657369000624136) (lf 8120885333) (lf 8120885333)) (lf 114852675792889672121417788)) (node (node (lf 83418980840616371656237060) (lf 702640712344371216) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 68723839311925) (lf 927843785873408058) (lf 68723839311925) (lf 68723839311925)) (node (lf 1876131) (lf 134150351650836) (lf 1876131) (lf 1876131)) (lf 3457297)) (node (node (lf 990879889489035404) (lf 112162266054680) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 4899528773) (lf 117661435084884) (lf 4899528773) (lf 4899528773)) (node (lf 16040943787) (lf 108864805060676) (lf 16040943787) (lf 16040943787)) (lf 3260743))) (node (node (node (lf 10134560903) (lf 900809545336029200) (lf 10134560903) (lf 10134560903)) (node (lf 16040452263) (lf 918844285615931420) (lf 16040452263) (lf 16040452263)) (node (lf 12396716465226540187664) (lf 891820484734795844) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 112434676543674628493180980) (lf 120952453726268) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 9731956875) (lf 105561169879104) (lf 9731956875) (lf 9731956875)) (node (lf 9076653868811560468630) (lf 927853685504589876) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 104576584825608357357961242) (lf 990866690986704904) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 1056879)) (node (node (lf 14429642887) (lf 7084387473004291375120) (lf 14429642887) (lf 14429642887)) (node (lf 96718788228421268288241696) (lf 963882483328925760) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7315693637) (lf 8707745989688981749780) (lf 7315693637) (lf 7315693637)) (lf 3408159)) (node (node (lf 1564823) (lf 1135009369000722456) (lf 1564823) (lf 1564823)) (node (lf 5436416009) (lf 1080977167783460942) (lf 5436416009) (lf 5436416009)) (node (lf 16980484331) (lf 120960372670546) (lf 16980484331) (lf 16980484331)) (lf 3342673))) (node (node (node (lf 79791760533807327459983364) (lf 117660831105048) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 92487031319405306755432466) (lf 963856087936303132) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 5704933445) (lf 1044956066809110620) (lf 5704933445) (lf 5704933445)) (node (lf 16577781943) (lf 1062970465587003472) (lf 16577781943) (lf 16577781943))) (node (node (lf 9731956877) (lf 113260637388878) (lf 9731956877) (lf 9731956877)) (node (lf 66524279119897) (lf 1135006070466052148) (lf 66524279119897) (lf 66524279119897)) (node (lf 1567303803656110108) (lf 81373255860236) (lf 1567303803656110108) (lf 1567303803656110108)) (lf 1958079)) (node (node (lf 10537361547) (lf 112159850692624) (lf 10537361547) (lf 10537361547)) (node (lf 11953868501719538221060) (lf 981890279936835648) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 16040911015) (lf 127554489745446) (lf 16040911015) (lf 16040911015)) (lf 3227955)) (node (node (lf 319523) (lf 1135017065582231576) (lf 319523) (lf 319523)) (node (lf 12175328513094792527882) (lf 1135039055815114836) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16175194343) (lf 828755793951522858) (lf 16175194343) (lf 16175194343)) (lf 3277149)))) (node (node (node (node (lf 1335429) (lf 3506545) (lf 1335429) (lf 1335429)) (node (lf 162734700544008) (lf 119854821228568) (lf 162734700544008) (lf 162734700544008)) (node (lf 121509793849485) (lf 909804096918732812) (lf 121509793849485) (lf 121509793849485)) (node (lf 16175177961) (lf 1098979471933276216) (lf 16175177961) (lf 16175177961))) (node (node (lf 13624369291) (lf 864790095440904244) (lf 13624369291) (lf 13624369291)) (node (lf 64325524332597) (lf 963865983540953134) (lf 64325524332597) (lf 64325524332597)) (node (lf 5839151175) (lf 97865662087176) (lf 5839151175) (lf 5839151175)) (lf 16846250171)) (node (node (lf 7748434236364146507923) (lf 900799095143333904) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 855786745484361882) (lf 1135007169977974838) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 17181671584) (lf 9002839847275296391180) (lf 17181671584) (lf 17181671584)) (lf 3318163)) (node (node (lf 85837127663781805736230924) (lf 1080949679992307736) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 113812943986823) (lf 963880279473832008) (lf 113812943986823) (lf 113812943986823)) (node (lf 131957033582792) (lf 127555697705016) (lf 131957033582792) (lf 131957033582792)) (lf 3506497))) (node (node (node (lf 9463472261) (lf 3539325) (lf 9463472261) (lf 9463472261)) (node (lf 1941645) (lf 7379535384781250838556) (lf 1941645) (lf 1941645)) (node (lf 131405532717199) (lf 14093639762) (lf 131405532717199) (lf 131405532717199)) (node (lf 16846315699) (lf 8117513249515194957880) (lf 16846315699) (lf 16846315699))) (node (node (lf 112709673787525) (lf 963872585778118714) (lf 112709673787525) (lf 112709673787525)) (node (lf 101717107957927) (lf 7600923348458071916596) (lf 101717107957927) (lf 101717107957927)) (node (lf 8120885273) (lf 7748434226463977652232) (lf 8120885273) (lf 8120885273)) (lf 139105067245789)) (node (node (lf 85771907383428) (lf 6641611572038928285712) (lf 85771907383428) (lf 85771907383428)) (node (lf 11658900734477227950108) (lf 981886981401952314) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 1892515) (lf 7231952420594004721684) (lf 1892515) (lf 1892515)) (lf 3227925)) (node (node (lf 221199) (lf 981883680853491736) (lf 221199) (lf 221199)) (node (lf 57729796874311) (lf 138552156323924) (lf 57729796874311) (lf 57729796874311)) (node (lf 9224444023324234301610) (lf 129755526299716) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3244363))) (node (node (node (lf 13355835527) (lf 89619862323216) (lf 13355835527) (lf 13355835527)) (node (lf 8781505959233624260750) (lf 900805695434719260) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 102158438020456222141603906) (lf 1044942872669577284) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 138554908754148) (lf 1098999263142838332) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 13892706443) (lf 981894680869027912) (lf 13892706443) (lf 13892706443)) (node (lf 66524279136309) (lf 112162266611764) (lf 66524279136309) (lf 66524279136309)) (node (lf 121510733439131) (lf 8560172030501967134728) (lf 121510733439131) (lf 121510733439131)) (lf 974959)) (node (node (lf 1677910025) (lf 7379562399781945344016) (lf 1677910025) (lf 1677910025)) (node (lf 17248559289) (lf 927847081992372288) (lf 17248559289) (lf 17248559289)) (node (lf 15638241477) (lf 8707809040083765051412) (lf 15638241477) (lf 15638241477)) (lf 3522847)) (node (node (lf 2214830105) (lf 105558753935384) (lf 2214830105) (lf 2214830105)) (node (lf 110514274869385) (lf 9298122896727891165262) (lf 110514274869385) (lf 110514274869385)) (node (lf 16980517101) (lf 134155183489116) (lf 16980517101) (lf 16980517101)) (lf 3293523))) (node (node (node (lf 900799099506311300) (lf 138549404860440) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 133603213615283) (lf 9298122869240100470812) (lf 133603213615283) (lf 133603213615283)) (node (lf 64327672045651) (lf 76974940848136) (lf 64327672045651) (lf 64327672045651)) (node (lf 66528306077753) (lf 9003002015344788996178) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10805715081) (lf 131952334995540) (lf 10805715081) (lf 10805715081)) (node (lf 8120639513) (lf 981883682867068980) (lf 8120639513) (lf 8120639513)) (node (lf 16980353243) (lf 97865930522636) (lf 16980353243) (lf 16980353243)) (lf 8658067569)) (node (node (lf 14698111123) (lf 981863889644453904) (lf 14698111123) (lf 14698111123)) (node (lf 125907840344261) (lf 927853686846767176) (lf 125907840344261) (lf 125907840344261)) (node (lf 9076870068535266164902) (lf 11408998442) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3359031)) (node (node (lf 1400995) (lf 119860458373144) (lf 1400995) (lf 1400995)) (node (lf 129206509478091) (lf 9298140915524447191126) (lf 129206509478091) (lf 129206509478091)) (node (lf 16040943791) (lf 8560118005998136262698) (lf 16040943791) (lf 16040943791)) (lf 3309923)))) (node (node (node (node (lf 1204363) (lf 3277173) (lf 1204363) (lf 1204363)) (node (lf 10994736881380318601250) (lf 783712102706954268) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 1062970472097464516) (lf 882786897200971796) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 1990771) (lf 8117450199120411656248) (lf 1990771) (lf 1990771))) (node (node (lf 15944059559947) (lf 1135006073083625524) (lf 15944059559947) (lf 15944059559947)) (node (lf 134702591025331) (lf 1135002771931168814) (lf 134702591025331) (lf 134702591025331)) (node (lf 135804116164807) (lf 108860778528776) (lf 135804116164807) (lf 135804116164807)) (lf 68727732084845)) (node (node (lf 46731190542357) (lf 981863889643962384) (lf 46731190542357) (lf 46731190542357)) (node (lf 9224227823600260169882) (lf 8855301948771138011194) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 876647) (lf 97866467393556) (lf 876647) (lf 876647)) (lf 3195149)) (node (node (lf 88521223348365) (lf 864786790262095896) (lf 88521223348365) (lf 88521223348365)) (node (lf 118211393151111) (lf 1080973869785677896) (lf 118211393151111) (lf 118211393151111)) (node (lf 7315742795) (lf 13288128572) (lf 7315742795) (lf 7315742795)) (lf 3195205))) (node (node (node (lf 13221601413) (lf 3506559) (lf 13221601413) (lf 13221601413)) (node (lf 61026049810471) (lf 9297996768450533867548) (lf 61026049810471) (lf 61026049810471)) (node (lf 130855776895118) (lf 16375513183) (lf 130855776895118) (lf 130855776895118)) (node (lf 68727329415253) (lf 8707908139066776682552) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 10537246853) (lf 1135009371618508858) (lf 10537246853) (lf 10537246853)) (node (lf 135802102669479) (lf 864790092555223092) (lf 135802102669479) (lf 135802102669479)) (node (lf 8120770585) (lf 7231952413996934955016) (lf 8120770585) (lf 8120770585)) (lf 141304224653533)) (node (node (lf 98966516703364) (lf 7379508356586416799760) (lf 98966516703364) (lf 98966516703364)) (node (lf 516143) (lf 918844288031850560) (lf 516143) (lf 516143)) (node (lf 1990851) (lf 8560117993903508357140) (lf 1990851) (lf 1990851)) (lf 3424537)) (node (node (lf 1319067) (lf 837769590141796376) (lf 1319067) (lf 1319067)) (node (lf 57729259986953) (lf 1135024767532761174) (lf 57729259986953) (lf 57729259986953)) (node (lf 13429788193594314408036) (lf 134153707094086) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3408207))) (node (node (node (lf 7305658333200028598407) (lf 98966985670680) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 16174817455) (lf 963882480913006620) (lf 16174817455) (lf 16174817455)) (node (lf 120410953375891) (lf 990900776048754758) (lf 120410953375891) (lf 120410953375891)) (node (lf 1135041812513980596) (lf 1044942872669454404) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1187857) (lf 13691805780) (lf 1187857) (lf 1187857)) (node (lf 3825655833) (lf 8043708256622689763380) (lf 3825655833) (lf 3825655833)) (node (lf 1126020867820175514) (lf 945830694042075144) (lf 1126020867820175514) (lf 1126020867820175514)) (lf 2105591)) (node (node (lf 3825410057) (lf 918844284810625040) (lf 3825410057) (lf 3825410057)) (node (lf 614467) (lf 9298086860234290741312) (lf 614467) (lf 614467)) (node (lf 1099008067021611204) (lf 93469628776486) (lf 1099008067021611204) (lf 1099008067021611204)) (lf 3260715)) (node (node (lf 4362346521) (lf 1135012667535654936) (lf 4362346521) (lf 4362346521)) (node (lf 110514207752328) (lf 1135020364117508174) (lf 110514207752328) (lf 110514207752328)) (node (lf 15906676941) (lf 7453250308979743342630) (lf 15906676941) (lf 15906676941)) (lf 3227993))) (node (node (node (lf 1138699) (lf 864780749122306076) (lf 1138699) (lf 1138699)) (node (lf 8929061901273753084066) (lf 810743598491795502) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 64327135158293) (lf 630578719991365640) (lf 64327135158293) (lf 64327135158293)) (lf 2056315)) (node (node (lf 3422724115) (lf 1080981569252753494) (lf 3422724115) (lf 3422724115)) (node (lf 12416630964) (lf 7084387493895012302902) (lf 12416630964) (lf 12416630964)) (node (lf 139103053766813) (lf 9395896332) (lf 139103053766813) (lf 139103053766813)) (lf 8657969217)) (node (node (lf 8043618171440365453450) (lf 963849493148254224) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1026932878649893058) (lf 1080976074177642568) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 7584161893) (lf 101167015591986) (lf 7584161893) (lf 7584161893)) (lf 3359035)) (node (node (lf 100617059360903) (lf 113255335444504) (lf 100617059360903) (lf 100617059360903)) (node (lf 129207314800843) (lf 1135039055815180400) (lf 129207314800843) (lf 129207314800843)) (node (lf 8855513644349823500462) (lf 9002839868166017318962) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3178861))))))
set_option maxRecDepth 524288 in
private def p27673 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xda4232420383ea080a1d3c365074d0b1e1a282c685970d14165428583f20a1213fc1f904fd0a0e0fc8282846307dc11843a986ca0ea21d2c36507490e861b283a087470d941d1440986ce1022205c367081511a61b484689d1b0d9c7464f7986ca3de20d7c1f9035d3b061a28ec08b8f07d42e3482980821eea39fc8290e7d3e4e33082090ad60f8a3a7c74f03793e4601a83729f1f04b47c6cf1f06e53e2e29986588eb320a43ac4f8989ca2bb23bcc8290ef13e1e34c8af69f0b089418b4f8382e2069a7c0c64d06e63dfe3d288209efb03fc7a74f7b8e76208274fc55b1d3d3de602e857507513dde0fc868f0d120a1206ac0d901aa009a1b9c35b06e53a1e0bc8e869eeb11c424584871a95119e1b484669ee7076c191816703213dc623f8e649edf05ec06781d29edb154c2ca4f6b83221d2e3cd874a9ed305ac3438455099d32363478318870b00ec1c24c818ad6165263ec5ef0bda150a413c829104d270617b82e105e6270263acc7d1902062c0c68c74990332340c38c809ecf15ac2c84c7d990e31f40c48cce9ecb01447b1c03900e93d863b6879c9ebf35442398e689ebb356c735847d1ced3d3e1ad803502563c7c1b944678c72119a583cb071e9d3d6e0b780af034d3d6638085d70d853d5e33683990951119e08a84669eab2834034897a92c727b403489629ea70c8c4e644cd82d211542664f5186ce16d42a14387807e0e1a18dc34306352c1e17882df160d3d3e4e282d913b93d3608584689e9700e409b8f49803601d27a3c05104113d162b9856f0de109b60f9826c9e8729cc599832316c93d061b4810b08cd3cfe347831a9b9f373c69484751a55373e247847d1b9d2cb65a98a6306462cb279ec36908cd3cee01c80789e7307d42b582049e6f0324122431d86860c7279ac3430d1e0c72799c17103553cc637a86430d590b6e16d8aa69e5f17ec2fb85429e5b125c262436f86b60dba553c1f1010a088a552c7070a310b6e754871c85a70b4c79682db154a0bd455342db85b60b8c55f4f2d85a626ec4d482dd13553a6e1af85a31d363c9a795c0331e493ca61a1862b0c5e0c62793c1f10116088a792c54f06e91e963f887a48e771fc439d4f238c3618543784f2185ee193278fc7a70e7b1e3439e46618aea1982374c6e90dce1b9410082cf039a095a78ec0d3087d0d661a0870b03d60d6278dc70b0a2d3c6638286c69e2f17a419f80c90485203e4198835101d3c5637c834e8d97030c05c80af0d9601540134f1386b6153c1b84f11810a3b52787c54d0d4a171239ac623091603fc095826d0eda1cd2784c70b1e113c360ad848b02553c2e04582208edb20b43b64f0983d61462783c0d301f13c166c5820d1acd3c0e6db854d1b7139867818e610aa239d2781c54d0a9e398a159c33d05653c0601783709dff0d9402b80dd07513bf615b86609df702442034ef982e605bc2034ef79d2a009c0b681d29deb1e3c3b1c83b0ec507460e281d101f11d1641a87449dc7199c771480d8c1a20343de4ef38d161a242a1420783ea081a778c091081119860fa86609ddf0d041ac4eed8aaa1642775c1b701d13ba60b484d09dcf17a40fe82449cfb037473e4ee58122102a771c33d03fa17a412281bb05693b86343816b06153b7e1a186970bda1bc20d7c639022a0a020d6c1ad037e06ba768c5251da2171276ec293092603fc0964edb8ac6012c1c84ed9812a14dc29a8531046205d40134ed78a3e170276ac02b01c6028a769c70f0f393b463ff882d0fe93b3e20d80c49d9b1814765c59f0b813b262d085c09d8f1a942e14ec586e21714761c7a1100720944014ebf8d4a193a3adcebf0eb51c4e389881f0c9d3b06338815105951ece3d98ebf905a1e72011c02300260e1275ec551006a124c1ba438788360e1a75dc47f020204b275cc67102a2129a39cc80b0e7104fe3d9882d0e3904e601f838280fb04fc00a813880f701f4008807a9d630d9c75845c78ad60af402c82088b87171c28d85c29d6f167c2e24eb18b6a02642044007800e00147584eb5820e04140e94e7d8bfa10fa1c0c36307011b2e0cc819f015e074c0828e7c8d931b2436e86ca9cfb07d406280270332067c73e4eb380b6009a758c62304d91ec63f887b09d5f1b6c3068839101b20ec4064ead905a1eca3d4c363070d1c3e38787a89d57042409d47ab800e001414887aa8f770d8c3dd4d798b42167c6bc4ea9905a1d6a753c01f02793a9638887b49d47001c00185a104411f5638987d49d4315841c74e9f88320e1a3d5c3070c4609ba3b8c7130ee11c4638887aa9d3b0d8c1c24e9b87de3a6638b87609d2f1ecc41687fe8f7715741c3476f821204f238bc7170f751d763b788250eb91cbe40a872e9d2b052c0a780269d2705340a480268cc30174104435186720d4232dc093049208c216bc29d02120a0216ac6610a56196a169c2d305aa0bbc16b89c085ab0b4c58382d513b90b4e17482d305ce2712748c46d09023872747c1c1038e06aa746c16f02e6102a745c6e31d13066c0d081d29d0b070c0e481aa9d0707d4299827904153a067408e831d0a36b2743c6e30dba08ac18e4e819d020a5c1448d869d0b0a346c04e839b123a066cd82911afd39fe70986051c2939f602c81d29cf700fc73d4cef9cfa39fc0158cee9cff321473ec02d006231da73dc413070d) (ReplayFast.packedGroup 6 0x5a47f08f87155d29fe5188f971376111c5718fc314623c2455f81db1f8a1e3c3b187970f1a1be41988fd11cfa39342128a7f0b723c5c7f3868510693f0e5188f09157e076c7e28791103e1e5c3a4878d0df20cc47e18ad689331e340b48683037a12642674aed8e8a064a4ddc9bb1f4e2bf45768ad6a04b00e47afceb502752bde0b984f903552bb67af8261157e26ec05c8af693773d7c1308aed157e28c44dd830300fa0bc408f8d38a0473f1437c87970f221e343a4881f1f8540862aa865ca02f140428b4f5fa02e408480b8fa71ebe2bf27c4c1e70a063fb27afcf5f157e405c56b8af783ce140c0d58f3302e62abc57b83251f12393a810c0c315ad3d7e80b81e50e163d7a80fc1dd00d203aa80ec5291dc9405e80b8ad6a0370d440c990198e921e5a80bcf09202e406411b8afd157e28c438185010d8e1a3c55789bb06060c8c1788e0ca0332b5c80b8afd0bc21c0c28086c9084e1b1c2ae86890cb9405e7848abf146225240ec8fc50f2e1e4440f87490f1a1be41988ad71f863e5c7274fa78e063e9a7f7c1671fdd40560b6816f004d3fbe1958fee9fc3058c0b48fe0a02718b47a0501185860a02807c1d30586095a806c7e50f7d402e36f86e50d8d20263938808a01308c411c50078e061a3c36350058cd21bc2801c6330de140062f582428eab079479947178e2e1d527ffc05300ed3ff62d982309ff71a5c18e4ff98d1a13dc3634ff782ce0c8c0c94fc586623f127cdcf9b01d13fd60ff82cd1fe71bac12b4ff182ce3fbe342830c9fdb1c1c28b4feb8aba3a727f4c6f91fcf0d447f2c6af1fc7207c3c84fe189be2bda7efc03f07013f7638185011f413f6e74982cc9fb3174c2a14fd7816a02ac0134fa58bce3e927eac03d01891d2e3a588369fa705ac343830c9fa30fa41fa8ee315ed3f3e2b58fcd80a2081a775ceeb03253f2e2f9861c9f9315ac1034fc78ab60dfa7e2c6f906a13f0e27184f515ee2bb40b48683099e064423f86ac9f8305cc26f4fbf8bce10b27dec06b01d53eee2ba83a69f73072407c4fb782d213a47dac68309a13ece5188abf13760c0c03e8aed05e2047c2758d3c9f63079c28185169f5f047c0c846cf87261104307c6eb0951182630786cf0c113eb60ed8fab8dfe0d427d4c7310f2d3e9e2828f9c9f4b032c2164fa39026183240cc79910313e860f485169f3f140456b4f9d83ce145a3a0c7410f2d11560b4868308aa133a7cdc7bd0e513e66130807a9f2f13ac5764f938bd609127a3c56b1e8d1cce07587330c193e163ea87a29f031a0c2674f5f9ebe145a7b4c1e70a313d7e2818ad69e6f013402781d29e4b154c2c847f7837a1fda399c73310313c562f884409e1b15447c04f0b8aa63d9a780c5f10c393ba61c984a89dc71a0c3f84edd819603aa762c1150c720a0a750c011003604f274dc6ad0a9a1aba365c03d0d952c1e1ad8ec4938307d47c9473583e61cd2420c2e11dc520fe7ba8f5e899b142c266483d805a3c3241dc3431f0920e62858f68906b022c74d4833867e3cda417c9c1160d20b619c8f14904b0d6c792481586b63c023f9c5a31e151fc62858ee88fd30d74750479b806a3b72135c1f304d50d4e19c835284870cfc121421f83e2087a111c1f1044508860f8822087e70d7c1f9438b86ba0e2a1c8c35d07210ad619e82b4848b0cfc12243ef86be0fba184c33b0611090619f824084df07cc137434f86720d3a1a6c33906990d2e19c834a86e30d6c1b8436d86b60db21bac35b06e911661b08458871b0d741c6438f86ba0e3a22bc36108ad134628584d0885b143c21647518f361d423ccc79b0f311e163cd87848efb1e6c3be476b8f361daa399c79b0e6506f63f981bc8e931fcc3a447c38fe61f0a3c6c7f30fd11cc63f987308e831fcc3a0400f8f1a003a3c5c78d0f151c9e3c687268e371e3438d47758f1a1dd238ac7f10e291f363f887cc8e4b1fc439247d78fe21f5a409c81510251f0640a87c08ecf20543b3481f906a20ca3f2c8350fc91e0641a87808feb20ec3fa471990761c623f1c83b0fc51ef641d87bc8eff20ec3bf477790761dda405c80b103d1fbe40587ee8fc3202c3f0478790161e1a3f6c8250fd91f2641287c88f6f20943db4721904a1c823eec82f0fb91f1e41787c68a4b20b4292470d905a1c323e8c82d0fa11b6e41e86da8ff3210436d47f7907e1b6a3fac8390db514963fa85248eaf1fe429247558fee14920dec75503791d4e3a981bc8ea31d5c0de474d8ea206f238cc74d0379003e38c800e8e2b1c54007470d8e1a003a7cac0410f510c2e19d830a861b0cec18644cf8a16133a218c50f086110be287842e87db0d7c1f643f186be0fc21f5c35f07d5116e1b0845a9d3f0d8c74f4c8d868632321c2c36307093d1e0fa8f46870f0d8c1c34f5183ee3d4279fc3431e7d3d361b48f4c9dfb15d477e4f278b463c9a77cc3671df13bee1b38efa9dcb0d9c7724ebd86b63af2770c33b1dc13bc61b38ef09db70d7476d413986c604e212bc34704ad39ee1b38e7a87070d8c1c1437f86c60dfa206c3670819101e1b38406880b0d9c20242d783f20b5a164c34505910b361a282cc859f0d14167446386d2118a18fc343063d0c661a18318862f0d0c18b420983ea0822102c1f50409082e0fa820a8cb707dc32d427d83f209f2140c1f9050111ae1b4846a88cb)) (q (ReplayFast.packedGroup 6 0xa4c642457d807615f465647d38ad20e9239cc12d0e471ce4391457d8fae15f401d862108fe322420884190202328465381890996116c3e987ed09dd32263eb803b005232ac2a68cf48faf00ec0208c848e431f5c3b9457d807601043908c910afa323c33a847117691cde375861c8afb010401d857d06fe114c1ea8c8908e2442a390c03b0052004c66e90f1221a3284043911119363aec39b8721014d444601d81871935443e33a84c0a21b11fc31081010b52102c264845b0fb21cf464d8ebb8536061c75d51038b52102266ec57d06fe00ec229910307aa443466e84732215443623f8453193e442e24b8baf2213128c25286df220f070428c5103807600a48788ca91956152467a51018b6a102a878c03b195915f601f803b008215742ad837d06f6155c878857ca1ff091c10350f188e643c287dc0e3015143de04380a2a1e311c4697457da1e215f464290f71a4d43e604391028afb1514014801121f215f46558c7719eb43f464d457d8a8a149c2be90ff0c4204042a2852721ee441c14991010fae33d487d5107a1ee360a882c561077e011c1c751038b3e0fba880c8210c4219342c38b78a1a315841df90d0a1ff149c109821121fe36643ab8d70a1ff0844109854521ee43f487f8d65056e364287fc5270412359287ec29b1d7e061c410873b1d7543ee22c8495074e36ea67ac3bf16f115f62be8213042233e46798757856e08222bec57d052633da2bec62102020d841088cf319ee3414104820703e60ac4123826d19ea1db43ba85a110361d5c2be864ca1f332b46e690f787a22de287ac2b7050143c629585270052005400890f11a5943ce39e812aa1e3114c87883a7092a3ae4879815b195143ce6ed81010c4211643ec873d02560a1c14982811b0943c66de8b79077a32a2877c6e50dbe43b632a86c2a1d7025c04c831ca08719c482150e9845605e418b459985421662873c4d31e9943967e287190f1d406e0ed901a9dcb040c313845a9057003413748058b4217123d8c79910551e26405880483df105c77240898f621e22024c6fd06a5003e0f780890092003a871c5290a72195a58ec32b1639438687088070b8943863d28ebca1bf14cc2958594a13700dc84d50dd802a007c06250db8f4a0dcc86cc3ab00f53afe23f86211d7d435e01b80f300ed43561a390d38682099a868c04708560e3a867c0bd04cd43364048eb69d4b3a941f741d18682074413350cb8c5a3cf2864c4951e79431e3ad83708e9b1de43a650c58a62178a861c3cb102943062ac86570a72178a85fc109050942f62ac86c10cad42ee1a28341105e0c0461550b1a1621ff285cc4931ef942de29c8658a16b1c7405050b38022006c09d50af86860d141a390af040542c63d28370a15f006c1428533040942b604280a2a1570d0c1a390a98b6a026411845258b421492853c011070542961a28341105d42262d183ee8a4303fc1498521107b3dec41e45218a920a4c84443918722148422c47d588b21ebe3ea87aea147143c06681bca113188c84450a18aea0174105509f868a0d1c79c509d87ae0e1284dc077213300640625097a032064284ac5571f290e2e2b0838aa12718142e04ee589a63b92848c053074d423e04585a307e1423604380a6a1170c8c1988b34a11319d4245864ca10f15741c35085882e0312841c62d0cad42062ab837ea0ff045431c8284a0fb16a42f1507b8aae41e601f87a89e4310741c1476b8ed61fe216fc62301fe0b7c13687730eda1cec40d8f2102550b7e16f82e102563dec3264ab186462ac2553c085014d28ce18385a1154d28865118a21064a28ca83bc55b08320dfa83ac047072141ce2ae8384a0e315a41d3506f8c4e040c22c506d821604ea835c3db0aae0e12834c62d1e99419e1a2834720cb0144101506386761a143fa5061a0c22acc1928aaaa0c30ca41978b18a0bf118425550038c6e400a82ec6850d5d416e2ae8138a0b31c1c7d050578dbe12a282ac1e91549414e0e384e09d67074c0878eb2a0a305f434c84dc819f033c0688026a02f1c0c80b504f9f520d4a826c1670d0a0c2a78dc1eb1e35412e33782cea09307a428c50479d26009c13982caa08b0b8c0a186670569410e0a884aaa08305b40d3410f8226043c0e9503f868605c40e9501182e20c72741ce83202140f62fe80dd088140ee020813a8f031e043c8503982e23cfa2ccc62f0cb9165e2cb85270b313bae0ec87310e923baa81bc74d0e7e058281ac6830d5d1e0e3c18190a06700e403b503182a212a23bec77d0ff140be1fe817b09bd40b61fa9028a0570a0c16550298dba1b8426f81c9087d409e3a581928f071d243c150238e961ab27f0c33b0efe1c64185814104d20b2a7e8c42f085a158438b83f09f8700cc7d9c3711f3f028c7cbc7270f4d2afe0d68e8503562afc07c4f8783ce3fb2726c0c31e652bf60298f3a957f00e4038901492932afc4a48ad783ce145255fcabf15ad2be634b822d06392b8e01c8f37004d2afe281894893773cdc03a49499e1225244dd81e90a2e1c0c7d98afc946300ec1c049bb95ae140456b8a311e122afc0ed8afd0662408a4a4c94913762abe381851293773e7c4a4cafd15ae25247e189bb15f229fe383851293773f0c5188f09157e076c7e287970e921e344dd844715c629fc04e8f970662076c7e881931fee) (ReplayFast.packedGroup 6 0x483e907921112b60bbc48a521185ce0ba4491520f929224f417a890ea3bf09c48ef831aa04f409c28c520da41a0cbc1988926a41b24d4196894aa41706fc28b52098dce1b843615207802e00840625205872e017a84cc0112131480e13a863aa40304c40d351ff864e2c628fec27121d147ee3298275054d47e63779193821a464a8fbc22b013547d637f834ea3e702546ff51f18dfa0d3a598c323166147be08581369c8f0c9451b4cc78ada0ea25f2c0d100bd2e365c683c707a6331a5c6ce47079233424f3c4bd096e2e32259c9e513ce12bc4f644ad895a12d425f84bb17c912b62598a0d095a284a6ffc5af04612c7e1478dfe94932dcc524832b163d37ee70b8d35052637ea8f6c6531eb146e68e091b8947f0c84196832f147d47ae00c8230a3d3154c8a34b3782d2059c59b516d865e45b28f3c5ad0811479602b83a4a3c7150423451e184d23b828efc1c7059546fe0a891bf059d477600f8136a3b705a40de51d9803a0e928ebc1fd196547561738948a3a7059c82f51d1a0c61e3a8e7c2cb0592053410351af89d646ba8e6c2710635472e0fa81f9059120c641886aca39315942c851478aca163a6abc5f9228d09de13b831a9a9f355c2378d4ea38f3ad409b51c5807a04da8e1c4a70946053c1d251c186d20d9425151bf83f20da431c8542a37b09d4165405b8752016c16740a981521e728ddc15b1a3946e674a84a8a36f0c9434291b58c821ab28d0c4a92342128a322cba1172a191456651b39792191456c51b18c82190c4d951af8d5a1d2e3a581908c8f191c4a451ad82a23dba1d8ce311c4e0ec470d477d8d421df20cac11f032946ae0a882cea35346ac8d48a2ea357047408f8aeaa353048453851a780a610f28d2d0310601468e13882ac973f468c5cf84bb17d9468e25f84bd172146860a58468a33f452c6d8519d84e23cfa8cdc2711e7e46660e382ce8567050c159519789ee137a8cacca31b620f2c6e451938222074a8c8c6a90d4a38f28c7c17d02ea11a28c6c15105992b864a3844515c1409e0e084a8905b076c198882c8fcb1f943c841b182d2409c81a4197823a05820cac1950362065a876c6e70dc243b28c5c73f028605828c4c11d1a85461e17b89da9413016410444b3896612e450451859d8a0b3a8c1d183079e0f0464e51839b620f24651518182fa0c7a8bfc05d040d1f5e3eb8caca2fb004c00c8078a2f7014402782cea2f30ebc6dd5177a2ee32741d78c9ea2ef0ef41e48daea2eb00b464e517382120a02054cea90fe502960548003014945c61ec80530fa545be20b8ef0a2db190c1748e16a2d709542ff516983c6069a8b3c05307494596096800d014d1d5e2958527056e1d5c00d82848d9707d436542df85320b7a583c54f160d4566334915899ab078466a47e780661f9a75fc29b1d7d43f62a690fca1f700ac87d50938a8e424a741c0591d051cd61498734a2c7153c1b64cd98aca3362851c54f1d6d3b362a38ecca0bf0cfc851445589ce1152266c4e709993b9e19f8ee6a09b19a482f4fc586564132795c1db1f892bde0f38af686b70d6c79547f383e21fca8b0d16122c622fc191888ca2c70c94198887ca2c322c4468832b10fd457e1db83c31b5d430e2a590c2a2bb02142d08220a2b7134c20551598a8214fc74a8027073612a255fc1e3157d40c63389030a2af15942b386f0a2ab18bc14f865ca1ff15ac87f51538aae04e2159c667056545461128ebaa29f13e47c3514d8dd61b9c31d8c7c8747016c1d14cdb8b5a103266cc5a50aa6150a66bc4fd08d133561a58ef51065334e0f180d103a50ece6698cd507660efc66d4cd599a6336466a83b719ad334e66983b3229a336a669ccd919a545361d983d11cb536f66e483b91b79336e66d8e5e87670f141d9514b87620f0c6dd43b387960ecc7364cdb87a20ee472e4cd999b633841d88cd899b70f0c1d68cda90df400c141486d90da21bc2a1514983b607840ef890a9447288c8a48ab9023a275a8a4c123023e26aa511c98d1446048452351478bea150a816c4f507ea40b428b81bf0386137c373843e885f032c22385e7085d45163178656a287025c26c840aa28307947774ff783b63fda89fc62304d944f62ae9078a26b00dc89a513b864604b289cc3ab00f144de23f864ca26b01448975133856e0a0400d8756a26300ec3a8512f81e601d2790c55b007e3c82896c03f1d393b462b08ed0a2571c3c76d452583e2151c2925129856e080a893c7a70e4e42b2892c09d0471448e215826ea2430dd488fcf97014d3fc601c8f4902751f9e1e383708f373e5c1b8478580721d4602880788c4b042414145638c5e0424150828284df012c2b1838e801f188c39e855106b60a4c3cd80ff0c9e19340eb81690c4a09bc13684e9099e0cac0a187e70fd61de43c28751208a003c7f847138e261e8a88ec4192237156c7ca51198a7211aa879d0f30f4d445e04c85b5081944563178282a2273f8c3554f7b82563dec327465f8c5e197a800c0cd2001444678f8126a21b1f743cf510b8dfe179c0f084471f473e8c1a950f18dfe0d327d1cfa30f293f9e7f186ac9f7716a42024fb980a60e8a75dc69902fa0c7267ac3310656271a003c551103620843b687a5000e0dca66ec6f90d063f9a312c6250d0a09ba648c05d1f75323e0df8fb8991315ac3ab47d7992e))) (q (q (ReplayFast.packedGroup 6 0x7bc600879f0f8e143c22687a30fc201a4243850d09850e361198c4483df151440a8c00808b30fc97592f30a561514287850d185a0114029916506da1e743d1870f1d5a1f443f7838d07d6115c2768c5d18b6317c87381eea2cb30b4029804525e6143c286848d092611ec8b2879d0e1e0e3461851659e2630e460e8c37006649046074c2da5e64bc4616879d1e2600a403a4c2d8fa230b423d8456985b4bc47b181efa5e63ab41f58529186630dc60e84931d7a00d43d387a30e7a1c9c3f784ed187207bc6078c2d030e0a6c8b244ed8a1613b2979d2f318754bc624380df0a8a4bc222bc50b0a1a188422b52f38aa630f2978c50f089a4b341b652ef879a315a976d2a1026d4bae1e08c2ea5d3014c86b52e78122009a276c6a309d902360468091087d0fae287850b0b3e0faa910c3d700f10e2e287850d07150fb604383ec86c70d8c1bb9220a5cb2dfc5bb92e38e0e3c02970c4110f5109b6313826c87e3167c1f852df8d4a15342df4fd98b963f62880c09922014b7602e92dc927f26b4034893ea5bb15d41d252db80da01ac48752d98cda12a296bc5310a521652322c6450c8e2b1c3218b928f07059c3c18fee8c8f190432346318c6a18c437852d58cd21bc431a84aa9a5712342498d2aa5a72edc568864317694b462b58208a59f2784034895ea59b1f243d052cb8c5618a43784fbd83c211147de52c9826204cc06a4f93819a3e4a963c5eb03fa20ca909c5cf2425182e2f384470c15413e0f0904ea58b0e4c77492c3839a110209fd0f7027e43e2960c1e100d2413e82780eaa57f0e4c1f252bd872640f295dc02108154ae62ab8e9ca56f15c437852b5a2ae163a3b5d0610ed54ace212842115c3156c74e4ac583ea095a4a1cae1158a24fc2218942958b11242238ac495c32b845654ff39fe60b3a958c50315ad16062f48580a55f07841a8476b96920c8459345818df61602122c50f067e17ac3b58244a3b314dc8ec43a7970a2e4c4b08b911682160c8854057874e015c21f52ad8bc21b22955c1c3039202e48b492010266033a1c0c04107014aa637386dd0c3946162c5858d1de504be0a890311d7245fc8c2412986063b02002c12f000a04a2930c55b0832178a58dc365255129165228b1b06562d7a53dc32514f5095612a929aa46f386c1e38e3087630ec491b8e21075a38a23f3c54b0fcd3afe2a68ebea1fb00c487e4e83821a3a0a8b5c5af22d549060d29260a43716e492051bd83ba486a8cbc68d232d0b8e33591bc85670b8c159518d8ce246328bfc57522fd41360a5904c9d670d9475944998a161262807c347201d2c169558b0516a54aae16c82f3161d2c161708b04a3d318448f44a0d85e20bcc50652a98ada150a951d2a925462d4a954c2f305ee274a953cec306d9449e8938370a54b083c6b652a385e227ea950c015003601e28dfc1f7047139b63ac879294c32d44595832314c1397e8df8eb89cb739b472d83bb1cbd39b61e383af1cd94a7e00b801d00f14a5e2c1928ca4cb0ebc1e383c11cd93dd62a892968bff15942ff483f907e3dd4932529d8ab60e123a0c74106954a6e028926aa47748ec527512ba2561e72542ca8515160c8c50f5265a4ca34ba94cc0351a4d4a5e003864e9e0f07a478352959a06061c696456f8ade0812946d28d24694a269449234a52709c4646516b8ade45aa6f9c59f0b4237ca641c29f059d31e6641820f18f14a466cc8cab041a35c2947d27d19554a3640c922e9f574a247d5528b8b0e161450c5289903248ca844c08b2111495e00b9256a50f0c049375285841a35ca941cd03042233ca6e9c46f1ba54a060ff8300a4e749cc180527f8aa2376a93ecd710422376293dcd371a8611ec69d5279820211f47a752779b8608446b45231855e48c41535275855e49ce15b82aca4e31b0c84386c6a4df35bc6548c93041e32626b7d26f042608346b7526f9ac608446cb526d8a9e152c6ec526b8ade081a934c56f049e081a933d267092611f471c52679c4a11fc70e4cb78c42188c65b526588fa374a931c2cd105d498601e91eea4bf36d46b3821119394976310864ea4b7326c6d482111ac949662a98592a4af00940fc9255826e0ab291cc3232471494e6c88ca3041a35aa928d2451945493e3709048a49b386c66183cb1c61492e01281f9191a05fa924c5870b0a2f12923cd7d0422357a922cdc9042235aa921c03509263c32324c6210c91484631c9210a483153c781523f96f248f64f084bd170112ce32a855e895b12b4259523b94c2110c52d523982ce406a91bc3b107860edc70c4b979cfe38324f3c68709a116062c0860c896712cc4f38b9309622e5a6a9cd5308f6353291ac6ff06a548ce37f860aa463042409b522f8dfe181a916c15b1a6948ae37f860710323eaa914c017004a07e490a52278382073407c5225817a108a357c68502ce1aba3a5c68302d213a426746af8e961aba59ec285055928f659e8325066228f259eca7d06462cf28f9c92912b91bbe37785af046247cc04981d2a4472574199893c9f5f13ac7d7494f8cca1fda494c92912560cac4a752219eae150a90fc65305592936193832914993f0627c8fc0a43b00dc0624929864a0cc4494521b83be075c49552199c6219d471a52178b4a178a90ac1370549484e2ee8542a3db1b9c8f685d721da31f2908c11508d1) (ReplayFast.packedGroup 6 0x11fc2c78aa50e0e17c40e081e70a2610fc253850907ee0fe420786e508ae1fb400b863a8f7323d43dc8982869f3f941a749838a162ec23dcc511094e070428c87070dc214540e684a30fbe011461f850b13060e4c1ce843f0b1e1ee420787fc91eb143c28586df0dd614640e188f5087e2f3247ac5110dbe14640e084a506ca144c7b4866d0cd21f7c02288f5187d2fae80c834e97734aec2a148f58a16260c28488f518111f7e2888045187e1c0c28985190a0207043ef8981094e19b45dc839306fe2f042ca87fc9773143c2858bea8a23142c2868511182e2fdc38185130a022ee260bc50d0a16144460acc3f17ea19045f045118a2230fc4c083931306142c2878511187e26041c987030a262fee2808ba69303143c28589810382070c25486eb08822fae5e68bdb097a280a4c0c5190dbe1b8438184a92586260a3fec1ef130114466078c3f0a1614445fd87fd1ed22fac284851297d7142c2888c3f181e2fec4b587fd0a3207140228beb17fb143c2858ba697d70da428585f10c621104231849f073a238c5f54bc18a162e3c5becb9b097a27a24b5cb7d12d611245e04bfba09207a437086e30e06145408789830a1211942348f1d088214e42508e8d03a5144660781ef008a30fc2858511209241547ee81e90dc21b8c28a810f0f72260c2348f1d0a66103c2c789818782315a288cc3f0a16144428987fd8e0e1c0c3dc89810d2a11245fd46958d2a2e3a288c5110a3207142808c0f008a30fc28587b91306260422487fd0be22ff23fec3690c62110421f846308d20e741fb80250a8514462808c0f03de011461f850b0dc21b8c28887070f72260c4c0810f088210fc2248465073a2fa42c787fc981f30fc28581c30a321c1c38187b91306034c4c0844917fb2fa45fdcbfb0c822ff24c1c50f0a1610845e6498192ee260432089828ffb1ff42078c0d890e315a604c3f70a851fb63f68c53092630823f6c47b181111fe635847b08fe1fb2255c1cd0955302623f8c1e980f2f5c8168bbe98031c0c60044218a1e142c2104c0189ee482c8cb4beb9de61bc25c5cb890c822e2a34ac97708922fa2348c6910d2a150a5cec5f1087d2e1e06984408ffb31bc24684910fdb315c61287e180823a723efc50b0a1a2ee23e4cbaf177e19045de47b9971e2e743208b9a8e2317c48a3463b898e115c74a8137095604242b4863b0a85131e00b8025026d130600991dc88af159c334854288432f6c3208bdc871b091c8bf438b84b645fa0f7cc3f03de18142a4850f079a19d422587c70f9a20043fe8ed70b1107be61f8549071607bc62c83c308ad07be1c58beb187e08dc0f78415098215241e68457090631520f7c54908420f3422b8c1518a207bc3dc87b50fc21f1c263838d091611c46028c1f18a600e428191ee89832fac20a838b187e15241e68457098e305462a87df0fda13040c68c4a87e701048f7438d8a1e0f44600438b97d6011461f850f079a2e1c1c6848318e2106c2078c1b18d207bc3da87110f8e0e2c2268c0718c50e365f58b87079a011461f850f098e1f6c3ef870f1d5a1f241c5844d18c6301c60d841318d20fcc1c64c0781c642746064b87883a106420883cd008a30fc2878b870906306463281ef0f6a1c443e3838b089a317c071909d18112e1e1e68045187e143c26387db0fbe1c3c75687c9071611345c381ef01c6316c84e8c06970f2e1c60b4beb97d6303c0228c1d80761ea2607cbeb187a446c2bc8beb187a303c60e8fc7187e1b5428581b50a1a30c45d78bb91e12308c5a784f909ee297c5df83311fd130c6287850b07262e8c5d38c2309ee30be5d686411755308e2458c22983b30fc287850d1f8e120c5d792bf174530462d48542981f15e402283e506fd3006071844c97d70f346178c3f0a92115a5c3c3f3046a30423d9c03303de1ecc1b8481da59a0dc23eec7dd10390fce287850b0116168c1f9437d8e064122022cc3f008a155c2ad837d170e31cc1db83d118c63034029803b22712e1e1d585570a4e142c1e683cf076a302c630916718022e1c20783f518de1a8c2418aaf17d530061e78c0b075628c25c3cc670b3e31341f547cb8a1e0fac22584ef8f8e1ed21bec0450aae156c61f92f10f9619d41be84ef013a143c0dc86d10e0e3c2430e85131ed21b9c2f884e30d862f7c5368b5d0d4a406a3e5d2f1187e0114277860506fa1f2c287850b06ee106c2098b87173240a428947cba5e230fc33a804509de18145e244f180a64882277c55b187913b600d81368983142c26044c78a1a443a1bec55b06fa181461e44c1890613ba1bec37d0982143c22587c50e1e0e2c3e787270302303c61883d721f63002260c4c10ab6155c97244c186fa06042ad850f0896140c3e587ef0a1630f461c86a309e10df62ad85570a1e30f4607860508961f143e5870f1d5a1f843f7838b03de30c4619837d09824b9420784ed1871130628683d7180219d426384c102b611c460e91ef186d4b9628792e486fb156c2ab852700220dec1be83a516fe10cc97ac7070c394bce01d83d71ffd4bc602285571875313675687ff1e1e31328b2c29d00f931760098074808b011461744ed890613b2622c50f0c0a112a616c50d175d011661f92eb008a151422bc50d090e19d41b6910d09810fb601e90dd026d07be287850b07d9011661f92eb008a)) (q (ReplayFast.packedGroup 6 0x297c34ac2f506621b6488991f08c7710d41fc902d0a1a2ef221ac045086a01dc38183f90cae1a548168bd50e1618f436a81b9036a1b443d88ad70c751ec634a80450c7a1b540dc81b50da213e431dca4f167e2e0c4f083eb16f10fe603b8703086a011432b80770e160fe43f6850b0a1a1a543fe870b17aa27a417a8b4287f31fb428680770e0e142c1fc8bf30e162da436c804511be15642aa858318e50fe603b87070a160fe431d8bd517310fe603b870b0fda10d4022850b17aa18ec5a188df0aba156436c83f9171d1b66022863d0db206d436886050f61237e03b8703086a235e32b80448c7701dc38184350c7601123f6c7ed086a01dc022850b0e062f545cd863b8d2a195a255c1e90a2910d621a84ab0c751ee63568fe323e118ee286850b17ea2844286850b097a2f82255c0770e0e10d4022862d0a5614cc37086df09560e4c253858f0382073428a843f178218ec207839e886b01dc36e80450c5a10d426e86cf837e145221ad02d00ee011435e870b086a13e4616850d180a2efa21ac077008a18b429585330dc21b7436f84ab072610d421f83f5073e1c1c2c7863b16f201141cf863b247912ae25584408d2b01142ae85550c75100e2ac85e280ef25ac28c81c103861b3c20180770a162e3c8168b78880714640e18367038a25dc03b804507561124201902d073e237c46e8bb30c7617c42aa87b88807144c4bb83ab01be01dc022850b0d2a2ec42f885010806235a4bbc0770a1641244bb902d12cd25ae03b850b0a1a2f8403b8bf68ffb2da417a8a1080ef25ac81687fd00ee143447a498185a20d624b5c7fd00ee142c286896a92e70be41ac496b897a284247ac4bd13e9235e3e5865691a705f434c831a906f20dc3cc83508ffb01dc285850d180e2fd21f5c33107d51fb6285850d17e91f7e1ee8c1d07c91f2e2ac85550c3901de03b87c9838614623d8c3530a231ec433e447f8ffe3b22219c52f0a82195a1f5c4eb20463eba1cfc55d06fd0e762aa865686cf17e41ce844083df066c09b4077808a07bc1b386eb00ee18b488384a680ef1bac8e085f5008a46841c9839f086601dc2ae8e9d002e2c6a03bc5f1008a142c03b8d570ab215541fc863b07d614445cc436783de011421f844108060e4c1ce839f0f9601dc1b3855508fe18ee1e092ee88ff142c5be4367808a1f2c3e485b906ce142c2a183f7209211fc4b540778a16005c46b863b209201da3e5c3670aba3a741bf801718111f261b380450a260fe42ac85a90e2310545dc43f998b212242378c271e9a31b21d2c3670ab230420f7c3a5087e11041fa839307f20dfc0f74403a59618b420141ef88820e7c1ce8393087e0ffc1fa8367008a1c440f785430f72100e31481cf094d07be00b81ef11a6415403b863a87f301142ae85590aaa18741fc840318ae0f3430287b3973e27aa201c0450aba15641fc855507824b94302851309a611bc63543f998b211bc2408c6d09a631c21d2c3f9074a100c388c4d30a2514463028c56874b01141fc862d0dd647042fa85f9074a150a201c0450aba155420183eb18a2315c1e686050f950fae1e0851107d630ca288c7b50f8e311461d4403808a15542ac855d0a8a31a462c8c730786122424087b3184e31c49208c1a87f31bac2888420874b441c2f886eb1dd240b40f7c8e511a641242248850808b30fc02281ef07f21f241d285130a3213d40e184030fbe302c4c0843f087a30341c987108fbf100c1d28519038a070c0e083f90a2613d43e4804511be23743f687b90dd6355c22e84a68f731a44378843f0cd20ffc2a1440387f20e9428984f50a1e2e8c1d283f90a2613dc27a87b8874b1f241fc81ef008a30fc28786df0dba47043fe83a50fbe2b5c28a81bf0382137c26e8f57095211741cd897311ea100c1ea84c7130525ce475854307f62e8a3efc3f90ffa143c27a8ba307f213d43fe87030f7330fc2878c2e874b0fe43fe870303de30fc28783a50f7213d45d18b8b181a1f7c8b8863a8f730e941fc87fd0e0e1b7461f850f0a2a06fc0f484df11ea2e145e7844912e50e961fc87c90dbe1ff40f78045187e143c1bf8e9d09ea00440208515038212a41d287d30f72260c5c247fd8f920fe4022902d17aa0dfc3e487fd17ab1b8436f92c48ffb01141fc87c90dbe47043f687070b1e1ff23f6c5330a6e0e743f647fd808a1c1c1fc902d187e07bc3e486e117aa1ff45bc4bd5981610ec1c9839d06fe163c60647c987f2143c28687c917aa301e8168bbc980b06e40da850d169e297c4fa83311e5640647d749819f2a0dfc4c0898307aa10f23e4c3f9008a30fc287850d0f9230143208c070a26146427b81c317ae302c21f4c07987e301432083f90a1e14343818c069817260447a4c058a1e14345e583f917ef40b461647c987f230fc28686e10a2613d427b87c89307122c612498187ea1ea402084831846134c2458471184105de0bb80268807117c22e84d30a86100c01380410906308a47ac487090611c462a84d318a51ee60f780450ad21ff41e787b88fdb355c21d844107fe073496c85428fbf0ed41e08c4e8f730e14605463b879e0f0460245118dce10cc82984a6886b072421a84e088ff165430e4421894a128c0e686eb08810fe6285850d0fbe0fe460a8bf687f31f7c28881ef008a30fc3dc898106ca10841c9839d181e) (ReplayFast.packedGroup 6 0x11a22e2c62d085b134c234409f8196076c19c850f246a442c3cb91db013d060e065850f0f261e5c39f8731037a05840c180e4813f1e5440987970f861cc437f81e10c16179c0658547085a03a42cf809f0b8a3a5c1f840e79f52039a159c1430e9a0aca5dec3231f592ec60b3832b032506c627481b0946b14a485b4a21944228fc5268a34974f106c7ca4b9f81be099a5cdd00305092e6629585e28613111c7d541b3843a0c22076c24d040d039e07381b301d92e2e0e3831a96fb1be40b484e920352cce33582cd059e09d418142778d2609da58dc68f1e3128462938f8a8a0f141c3644977a4ce49ea434c2eb05ee252238fd2d30c8e46ca250d21120850bd614e830285d321a4433802684db09b48ea89fa84db0ba417a89ae8207040c13643c78dd64a6c166420b8b52102a059c6d903ce146436f80b316361b8c10583c7017225da1e3d1c1094e12a40298a110226478c80a420b841602e436c8ad703ce146436f80b316361b8c784819b0942129c1e385411e9912860a88301105e33e21e3d1c1094e074c08580ce8417079c28c86e304160a1c38f83c703ce146436f8b1b01661b8c05c91c1047245a47ad81f701e2071c8dc84a1094d1c7e0789024878f2b5c7d381e701721b6428185190dbe02cc58d91c10dc61b8482a8a030e3e014c1e38fbb202a02e4078823501363bda38fc4a9170e46e40e381cd1f7608d404d43c7963602cc0f3851917aa01e2105c3c70a8a096c36c8ad70a06079c28c86df01662c6c5c590551f4e060438f820b0a9e15449368ddd0f37195c29985908e3f151436c8ad70a06079c28c86df16361b8482a8fa7218241f42f18f1d0a7246848b88b330e3b152c93f43c783ce146436f8b1b238202cc3718ad70a0641547d383c700fe1c7c501871c8e3f0f1c001825b0db22b5c28181e70a321b7c0598b1b1716037c0c0820b0302029439387a706ea12ec1b8471d9d2a46e425380f109410f1e12d86d915ae140c0f385190dbe02cc58d8b8b03022df41e344a180a6405425081d2897712ec226c4b913f50f1e82a80df04161e6c1d583c70782165c6e4420ba0aa037c6db8db1014a1c7438f870f0f8e082c22683ab079a165c6da444d88a21134302842922e236d2105c495095246848188daf029e14cc10583b51db6359a5c5ca310f520f5c29591a0971300cc7894b7da0aa2ccc5be83ab078e0f041d78dc91b7615a492c4b3383ce14640598b1b1f4e415456b850321823a7c36e8f090db236e4078823516d240446da8b330cea48444a482a7055a0c040a88e8a96fb037c0c0879b80661e6c0504b339b6a36e46d98d9d0cea11c45f88b65064a2cca5b4c55314be178a5adc79b01492076019881d08a12d661799186968728641788b7096372b5c28188f4958b2b1425784bd14292b165f384b7141d29ae1788a1c91eb29a447a8bbd096227ea47ac4af11e929a64f98a67975e12dc5da4a5f8a6214a42c84a5b8a6e14bc2c84a1181e2074a501c53d0a5e178a4f4c5310a52163a4f1c1f71589260e75c86608167079c05980130a321b8456b85030db2260c78e840b220216a411c498383ce1b6428c86df016601cc01c898313c600548b3853308d225dc25349e392ee12a24c1c073095925de0e381a692d740c48bf918c91bf09cc16348d78aae15a41ea8594907340540d340a78062061c05347fd86860d1414e827c8ee703fc89f90db0ee51ee66a7848908e6399a3d8d2130d851c8e0f880850e191b56391812a8da3006462e46959f3e205231dc55b20f918ae20985fb807e031227dc1e7154913e60b981e709f206a226ec4e51071117e1a385fb0de10fae0f180b9035506e62ea861c80ef15a41d04045808a117c1f581b509ea01da0dac7ed0aba14540df908309f501de02283eb0db21fb478480770c7a1b5428781b9036a1b4446b43eb808a01dc36a850f0a1606e40da86d109ba2e9c5e68f0916b618f4280850307d62f7222fcf0900ee011431e86d50a1e142c0dc81b50da2117c5ad84dd0c562f745e6863b0a060fae53583eb140518ee03b8bfc8c5701dc287850b17f5137628780770a163c245ad80450c7a1b540da86d115ae144c5018a6b0e0e1c0c5ed8bd90d2a2f7222fd2eb1e1201dc022863d0daa143c0dc81b50da21fb426e852d0a5e15642aa87b90f6206fc0e087fd0a2613ec36f86dd09be18ac22f863b0952109c46f8b85171212f44f148df87ce0e6c21a47fd80ee011431e86d50a1e06e40da86d109ea18ea3d8c7b9008a1fb478480770c7a1b5428781b50da2145427184f516962eb43d88baa8f7301dc28786d9132629b425e8a668c571fb47848077008a18f436a850f037206d4368850d0f71137636c87ed1e1201dc02286d50a1e06e40da86d10a1a1ff426e8b590c5629a236cc4f915ad18ae5eb8bcb0c7a1b6226ec0450c5218b431587ed1e1201dc31e86d50a1e06e40da86d1094e071c26e84f909ea235e31d8a5a8ffb235c3f6c70309ee144a3dccbcb16b22f5c36cc3eb140118ee5a58bad13e20fac5d144fb89ba1b74289417b89f640ba0bbc17b02ed10d601b92e687f30fe430e43a58d220e9426f43f98e02195a03bc3f9205a01dc38587030e0e011431e86d5036a1b4428684350c762eec5a78bbf0db2138c27c8a5f0f630cc417987b88db3011431e86d5036a1b442868ad713ea)))) (q (q (q (ReplayFast.packedGroup 6 0x14bc0fa885305fe19645e088a5129212dc44d485384c61c2c4b988531121224e297853d03ee178c9038238912310cc92b485382d607e40fa81f7196a214c42e8891115607f46588307195d22462c18fb111cd21760fc81f71121214e0b581f5117622f4450858323ad213e0fa925a9033007429781f50a6e005c2c8889283731c040dc431f8196413a186d22f103243c20b5c85d04b605aa16ec1df05e231720b5c16b061a030c0fc884f0dba07dc0fa885d0dc2095c0e4831f0e161c0c16e430d83f2213c36e81f703ea2174370825703920c7c385870302d60c3416ed16105b90c362818e8485bb07e442786dd03ee07d442e86e104ae072418f88e10e161c0c379825d05ba10cc42988d9061a23dc47588b511fa229c4f188f891b3220c444888d10fe21f4445887b0a1e179c22383390b0623ba186c85d04ba0b740ec830d120e23c446889090bce111c461c2f30b063172186c5370a5e21740b5825d0b220b74275830d11b2230c46688a31162278e28785e7088e160c19e88ef8cce1a1475748d989d607640fa8fad0f2e1e44398881f11b223bc22392451db923668db86411bae1ab427a88b890a72154426884510b2214c42b884b1f5a13ac7f191b6909f236442e816b109e11fc16e8541004a007429b85130a320f9427a81c103860ea423489e30dd6129a46cc8d910b921960348864861b458442e825d11922224483830d1175236612e8a5a909f097429785370b26213a46ac4f50819213e16e91d904ba14bc0fa80171d3a11fc1d988d5109e23642239250929f4a0c63b48e183f207d40fb86df0dc20b3c46dc1cd04ad229609d8c2e88ff007400b807486130784184416b90ba096c428885d03ea07dc0b5920708fe23942f982570fef070c552447f910211fc474885d05ba236c22385e703b207dc12c86cd118222cc1918fab0b7208e223fc85d05ba236c22380cb04b2230479587970e62407c433416b90a20b7446d81e702d614144748aa511ca111c37b886705ba236c065825911820ba617892c082d705ac7c388e485bb03742fe89e282d721440fc8025003a008429e81f503ee005c20488db0a1e179c06582dd1782238423f89e31fe61b9c0a081c71f820c7c17488e311660774473833b0d0e05ac37d894e88ff07e40fa8bc111c2009400e802103ee005c0e481cd059e198c3728fc1063e239c17488e311661bec0a281dd06761a1c0b587f685bb236c2f3850f03ce21440fc81f503ee229423f82570392145c7d38f1b0de61b7447488e711820c7c33381e105ba0d4c8e888b288ff1b847ce430d8d0a059c37c81db1e5648e47f4878f0f221dfc40f830d1d3611fc8ae4d3f818617648df4ce7852636b265dc0c315ed32e627486ac996b07e40fb8ab0912701d492d4891996a0c1c65c416183ba01a40b0485d90ba224c25e889098cb05f463246cd83f207dc64645f78bee095a359c6fd209d1ac635986cd0d6130ce37286df18660c6a65bc5fd23cd001e31180070c990b7e01a855105bd31ce0d280911fa931c6247847d1c6d0f1e2f983c698df00d4080911106e50d3637c8fe7069929961978a648c4f32dc65d862719cd31b60178b0698d7121c2388e6498d3120c240846d1cd1319e1958ac098cb07e40fb8699063d318e0ed81d910993186630832f065a29d2630caef066228aa62fd1490695317637f8fa298b7154c2f14c59991e069a62bcd8d1b1e10ac6c84c558aa20dca629cd3f0c0a3502628c1c11ddd313e37386c49813071c41d4599867205a487241a98d1e1c0c282903903ce05c4362859903512406381851691e7077c91a487584e20a92436c1bf063921ae06181ac8613179c184453f86622df229dcc09090e11bc71c4535a21a0dba296c3cd1cb90d961b2886b10e90d961b288f30a7e14b429d853510da240247dce5508de3922435c4b7095e21aa436c4bd10d921d647d84b110e9126684b92ae86d30ce424c87971e550d968e086df06ca0da488384a4989b076c0b481908d5b1a0c37c86ac98971e047e24c45854604ea61fc4471d952ac60b8831688ff3aa423f4a3f956228fa61ec54f0b823b0c40a4c3b83be0bc491a4c398dca1b0a399c6fb0196111c2f385830e6530de15f8208986706fc77747f19f7e40343f84c3184e20a9a418c5f10875115634184550dea19043f1883095630cc45104a3f944228fc5584c2f985e34bc1488d1e985f0a3c14d8d86985b1afc35c86f0984f4b342274c2584e20c0a611c17923ed3086192905c983f462c3c945a58b4a169c3784c1d87322cee3388e5e94f7177c2e88542949346a44cb812313711d3673e874c9477292453d8a3b06622cea53dc32314f530460d28ad68297052c0878c110a31306e5e081151d7130665f68a0b096e2f8a60bc62d08d130569368db70a8e36d2608c6df094d303e6078d45090e351a607c48909163922591c333164530360a584a6981719c417f4c099c3a11c47124c079aa2120c6a64c0580660dc25fec3071bc52fee8a282a497ef00d41b8446186ca0e640a584a708c2150a5facd970cea366a5f9c7030a02144a5f3c0af0981275e78489d690570c1c415822297c31e941b64bdd882a41f25edc035091e3e3a5ecc6c108052f5e1128256901f203c3034bcd9f1a00125e0c67123552efe2699210930708b434b831e8e9b260c7bc460b8c62) (ReplayFast.packedGroup 6 0x2134432816b109a03244588c63047607dc13385d904720274072872b0e8a20d45d8418f8cb2028c0b5823b04ce0d2c69f81f70bb208e404e9161047a2df40c786a10b46022c8478e9904450d2e051849d11d21964287834b1181143e0b5823b04ce22cc46088510df24abc3c8881f0ece3e1c27188dd236e239a24ec2650cb205ac11d826703ee14bc29e85e3047202e48b087e2847b028c32c816b047608f424e887f0f56099c69f88c0893b143c32c91610f5605ac11d849d04cd143e287865902d608ec44687ab04ce34fc47447ab8a5e14f40fb80b904ca1eaa287c50f086714bc29e81f704ca10cc05c87ab84724ac42f14433911610cc3eb88848ee3099452d450f8df219640b5823b04ce11fc28788450192078495787970ee21cc404e860781ca01a442d450f86ca1504297853d0a6e34fc8a78bb91b41127669f834b91d20c94459423d86961964051818122c205ac3d588430fc6203c2dc8da7047a22c445d81db0bd248ac2c188bc847b13ac46284e902ce16e40b581db1e561e5c3c787950efe204c7f7881903fa08fc11e849d0c0e40b4481449d8f861be40b581f903ea07f411f823d0c0e22ac4768bc10a1e417c21888ff093a418a303c16b0df20cfc0fc81f52466181c022858320c61c643318141059e22b2421c7ab0cb206048b081810cb214bc3f1880f17ba36823bec6f70ef9203e0b5823b03ee433c11c47e38a5e07d429b81f71126280c11c80f30b22496a3d5c659030245843d588b11e561e5c3c687e31b4e3b8c45c84f504ca1d9e0fa81f708fe481c3b347e389d622d23d5c659031e1f8c40787ab106b13ac46247ab8f56369a407c65903ee027411c85d911811f8e32c826518c51f5e3208dac8f57059c5d887430fc63ed4463818109ea09949038cfa831f076c0b381811e561e5c3c787490efe3f141fa84e309d6416423f8771013a063c219889119ce22623b8c1f503ee1d9e11c861724b50fd67958791103e1be40b381f718421d9c80d434b8cb2028c0c09161117e059c1a583f503021dc413281670cb22344297853d03ee241c37f8fad20361e5c04e878d0472178c81689e712091dc60b586590476099c42c81f508fe496c36d81f71996333c30b8239082e481a388c8d508110fd60c083f510b211fc43b806911fa131c08f8c8687eb05ac32c88d111e217ac0ed81f704ca241c37f901b013a08e448485b905e64a5a1a5c4e3069622bc0fc81f50a2a070416786df0a250d2e32c88d103b605ac0fa81fd05b237ac1a5878f0ec63e4c47884d1120a0fd447444d189ce23f2051c65903f207dc6328319062e1f5c33f86dd02c606fc0b8871111a222bc482888d05b2076c05187ab0ee213423d5c7eb0f320d4c37e8908814705ac38887d7115e07f432c88d103f207dc18b8171111a06fc18c86dd060a14bc0fa83e9014608e440c832d113e1dc44528d6d11b23aa43ff90a31ace2e9c84382ac8ee3138c28b40a38e221f5c457816b03fa07d46b287110fae22bc0fb816b03fa07d46af87110cb223440fc81f7062e05c4446832d113e1f5c457823702d607f416c80a303ea33cc6b18d73030e0a8c68e40a3860a3c9c3af87710ec21c94388865903f207dc18b8171111a1f5c457823707d205ac0fe8c6503ea358467987ab031a028c28488a88e2307e40fb831702e206fc18c86dd0fae19640b58853113607f441a887f05b21c4444381f903ee0c64373831702e2196443f86f907d231940e48843115205ac40783530f1e1d8c7c9843f1105203e0f0880f1089221e0b58c6503fa221c4518516910f07d46b447118cb207e40fb831702e2214c3eb889b106a05ac63281fd037e0c6436e83050472221c3888516910f07d467988a711b1210e421888691b307d40fb8d5f1e4e35a2453c88703ea229c46c88431ad9229e3b0872503ea07dc6af88a71acd236600b8e9e914f00cc553483582d619640fc81f7062e05c442987d7113607f4632830503ea0cc441a88a7047223643888d5f1ad233cc79388c10ec210643928d670066028e0b5823b03ea07dc2ec826701be42b405180871bbd1c461b285410a5e14f429b871091b307dc1988c65118e13a40b581f9062e05c43eb889b03fa22a60fa8d6c914f08dc452c1f51ae120d663286590662231c27486a5106a07d40fb8d5e906b19640fb85b90472319418281f51ada35cc8438d670a9e228c6b48f27118220d475492250ffe35ac61f884c91470d942a0852f0a7a14dc20b8bb89137228c198887a90a719640b5885303fa2062429c1f903ee0c5c0b883190cfe1f5c63288a3115221ec0ed84e916fa1d9c7f4484389ca221240cc1f51ac9203e05e85088cb3098432c47d783f207d40fb8319062e1b948cc477d901e40d23b3c5b922491a860fb8d768cb3196435088e88db701a443b46a18cb211fc42c870b03f23ec443b84c700d210cc44887d7113d1966131881910a6098c52d865912e610cc0b5833f03ea1a8442a884310ae21242f486f70b0607f433390451bda31043be46a182d60cfc0fa80c900d221c443988610bd21bdc2c181fd0cce3b9c6f68c410ece1a8436d465990a615042978659113601a442f81f9004a005c452489b83f207dc42383290666212c558884490a7007400b807504c6296c429887110e6160c654485384c6296c00e801700ea0d642a081f9004a)) (q (ReplayFast.packedGroup 6 0x8e244ac52b0b21224e20d91529123106c09c48818aa22202292c6210a4904b607f812c911b21cc2cb888b8ad20f7a444cfc904ba3d9a443c2630b2d1976299865c910b014464448838d4a2c1a1ddc47307761eba440c293217121fe2b483a88f5f125c43287af20dd21f617582e513a104d601c813490f715ac2c9487983122f6a43bd119081921ce30b8f2490e300d45e6412d806a04b478f836e90cb125c76d4863892e44aa430c64f0a463c3a42dc85b14b1217e75e803521e50bbe1ef8c8084db09b45a989d305de2ad242ec15b0e690e460238390861b0bcc2c1830c90b7391c520485999ea262c192898c90af0be461991df05961b7462847db806e26ea261d17f20610a8608482a102750e4624b815b0202130c3ed870f0fa20e4242ac10108fa1162412c551091a1a8c389882490a73aec14248519d3643e474b8eca909f1a0c274834c825713a4095484d8e163ec2425d24f1e3921260be86992399211e06d8026908b206411690ef0a851fae0b483311f0204ac3f5815d1ed504ae0b48f810fca20b2005d17f1cfa4b72000c001001604aa421c25d215114de29b856b0ad2017c01348398d1a1b0a41ac04120d915b62b692b686cb0d9453d481986ca484a1d2c365074910d61b284348f630d943d8469186ca1a4222bc36508ad05de1b28176901f0d9441c47fd86ca40523f1c36525551f5e1b292c88f6f0d947ed47ab86ca46123bec3651fb11dee1b291ec8ee30d946ab476786ca4532395c365157d1c5e1b28cd8819f0d9406746db86ca411a365c3651e5d1ac61b28ae28d5f0d947eb46ab86ca31f2350c3650d95199e1b28ef28cb30d94749463b86ca3a52013c365004d150e1b285428c570cc44168fe30d61181e31a84d508d515fe6de8ca88a5f491c64a4185830a108a287cbc1060113fe019836e89fb072c378449d866232e223fc48318d510ce01c8c4487d70d2451f435181963ef2048c0910c550c9e0a488de8583104431d416b82121ff2022c045186903561b2823b02d60352007c50b001d0ace19586ae847b075c7d74223a2be467a0f6c321149905b60b69200831f036c9024185884e13f4206413d89fe0faa051c06901c900961318300802f005c7d380a2802f00943b8818502d608ec00b843304cd005e00b81ed01450096051837d004a07d41a8402583f207dc0518c8d002e21f40128879064221fc130826308fe2114444885b027a222a012c02506fa028a012c16b047600940c78266804b005c42281f903ee028c646887d02d607d44b9847f10f60acc42d401783f207dc0518c8d02d607d401280171096088c42a8a5b047a11fc4278327108e25cc424885703fa160c5fe8de0847b05ac00b823d0447005c0c2c263031d005e0f4826101461c0c0fc81f7191a00840fa8017044606149278771046e03bc079834b1f4249bc92592570d6e42ec0e986f105820c02111c1f50ee203cc92d401784ca09840518fdd03f207dc64680170472088c27184f71d3e1b0446088e51166238c46e8bbd06461e5c6ce8dad0e92124c626422383d2240405140258446009406f853704c610cc23f8f25109d10ce05181eb03ee08e480b920686a311fc92d422381be088c0c7c0a30a8214bc0fb85d7031e08e490385010d920c04914865c86971c0c7fc402581be07e40fb80a3191a00940c2834b031e0c04914434b81be00940b5823d8476099a0c7c0a30e0607e40fa81f70bae08e490385012016145c0e082ce830b0614458832d112906161918327112d00960c28263004a0c9c44e80df003a005c03a885f14b6252409ec0690479009605181f903ee32340c281f5004a22845e088b710c612dc45e4025814607e40fb8c8d112a05ac01281f5002e07f445a813d024634720c2c35905a207640b580c901be07e40fb80a3191a0cfc00e81f5002e25cc03a818f114222f4431866703fa01a40a182b518061dec39881bd030a03920c7c0df003a005c03a897303b205ac0fc81f502ce063c4568873056707f403482b3060e32c20c7c0df003a005c03a8973031e218413180691156296c11ec58310b9063e06f823d060e063a159c16b03ea07dc0fe8069195d063e00e801700ea05ac0fa81f704c6063c0fe8cae847b05ac0fc81f5047a098c0fe8a5b10e2160c6f1423d82d6032419f81f905660114623422382d608ec5cf41ed8bc222020c7c52f03ea14dc0fb8591248d028e0c7834b047a028c32c8351030245842198265101e16e40f688c9093a132427482230b062332268c7b72111127646383f583d213d428a41ed901e16e40f688bb07ea13ac47b41ed9e561e4440f878f0efe076c37c816b03da17a4915857f0af6160c45e83f509d20d7c3428fc51fde1aac31185a30e2e423a219c65901460d440c09161031e0d2c0b588d103b6099440789070b7217a4915858312110d460c783510f5622321a8c18f014619641a887ab22c10d46219818e844705ac46488c70bd21df20c7c34b014619640b5823b03ee099c69f85d922c208e404e818f10fe223442286f9019207841a887970e62181a0c7c0a302d608ec32c8267069634fc2ec91610c0208f40c782230d4236ac8478e970b85088e0b5818f10b2032405188bf0cb22344631823b04ce0d2c0fb85d90472027411180e50e561d142688ff68447063c36d8858831f1964051834b031e) (ReplayFast.packedGroup 6 0x3e3ba800e830707740c1449983b212621b4c4e906d1027e223809e8d2b00bc34a45998a161662273c5a11879115627384548f073074818412f8ce204ba395c32b0f051b6e00b872a8347472c36d419d834606743ed477d8ba6005c3be86ab0aed3c165a98b550c822d32603c2f712b509ee0ba827a954f2a9c6034d3b9a7634dc2398e1c91ab23542114d3b88de122469d471181321c42473c8e71b21353e6a784229dcb0bc44d647219dca1c840814e698596472c32c4c83990607d41634bb988f22ee47344ef7880a101c2988019040d3bd617982f113493bce17982f114093bc65b38333148d3bb616382cd03f229323dbd1cb0f6d389e31884a684f7005c13d831c876b43dc4048eca875f0ed470d83af1c4d319e00b80ce869f076c37c834e96471bf4453427b845a09ec18d4aa998ce2aa20f6c1ed16453ba685482771ea13b9e31d84a6964f0c8c5934ee3812a08c25d8cf5d17623dc423a4edf944a2acc1988acc8cdb19b43784ed7a3f209f239cccff1b8a1ce469345f38be615ba769c58d0a853af60fc8273004d3abe0ed83529d4b4b2c8104e9f85ca0bcc4a44e97a2fe49ba733c1fd1ccd175634686f083731c040dc85d50dce1b1a74ad2a90d8d3a4e0988133004d02ee0f180bb01f13a2e64d820d1ac939d66c48da90426326a725cd891aca083c6d44cc99c960f3c6644e4b999a0ef47254e679dea3e4a732c54f254e170272fc8070f4a205464c4cbf9e0a32fa72ec03925d90ed61e083b51c3130be8288467185d396e1028e59a1763d12723cbc122fe410a71cc0412565336e30e8f0119b5130e2618bc099e733cc4e882f313d938c66128300877f0efc6514e2f83d203e2716c017035606b401c87fc9c5729346124a3f87320e6c51f4ded838e026c32c4deb855a37a6233883e86270c4c08882849bc70d1432c802703a60444167415382a6074a6f0c2ad0572074a45fc177117d091606682449bbf0ab47c1828497972a5c7c98bca9baf152c85885889b7b4b2c32b452d9cb649941da852c96132c245474dafa5aa4b642a142ed90d236bc17282ed13b936be6d7894889e300ec2784d67841e359a6d7c2f705e626aa6c3c34303a535b6380861d0dce49c21e2d24d1ada0f441e28e208e6f1b7c39b4d6d997e0f0c6624c25859a30941674d6988263bc26afc2bd0601356675a91c49aaf0a1c16a4d538cb20c02650d2771941354629385330cad353e20684d9084d327e1e88c9e9a970edc1dc8ca899b333646dd83bd1945309e6138f1299930ed46644d4185ee0bc45254d3f9ec2040a67acde91c56339c7164cf385ee0bc45a34ce78b46022c2158ea522452c260fe8b0899b30f3c1da8c9e999f0ed41e08dae999745e46d84cb9868a150c5269003239d13be3118dcc889f10ac87c84ef089d32d604a802699634b741d083a3209532be5e092dd2061323610282030a4e429a644c1510ce209c416747d380321f4a4cdc8591335321e96590030559320e52682ca98fb01045704c6b884e13d488b4c65949a0b3a42fc49310bd318e24f86f088c34564230904c98a3455c7764c478aa2486c6ee4c458ad24b625cfc3430de23b7c5cf4c418dda073c2544c3f987e32fc1e08cc2987f0f241e78e1a8b6f1b942db4c379a7238bc71a8e1b186b3af47c288548b6f16dc5264c33821a2362617c699230130862bb854282a700640a94c038c623cf2524d1a91492282a5fec8b104052fae52686f097b73d141044bcd857e1bc2247c48f0926375a5dcc48f08e92ec623a84931eb9169e2d38b9f8d26150a336d0050cda150a5bec6751a292b8e571848f09223892571ce1f092638f255fc48d1a792a9e244848b090a39aa53dccc31c620efc7134a4d8cde19ac2a14a3f8d2205dc26f45b18b621bc20a9c01f02a5285680182d68d3718dc34d4a0f941e19ec33c8e58941f385c33a8e129407005c3d5c7010f561b0a4f3c573186d278e9168cbc931708243fe865903a524268ca8909193a0f446da490987860f146544907834606740e948e791ce349a482d273060509ee13d854292071aec965490196660c0247fcda10856367a47ec2991b5923e6084802691ef03d407781d291e301348d348ef91de23c44878123121523c608f8121124d23be48d8945023a24ba16dc2db215923b667f8d7b006242b208bc1c9039a045a475c09703a523a611685b691cf0a646e648e58d521a9c73a48e38b2a0c0c18085671905116e291859b08b6132420648e18c761292056c0ad004d1ce6080818700621ce405248df861e08e246cd0030501234642c8a14919b372c6e386a91b450c5618a82309193185c2cb46d580621b5487b446b819e009c23580ad07fb05dc1fe809a918f371c0c48cfe918b33e46ca81891a4105e60bc88c182ea009a45fc097081522f628a85130382415a45dc149022d22e606780f8916f3aec90848b588ae46e242bc27110ad16ae7a885ab08451bd627586f49167035412b48b180b201540e948afa1fe08e2456c1150c7243d242ac62110a922ae2a88f9088ef06640e94475915611d46ac848d1a9511d623a84771aa122ae6a98d5a915302540e9419783b60b9c0cb46f58dea46d2453c1db06462fac7b948a5806e44ba451cf3f0cad22862918b06913f1814764489d9da60db244dc9d7141e0c944e5489987be15a42c84897848e))) (q (q (ReplayFast.packedGroup 6 0x3dc07880f30806203c75a80270db644743fe80a9013604f41ee4a659b8a11ec6e6413d882a16a41328c5b027a3eec9278b86880708d420147b9802e0c041818b8b0f724952201c01700e601c407b80f101520c0418187b9004e100c0a88eb91ee63dbc90882ac880701cc07880f706061ee418080a9026e0ab415d840314ca2d642554a6584ca2da41ee855b0fbd100e2f0807300e2005c07880f706061ee40138301026e0ab415c81d3012e49d40548403095610641d68da288070c0c180807301e203dc3dc8137055a09c493a85b904ca02a41688a3b0a3212ac370841904ae37ac1ee8a851e8628e444d85790bd2100a1d6cd9f1aee36746b283ad1b41290e5d58ba5096e27c245fc33116611f9e091812113210c7e18f8ab5144e0cc456c443380e6203c75a84328f733ad48c982ac8eb736e42388db28abf121c2388e42863f0c7c5aa833314850c7e1968a64815313c4029830101520c7c07980f101ee01cc12d904922fe1b7c2af8423002e3ea411c455f863e096c03980f701e203cc054830100a6005c11c8b8b098623d218fc0a914d20c0c18083d909e2014c1338075006e08e41238229044a2ec418f836f97e623d218fc4f107b20c041818267048e2ec40298075006e3d8c639828705620dbc211842725621c447d183950abe0a7c18f8db51b5234b46818489030e28e218fc31f0f72168c51d86050b0633fc693818714c1168e69184891b390c7e18f8dab1b0233ec6d28d9d1a7e0d6a2afc55f055a09d47a8436f89e20f64180830304ce091c5d888f4863f28ec2c18f42820738040818e42825b0c7c5d18967088e2eca054ca6906060c041ec84f100a60b442dc8237046a005c05480df01e203dc039825b01664124255917f0dbe1c0c6f1807f23fa0dbc2ef85d1082a13043c18ded16660b3c32b8de9025a15d65428a3b14723d0c44d85e90b06100e0eb84b7251a2d821b7c0f1002e03dc1808de3003e0c0c09b80171bc60dbc2d488bf080637821b7c0171bda3dbc284412d99f636a46ce80331f1902a600b8235046e29a4181830107b213c402982670da201d47b180290152173c38185dd1f1e293428986cb185902a611d801706060c0405485df0ba24ac4526812d0f0632d412b81c903860734797851516660b3c20a90bd1bd2168c51d8a391e86160c94a412da562177c00b8303050e0c041d582b70aea49d41b28c6f1e5218b43a684150eb6373c096836f1e86226c51d879d0b0612dc3e88d8520de37423adc75b196e1f9c68d818b19e132de4cd8a39097a298651e8a4a8fcf06340c38d4c8eb7390c7228d451a3211b40c48a6e815308ec181830107563eac7d6875b04ae17dc3708cb7196a100c28c8151015206fc797475b9f1608ec18183010392073406e8eff1e5e440c5e0829f0153168c5308db51b8635f4681871d015230122d1cd7719f636846d48d9d010a168c110875b0fcd3eb60f381a71ed2072437082569f57430493a412d99f636046918d9d025a369a7d4c0991bc505de0bb85089f1f09d490f4bb197822ec43c14cc78d761ad45f54cb58bfa331a5c5c2b9232632d40e94a6994d2014c1328075006e0c0c18083d909e209742ec917f08461cdc9548239108629ce1388b8b184929a6029826500ea00dc368830306020f645528707037e070412e917f14d23cbc11c8dff0c3929a655281c10e0e29fc02982651ec631cc00b8303060213c4309825d0b96174c8bf8783149a2fac1678607053e20fc5344a6f94de29cc25b8994983b071c60e45f5887a2e1c2fa91429ebb05dc270474d8e9a45fa170c2e11291361e01a8f8e97b3464c0134bb9806e06640cf89ba97630a7c2af4475976211d42488bb885c30bdc170412d831204b2088d15b0a7210b2086c111021a361c13f4acb9292161c2c18aca977749247ae440b8b5a102a51ac9f9177612dc5e2470597b21b0451a431f92ce2ecc5a68ba30dfe0c7a2eac9e5158e047452945b18e0a17522d6c5ad0b613e963b88b869f47134c2324f9f83c63e0a772c2911b0521f643e8ee515653e767dc90910bf23c727c8ca3508053e367cf87e69353042c09a473f9a4e37349218db08ddf10f421d903d0386073437741618e7e0582175c2e505d6275a170c2e113513e2e29390c49b5f0c04157460f8c1e36ba7c2c9e918b53e062c3858516e12fae1a28bea9ee747bc8214b59a49e30b24f3d17f07b909564f382550de10b7e24982de96872d645a14f71912a0e72695c66f0ce229341fb83a894d729ac5ba4aa7954e42a258cd10111a642a2553c8d3222d235646a8426912b14cc44a4a4786622c62247caa71a56123c6974a39947229d41928a469ed716142c38a789ec31dc42204f5d9702160c5bf4f498066449a641c27119053d1613982ce8567075c08f84eb05653cbe138831b1e4f1b946124f1f83b21cca78cd03109593c4e75c921109853a665e48b530662298a5ccc539173125a648c896f096e25a2639c0151e912986596858314c131be8418eb885eb3d9417a477d856e400c3be4c338fe63a6484742f58da200e403a87b705ea45ea60ec1c1034d227e2a3889e88fb11f4637459983b61662407c017101d0eb61d68ce6839f073c619458188921602388c5b50e211dd620b8c728c6f111c7d243138c6e0c4a3b9c4d3081e14a4205801f0a5611a2149c2930ee5) (ReplayFast.packedGroup 6 0x494c1e08b3098df08bc0134a3d87560f7c211917f147a3082635c54308ae18c42514c5d818208cc05884170b6e1eda51ec69d13374a4465f85c30a9e397a42cc8591336277c19189ce8db728f436d4c33a17636f2610c233082e4a4485d8cbf1be639942438dbd1b3522c600d88b09833330c0ad8d3897bb27e448c844713e12ee625188f487434b741d049e393c626ca5d8c7071f952e962ae908297270e6c02f4b8b9b3611c46c94b83899630ca05bc44101b63f22056c0b701592df65348d37091638925a2d29116622cce2d08d7496634a447328cbe963b455c2a14a458aae3d9a1d1ca4d05990e868c683a1074615c416640dd8bfa037412b420d948a31e4109820d1a152b860718c98916300640bf88b089db00442764535949a0b22262c53509892b368e78f389117222c7924a858a96153c71f4a69890e12246a14a6193d6160c4f64a459a2a31ec1088d08947f1d341f24a399132165a4ecd193050925d68bf83de917f010495c473380d207743994651947e3d32325ca0909511476328851d0c95214e5be8d16885f10bc0658f9a8f9722c47e447ab9d72198425184a50ae628223b8c96b040645fc102814f25b11dae8c982828e7f1dc421d471794761eac2c186db94c22c841958b748b5b47f446083168b5731847788ab88aeb16ac5a48333148102a605484d9868a0c0226bc5ad0ca6430217acb83167e0cc45274255968e160c5a240a98606135c14f8301015201ec12d80f322fa0bd411c84d90a6219bc6a8823122f61c0c8cd868f04a90bd603d825b253e156417a85590cae14cc26ccfcd09b10bd692782f489af0c0c18080a909ae0a743c284d9978212b226bc303055a0c0c18080a905a20ae48d1807b04b603cc8be84d700760e1457085292011135e03d91a304b603cc8be84d7047242a46ff82311e3a14c48b38f1889af01ec07880f703a6468c132859704b64a848be85b9209212ac1be80b30dc205fc26b84d91d7220fc78e8f9d0aea14b418646b3917e28e458e8b66861b2e145c98b911682179c18645ab865e0cb452c4433a0c21dac566419d90a64842073cbf3073902a6219826501ce02a41808303053e067411a90310b5641ac01d873722f601d22d5c233002e0f742c5858d0c36185496585ab0a850676073843306060a7c18082650da2005c3408239006e44d403a8d5322f62ccc36f86e50dd61cdc3e585b7033a1b1c1ce46818ab2175c30986191b7913be63584228867039c359830106061b6c11a80f101e603dc0388433053e01cc06f863d01520eac168871717824124255837d0dbe1b7427184ef06361cfc83587b90d0236a4468c7b9147a22fc25784bd11a11a063d58dab0a8e368c30284510f8e20042e086810b851eae51d858314791cfe7b883dc8e2f03dc07882bf1abe13bc0e946db8d6603cc11c80e70ab2005c181829f06021acc03980f101e6096c82484ab0db60df436f8bdd1bda0b3a36dc55900e249a47e685310a66331c32b46818d020d32359c0e70152005c3688c7304ce40f41808303053e1acc38b82350452092412386db20d600ec2ae8a851aa62cca36dc30120620b441ee857911aa1b6a38bc0170da231cc1338303053e1acc18082390ab21c5c1ee803b00ea354c06a80511fe51c5e4398f672392236c82546b3860200dc89a82331aa627622d6c5590d96195c17ac5cf198d039e18180a9234a039a09ec037226a22ca073c13d0da2005c05482d100c20c0435982f507b6185c2c5858d0c361c5c04e8037226a196459985430f5608cc39f82ad23460aec6f48f690b5a1ee43be88bf18be0eb407348bfa11628e239fcbb91e951c5e35982f50c3616342c5861707b61c5c7e7851903820c0459980170e7e150a3bec975123612dc4bd473f847216ae2d588f485eb1acc09e80a905ea1c5c39f80370da20f7438385131ed23b3a0cec0370da20674842473f86020f7439b803b00ea014436880170cb2309411c8dff25e91ce630e8f0123cd1c5e12e86b285eb1acc09e80a90c32184c18080170b96174c52682f50efa0ab2359c301027a31cc368801701520b440308267207a29a42bc83db14be1acc38b8037226a08cc598865901aa29147f9825704e237a42f286e121da04b406185190a26075420b88bf0f72317460c471784ce40f438b86db92d2290c51a910b0db51c5e36888d48d6729a444a83db015204f4133903d0602005c1d582d100c221cc11b82350e2e15ac52282ad04ae37a406381c90386069c096830104ce08d452282ad08ce09c46f48237207a0a1c16880610bc2145420a88bf0f721cfc6d186b30e7129a6054813d04ce0c0463986d1002e29a401d80750cb203540288b33150a0ddc47a4b6188e2122c6944b4f969e39e42398d5c969f11c42458d54966344d41338c730da2005c01b82330cb2035459986cb04ad2a163658257045229346104a6981520f72522cc730da2005c01c8f65053a19644ecc0d51fe51dee2eb877b0c3922fe1d68a391476276422388bf14892766494897c8e7f37146e686210e7d26ee01c81a1033626ea407cc23004d1b6e36d8b4e8f731ee440784af096e275a407c9dd09622d923dccb6b13b212f45b046db93a612dc5a944ef838e0b3c1238ed91f9904f6059813c880713bc6c1413d81ee03c409e807300e21ee209ec0f3047208d40398071002e)) (q (ReplayFast.packedGroup 6 0x1f5c0e9450f853a143a66acb451117222c1f347d78fc61f5c133408981120cda663d1571e4932e625784bd136931a600b85dd0cce1b125c7c659059d11d62239288874f2b5c5a2888d1e360c0c23a8b45046a08dc1d3829d00863c6c1808c3f056e09cc38186c51f421b9c63443a7846a330c78d8475168a0b441808cb909561acc5c683e716f20e9c8168b8e99870c6418b86dd241504b6096896700d227ca65ccf1b002e08d42ee87030d8a3e8433386e904cd31be78380dd04cd31a64598266987f0a7461f8300971f369c5ca8a5309d22e3a62fccfb01c6368a5a4c6311e8111d678d847488ff31a423f447588ea08d462f8c69169231ba62fc47f18be2d2662e8b2790b212f436d4983964e2d221d9c3b3130511d638186c50d1a32e4908916508e932e638186c50bba005c333823506021ba47d08266976f095c1334b29976e2d341928b2898f32794034896098df12042418e4898431b7c6104c6b84e20c0262ecebb2422317223fc47f1cd611bc73b4c5f9cae121c7224c5d86320c5c31a918e8c13160c3044313a15e0c4a61fd1a324ea1acc92d4c218dca1bac3364c0da4223aec7624313840a2ff41898e58979732b46ed82111ae5289e4a08ad5159e3c7c5134b61a42245447624b459e1202a2598cebb0a1109be6b9826f1b7d2c960198cfe96473b946e646ed8dca1bac376866c821b04341404b0b85f202a2571cf99015122de45b907e95c315b42a14abf9b4e348c0c48cfa94d3368c6e6829b1a4d293e63b82131a0528f617989988b833bcc5ae82f71985166e2cd85c089c31a4427049e38e023a52146c9e305320a3469949e39a8e0a2c7024983967e2e045278b23164922a604988a890df0424437492b802a300a0dcc501037114d613a853491a33cf44bb477ba32239043538e3a8cff06947ea4665a41a488c49545758aea3b7a2dbcae31a6e2afc6a1459b9d860dc202fc05f24dd14ee00b87010ef5129616482c7149a07342d48dec88af07346f6436f884643ac6a7831c86d30a4414d8d3080bf185c02f42ef805e32620eacd8d1aea36446b18ce71b1d017e02f825d0ee20754256424584ba45fa10cc28520fe303202fc05f24dd075602f83e680ef005c3338f5880bf1c1c30a85191ed2071402f807d00ee155c0208f9517e6331c918407784c601dc951825d04c601dc417896b0e0e3da402f807d0a3207042898615002e0914171821918ba0b3421185671ea208e203bc7071ed2017c260825d04ca180403b8c3f1faa07543b888f4858b29745a683231651075665f929124a633e42a78ae1103901de03b81d5048b163425641d58e0e185428c81c517e6331c28984f500ee118c29d825d03aa08668bf82ee83ab01dc02f87071ed201f428c81bf0a26185412e8601187e12b42c58b451dd228f203bc7070c2a14640e28bf3198e144c27a826500be3da4131825d0c021dc44b580770a5616347a68c3f0a762d046cc8b3116162a444b08a53172a16740fe833119a901de38385190382311412e87710c2a07145f98cc70a2613d402f80170c0216541d580770b3614e47a6853b166101de622854308ae389a02fc7070a32070c0e081d51ed2144c30a826304ba099403b855711ae110410c882f12d6017c2b5820700221ea45f984f50f723bcc60382f105e6032c50e8a1313320da450b405f905e0bb446b8557002e017c19382cd0ace16549518a4d081e0de463785b6843318543838519038601dc46b84410a26155c1c381c51ed2097400b836f0ad61dc41038f390022006c65c87a9180614e45f980e71336098c3dc825d1e7218542bc82650efa08646308e0d130632f210cc77d0f7207ec15482c504e21bc4468867f18be1e4c3c787590ec608645e58f5500d2199437e89ff048a268a1b7c4a511ea1c1c30a8519038a01dc2ab84a506de331c289838709ea118c5c58a6893372d846cd498381c63432252c7070a2601dc2ab88d70a3207140e081bf1ed218541318017231a31142528c6b25aa31e44cd898313c61ea400a8daf05023a044a484bd135d278e38386150aae14640e084a51336114c7b4851304c613d490882a91d02252425e8989136e26f409589aa933714640e28bf31335260e8c689831b5e30824c1c4f524220aa44c186b31d02278a63cc5570a3207141ce80e713371fb43d480150c1501de131825d00ee266c8bf83df186f45dc679499b84c601dc506825d105e25ac383851903820b1c4cd8de8941b28344eb82f716c9266e131807705da20bc383851903820b8c1ce8bf3254501de12e80770ee245fc1ef84ac80ef01dc61f869d0c02266a03bc7071ed201dc30a8519038a331c1318cf1063e303c610c71f14ba27cc8c48ad080ef1c1c30a8519038a331c28984f500ee118c4bb8c2088c718c42314c218c021c1c30a8077095a16341d58513184229a6132925319f22b843be40778e0e14640e08c4519e218540e28cc71ed230dc3189253197e29a403b4c378e0e14640e08c45092a33c430a81c5198e3da44bb84a7186e19a403bc263002e180465f8c790782166c2a1858d00ee2b1a678c7070c2a14640e282af198f4b2c1ce4c07998e0bc46034cc7922a0bcc4914cc39de6275265bc6db05ee216265ac22d0a8531ee15390bf055d1a8609886a08c9740c4325407793361a742ba8d8880af015c03b4c79997e) (ReplayFast.packedGroup 6 0xd6427c8f5b1f064104105846904da2b444bb855b242e10fc6858ad9156a0c9455648fd92c20a5c47e8d22852f0a5c14a8d2e92c336244aacd9b0536348249acfa702691bb636f86ec925300cc88f48fb9b22373414b8da291b74bcc937476fa23619861ee83e700a63d8a315c62b2431073e7a581ce8c5719e433d8e728bc7089431245cf91320f9a2d5c5a7063904d6784813487c707b42d58c5d12ed073e276820924dd04d609a82ed039e04b418f8d88826b04d409682ae851b0a346fd4135839e2da42f183e30b9e04243b7813500820f9a2e7c12d1d0208d44a48cc30b9d0f8e09681cf046a099c153810907c618ac36880391eca1edc37588b28c572da488d83e687c704b4153810904ce08d42f181cf173231ec1f180391eca22cc37086e710da145a1f1c1cf025a2da488d83e30cc249ba2f1cf4b223a073c5ac457d9d0243a42be45cf83da283a2bec1ed141e25220e7cf09039e1c0c1338347025a0a9c15781090afa446c2768f4b1eee2704663926e839f04b4381801705da099c3158e81046a17742e78b6111b61bb42f184a7038e07040e681cf1e6a3b5a46dcd891d022d845c588da8c57252449492bd15a218ac47d89ae925332e456848db8f720cb4537462b897a243a2f1c9611d8115f609685dd0b9e005c526823523f6206413386cb0402236c1664475807615f4652412d825a4ac40968237046a002c2ad911b035a14142f18303148e49cc2fb8266825b002c11a8475083204b431546cfa3e624a44aa8323126918ae28a851303861b841819273176d04b600584750832104409682371c7111d6096843d9f8e002a21dc94900fa16ac68a84750c5613ac1988a231ab50d3e2578ad283a32bcc25b89bc825b04b4181414f887610f43708d0c825b002c0e882c1046a08dc00b855b029e002c0e882350ab6178c36781d10016156c2f182c1046a16e416882671cfa446c93985f70386145409684e3164e0d3a174cbc7088e2eb20a7c4190ba20de428a8513037e070c36f86e1013610fc1748461029d0ba64c9826704ae29147bc83e482c31bfc1a982e90f2606ec0b046cf9d763fec28486ce83a31c0c2f082350016156c7ca87a9055a00540e8888b0d8a3ddc93a8267132f343412b41d18e0614640e286b9001617842ad8f95002e331c0e84399879a0f3c668414f8a860e640a7499396160c020b7c16f0135260e88d800a83a308dc054830107ca3e3c0e8881881b739f48bf80da92a711cc2458e548c5712bc516434f9326260c31589530d0a0d3c5a94983930612f45e44953965e2c8459c830912a518ae25e86410c56274a4c9ca6d097a263448589930612265a536c933149629e41848a6c84a7094c1014d47a5ba39f45544d45a022189266accd510b5238608588e08e3b1c746dc85491b6934fe25b8a2c9a6f211c220427d868609f2699c4c123de3b9a698cda3031a33fa694c7031f41346e1388f270631346645882069a2f0c444374d159292191c23a4d0d8386145a48ec4af1239053e7ab91a1237207340a783fc944f1ad435d92b491f701a45134631935e12f4568455f8abe23ea05dc6310175342e5678ad512820c2455a4d0983ce140c7264d039f2e430a678c02f006a3212673ce8909d9318e05780bf004d2d2635a86bb0ca62d22350d0bb0d412aae5558ab306462892554cc911d72428206dc43d0876036c9354a478392070c0d34983940e24944ef83091435216e42d8983148e0c14195885a944336a433a8dac87d70a3c69341ed955228841f581ec95530fac5548a20989f05b46ef484781ae211a51bc321146d222e3708c4e8017002c5a28c631e121564841888a99ab1acc25c86da9117222c1808c6f9d7212b2631c00b181f1b045f5c6bb0a252e361308302970b412c18041d18ae215b422f81d09693396440c4b298dda129a591cb231b4504be6c28d610422325a005c12f00160bfa097cb2919aa002c11a812f09592ca612c800b060525866068eb8825f04bc62e8eb888eb12bc579400b80160e9e1aa83570a310c367dd830d22050d162b38c2c861b2bdc26040bb9e9a13546318b4880170e9c5a285b905a2002c1a285df082a335405d830d0af2164c13385691cfa45dc5c28b411722442c4b0430d85a2099c73e890916822e445c2896103c2179c23a40bb99aa165c1a28b45002e02ec66a85e1001608dc5a28c8f046a16e48248f070dba0c743598b8d06190d1666a8597074e33540058b45046a0d145f58f690dba2de48088b2917192fae2848ebb0d662e345bc434599aa303c1338017074e1afc35c85cf0bba0c041a2824f17d5303e66a800b074e2d1400b8235046e03e41be85b91f1614247178f071d764794359917706192d665b483e6925f2564497832312a102ee3f180ba9677005c07cc1e30fc603e231dc09b0c75143e192834c8767277450e83311331002e66a800b074e2d1411a823706020d1428783b3055a20fc36c92108a1f0c0428784ad17823ae427a92108a1f14246378ebb0a1e2c9c607450f86020a7465784ac8767143c2564345868a005c2ee85cf0d721afc5268b5904ce117c59d84ac80170e9c66a90bb168a005c11a82d1060249d415f82bd19e2339c1d9841500163c621d9c1191e16138c5cc85091d760ecc648800b21ce1eaa673c1a119cd33c685d8b59185a093c1334ce78336))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6946ac43ad84ca01ea1c9c39317aa1f24220439d8726086637086eb204d04d609a83e6804300841ec87de804309941d68591112a03c452d837d01ee03cc13080a90b2e01cc52f8021209202cc37185671ec214541ce865711ea052c10c88b4875b09942cb807314b600841b783ad237223d21d6c02104ca297c13080a901e6165c03980f70aaa0dbc078851520921b845c3839d0166225400f8219984623d409b903104320aac3eb85de873b10142698bb886df1b7c824410d84c24a8a010c7af20d603dc07880f304ca13fc05984ab0042108c2a980170b2e225452f8f0b10e6472403980710ace30b40058261046a18ec417836f055e04346c883ad09b207b21b7c553239230b43cd40219fba265c1fa91171382218c132889500e600840388a5f081a007c23584ab082a02cc3d7906b01e60e747849049107e02a450686dd06de1acc7078e171a6a382470384971869008629e80210819270613289e890c7265c1fa8265112a297c206801f08d244223d7c9c109ff1b8c82443af875e10ec6c68cf91ac6364c43184fe875f37f46f28e191c3a0ebc3d749e9a2fa27a4206463ba44a154c11a863a938303dc0788eb500724ac409b499781e2493c220499384c202a24c5cc4b1e5511be7488e1f08de38da4c1cb7f12be111c5bb492d8bae002a184ca55125a29441848a4092f70afc1024977842246ea4bac58517fd0e0e0208382929b078c0d5813102661d6a49dc39b18361aba494cbb5097e27ca1c1c5570705107620e841b0d9123e63518b9491c7078c62c48d98ab6002a460cca902b634b244cc89520411d6e6338e888e0b1a3c38186c2862b15d479f831482df05bc3ad44fd9782412c1d4431595561c141968a36812b025427e85b306290fc604383f0911b3dac52b858314a912862508ec090ff311c78148778aba1f822d5c0170b551f7e13285968edf387c6388d3c8cbb149c32e4713849e2f32382d1ff14811b3e2a690e089b7154438941138226025c26d88768d971b2c6ec854d1bb51b2e2a485471bb909567c0825487d7360c1f58da28d832e7c43746819f9e25d22b8c571075119fe4a681fd127518c60ef81e1123509f613e88d88c5716945704613a292263223cc4791c39177e318894884f7007c13d823080b73ae402d44d9862e43a446041538602017a049c2311dc6024c0a9445f8c5623ec4a441cf97ce19fa09ac87f07bd045e11a81cf026a17842ec85df00161064208837908be35444398f1b05aa0a8c841915504ce144c05486e1147e045a26bc85900d21b3a22fc705026b117c131813521821b0478d4135826a117e0e7845f09ae136434044d7802e099c18184d70601117e0e7812d04ba174c30b87df22fe18642eb80a907ce446c7b483030602468c15680a9187e2c9c92d413584c604d2186c9291809095e5fd82ae8417083c6e441cf839e185c10585e1061a3544439420b839e185c09a8b6910e61ad435d856708be434c66341cf841608dc11a82570ab2184c2f086cb082245141528379002e195c31481a91aa24ac40e746cb8c26178412b85590416451433082a48c27095c2ac86cb0c32175c3098c328d97095c2ac820b046a005c86086c10d7607bc329835904ce1b2c4cb42139b22328c1098dc884af095c382c5d90619095e105876f055d082e10585d90bc20b54186411784ae045c459420b84162234105870517d63e42446c5d705a9082e10586190bae098c30b876f11fa25245078f69063d0e561ca8f6090db0f848bf805e90d7178416a486997a225ec2238bec8b9f0104918439188e60e422d8c4e90b9d07be0fa8b48820f041c0f7425380aa094a1a0c3410b61211605c8f9e8fd707e447c429389160a4a007c035001d1ec60fa898a88c314ac23046cd8aaa238a2e7c1df0fd5169e3668844800f154400343a58ab20e92282c0170f6110ee6678cca87c710642e7430d85c20c3409a83e3256214121f1c30d055e04d42ef86610b2215a41ef92b11e950c361868f0906050c3609a830d256201f2186cf0911fa04d41f1886b10d210441bc8235046e177c2f0801705da362421d81ed0a2a0c347ab85a710d921a611b81350bbe0f8c00588691fe22264330486990d623f424789b3145621a446243e39e1204d420c85e1046a002c95883e324620abc01c888d0cc10f8e03e82ed07c63622445c80b0a391f5e47e91731d011b9e59386b28c77115c1d145a9872e34da282c37924610c360e381cd0c750bf60098ea683cb030402141a988ae0b2a0b7c4871ba505b60ae815f191504a609482fc826b08dc0b68983026a082c0d6812d03ca0be46278505173105b611b816f026a082c15382af03ce05b41ac8017046a1f5c1338347061a17740d487030a0a222c5cd430d855e04cc7c58b9918f6404481f86e7141222ca0b7c237026a082c15782a70266079c0b68359002e08d43eb826702de0c342d48e8d0bfa403a0b7c45702de3fd401349618a6619ac8e7493588f64972105c20b05c33c24096420b84160b8449a8b6912922b542c18d96841704d449a8b9904163a0431281711f16005c11a90111ff6169c62d855b0cc10b861058935026a2584170825905d90b8611a8b991f160bb48a086df0dba0b846a291ce92c304d449a8b9904163a04312823520221b748a082ec841704d411b8a4711fa24d45cc85b903ce) (ReplayFast.packedGroup 6 0x77c60f88f2816707f411f8aff137e077c94685831605026654381fd1601000e04b80031b31009e042803101fe061c39190b48007000c278809b0346025c07980f701e201c40398021075635fc6c880df1b1a009c6cb86050166227a013cd6301be365c6158d7502ea07dc04c80271d6a043c69083bb1b2502ce40387cd08a1000e04b80f319f2025c04d80f701e201c4039802101be0eac05981f70592000c03f8087004e0bdc54283710f4e1c9c05283271d6a0cec5cb818703650cee07b80f1004202cc0fb82c900fe009c0438327021e3ad4001800d150a0dc43d088030f3a1f4406f8d8f1b2e36446cc8d3b1b26424c613842908b50c9e8558c4885ef025c6c542c981be0c9c6c540b381be02cc1938e1b1c4637f46f88e21113e1ffc7548a331c0d02ce06f80851bea37dc6f88df90a96181440e409b812e03cc07b80f100e201cc01080df075607e416484f1013602cc19d82f700fe009c8c98c13010a310a193ca851f850bde60a8cf91f86362a059c02101e60b24278809b04c2108c0fc81a301ee03c40388073209202cc3719193004e308c193409b859207e40d180f301ee03c4038807305ee08d485d9193004e308c04d81c710960e548c6857105990e564ec907f0a6618cc25383a885ef03dc17b84150a290c9e1628e4a85ef008407b81a301e201cc03890bb232607e401382611c9641240598e8705890b26164809700e201cc1d582f71b2203c407b80f30042037c193433b83f242ac04c8bd8864f07e485d9193004e02640ba8d9685ef08d4164c1a3012e01c403983ab0aee0b242ad92e103a90b266c580f101ee008407980df2176464c0fc802719f201fc0198d970a963eca10bc8fd129106a63028d988347096c8bf802107ba01cc03880f101ee03cc833825b20ca3f3429981a3042e0b242b985270351085e0fa9193042e203c3b541a9847207d497081a8834701cc12d8fcd05ee149c3d482c901e608e403980f704b63f342b9807120ca068c00f90670bc20cea17bc02104b6279a164c0f704b63f34832906701e201c40398ed903a60b0c16482a507fa471a164c2c901ee1462164c0f704b641940fa807301e2419c0388fcd1db2074c32c82c304c200843818a11016615f210bc1f523260b0c47580268367314c69c41759b3233e46c68d8f01b71814227409784c20b4407980f701e201c403990a5105e0bb40d981fb02ea025c10b82f701b6170412d8a8d1f9a45fc7c985730ed2068c00f832716d605141648a4b1f4e0cee6a8875a8593075c8e9421784ca2d0c04b89dd0b0603c40d981fb002e0bb441782d100c2096c4b0899f1f9a149c1ca85c11f261d943ac8216812f01cc03880f101ee03cc0d9801705da20bc85282d105e60bc404b89990ffa074c32c82c307fa026c19d82c9142d0ff61238fa71f9a3544153433b899203dc03882f305e2025c4cc80f30366036c12d8e2d0a063bda06dc0f100e206cc934838b0881025e039807101ee0b4441782ed012e068c36f8518812f09945a1807300e203c407b80f3036605d45de87970f1a1e3c19181db02ce0bcc17882d1214a20bc176801707fa284c28686ff060a0cec04b8a171ede05040de82c9048e0e3404c86ef134a03342e040978efe143419d882f0d0e3b847e98269043a025c22b83e9099a283204bc82f214a0b440e982cb012e198c06d87f50bce17021fec6711d8205440d1826903a63dbc0b187fd142e26643438323177a1e041854327a35a12820bac01705da20bc852822f04e20c9c0138eb5021e05d445d432785da47f441741b3802e0bb441782d100e201cc193802723fa06cc117c22f05e20bdc590422f939a0bcc4e341b385a220bc8c681b305e61ee20d9c22f14d6096c41782d1231a06cc3dc42c987fa4a8a0d9cef504ca2d0c2f4832505e21bdc03982d1105e0bb41938071002e009c07980f701e24a8c50681b3177a26642818e2c83674634509850d0d0a1e5c3c7878d0efe418c26e8663142e0b241fe8269036514d628192a2845f005c176882f05a208bc29c852b0a6908be11785e1254508be117857781e608e2117c07305a220bc176832700e2009c92780f3004202647d38235045e25ec2788aab0aee150c32a9230955743bc526496184ea25823adc2a7055e48c4161875b1c5925ee21192a28dcb1b9436f8e5912f509f636f82bb04f9172e3109136858b0b1455583230b96274a555c5cb139129b62eb843c94b7096c08b42c594c60b1425e89908ddb0e4c47a462b889233822e5cb2d097a0b120e2c7070a3207140e08f69002e12b42e985d70b962ca4376860f0a12117426a862a925724ac3d444a39842128a445c88b0f4522ae24988aa90bf165c640805e85330a6442f4a5780420f647ff4a5580420f6403d4a5180a2435a523c11724b1290612c80a88f0f185469b43c982b612241e488708ebf104c09c43378ebe1e1c19b436986d22c7c6a14a37991631fc67290fd19c528262f08fc693d308cc5db49c18dbe30e2481c303233a0c0245ad0d5137521ce35e86b725962c72431c25d1f911f260f080e48f5f098c181479b84ca320403d805e8c771c0430e46119b2a4a946ea45df97ea19ec33c8dda8b933cf423f453d8266010a292c52b0a4e44ca27fc7010aaa1ad42e4861112062c72235c6050786166a1cec3610a490e4e1ce8392880b)) (q (ReplayFast.packedGroup 6 0x82e1058d6a901f37641078d7085ef42ec17b42bda1760af2250d0bb0941202685d91c6812f42ec04b419ba176066a202d0bb0809201685d892a8feb42ec43944a3a176128a3f3d0bb12991f6e85d8d588e2742ec38946c1a1761b02049d0bb01251f5685d8d188f9b42ec67340bba17602ea3e5d0bb1d11118e85d84628f6342ec6014789a17622c2205d0bb08151e0685d91928ef742ec6434777a1762f6a3b9d0bb17f91dae85d87b08ecb42ec47b475ba1761f6a2b6d0bb0ad9052e85d814a8c1742ec3054755a1763d7a3a0d0bb25a91c8e85d92ca8e3f42ec669471ba176455a386d0bb1e451bc685d90028ddf42ec759410fa176043a371d0bb1e6d1b6685d86f083a742ec0e946d5822e08e230cc24f25350d161a28a7a8bff0f9489645e397d22fbc5b1853f14e1174e85d88a9046110e68bf926b170d10de181805e861f18647b442d784ca045c2e985d906fd09be368921c8497045c0fbd077001505ae35289bc805342ec14e810901da07dc16b816b057208d411985e304961b5444a8a5f0c4a0c441878c510de21b0c0e991c90bfe15142ab8429108e10dc21c8029053a05ac15b859707561b646dc83710f3a1c3c13746d988461c7a36ad0bb0c2a345c79145e3853a2e3430d8357112a178c133416b853a05ac1ab82fa85af0d54181424ba1760894125886e82d70b5c0b5861511291b3e0ed89d28d63194c32a85428d27112422189648b33060403e811d0e3e0b54697411d830204744f987e7135d047608e811f15a115c624384891a5d0a6e14d86a50ae102de2f8903d016d017602e90fe8b27153c86387f284f7005c2a182310d2609ea285d0bb1d4912762ab856907aa164a24dc557016a02f43d442958aae1ea2144c289052a347a0a3c9bd06622622018cf2b0f22207c3cb878d0e921e3c37c81db0672142c66e8683189a3edc3a5849d1d3600c41af80871d96188408083b50ffe3ab43e890f908b2032c2cc849b028e1fd438685eb111d1a1e2f880571061133e274868302d2076c3cb87910e921e3440f8c4d03263ed42678f3102021b52336c2631515199e00192268c9f08cc5984633a06245fc6444613802e08cc06084d88b53125c2d4460f89622fe21cac395237a184a088c40f022117d607f81248bb7427c3e545a98faa41d21e1c6b70d7a39620d4c56b1599012e079802101be362c6c88cf90066176c1e185a90f4e1c9c02583c30a96037c0d4881c8bb700846cb45a986e2152c6cb45a58dfe3aba2cdc0510f0a000c7b1458fa59e01ac03689188aff00d424984da88ef228426d402d8916056c0168476814f167c0438f0f1012029a2bec7890a3915de0ed80488ae71a942a688608ae30d6c29186ce8ac712dc4404541800601d226dc4db18a90d6e2a6864f1efe0d6a037c0e300561c6c393806f00123b5228dc6a50a9a168440287ff1d521db4311882a8a1b103c58c42bd857a2ff227fd17f1f920f8226ecd27005a328a266c21d1d75131e3b18777108112961e8922a8943150c33385a50d8d04463b987a900260054088447781fe188c7bd419d82020a6c41e8ebe822b045415b863903390efe29c83be82d705ac50a446f8a9e3b2a1ddc66b2405007600e83ba87230ef41c843278e0620e213ec5e1064d03b6375827c80ab015407644618ba6236222dc19f217611da149c5510525003e249800e88af131c69944158a9e166a1fecc410c1d0efe2a08460877700442d443b998d21b2202bc56900ad0ec60e485f4875f140495643a98bae0d2a1cac1d703b2076c48a43478afe0d1c6a58c9e868f0efc6dd4345868a38a41dc8cc4868b0edc1e88cc086873a2c6c44327864e0cee1be8116864f29b41938b3f0bae0cec5c0859705e6365a19dc5d717750c9e131843d06b10bde2ed86670cd9065e0ef832d0e82065a16dcf2100150b266e4854b1b6108fe11f86ff0df22f1a11fcb510dee2d520f1c4130db240743d441cb84c602a20d9c7c7089506ae14383028347155c1c3419b8aa647a42c783451f15061685d909900aa016448341759c6633d46fc414d829a0b1a0b9cf4b02ea03cc0b9417582ea01ec08b8239034a067c0cc87db0dc6145a0bac235046605cc368819b1f4e08e40ba875504b2068a0bac19b1f0e2bdc0cd8185084e3a3c0b98f650472099c1128563058e2c1401c807500a605d20b9c19b1d1e061401c82650042000c0f1817300f21d44799842700a6158c1638261160a0ec45bf81a19b2e06a46c8417383363a3c01c80030ea2078c7998563058e06ac0e5818504c220bc0b9419b802e066c0d081b3116a000c950917d21761ac20d9c26500f61b444dd83470686045c7d382390347438c1184185a56220a20b9c0b31d1e00e403c807b0ea2014c669817102e6158c0bad06908de0eba059c003022d026e3bd8e171c221a8c70a40998066448204bc55909fe289a039c0c3030901c66b38d8a804f154432740039326025c013800309e23632001c0970042365c04b80f319f2000c04b80df0756362c019854b06e21e9c393804b846a42b46ba40278346025c6b1809701e633e404d80971afe000c11a80971aea068c0108e4b010a012c1ae809701be0eac183802700e2362c0198fc30a360b6a038c07301e6000c04d81a3002e156c25285b9012e01c4030801704ca096c13084d9013202cc541899d1502) (ReplayFast.packedGroup 6 0x27ec32084eb089a27844e98f2b06621e3c1a687810ec61a144e488f51d7645441c9821d134240044f840f993e611344f082cd13f21dfc07c87410bce1bb44f840f9864e27f478489d3089a278443389fb1056000c05c80f91c5e1f8c4d7830322d920ae22689e1059a1bb45ee477f9e124a8a3a0c327059a27e43a08f0913a611344f08867105603e448c81e10efd03e600180b901f20b52415cf0913a611344f088671056078448c8003017238d471787e3060520ae78489d3059a27e43bfc8c313f51d0619389fd0c8227ea0b8c17104e220ea226c44d13e50c9e193863d059a27e44fd85831e124a8c4e98fa70b521b3c41586d7113e1bb4461837d17b90c9e46d87410d92138c78492a3059a27e44e986ff1f4e0c9c38285a913ee272416285a5114e1e3c08c877f23c20ab23a0c74111f1236e78492a30606236a47ccf09059a27e495189fb025a13e4694891891b73e9c458c5a900fa23e23a0c8f712591ab603e88b0859b098c16644a98c821ab2166c9d313f60b344f084b913e50ea612e8770823b236c25485570e0e3c2428c8f69254642540e085a91a420a5447a811d002a442410c87410c160abc1d48656895323dc39b88db0e0e14640e084a911e9236e46b8265048a236a483c24524dd23e608e8d2091ef0f8c7e3426f81e609ba479c4891a4123ae0f385031e65238e11c86d51ed923660ed81e1124d234675c81349177162c769422d845a0c62425c615109522d65928db0892f120c47c44598c4211c424b84588247048c64e802b19f922c608e8d22906f3f24935861c8d270784356444593061a4c5d4844512d91ab637c88370d59195695887a8894319542504863855a0c0a3a8cb450ea1085e157821690a7095c16a484f807615023b7c0510a811d463a8800320d600ec03a80511c95085e50782168e7f0fdc39f4751807641ac3a88ae31c951c6e45485408517348c6c4828b1b0115062a0807882db05b460c46bf9b5235dc6cf8da109a2326a2eac07d1a42048609085d489f313e413e46b988f6136a285c07d1446348227cc6bf0d720eac27c85530e3513e61d59077078348dc1e083cd1c4111e616a86471a5d08263b78c7108f1052602c92d1058605240a8884f0a1613e410485c7148a225446882ab13662b9c25b8948909f0164431450b8aaa016444444f98ad601647e490ff020a07340e081f504b60974523823918c61f6a104c28700b23f24127850b0ad6082416185c71d01069e77c81e709f23bec0d34833806a45d23c0c9d313fa213c4fb46fd8dfa1be45ff449d84ca12723adc109053a40ea2d5c0f30eb50ae615782ad0f020ae414243d18c0a0f445bf43e3822e0f8c1328003046a41241be870b07ca0f9c255855b24c24474298823714b6323c47185ab22fe126e373925a87c7154c30b849b022e000c1f184aa8937126c82481168937185c3818b68870f126c2ab83871e3629fc28a8a452392070c4f442cd859a27ea413ca351486111c4b447ad9ca21a8c72746d38452099a35ec4230b5119f65e98a07097a2f7a059c0b325391346868842b09a21eb215ac1fd10661b5c15a4123806600bc63b41218242048c4c745e59cde1a94738430b8d6e1af436c42cd8e0e0b347b485a8859b09744d082cd04ca09744d0891903c20d2495180490f1e1d8c3c9875910a617944e4816703020d24162857904ca24640f092a300921e3c3bf87930eb20ce40648719028208540fe89c30cfa198c36982cf04d20c2a33ec57904ca24640f080490f26209c37e867d14fe138c453848b13e5214e4d081fb22fe02dc7c989f08bcb15e495185e5138607f410a45e590a6309433888f4859b099448c818103c20d2495180490f1e1d8c08b87070c3a1cdc78085e513e220cc96381fb13860b34429c15113ea12bc4f942cd984a0b3416280a924b51d3e576874e8c13087436a45a99322298c25e8a5c8497083c6b94123823e048c4d64121823e048451241eb8ac216a2096c5830c02037c08b859700f632a40f5860101be045c2cb85b90b061bec034806b19e627440f0928d246a1b5c3c98795104e204c33e86090c7a038c096823710a507ae06f86011e361c2c0f5824b1ddd22a6026804f0f9915f6352857d25bd2286122805e913f48fc25dc4bb1251102e36c86910815116e22d909a9133396410346ab802e1aaa022c045206d223e0229062910301147f0474f808a1d3a3a9c0450ea506f602281bc8e33011438c47f9808a1fe2439c03b0f7521be3f58e6890c310cc558857490971554391854288b7116c8194097812e3e1235dc5590d7617342b685428e371c6c2ca44a3a1c6128a22dc04f009a116a423cf091ed21c1c1334841a5624a8a285c50b05a920e64a98d228cdb045c2f0843c8063210433688471082180441c8a9d0b6224e40f086fd0e0e268c1a980690f2e1cc425b8a9707262a5453f8f690196138c50f80e515262fcc27a8a9f15320cc40184847908219b41798a9c90832a6c4d18a9d1072210454a8393096e2a5a420c5b112721ccc54e4839953a2a4425f89a28b63096c54e84ab1072096c4d184bf096e2a4454b800306fa412454f86df152602f495884f5244e287c54c84a708a616c241ec1ff172520e6130825b151520ae37e85110aed142e44c87010a15025e00b80968617059c185420b84163642038c0711b69))) (q (q (ReplayFast.packedGroup 6 0x320444385970e0e441c36641f3802e3e9c0ddc5551aa2438c25d8590832f0824690419183c2076c49841418bce05020c2c0cb0bce20347df4149906634920a0c6fb0c1903162e4847f0216123a02cc059075e061202cc1910a5605047d3805905060ebc0624059828214ac2a99209138201647d381a904b6091c11c814925a20ebc84c41918aa614ac0a0920913820c0c02cc56b1f4e09641a08fc91e721f5400d805906aa40aa0c2c191054e061412c82f91e7106160c882a7055a3e9c06285530d9205042948197030a091c8e28238830b07cc00c81852011065e2e3819682930b2c17681488323155c0c8826304b21a042cb419182821d5c2958fa7018a09fc14192750586154c3648191032f15ac02a825b0f9a3f220c8c1410aa614a40c88291047209748f590fe83233e9c1f640c58aa6005400f801b1f9243fc12d80c5047105062b5852b0e061a3c282412d93ae272c191899482570eac1d640c7a05a2b6a018c0c71e1200c45b140c7818e0392069c0d303d2101440480391e0d046e03e8a491a41031e13080c71fba2fba063cb6314160bc45b186f907ea2fa450581df01be0d4c3cb87910e921e3440f80c7256229c2063c6830df2077c0b4833109d2102429f812d02360642018ca0b01ca0bc49588a710062031c04e82f112f2078407282cf0df20cc441687970f221e3440f819702562f3c8168be9081213a43418851025904ae178882d00d20ce40c18141028605145888be30ce204aa0cbc33103c216e41f1812d17222fa41a8902d179d00c61788031018f1cbc3ca857717d900c64bc8069030207841a4801701461f2401880c70376032c0cb8bcf1cfa2bac2fe82db172212d40728be303ee0fdc1b387030a021ac417b86c885b725e403487c901962f3c1c98be3096e2fb2167c0e517e62fba095c01706a22e44253845302562fa427a845d084a109c1fd836283ef2d8c2f187c9205a19ba051c0c9014507ce1338fc924d618ea0e6c00b07c6143a096c4090e96132c66e40cf83e6360a005c0cf0bae07342ac81c50016420c16083e320ee21dc16d80cf00f63c6c1818301035a0a7c75c85130a2a1b7c36e86e1037e07040e182cf063610fc648812d19aa3322096c07b0b7204b442d83091a46056c63a41cd838a033c17041c9856e0c4a0e2c5d90e0e0f8c0e2851281a338ac18040cf83ee0f8c13080a904ca0b6c12d800b08c208d421e8e2f1fba3e842e884110b2e0c0c18081c9039a034436e80170fc60c7426f8609129e319492d829f04e6484442d8859019e01b423a460987c60984132800b040e354463e8904887b0f8c132843c83ef0f8c13281f688f31a7423c44bb8c36212a175c07d11de34820fcc3ff0a11039607284bb16f1039607282eb050e03e47848b4d03f2259c3048bb3060613ec458460980d2077c34f41f99e122d34072828701f209942d88bb3176a0c0c11d8c3b0f1e131c25b8b0d12d62eba072cf0901f22d341f18ad111ba03944b3826504b616c40018bb3176a30ec3c784c7096e2c345d7903122fe24ec1be863303f238bc11c8a5f0cb5039607c8b4d05e2077c5da80e50f2e0122072cb4d01f201a406f87e50fb62e8c01880c903be1cc4072809d05e22ed4024878f0ec6182480047db8fb603e23f2c0f900d2077c12e8bb30d3f30ec3cb87310d3e2e8c3edc39314cd1a7e2238edc8c07180c34f87f88faf31e4036806b123504b64f68917025a27aa3dbc01711751eb68c1881489130a7c45640058e7a122400243b5947a26320cdc26d1161045e08b819a8237046c74d83b48f3705a42264789897a2e520ffc011003207fc3db46d78b36082a13cc53904f208c2333c4f50a2510661f184191f8d143e109887b24a5106620c84aa84ff31ec13f43bf86f20efc1b142918ad6099c12388e2804f188c14886a5004d0da6342850e851b0da414645118f12226224dc2f30b06230c1a986d70a21102679587e51f6d0dbe4ba8ba083f307e41b78003191e489c937925b06020c0c2a586e683f3000c943879b03f20c0a1b7c0030172323c9138755171a49ba0fcc00307ca0f9c3cd81f9002e0be401f80b9015603bc83c80f50466354c3dd852903a61f6c2e682ad057609cc6f1817f072e1024600849a83f302f433381f906de0b3a0fcc1f9000602f4130866707ce0de43cd8303209207a436f8f4511711e6e00183e5071649ba360c377254503b614e810901da1b0237ec7ad1ca51a5e00f88e0861f08e4187800a8a930d742a48ed08a370a4428d44d19c1a32f47058def1c261344704416185e20582336c69711d1175e2eb866c857b071c15e4369852e0da2334c29712a90efe33483be845b1a5c11646cf8dfe1bf21dbc1d70d9d007600d801c83670edc0d946c183f21b022e6c8571a35152e42b8f2e852700d414942f78b9a0bda0f1c03f03c511ae2a5846a8f031e6c2cb416183be05822d6c2710b590b9e4078d98832f0b9c0cb477f8aaa1fd23aac7e722d1136600b84d88e830a1c3eb466f81962f3a03ac003007201d44548f871e9519ae176882f04e20b1a125cd9b0496376a107cd211a5a083c68e45a7a52619bc33585a682a3054441e46e3a5162982356d2db127d11367958331203208f21a6c6e30a810c9e05f86a1033e1d5207cc0f913024a8c07c42cd8d5a16a207ccf0901f216a419389f313fa) (ReplayFast.packedGroup 6 0x39c1f3416d86d600020b5c30324a505a60548f0682bf21842ba84331d0640fa09dc0e501f2047c2d441398bba12ca09bc663111d049668180a4822b002c15741058246362c5ad833c81a7047c07240d190fe039c60a40cf84ca03e45478b3f16fe17a416e40a7a46201f2050c37d039d016e02d83e48113042c3288f3c810b010420d8ba7034a14a428481cf2092034c92084ed0dba35a47ae406385460b5202ec8e50bc9011e2ab85948047151c6e54001800236c4023802d0ad6005c01180450aae002c02e829d070e22fc1ea8a4502d20c0415f903100c61d9c30d870d173e222412e823900323ff2031c02d02163cf431a870c80bb00b4011800b216601f460888ae808f00046d8802d004601140058dcb1b46011c6e686a500ba005c0208eab257204ec59183d50d2e0c4a02ed0950a0e01f2023c023005a368c7848301002e010414a92b117e613b409b86e702f204142a5402d80462d146d180230eb6008c928800b005a21dc1518829106a0f9451f838d082608e2016cca31b92373459192510806002c6e586a51b06033c28d8d7b048e0e341a38dbb008e15842a4859f04663704854850d154e0c146e384291a6202241c7402380461b5c10940239b4641ac651802301ce23ec83580d124a607346e586a50a9a36446bd815f0cf2091c02e87711b7633640168dc50c9211c43ee8f2c805b0bdc41a4023a0d6073410e83fa800336c4000803b0ede36c4011800120d629041054001804636c4000825d042629149294001804636c40168dc50002039c6e6800b1b96349c1c38cff1b46061c05386a51b8204446e386c9035a124453a402d8002039c0058dcb08a6373465184051b45000665184dd047649441238d7b0002018c0168dc5050e0fac77e85250272106c2098dc717063702031cd7b03e2002c6e58d2719fe457404287610e4a00b46e2836102021c5403180a100cb061c6d1402d850e22b41f54001a4a2091c6bd81f11946002c6e58d2709ba08ec0168cff22ba02143b0873b00023714092806501fe04546c140658e4a1cec0328714824b4944651835d06be36ec6e08efd0222360c463815b0be9019667f806500c6049487b88c702223702000c73b19460d84080871500ca11cc000402d9af6002c6e58dc90a8e00b420d84131b821fcc75487ff119a3ada016c03f1b9249443dd8da31946349c0ad800b1b96151c26e8dcd080a05ac35288b7005905ae15882b70e6a360a068c21301ce3732011c0171b620fd40e4816b004605b49288f090aae039c06886150c36162c13c85b30e1a218c15d830084f3150c378886281a308cc52f8267244e034432d8e2e82db008c1c6816d01ce0f920d4c0110026081c2988533114608c20b6c16b071a008c0b683e506ae0d5437285570bb63d9c30a809482db24140b5402382d6002c0b692511b460e3401185270a5214ac2ae8207040a08cc534927500320adc13c82310352099c954831b00161ab48c782ce8353211464783470629008e0b5816d24a2008c1198e9d0022081c894853107d608c446981a9055a09e4894886284f309841318acb0d5a33820d4c011225249ac00582792202103c0d48357163630ca13cc011040e14cc005839f084a0f0c32b41a98022081c299926b154e10e41fc826682db05b400992b882db05ac2ab80e70b2a4b5c2cb823104c6218c2b383110e1905ae26e801724a6084c87f80e7039a006400d8a69055e37346e58f390562155c2b5816d04f206a414289c102d509e613c8cb5050507261fa8db10392104407382128823084c0e68dcb0822368a0e6c5570c2e0732208cca31b9a1a942a682af14d21014606802c880b349c0ce8dc483930fd46d8800b03920fee1c38238862707444a4402d9a4e00b46c142859ca63334701885d1a450726005925122fe0fec15b9129040a006c2938533050a0c4c11c81c90dba0c740df8139017a106c7f6826682730f9409c41c986260adc2b7800b0392187407a826686270adc1aa835706250fee928917f1b46002c1f283fb25520c641318265001608e46b6884719a90fee928917f07ca002c7848267047202f482d890487eb36c45a2906b04160fb601d876e875f00e42a0436780a6150214dc49305350d8e2b88d25091636e21a8c55b07c61f8219eca4f19f10a5e4cd8b4f0cf6252414b8838861300e4276854085ef404c23382a685c315c4731848b1a910b6e9428d9a859f28dc66f42cd8b6a17da165c91d124506ee50084af1409039e00b81bb01ce15548e48a5f0efe2aba161d0830cae18a425341bb802e06ea148c4b1097a25fa116c227116505ee346817a84130064009854081cf186c30a872301ce0824022822d04be0f641328c730aaa0a4447a8aa5221206fc8419197182d0a461168209008a099412f83d918e629fc2e2827fa21223d212fc8a107bd08b6022861b0c2a1c8c073811c8413005c30d82090a2507de30a91c883e7344c0c38e0c83af0974340416985f2097c79c4045802e06ec5f981f30aaa03e42d480450ad245540728f09097a047c5a98169059a0cb44a44169802e0a8c6918e99058a08b4358404583e616a40fb827f01f2075c00582d101ca23d41be834b0dda12f408f903117562f0c4b78b0f02d2032c19e814300d2011213fc0170aaa420c25188f4841315542ca856525ae1dfc6a841f78aaa)) (q (ReplayFast.packedGroup 6 0x21609f8da91b4618143a883e5007e005c0428da7014206e473d8a7f006212142368d231b4a18b404441b99b46369c09f8da90c0a36b42418a7f006102861bb855d037236b2042c75107ca005c843841b029e0284042414f9b5a36a43a88c9b1a46085c10885211aca3bf46c0413f87560f540a78da7034601be6d18d9f0ea2326c67d8c5f027e103c08890951b4a348c08080e702b636b403787d908b104fe0158da111fe04fa0a7c7511936053c62f820f09c616e431e84830d461b24255897c829f41ec6d183d5082623fc0a7820f81ce36b20a7c41309c618f424186a3083a053c5e941f3957e06b46918da7090a056c4ca41d586d636a486183cb1b3e1e7438791050852139c6bb809d09dd06e624180e4832f122c072415f806e0d9a095c15b1a4503c61308cf280f3071439b4075838a3c02038c3ad04c601d49518f8900ea098c3838265038a3d2c03880370a82013c17682af01ce20bc1e3861c80e3098c078807100ea09947c48f4b0da231cc0e288d508462fcc21385290a7210b432b882f141a0bb41548eb91bd101d603882650da201d48b88a7f025601e420384d304fd01e6038812b14fe1c4420b80788257071403a825d1f9e01c48b883ab01e204ac211823303a904ae03a87071ed209940788f4b01ce2df4072407584ca07143688c7300e203c4383861d0c3204ac0af80750e0e071430e82190bda0eac13181f31f1223540dc81d5082e336c0cb8c2f0d66392a0cbc5b72196065a0f9c1c507561c1c39c81d482bf1c1c0e2861d0bda0994368807101e2014c2a08f690cc200dc69088d5027504ae0e2870704ca01c4078823309de03e47b486610b52034c69040f184c61c1c13281c5023a3e245f983ad06ee0f5c1ed8aa514fe199c5d8861d037e106c10c86ab0f7231cc3688f4b08ca01e46ff875104ee214c14b8c6080f3099436a40718e0e071478083d900c72a940e18f148067165c019807b00a201e40098a5101e203dc934826104b60e2c22082070a5a14c47ee88d5046a0abc0af8216806700cc03d405d905e012a019c59704c200cc25584f5242220fc506804a806701c4154828d1596083c1258d9705be3612002c05d006608cc0e28005006e295c031800106d618046e68dcb1af610ec2d084871cc90176000836b038a018c73086011b9a372c6d18ec7100e1e9402e4125890e0d6a02ec05d1b61018e073800480bb1eb46514005800a3722016c05d0df9008e0cf81990b5500160168cff0af200cc651812b038a008c6d180631a4e061c000829b07962fdc10881251b9a1e9c6b5821300d211f400281f31b89018e00085791b4607140168033194604ac0118601079620543d088031d8e170c1098dcd0d3a018a0f9c48907d500b60168001075615e41b5914b25d22422016c57904c600b465181f31a4e02a436b41f38002046409582331af616843009299082900b6016806109ba04ac1198d7b0b42180420a8000805b15e4016812b046635ec2d08601187a36c2095c1c51b9500ce13290d9006641ac6d881c501ce180467f8dcb1b9a2e243d088031d8e368a019c1cb0256097467f81f3038a1cdc9548601000200cc93683710f42200c6e48dcb1b22105423785c30a3e370434e8dd71086082c33b90651f9a37348ef8a1083e707143008cff03e600cc00041f3800249b41b887a1100635ec7648dca83e3071411c41cd9a820ed20e4c06500f506c601c871a812b0af404a81d2833b1a1437a41919032402c38184a10d9105e646b926e812f17840e288f70676025c296827c82d705ac1f18a0882d70f8c2ad8c7d02d645141f18c7d022a156c1f18c7d02d6197c1f1855b070a31f483b800b11fa06420b5c2d707c641dc05983e30832002c0bc82ab02d60dac00081919e363c840d682c10b72250c73e819d0322251c49e89270cca24dc46c8c750bd212920c8c1ad0b72112447b8afb157a28bc0c8902d0df20cc463a8af501c606c20cec1ad144a15d455f417987c6002c152886b1f8d05ae005835105160a24690828f1afd043e00f80130459033e8a9839880ff00ec1a6406584ca01942cb816d1b62043c6e483cb02d60b24067806504ca037c9228cff1b960e2c5c486951e9236ec3ce800900fe021c6bd85610e1e37041c785b5085223545dd416b821e0184089c00b0425033e087806104b6033c8bf811324a1033e130825b017a043c030806502d615e48a99177019d05ae1328065017a2eec6e440f581ea1d9432c8772822709940328596821f0004651802106d6019406f80f322fa2b8c12d826104163f34164859b071641942988d270a5a2fdc3d38727021e21f443a823111d9043e5fb87a70e4e037c68981f3014901960018ca300ca02ac05a816d01de03d4119801702d6043c357801707c636c4017800307560f7c1f386ef072e0e6c07381131b62372c6d18dcd1af2220a0b5c3e302da000c1f380e71b9637146d18dcd033a349c03280b9016a03bc07a880881a302f407c406582da000c0b584dd07c60eac06f8db101a20dc43d3872719fe349c03280a482d705ac143817907c6000c0b680d1116a36c412d8c8f0756037c1b88dcb0f4e1e8c3d08cff1b9a1c9c40588031e9243dc0528d7b1b8242a46d18d3104ee15cc6e390e714c905ae001816d04b609849138c8f039213fc0b541c98e3e3a820bcc00302da) (ReplayFast.packedGroup 6 0xc71780550a4e096c0f48c8f0bb609841c5801305da19741a280f10006037c1bf85d50e3a060408240f18a061752010c00324de09942cb83e325220df4078802101a21a941a140d1958a28743078bf08043000c93782650b2e0f8c94880f106861a9407990490de62254130837d04b6039c4b58393105e1d0433e802103be03dc1a98b171cce2a8a010c9bd01a2008207bc265097a077c01885b116260d4c263878e81e7000c93782650b2e0f8c948826106fa03c41a186a516ce277c25e8b7481e349bc07382db1959036e3be82910596246a069c1c5218101ee001807a814318e4873409587ca3f7a044c00b047201fe12386e504ce0be41aa835704a615bc04a403780fe039c01b407f806e01fc280907b1f4e099438081c521ba13dc904860b039e20fc0724037806e07146b640378142022401b836707b90286044825d0a761ebc4364089838a1c0412e8fa700fe099428090991fbe435c29d883704c610da043c89904061adc93a408586060c0437486b080ff01fc0e286c880ff071407389e280cf09747894033899a090a009c003244e323c3aa807f0026008401980670a4e034a033c00304b61b941c5800b04ca005c7d280671ece0f82033c23904ca45ac1c5826110f614b403384ef058a0bd4803830b0e09019e032800304ca36a464d8dab19f60f4430281d51b3900ce009825b00420e2c005823900fe098401983010006323c03386e50016099415b8f67010a24141f287e0810b000c64788a30cae42a4927830b0849019e3d48f950022080c89481a924e900ce01080130006096c1309227191e1d54293855d040e13b448240218042004a00fc231003e130459e4021801608e4001825b04c2489c647875504ca037c0f48021251e253c92d83010a9642a42e982c51fba1c5c42c90e3179632a403386cb0d4a00cc650402183d209941808a5f0a96174a009c0030026149c010808507c6106442f408580fe008407380130a4e14c400b8003244e15ac1d18c7b0ad22f9415382af047208ac3f580410006099451c4021800649bc0019227191e096c00985270a62008411c81e90ba6320c3b940218006096c1309227191e1d541f1823501120e2c20c852d1cea09f442d81e9062e09c43b9401380fe000c12d8261244e323c3aa801700260f8c11a881906ca3db40428e7510b6106401040859eda0c5c1388084802701fc001825b244e323c3aa801700262be42a18087040a081c2768874810f151403f82610006489c13280df050e19ac948926f19f236242ab80e70b2e32fc15783ab180a3f0c6cd87a70f46021c35287271016363c0528935031a364c8738d948033173c15740138472000c12d80a10a5208c400c820724de000c12d82390a5208c40099227191e1d5407392308143000c05080d380aa38ba050c2650b220226001926e810b0814937407f8006323c13b85390a66096c130922700fe002c11c82310032081c480407f800614cc12d826512c2081403f823907c64964937407f8006096c64782770a72489c3aa82310026007c90a862f2461017606980f8809745fc2964033a19a43da010c2650756165c001810d0789000e1328021000601744c9807f010a14b40298541007200cc03f80031f32264c951804a810b000c4c9807f1f3233cc025407f811201fc20784aa80ff022407b807f02c6000c4c984190076150489892a104123e64079805d00ca09944788425010a140c27a830902fe237c0a682a9051a0b4c08d850b1a4204842218ae515b626c42268a288113000c518405d8112264c001802104ca01741be84ab2092096c36f92a101420f0406d896b0ee203c427a8d51182e470a078cb091776379a06dc003095902861308003004233cc41783a10a590176001825b1f3202244c980a112d60172050c003132e42441be8d508113000c839408580063f74518406f8ea2326c0378dab001607146c48da3079e05ac1f180f080df1d4464d80db010a01bc07388771a4615740448da50b721d4464d83911b3e02846a38aa90ebe225a050c75124b501be0428751193602846d48557027e224c3f0806f18be348c0ad849d122d04fe042813e814302140448da5029e04fc04280a10701053e2bc8dad0c4211c43a88c9b1a46053c08081eb1b3d02866d18605011202143a88c9b0836103c67d8c5f1b4208442278d651a8e367a044c0850ea2326c04480a11a4601041c087e1021621dc95c852b1e7a36a424f83d3027e335c22b413f9b5a16e40c48da681b70f3c6d140a1810a02846d6848b0ea2326c0ad8da3079e2792050c39f1fd6005460b80a109ea369a050c55d225a04643a88c9b09c607ca044c085032e348c09f803f1fd6367c06d8da90ea2326c0cb8d2302b602246d383bd010a16e46d686c90141065e6cf80db1b5202246d3875119360ef404285b910ee36b40c4c6c9092d04fe67d8d9f01b636a40448da70ea2326c1de8085023212140c481ad14a5036e04287511936367c1de855701ce1f846d68d2302b6036c67d813f00de369a09fc5b909c61a8c0c486c9035a296206dc08501ce36b42ab9153112210746d380a18d4627ba044c75119360ef40888da10112106c67d8da318be036a044c08507020e7c69181971b5902160428cfb027e36a41d587511936368c1f28c5f0c0a08446b284510f9e1c9c788838d1aed)))) (q (q (q (ReplayFast.packedGroup 6 0x76c0e481af0f5612b20edc00b07c601ec93783e3119107261f18235181a31ba0d4c35905d90646100817e822b117c08a815d84261e14105414980de3672094c37903c9044613b8af9029503ee03e81e908f1035e0738a5514d241ac6d880d70ae2002c730929906ea1e743878dcd1a4e10ec6dd811101f6125476d8d6a822341ac6d880d70ae2002c730929906ea1e8c405879d0e1e3734693843b1b7603ec6b588651db637142338dcd0806360c2b1864c81f741ac6d888851e8e360c15881da81af41ac6d885711b224a644738dcd1a4e057414c80d70cf203ec0808f0d098a371430f90c881af0eac0e4408d8b1a071412e877100e2017c46b808d1e1229fc27d8707154a086408881c103ea19b43738342811b09743b8805f11ae442200ec01d00c70714971401d80c6098c0c8801d0be202342c6858b01ae29fc27d8707154a070c5ce8417051e14241ff8128803b018c13181910b1a17c400e8a7f09f62a940e081c3173a05244448900829307143db814903f1064602281038b1a162c03b406380c617c400e858d00e2222402f40d78e0e035c0e285f10c3a00741d7825f00c7235c03140d7838a09742f8861d0b1a162c081819111ae0e1c78a883104c2017406b85b504f5064608181c504c617c430e858d0b1603b412e801d075e22240738a0307be1fdc18181c5173a064460881a91dd208e20c8cb9d060213040f9826504fa081c0fc8a7e820707141318303050e17c430e858d0b1603b412e8301098600741d783ab002a00f402087b1056217c430e80e7000a180408141498b1a1edc14b83f711ae108a094c58d0f6e07ac3bd82fa824748440db870c820721fc091812901c6207422887c50f8e1db440081031b6e3b1c6dc41299a0e33f467d8d0519ee3404352862308f63dd2091c1231936189c0948c9d195a1ae46524129995a1a946554087849e05fa042c2f904b2080a00bcfa704de44f400b804507ce12b200bcfa7010a1c0c0cb829f0546005c35b808717823c241804087810e1c4c3bb408999e2052200bc0850ca6002c3818233006e064436385311e360a7c00b817e810b02140448fa7031a18bc14082331d76305c75c40898d1e08cc18c4085806e02140bf80851f4e063488a819718160bfc5e08e4724d60d0460b40859f4e063488a82590251000e001808880ff000c03f4017802e02120b9c00302e5064600b8190839f000c0e742c1800617ea15fc0030d59045e0018116857b000c17542a5802e0efa14dc00311b10a5e00b873e852b000c413429380061b4a148c00308b50a3e00b840a851b005c631428b8006211a144c0170d750a1600187d68507000c1ca427f802e3a4a13ec01718c909e6001844484cf000c4f44265802e2e3a130c0170f0d096e001863084a7000c26b424b800619fa121c00310d108fe0018660846f000c4974231802e1382116c0030b1d08ae001896281b7000c06d42118006301a107c0170b59081e00b8d2a840b000c63941f5802e0ff20f9c0171aa507ae00b8a4c83d3000c47741df80061dd20edc0030525075600b83a48373005c21a4091800602420dbc0170d2106a600b87fc8337000c9074197800642620cac0031fe1063600190dc8313005c32c417f8006099a0bbc003123505ae001892082d3000c4a241638006252a0abc0031279053e001890e829b000c489414b802e150a09fc0031249046e0018956821b000c4af4107800625f2082c00312b103de001895081eb000c4b740f18006251a077c0031219033e0018940819b000c48840bd8006248a05cc003130d02d6001890a815b000c49940ab80062612032c00312290166001895a8067000c4ae4021800625c2009c91f000702e41be826109560164010803304ca02d43d980f500ca28ec009809d09c6000c0228dad1e0a08fc2d492391655000e001806f07cd019601080f5060209c4469850880670084032803301560eac22187df169602b40b4864f058900ce01980b587561f7c056831f058a193c00940ad80ca000c1cc403389c6008416880f1006602b407a882d06621e5c3a48013013a033c07c40ab81e202b401080f50026005c27180bd016a02ac0778b4b04b62a2419f80cd0466354c3b2816301ee2cc416240f781f20edc0018013013a326c0ab874e81df02ac05a80211aa61d941d8839702ed02b607a8013017a16a2019c0f50006004c0f48017006629f42d4841b14ea12bc0778a7702960f7c1cd80ac806700cc5aa805980b20082019c0f5002602f407a80330dfe0084009809d09c6142491c80f3139d03d618180208067008400980bd0066142416280f398d6234a019c021002602740ed84e305a247d43cb878f0e921d8c7fb8195032606dc28485b1166a17a4019405980b20c0a078d23f017a008413080130605037e25e80e4819f065407240b9804202e45c68003167501761f1823880b302f4009404b81ce0162010c02100060e2c13080df017a02d405c804b07ca039c918819a8097037c05c80bd04b60984010838b00ca000c132859700ba012c0678345191a0df482d82ed186232da02ec26504b6008406f81f5016a02ac07a80b9017a09841c5806519e603c41d8923b020e017469040f184ca165c3d980df00ca08dc1308cf31cfe02e405e8d2905e9037e0f485150042000c0f4825b191e176c1c583e50042) (ReplayFast.packedGroup 6 0x210c02e406780ce0054038825e80cf00dc00a836b07aa2fcc0468a7f081e019c417825d05da13ec2c5858d154a06fc0888cb704220734141801d0b8208bc065816701a21ee437c8f2b0d0a3bd43c788810bd604da033c015000a0074008800901b601a40718d0f1a2210ac0dd89fe807f00fc94740578022071412e8aa70471011e03d82bf193100fe3528bca802b098c023801500f61c1c01b803f205a17c4506828508c632640338300808f01ec383803f00ea011c2564015802a01ec3838037007e01d40738f8914fe146402381c304263c54207805720e100563838037007e01d486f80e7205a17c47a6860b002a4ae41b140478842235c023405789da20fa024c2d124c500fe03d8f09095a012401f8eb90f5644241808178807f00fc01b84ad00923c246798a7f09ea3e245f99211174a32bc18085d507e60aa2024c0371e1229fc03d8011038a108c0238bbf195e0c0413d40479d721eac0a9403f806e1c1c28c81c100f600440e284ad007e4b5c622804722ee1f4c46a403f806e29fc27a807b1e121c1c10582071e2617cc9434037913e012401b803f1e122a9427d80a9038201e41f282451c620a3a024c03f006e01841168263154a13ec0e0807907ce0f941228e31058a01ba01bc0490b1a00fc55281bf006e162c02b8a7f0c2a186c784830111ae40c4402823109f60114081850880af023c01f8049154a070c0e08f09060229fc30d8b450b16163400e8615006e425407683df0f9a02ec3a684fc8093186c30a803f05a200dc00881c500f602541c18f691e12146414186bd06060c0406f81c301f208b414e8b9d195e0ce402b810d17022ddc5bd8049028a060a04ad081011f00fc022836301c900fe038803e80bf1d6410d403f823a00fc14081d707cd00fe03d808e806f00dc00e807b013600fc04a8245007e02dc01b403f8136047401b8075013600dc00e807b00be0914384852d19e600fa059c06d00c9026e13183030022071411c884301e6440204ad08100bd023e131822d01be03e41788c9880c7004467c403f845a326201bc0111d6207c200cc8f300110046008801900e100960f682d5042d00660e5801184c6018c00c8011007e00741808025007a47bc27688d0804b0094008858d00320c0c1808045055a09d435587b704e609c415d81c500c600fc2c583ab006e180430d870d036e16cc30582970d66326c04d8daa80c7030c27d8063003200940228011007e162c2c6801d031a065c18091c5026a0ab475c86710245018e181801880373e243838fed09ea1442008c063002209748bf808f22ed004612e8263004a018c00c86e50e1a08cc30d856b22fe192c79c82b71f92006c0088045006e29fc28c8f692572181c0df83170129018e1318062813705242738d7680c700640128045006e1c1c53f85191ed2224c0df81c125ae0c04181854b0c2a018c5e082ad2482077c02b809590b609da031c04505761c3434d84f509aa0b1413b402584c6006404d8233004a0adc01f890903f200141f3803706321c1c031820b14fe0a2c103809510b617b48b786be813700641318303004a00fc0fc807907ce00dc539825d0516335492d4095995e32c201fc4fb007d023e01f80c31fbd00fe01f841b14fd00960128018807f006413183010032098c03783030582023c1318197007e00dc10786e6809f030c9514019812a013c131825d14fe0a2c17690870031025604a804f04c6017c122809b07c233ca04dc09500be09142964095809e098c12e838700be09143408c36809f026c059815b0136098c12e8233120e49bc03c80950186104c26884ed009d056e04d825d01663a5c04d80b31a4232642ff815b0aba366c47e82af091626ca059c1a314fd026e12e805f0ee2097c256404f807a080c43780b1015e0bf48fe82c4807705fc12380c3047100266c58c99000200ec004404d8ce6180a01dc03b009a106c0388f090a2a144c1f681c30dc2099a026c11d20d600ec0f184f101663c240bf903d0342315c5d4403b848613c401d80b300f60fb44278209040a013c02680711e1205fc81e82cd036610342078bf3054a06d404d80d08487090c038884f11e213c405982b5084a22f414a42b5909e0134027855d10e61f345f98852848741ac2ef4009856a32640048d8f00e200ec83582b907da213c10482050366103c95884ed04863484242861083673ac48f388b303650ae6278903d03673c240bf4009a0d602cc2cf81a11b2e151c27883cd07d2315c6c68561036616243da87fb07de1c3c00487e8856b3264059906b07da0b9a14cc6ff09310a5e1f38045107d0a3e1628c9a81bf03e406f8b5285131cb439487790ec60ad2140c11d00bd09ee1d4805e82af26ac140827b157a055c399894885032adc4a4828113560e4c25b8aba8503252455984bf135509ee55a8f8917e601f45118ac108f22ae213bc55f050a326a049c5af0125072603e81c884c301bc2d1419d86560672127c0bf0a79054606c8150842700743434117838a045a105c1c51761081e0e2861c8403002c27c41f9838a4aa20fac331099d07a60e082b883c7078c04841e5892621c204bc6b50ca60a2404b41db838a05fc11a80dc839307a4691419b83360af2089c1c50b2e044a0d7c3e3119206ba02bc05722ed06be0e4800b035e3a042ef89488393303c16a41af87c6)) (q (ReplayFast.packedGroup 6 0xd600c83e30bc21c0c028800b06b2076c0f783b9055e0a9c362814b02123dda00fc0e5006a03e200ccaaf003e1adc5f980e51f4e16a427180190e061a7407c8f09006a12f402485a72336021c36c404981be012407a80f9160a2c3c0a1809f11ea227c1c98baa806b16a408f8052803f2fcc55780e51f4e16a427180190e061c14361868b0d1203e408f8035039e007c029c0df058a12f402480f5166e0a6200fc97306b2007c11c40359f4e16a407280f9023e1c0c36186890d161c141568d23058a25cc1ac801f1eee063411c401f803e09641804019869600d438184f70a2e070c0df8c0107c6006420080518222009a01ac4f70e06300428b81bf038605ec00cc68d0d8a1b1c32981d5012e440c2fc856d0881003e0078b210032059c65d8a4a803301644ee800f003201d48168b5d006a18dc3df874516ca4ac40288b74806b00d402c89dd00322dd48168b5d001e2c8426488cf119601d41f48fc114961b6c5b280cb088e179c0ee86850dee13ac08f82b3235e08f439585bb0b7a18fc3a1874701161ef44098fd10c19014652586db047900d636e8666803317841a5400f96a605f434c84f509be0fa418e805900ea08741128a8d1e2e1da43e1863716ba40b406f400980c200240288d21006a00641d583e31b32153c1b9879d0e1e0dac102800f19f2229489a80531ac636341ee88651db6364c24a80bb1e79003e03080090032014469083e31b32003c47e80e71b2e30a406980350756153c1b9879f0f8e1e9c393873d06d601848468099014a00340418081024e05640aa87190ea61ca43e080eb0c0a11ac1ee859d071210c422540d3822a3482007c3e300c2002404e80511a4200d400c83ab1b32153c1b987a30fde04046cd800f1b2a231435184f2801f018400482051a42153c01a83730f3a1f443d1880b1b36042c6c98ead0f4e035c007842d01a611a2007cd931b3630a4690861f0c721174921857f055635fc574800f2361035e06b8d92821749e42e584b710a904061f18061001208140288d21006a00641d58d990a9e0dcc3ce8ead0216044c6c981011b0e04560c38d88822717140698c16821702746908d990a9e36544628879001a026206bc4651f46034e26483f11b1d014600c806100120eac01c80510a9e166c2a080531ac636341b6879d0f461e84387880b1006219476d80d31b2612548098d9b0ae63622069c287032901461f18d98803301840048019090e120402881b11c79014603081730031009e1f181af0016009c6078aaf17e60abc08b815c804f06bc005802701ae4ac408b80d300a1035e0d7800b01ae15640898e5d04ad035e0b680d70aa6002c3c040d780160452028c15d055d009e00583590a2a2b5c28981bf0dba08d418e8cd51b45008e0af802301ae01ec0b683dc8047000403d836b0046009c1ee402381ce008a013c3d9047d008e000802301ae37241b5802707564ba41114027804e008c06b8dc90b0605d2013c0231a4e373445587a31016124c0138dcb14d214743528da2804f0f8c03d4023914a00041b58027004637140bc8dcd0aa201440298d6b1b762274432402787562bf421d40238216008c0bc8dcd000215441b589a9248205fc6c8800b04de0a746e5841f1b06368c0dc802700a6208421d8be082ff371c143817900020dac6e6867902fe0a4479d92ad00a610ec0a986a71b4505fe6e383ab07c6372c351888b22c505e60008dcd091a29949208dc682eb3734693848b006104de0a98587026d036606c801a82d708a42fb415b8476006a0a9c9ef0f122e8201dc4bd00610016002803a810f0014043414b800a0642001c005000501fe002807e828b00143d94031800a00c209bc00506dd04d600286ce8247001414a411d800a0a4a088c00504f1043600282668207001444640f3800a0952078c00505d103b600286e281c7001438b40db800a2eea05dc005112902de0028a5e815700147b3409b800a164204ac0050b2d024e002816a811f001459c408d800a286203cc00501e101de00289b880eb00145b84071800a2a82033c0050155018e0028b1480b700144ed4057800a29e2024c005178900de0028ad48057001450d4025800a2dca00ec00517fd006e002817e802b0c1483f40119f4e0b02002c03717e6098c01b801500ce07e427d80050756071430087070416081c2f785ed003a01c4436836b06ee052c00882190092002403180250056038c0e381c1033611440888fed003625843e787c70126103c393880102ea37cc85690931bed0126417896105d9009601b801500ce1c1c10385ef0bda0074105807110da0ddc0a581f909f60014071819b05c6396c6b74011803a019c00a820b00e221b41b58079000a00448bf8aa503820124004802501b6038c1064025802a2a940e181c1006e0074033820b00e221b453f840f06ee0de403c8707040e17b427d8011054a0b0c22b8c23055e009200ec01500ce02a41f3801506020c0c383803700ce081c2f685ef03f213ec1bc8377029609d400e83bb23de0ab200ec01506060c0401b80670e0e081c2f785ed06ee052c13a80a9003a420c02b801500ce01e400e8a3f00b5019e13180150b1616340338303038a00dc55281bf0222011403b80a9002201d4211808d00de13ec129408d89f61b9c64d4075802a019c2c5858d06062a940df81110022) (ReplayFast.packedGroup 6 0x2872035c8c101f1019e00183e705e9018e940801a80c32704132405f826a0d4a02dc12b193500ce17882f300650166168800f0036043417982f105b21bac0ff89c480a73c2400d403393ba266450e898b1399009e019855701ce009c0208655014d00ce073803b004f0dac0008f090606009c04a83d5003640f402980450aae41ac02c80ab03ee026c05d8301021e00cc15681e904e614dc094812280b302541ea91a4804f025400d838707c6009a02bc30103d60992029c053070e02541f1823900fe0a7402085571e12006c113809b03e62e12029c0410aae195403e403f821e006a010c0f1004100b601f925a8057160c1154027849208e200ec24724dd000e029802706b2009c12c83ab00f6009c64d802d012a002c675801d05f200ac00c80570172092c3548cb301ea33a48bf8003083614b202bc3ab00f6009c0168095003a00ac3158067011a077412c835912e601c41688063028607f41448cb301460274001402d804e00ac00e83ab00f61614076825906b201c4033897305a20774031814303fa0a24051809d0006324a013c02b003a0eac03d80190036003c01682f119320c040138585026e326c198832500ae05c4047402d875601ec04a80ed002618ac046402b8b0e009e1d5807b012a32a200ec3ab00f60254029801d0b0e32a200ec02700a60eac03d805919320c0c00c802b003a04dc05c844904b22a8c064901f00be1cb2015c3ab00f6326c00f8333065200ac2c28103011e342406d402b875600640d7807b012a33ac3528060804f014c1d5807b193606bc04a80ed19d600ac01386a5005900ae1d580ed00a601ec00f8019012a01ac02d802a80d70eac04a807b00a6016464c830301da0064009806b04b2269c2c0805f102101ae02d801e80c30b54676405b8c8600b60168cec80b30b440d4405380d601b4009404f860601443508904809b0c0c48282ad031e3af2025c00f05ca007c417804d026204cc0258199015e067c146818901b2074a025c00f05ca007c026813307c62834417804b05a2013c7478e8505c6006c44b82c702d60a8477686c10189013e00782e5003e0134417801b026604c406a87cb0312089c02e404d809e14d40d6404b85a220bc7608273231a0f8c818896b07360a3444b4025809602aa007c025001e013408d806913a1013603580b2804b003c0268b47004a016422480f3012a014a026c00f00b6003c25f804c80b7274425c89d680672f5c00d4025804a00c2007c00f0062003c012c05b097a01d2007c00f07261ee2011c6e10219003e1f180df25620094019800f16de01645ae8a4b0d06076422380cb09d200043f8836b07d2108c04e842f0712008c1ef403381be009437b80610066041401286f701be12f4019801280c32d5c25e89d48067160c1f192b1088e032c0008141030a0dac40b83e908461cc404e828301d1009600c8b750032277c0308393004a00cc3998b5e80cb2414157406193be12dc5b6405380f63382028c8970035013625e8b40808f0a9c740801e807723f401bc2af003d00b600c82d4804f006450e40139e1200ec05e8065004e00b400980b5006e07d47954037804e02d40328331005a004c05e8283095200b40098027016a13a401d402d804e02d400c813f005a007c19981c8805b3c2400c813f004e02d401b80651e561e3c3b1802d029a3aec424821d008d00b600c813f004e02d40328f2b005a02f2023c0cd012603bc2f481fd048100de01b803b803204fa01bc0f9004e02d427a8f1b00ca3cac05e802d22a20532016c791103e009c05a819d02ed009e07c80c302ee009c032801911d62bdc09f814d0026139405e864104220da2013c84d01f1007e029803b003e05b400c82d500ee00ec00f82e100320b54028803b003e011c03080270f2e00dc5778a2b18c200b427184f51dd62ba404e804d081101de01b807c808f00ec61d804680c300ec028801f008e00dc09d81608077011c01d8948808f252403b8061008e01440f08019003e0204579839300f22b92040c01f00320b5401b80511312051c4d991b10b3213ac3498e7109ea26da030c4af136500de02881e10032252409a8081006e01dc8d88060806f011c01b8949072612dc25e8ae68103011c01b8949072600640e84037806e4ac45674037929201440f08037003e01e62f388c2806f4ac401b40479d3e011c1a4830280a30144385801902c6033c7d880fb02d101460ab89490032058c028829b02d2191c0ab80790032058c37b8061803e126a028d2b1019d01361f484228093002464c40359932002403d401f9292007c0b484bd029d007e01a8053003e0144816804d0032012403089b7028e26244da8455137901862578a2d15e61e6c57840498032012457740539e12055a028c04d088e2b7425b89b0809b111c0268adb097a26c2026c01908920e4c5618153205a2b240268157109a01f40908479158d0136224801902a60d2400f8575144a13a432286928093111c22492b10536031c0268049144a28a44c483931a7d01365648adf136e0e4c25b8af080933cac3cc83310dfe0ce42748cdd009a1a4a01ac949088e112401a8ac2803f111c4a4801f256200d656780e507260d3a00fc44925622b0a00ccbf30e0614640df80191f4e2abc27187ed1e1209b400f89031161006600c85e100160d6401a92a30401))) (q (q (ReplayFast.packedGroup 5 0x661128052800b0004007801b000a002442081cd0032091c1128e4b064608ba00cc2050036017409e9135114a094402c40058002006c00e828724de017400c81811082001435080bf1932365c6cc8d210076151c1e487bb1b15006673a800f0032073441782f105e60c8c1d99293139900666cc83e71b2e35d402e823b0122363c3f98ea90ffe3b346c840178002006c004801d00b90056004801185ca003a000c3a703560002006c02f104a1a8c2918c6c800f09c41128c090b99000678480a9003e000414e82a3000e08cc03f928f129e04bc0168bcb0c46049492f8f09003601fc0018227044a0a8c016800d1f4e09fc180815302a20342006c04124b60a8c14e830100c20192003c01f00020a8c14e8007251e496c297812f0a362f2a003c001003e08e4608800709da0212003c001003e08e401e8c1105460a74001830100c60ac426c8067144205246d68d81090e001a000cf090002007c008823300fe006c08e8225044e005400f8909129e4a3c92f8b890f3a1db40218c15053e003409c8056801b003c00f829f025e253c92d806503020c34180800d05622f04135832501a1005600d8225023a01fc119855d053e496c00a8019174a038c6968dd108e61aca00acc1d04fa0c02000c01f002208cc03f928f19de00b45e5800112120d8c23b925e8003004400f807f1e12047401680010032000c0a9830106ee0052000c01f002201fc016925b003608940008fa70589000600d8227044a047400f807f0466496c1628c1d06d6000c1808153002e01340108000802f0dec00ac78301a10046784801f00220a7c00a8c151212008c00b823901860a7c01f80678032019612980e3195100fe06080b103e60c0430980630b99005e00f8011053e005400d823b182a242401183010562005c6558c97190a325407f83070b42087c3ae826a802f08e400b890900ce093c057801b047602240f3803f24be49f429780dd0b26069c650403f8602006c126806302961daa011c14904c2348c6c0805b1ef900560088239210e3c6c008801f0472421c037829f003608ec00a8cab192e321464a8ca7060e168410f86a903160cda00ac239210e0a7c00a80c3003201bc6618252802b157483c82388023004400a8c9a802300441b183e70509004600f823900de005400880530836096428a8513038601940114015803e0ab46558ca9190a32b464a867509161a942d0857d0a3a15ec40d882110463aa41ce873b0f16329401f823b00360d2417c8015066900fe2d080530442087c7518259001a44ec00740118472014c12c806b24120044032803e80d7014c12c806b00ca00b45e589770cea) (ReplayFast.packedGroup 4 0x345838d950a46167c26d8d8f08f602846c940079e1202a40028007004e004c608830f004602dc0108029008a0f8c02880bb03560c0400d8043178206243e6818f1e8211fc03980e4800f06ac00280bb0026011416880270af20f8c1d5802d002e0c041588bc1000e003c08c8f4102de29bc01885a50f261e5c3ac8749043600546d58dad029236046d2800d189a1c8200bc005001e0b442bc81fb004a0a0c02f8e6d0429004e0d58005008a005c0138363001e0ce41f1887f1f4e0b442bc83ab009e0c04003803104b648d43c987970eb2086c009889b00d2041c19280f6802f06ac002802707c6011443f800f06720b442bc83ab06c60a0c180803f006248d43c987970eb2086c0098015846e01a409640139b5a05246d5800d0e92348c02d8dad0292005400981e502ca03f40c980e1037900566918f4f02910016784801500960f8c0008d89000a00547d38ad71aae005c0d28668802f0f8c00b401587c60014000801507c60014000800f02b6004473a801d064232646cc8d97065a0cbc6ba85470b42087c75487ff0b7e160c056806913310016002801e800f014c003801e803b0074029404d912e014a021c27f003d0106618801e807f468c00f403da462007a017c2870c4900b614e801e8047089c02940218492014a00dc133003d)) (q (ReplayFast.packedGroup 2 0x20bc0e682f106860bcc0208f52802f005400280e7000e009c1f1856b004a003c02a8047009a09a4193800d105e0104019400d875601246c582ef0019005600280e7000e00ea009c007000a039c023802707c60eac0078011017636646c48d8b005e0cbc177801916662c1a006cd891b32366c02380370d4a) (q (ReplayFast.packedGroup 1 0x2002cf09000a039c003800d00120014008804b001e00e401e400f804e0d8c506400d801a004c00a400d802e00140738007004e0f8c006800f0096) (ReplayFast.packedGroup 0 0x140008003000e0d646794007828a025401a802b1b2d0006002800b012a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27673 : (runProg 6 (evenMask 217) (s27673,get4 s27673 0) p27673).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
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
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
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
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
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
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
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
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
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
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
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
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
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
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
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
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4341 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4545 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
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
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6185 := (m.poolC false [17, 27] [30] 0 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  intro h18 h20 h38 h44 h76 h82 h84 h86 h88 h94 h104 h106 h112 h124
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u108 := (R u44 Z2242 44)
  have u48 := (R u112 Z2454 112)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s27673 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3811,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z961,(R Z5030 u76 76),Z961,Z961⟩,⟨Z1912,(R (R Z5963 u18 18) u82 82),Z1912,Z1912⟩,⟨Z2859,(R Z7578 u94 94),Z2859,Z2859⟩⟩,⟨⟨(R u1 Z195 1),(R Z4154 u38 38),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1285,Z5431,Z1285,Z1285⟩,⟨(R u44 Z2147 44),Z6727,(R u44 Z2147 44),(R u44 Z2147 44)⟩,(R u63 Z3126 63)⟩,⟨⟨(R u1 Z415 1),(R Z4688 u124 124),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u124 124),Z5595,(R (R (R Z1445 u76 76) u84 84) u124 124),(R (R (R Z1445 u76 76) u84 84) u124 124)⟩,⟨(R u112 Z2388 112),(R (R Z6911 u18 18) u82 82),(R u112 Z2388 112),(R u112 Z2388 112)⟩,(R u127 Z3292 127)⟩,⟨⟨Z671,(R Z4896 u124 124),Z671,Z671⟩,⟨(R Z1760 u106 106),(R (R Z5759 u38 38) u124 124),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2664,(R (R (R Z7216 u18 18) u82 82) u94 94),Z2664,Z2664⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3848,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1046 u22 22),Z5103,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R Z1972 u104 104),Z6147,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u49 Z2920 49),Z7649,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R Z268 u22 22),Z4422,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1324,(R Z5506 u124 124),Z1324,Z1324⟩,⟨Z2230,(R (R Z6756 u18 18) u82 82),Z2230,Z2230⟩,Z3184⟩,⟨⟨Z475,(R Z4748 u76 76),Z475,Z475⟩,⟨Z1501,(R Z5661 u124 124),Z1501,Z1501⟩,⟨(R u49 Z2515 49),(R (R Z7041 u18 18) u82 82),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3375⟩,⟨⟨Z710,(R (R Z4957 u38 38) u76 76),Z710,Z710⟩,⟨Z1812,(R Z5788 u124 124),Z1812,Z1812⟩,⟨(R u49 Z2707 49),(R (R (R Z7240 u18 18) u82 82) u94 94),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3886,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1151 u24 24),Z5138,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R (R Z2028 u104 104) u111 111),Z6283,(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,⟨Z2977,Z7687,Z2977,Z2977⟩⟩,⟨⟨(R u86 Z292 86),(R Z4518 u38 38),(R u86 Z292 86),(R u86 Z292 86)⟩,⟨Z1377,Z5541,Z1377,Z1377⟩,⟨(R (R u44 Z2263 44) u48 48),Z6820,(R (R u44 Z2263 44) u48 48),(R (R u44 Z2263 44) u48 48)⟩,Z3220⟩,⟨⟨Z512,(R Z4817 u38 38),Z512,Z512⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5710 u106 106),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2538 113),Z7116,(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3437⟩,⟨⟨(R u79 Z743 79),(R Z4980 u76 76),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u44 Z1829 44),(R Z5808 u38 38),(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R (R Z2776 u22 22) u38 38),(R (R (R Z7265 u18 18) u82 82) u104 104),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,Z3684⟩⟩,⟨⟨⟨Z141,(R Z4070 u76 76),Z141,Z141⟩,⟨(R u88 (R u86 Z1222 86) 88),(R Z5162 u38 38),(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨Z2125,Z6591,Z2125,Z2125⟩,⟨(R (R Z3017 u106 106) u124 124),(R Z7752 u104 104),(R (R Z3017 u106 106) u124 124),(R (R Z3017 u106 106) u124 124)⟩⟩,⟨⟨Z354,(R Z4598 u38 38),Z354,Z354⟩,⟨(R u20 Z1403 20),Z5563,(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨(R Z2347 u111 111),(R Z6866 u104 104),(R Z2347 u111 111),(R Z2347 u111 111)⟩,(R u127 Z3250 127)⟩,⟨⟨Z586,(R Z4861 u106 106),Z586,Z586⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5732 u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2597 49),(R (R Z7175 u18 18) u82 82),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3524⟩,⟨⟨(R u15 Z766 15),(R (R Z5012 u38 38) u76 76),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z1867 u104 104),(R Z5838 u106 106),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u86 Z2799 86),Z7304,(R u86 Z2799 86),(R u86 Z2799 86)⟩,Z3729⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3817,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z967 u84 84),(R (R Z5036 u76 76) u106 106),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1920,Z6015,Z1920,Z1920⟩,⟨(R Z2882 u24 24),(R Z7634 u94 94),(R Z2882 u24 24),(R Z2882 u24 24)⟩⟩,⟨⟨(R u1 Z206 1),Z4178,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1289,(R Z5455 u38 38),Z1289,Z1289⟩,⟨(R u44 Z2151 44),Z6739,(R u44 Z2151 44),(R u44 Z2151 44)⟩,(R u127 Z3151 127)⟩,⟨⟨(R u65 Z440 65),(R Z4730 u124 124),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1469,(R Z5608 u38 38),Z1469,Z1469⟩,⟨(R Z2399 u106 106),Z6920,(R Z2399 u106 106),(R Z2399 u106 106)⟩,(R u127 Z3299 127)⟩,⟨⟨Z689,(R Z4907 u76 76),Z689,Z689⟩,⟨Z1765,(R Z5766 u124 124),Z1765,Z1765⟩,⟨Z2668,(R (R (R Z7227 u18 18) u82 82) u94 94),Z2668,Z2668⟩,Z3603⟩⟩,⟨⟨⟨Z35,Z3861,Z35,Z35⟩,⟨(R u86 Z1053 86),Z5107,(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z1977,(R (R Z6185 u18 18) u82 82),Z1977,Z1977⟩,⟨(R u113 Z2940 113),Z7657,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z4450,(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨(R Z1337 u94 94),Z5521,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R (R Z2240 u108 108) u111 111),(R (R Z6761 u18 18) u82 82),(R (R Z2240 u108 108) u111 111),(R (R Z2240 u108 108) u111 111)⟩,Z3197⟩,⟨⟨Z482,Z4756,Z482,Z482⟩,⟨Z1507,(R (R Z5673 u38 38) u106 106),Z1507,Z1507⟩,⟨(R u113 Z2526 113),(R (R Z7047 u18 18) u82 82),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3392⟩,⟨⟨(R Z720 u94 94),(R Z4966 u76 76),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨Z1817,(R Z5793 u38 38),Z1817,Z1817⟩,⟨(R u113 Z2732 113),(R (R (R Z7245 u18 18) u82 82) u94 94),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3642⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3998,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u88 Z1158 88),Z5145,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2049,Z6462,Z2049,Z2049⟩,⟨Z2987,(R Z7696 u94 94),Z2987,Z2987⟩⟩,⟨⟨(R u15 Z308 15),Z4542,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1389,Z5546,Z1389,Z1389⟩,⟨Z2295,(R Z6830 u94 94),Z2295,Z2295⟩,(R Z3228 u94 94)⟩,⟨⟨(R u79 Z550 79),(R Z4824 u124 124),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1606,Z5716,Z1606,Z1606⟩,⟨(R u49 Z2543 49),(R Z7130 u104 104),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3456⟩,⟨⟨(R u79 Z748 79),(R (R Z4993 u38 38) u76 76),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u44 Z1833 44),(R (R Z5816 u38 38) u124 124),(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨Z2781,(R (R (R Z7275 u18 18) u82 82) u104 104),Z2781,Z2781⟩,Z3691⟩⟩,⟨⟨⟨(R u20 Z158 20),(R (R Z4088 u38 38) u76 76),(R u20 Z158 20),(R u20 Z158 20)⟩,⟨Z1235,Z5166,Z1235,Z1235⟩,⟨(R Z2134 u106 106),Z6623,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u127 Z3056 127),Z7758,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R Z377 u24 24),(R Z4618 u38 38),(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1407,(R Z5567 u106 106),Z1407,Z1407⟩,⟨Z2358,Z6878,Z2358,Z2358⟩,(R u127 Z3256 127)⟩,⟨⟨(R u15 Z622 15),(R Z4870 u38 38),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5738,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2623 113),(R (R Z7180 u18 18) u82 82),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3542⟩,⟨⟨(R u112 (R u79 Z793 79) 112),(R Z5016 u76 76),(R u112 (R u79 Z793 79) 112),(R u112 (R u79 Z793 79) 112)⟩,⟨Z1871,(R Z5844 u106 106),Z1871,Z1871⟩,⟨(R u63 Z2815 63),Z7341,(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3828,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u20 Z980 20),(R Z5042 u76 76),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z1956,Z6043,Z1956,Z1956⟩,⟨Z2886,(R Z7639 u94 94),Z2886,Z2886⟩⟩,⟨⟨(R u65 Z227 65),(R Z4342 u106 106),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1295,(R Z5466 u106 106),Z1295,Z1295⟩,⟨Z2155,Z6747,Z2155,Z2155⟩,(R u127 Z3162 127)⟩,⟨⟨(R u65 Z449 65),(R Z4738 u76 76),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1491,(R Z5635 u106 106),Z1491,Z1491⟩,⟨(R u112 Z2496 112),Z6974,(R u112 Z2496 112),(R u112 Z2496 112)⟩,Z3320⟩,⟨⟨Z694,(R (R Z4912 u38 38) u76 76),Z694,Z694⟩,⟨Z1789,(R Z5771 u106 106),Z1789,Z1789⟩,⟨(R (R Z2695 u84 84) u124 124),(R (R (R Z7231 u18 18) u82 82) u104 104),(R (R Z2695 u84 84) u124 124),(R (R Z2695 u84 84) u124 124)⟩,Z3615⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3873,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1075,(R Z5113 u124 124),Z1075,Z1075⟩,⟨Z2003,(R (R Z6199 u18 18) u82 82),Z2003,Z2003⟩,⟨(R u113 Z2952 113),(R Z7670 u104 104),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u86 Z283 86),Z4470,(R u86 Z283 86),(R u86 Z283 86)⟩,⟨Z1341,Z5531,Z1341,Z1341⟩,⟨(R u44 Z2246 44),Z6766,(R u44 Z2246 44),(R u44 Z2246 44)⟩,Z3202⟩,⟨⟨Z491,Z4765,Z491,Z491⟩,⟨Z1516,Z5686,Z1516,Z1516⟩,⟨(R u113 Z2530 113),Z7095,(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3397⟩,⟨⟨(R u15 Z726 15),(R Z4971 u76 76),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1821,(R (R Z5797 u38 38) u106 106),Z1821,Z1821⟩,⟨(R u113 Z2743 113),(R (R (R Z7250 u18 18) u82 82) u104 104),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4014 u38 38),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u88 Z1165 88),Z5149,(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R (R Z2056 u38 38) u48 48),Z6539,(R (R Z2056 u38 38) u48 48),(R (R Z2056 u38 38) u48 48)⟩,⟨Z2991,(R (R Z7716 u94 94) u104 104),Z2991,Z2991⟩⟩,⟨⟨(R u79 Z331 79),Z4550,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1394,(R (R Z5552 u38 38) u106 106),Z1394,Z1394⟩,⟨Z2319,(R Z6836 u94 94),Z2319,Z2319⟩,(R u63 Z3235 63)⟩,⟨⟨(R u79 Z557 79),(R Z4842 u106 106),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1630 u24 24),(R Z5722 u38 38),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2549 49),Z7136,(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3463⟩,⟨⟨(R u79 Z754 79),(R Z5002 u76 76),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1837,(R (R Z5821 u106 106) u124 124),Z1837,Z1837⟩,⟨(R u86 Z2789 86),(R (R Z7280 u18 18) u82 82),(R u86 Z2789 86),(R u86 Z2789 86)⟩,Z3697⟩⟩,⟨⟨⟨Z174,(R Z4110 u76 76),Z174,Z174⟩,⟨Z1262,(R Z5175 u106 106),Z1262,Z1262⟩,⟨(R u44 Z2139 44),Z6695,(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨(R u127 Z3063 127),(R Z7829 u104 104),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u88 Z385 88),Z4646,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨(R u20 Z1411 20),Z5572,(R u20 Z1411 20),(R u20 Z1411 20)⟩,⟨(R (R Z2372 u38 38) u48 48),Z6891,(R (R Z2372 u38 38) u48 48),(R (R Z2372 u38 38) u48 48)⟩,(R u127 (R Z3263 u111 111) 127)⟩,⟨⟨(R u79 Z647 79),(R Z4875 u38 38),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1735 u38 38),(R Z5750 u124 124),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u113 Z2634 113),(R (R Z7186 u18 18) u82 82),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3559⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z5021 u38 38) u76 76),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1896 u38 38),(R (R Z5852 u106 106) u124 124),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u127 Z2840 127),Z7424,(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3832,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R u20 Z995 20) u24 24),(R (R Z5054 u76 76) u124 124),(R (R u20 Z995 20) u24 24),(R (R u20 Z995 20) u24 24)⟩,⟨Z1967,Z6087,Z1967,Z1967⟩,⟨(R u88 Z2900 88),Z7643,(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4394 u106 106),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1304,(R Z5489 u106 106),Z1304,Z1304⟩,⟨(R u44 Z2193 44),(R (R Z6752 u18 18) u82 82),(R u44 Z2193 44),(R u44 Z2193 44)⟩,(R u127 Z3166 127)⟩,⟨⟨Z459,(R (R Z4742 u38 38) u76 76),Z459,Z459⟩,⟨(R Z1495 u94 94),Z5653,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u112 (R (R (R Z2505 u104 104) u108 108) u111 111) 112),(R Z6982 u94 94),(R u112 (R (R (R Z2505 u104 104) u108 108) u111 111) 112),(R u112 (R (R (R Z2505 u104 104) u108 108) u111 111) 112)⟩,Z3327⟩,⟨⟨Z702,(R (R Z4919 u76 76) u124 124),Z702,Z702⟩,⟨Z1799,Z5780,Z1799,Z1799⟩,⟨(R (R Z2699 u84 84) u124 124),(R (R Z7236 u18 18) u82 82),(R (R Z2699 u84 84) u124 124),(R (R Z2699 u84 84) u124 124)⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3880,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R u86 (R Z1127 u82 82) 86) u94 94),(R Z5131 u106 106),(R (R u86 (R Z1127 u82 82) 86) u94 94),(R (R u86 (R Z1127 u82 82) 86) u94 94)⟩,⟨Z2022,(R (R Z6219 u18 18) u82 82),Z2022,Z2022⟩,⟨(R u113 Z2958 113),Z7677,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u86 Z287 86),Z4494,(R u86 Z287 86),(R u86 Z287 86)⟩,⟨Z1370,(R Z5535 u106 106),Z1370,Z1370⟩,⟨(R u44 Z2256 44),Z6815,(R u44 Z2256 44),(R u44 Z2256 44)⟩,Z3211⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R Z4806 u106 106),(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5705 u124 124),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2534 113),(R Z7111 u104 104),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3417⟩,⟨⟨(R u15 Z734 15),(R Z4976 u76 76),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1825,(R Z5802 u38 38),Z1825,Z1825⟩,⟨Z2753,(R (R Z7256 u18 18) u82 82),Z2753,Z2753⟩,Z3666⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4046,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u88 (R u86 Z1210 86) 88),Z5156,(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨Z2107,Z6563,Z2107,Z2107⟩,⟨(R Z3013 u124 124),(R Z7731 u94 94),(R Z3013 u124 124),(R Z3013 u124 124)⟩⟩,⟨⟨(R u79 Z343 79),Z4578,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u20 Z1399 20),(R Z5558 u38 38),(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨Z2330,(R Z6849 u104 104),Z2330,Z2330⟩,(R u63 Z3242 63)⟩,⟨⟨(R u44 Z578 44),(R Z4852 u106 106),(R u44 Z578 44),(R u44 Z578 44)⟩,⟨(R Z1655 u94 94),Z5726,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u113 Z2572 113),Z7162,(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3510⟩,⟨⟨(R u15 Z760 15),(R Z5006 u76 76),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1854,Z5829,Z1854,Z1854⟩,⟨(R u86 Z2795 86),(R (R Z7290 u18 18) u82 82),(R u86 Z2795 86),(R u86 Z2795 86)⟩,Z3706⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z4134,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1274,(R Z5190 u124 124),Z1274,Z1274⟩,⟨Z2143,Z6715,Z2143,Z2143⟩,⟨(R u44 Z3087 44),Z7841,(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨(R Z401 u104 104),(R (R Z4666 u106 106) u124 124),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1421,(R Z5584 u124 124),Z1421,Z1421⟩,⟨(R u112 Z2378 112),(R (R Z6905 u18 18) u82 82),(R u112 Z2378 112),(R u112 Z2378 112)⟩,(R u63 Z3268 63)⟩,⟨⟨(R u79 Z658 79),(R Z4886 u106 106),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1751,(R (R Z5754 u38 38) u106 106),Z1751,Z1751⟩,⟨Z2647,(R (R Z7194 u18 18) u82 82),Z2647,Z2647⟩,Z3575⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z5026 u38 38) u76 76),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1901,(R Z5862 u124 124),Z1901,Z1901⟩,⟨(R u127 Z2849 127),Z7432,(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3774⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3813,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z964 u84 84),(R Z5031 u76 76),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1917,Z5967,Z1917,Z1917⟩,⟨Z2862,(R (R Z7581 u94 94) u104 104),Z2862,Z2862⟩⟩,⟨⟨(R u1 Z199 1),Z4158,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1286,Z5443,Z1286,Z1286⟩,⟨(R u44 Z2148 44),Z6728,(R u44 Z2148 44),(R u44 Z2148 44)⟩,(R u63 Z3127 63)⟩,⟨⟨(R u1 Z426 1),Z4698,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u124 124),(R Z5596 u124 124),(R (R (R Z1446 u76 76) u84 84) u124 124),(R (R (R Z1446 u76 76) u84 84) u124 124)⟩,⟨(R u112 Z2389 112),(R (R Z6914 u18 18) u82 82),(R u112 Z2389 112),(R u112 Z2389 112)⟩,(R u127 (R u112 Z3293 112) 127)⟩,⟨⟨Z676,Z4897,Z676,Z676⟩,⟨Z1761,(R Z5760 u38 38),Z1761,Z1761⟩,⟨(R u20 Z2665 20),(R (R (R Z7220 u18 18) u82 82) u104 104),(R u20 Z2665 20),(R u20 Z2665 20)⟩,Z3595⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3849,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1048 u22 22),Z5104,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R Z1973 u104 104),Z6155,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u49 Z2921 49),Z7650,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z4426,(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨Z1330,(R Z5508 u124 124),Z1330,Z1330⟩,⟨(R (R Z2236 u108 108) u111 111),(R (R (R Z6757 u18 18) u82 82) u104 104),(R (R Z2236 u108 108) u111 111),(R (R Z2236 u108 108) u111 111)⟩,Z3194⟩,⟨⟨Z478,(R (R Z4749 u76 76) u124 124),Z478,Z478⟩,⟨Z1503,Z5662,Z1503,Z1503⟩,⟨(R u49 Z2518 49),(R (R (R Z7042 u18 18) u82 82) u94 94),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3376⟩,⟨⟨Z712,(R (R Z4959 u76 76) u106 106),Z712,Z712⟩,⟨Z1813,(R (R Z5789 u38 38) u106 106),Z1813,Z1813⟩,⟨(R u49 Z2719 49),(R (R (R (R Z7241 u18 18) u82 82) u94 94) u104 104),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3637⟩⟩,⟨⟨⟨(R Z87 u82 82),(R Z3974 u76 76),(R Z87 u82 82),(R Z87 u82 82)⟩,⟨(R Z1153 u24 24),(R Z5139 u38 38),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2036,Z6302,Z2036,Z2036⟩,⟨Z2978,(R Z7691 u94 94),Z2978,Z2978⟩⟩,⟨⟨(R u86 Z293 86),Z4522,(R u86 Z293 86),(R u86 Z293 86)⟩,⟨Z1381,(R Z5542 u38 38),Z1381,Z1381⟩,⟨(R (R u44 Z2264 44) u48 48),(R Z6822 u104 104),(R (R u44 Z2264 44) u48 48),(R (R u44 Z2264 44) u48 48)⟩,(R Z3225 u94 94)⟩,⟨⟨(R u15 Z518 15),Z4818,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5712,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2540 113),Z7117,(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3451⟩,⟨⟨(R u79 Z744 79),(R (R Z4982 u38 38) u76 76),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1830,(R (R Z5809 u38 38) u124 124),Z1830,Z1830⟩,⟨(R (R Z2777 u22 22) u38 38),(R (R Z7269 u18 18) u82 82),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,Z3686⟩⟩,⟨⟨⟨(R u20 Z147 20),(R Z4074 u76 76),(R u20 Z147 20),(R u20 Z147 20)⟩,⟨(R u88 (R u86 Z1223 86) 88),(R (R Z5163 u38 38) u124 124),(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨(R Z2130 u106 106),Z6595,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z3018,(R Z7753 u104 104),Z3018,Z3018⟩⟩,⟨⟨Z366,(R Z4602 u38 38),Z366,Z366⟩,⟨Z1404,(R Z5564 u124 124),Z1404,Z1404⟩,⟨Z2348,(R Z6867 u104 104),Z2348,Z2348⟩,(R u127 Z3252 127)⟩,⟨⟨Z618,(R Z4866 u124 124),Z618,Z618⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5735 u106 106),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2610 49),(R (R Z7176 u18 18) u82 82),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3536⟩,⟨⟨(R u79 Z786 79),(R Z5013 u76 76),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z1868 u108 108),(R Z5840 u106 106),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2800,Z7329,Z2800,Z2800⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3823,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z969,(R (R Z5039 u76 76) u106 106),Z969,Z969⟩,⟨Z1922,Z6019,Z1922,Z1922⟩,⟨(R Z2883 u24 24),(R Z7635 u94 94),(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨(R u1 Z213 1),(R Z4182 u124 124),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1291,(R Z5457 u106 106),Z1291,Z1291⟩,⟨(R u44 Z2152 44),(R Z6741 u104 104),(R u44 Z2152 44),(R u44 Z2152 44)⟩,(R u127 Z3152 127)⟩,⟨⟨(R u65 Z441 65),(R Z4733 u76 76),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1470,(R Z5610 u106 106),Z1470,Z1470⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6929,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,(R u127 (R u112 Z3300 112) 127)⟩,⟨⟨Z690,(R Z4909 u76 76),Z690,Z690⟩,⟨Z1786,Z5767,Z1786,Z1786⟩,⟨Z2679,(R (R Z7228 u18 18) u82 82),Z2679,Z2679⟩,Z3604⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3864,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u86 Z1057 86),(R Z5108 u106 106),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z1978,(R (R Z6186 u18 18) u82 82),Z1978,Z1978⟩,⟨(R u113 Z2943 113),Z7658,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u86 Z276 86),Z4458,(R u86 Z276 86),(R u86 Z276 86)⟩,⟨(R Z1338 u82 82),Z5522,(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨(R Z2241 u111 111),(R (R Z6762 u18 18) u82 82),(R Z2241 u111 111),(R Z2241 u111 111)⟩,Z3199⟩,⟨⟨Z483,Z4757,Z483,Z483⟩,⟨Z1510,(R Z5677 u38 38),Z1510,Z1510⟩,⟨(R u113 Z2527 113),(R (R Z7049 u18 18) u82 82),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3393⟩,⟨⟨(R Z721 u94 94),(R Z4968 u76 76),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨Z1818,(R (R Z5794 u38 38) u124 124),Z1818,Z1818⟩,⟨(R u113 Z2733 113),(R (R (R Z7246 u18 18) u82 82) u94 94),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3644⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4002,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u88 Z1159 88),(R Z5146 u124 124),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R (R Z2051 u38 38) u48 48),(R Z6495 u94 94),(R (R Z2051 u38 38) u48 48),(R (R Z2051 u38 38) u48 48)⟩,⟨Z2988,(R (R Z7698 u94 94) u104 104),Z2988,Z2988⟩⟩,⟨⟨(R u15 Z309 15),(R Z4545 u124 124),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1390,Z5548,Z1390,Z1390⟩,⟨Z2300,(R Z6831 u94 94),Z2300,Z2300⟩,(R Z3229 u94 94)⟩,⟨⟨(R u79 Z551 79),Z4825,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1627 u24 24),(R Z5717 u38 38),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2544 49),Z7131,(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3458⟩,⟨⟨(R u79 Z749 79),(R (R Z4995 u76 76) u106 106),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1834,(R Z5817 u106 106),Z1834,Z1834⟩,⟨(R u86 Z2783 86),(R (R (R Z7276 u18 18) u82 82) u104 104),(R u86 Z2783 86),(R u86 Z2783 86)⟩,Z3692⟩⟩,⟨⟨⟨(R u20 Z160 20),(R (R Z4096 u76 76) u106 106),(R u20 Z160 20),(R u20 Z160 20)⟩,⟨Z1256,Z5167,Z1256,Z1256⟩,⟨Z2135,Z6663,Z2135,Z2135⟩,⟨(R u127 Z3057 127),Z7765,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R Z378 u24 24),(R Z4622 u106 106),(R Z378 u24 24),(R Z378 u24 24)⟩,⟨(R u20 Z1408 20),(R Z5569 u106 106),(R u20 Z1408 20),(R u20 Z1408 20)⟩,⟨Z2367,Z6881,Z2367,Z2367⟩,(R u127 Z3257 127)⟩,⟨⟨(R u15 Z634 15),(R Z4871 u38 38),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1712,(R Z5741 u124 124),Z1712,Z1712⟩,⟨(R u113 Z2624 113),(R (R (R Z7181 u18 18) u82 82) u104 104),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3543⟩,⟨⟨(R u112 (R u79 Z794 79) 112),(R Z5018 u76 76),(R u112 (R u79 Z794 79) 112),(R u112 (R u79 Z794 79) 112)⟩,⟨(R Z1892 u38 38),(R Z5846 u106 106),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u63 Z2826 63),(R Z7345 u94 94),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3741⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3829,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u20 Z990 20),(R (R Z5045 u76 76) u124 124),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1957,Z6054,Z1957,Z1957⟩,⟨(R u88 Z2889 88),(R Z7640 u94 94),(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4362 u124 124),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1298,(R (R Z5474 u38 38) u106 106),Z1298,Z1298⟩,⟨Z2156,(R (R Z6748 u18 18) u82 82),Z2156,Z2156⟩,(R u127 Z3163 127)⟩,⟨⟨(R u65 Z450 65),(R Z4739 u76 76),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1492,(R Z5637 u106 106),Z1492,Z1492⟩,⟨(R u112 (R (R (R Z2501 u104 104) u108 108) u111 111) 112),(R Z6975 u104 104),(R u112 (R (R (R Z2501 u104 104) u108 108) u111 111) 112),(R u112 (R (R (R Z2501 u104 104) u108 108) u111 111) 112)⟩,Z3324⟩,⟨⟨Z695,(R Z4913 u76 76),Z695,Z695⟩,⟨Z1796,(R (R Z5772 u106 106) u124 124),Z1796,Z1796⟩,⟨(R Z2696 u84 84),(R (R Z7232 u18 18) u82 82),(R Z2696 u84 84),(R Z2696 u84 84)⟩,Z3616⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3874,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u88 (R u86 Z1105 86) 88),Z5114,(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨Z2015,(R (R Z6203 u18 18) u82 82),Z2015,Z2015⟩,⟨(R u113 Z2953 113),(R Z7671 u104 104),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z284,(R Z4478 u38 38),Z284,Z284⟩,⟨Z1364,Z5532,Z1364,Z1364⟩,⟨(R u44 Z2250 44),Z6776,(R u44 Z2250 44),(R u44 Z2250 44)⟩,Z3203⟩,⟨⟨Z502,(R Z4766 u124 124),Z502,Z502⟩,⟨Z1519,(R (R Z5691 u106 106) u124 124),Z1519,Z1519⟩,⟨(R u113 Z2531 113),(R Z7096 u94 94),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3399⟩,⟨⟨(R u15 Z728 15),(R (R Z4972 u76 76) u106 106),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1822,(R (R Z5799 u38 38) u106 106),Z1822,Z1822⟩,⟨(R u113 Z2744 113),(R (R Z7251 u18 18) u82 82),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4022 u106 106),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1167,(R Z5150 u106 106),Z1167,Z1167⟩,⟨Z2083,Z6547,Z2083,Z2083⟩,⟨Z2998,(R (R Z7717 u94 94) u104 104),Z2998,Z2998⟩⟩,⟨⟨(R u79 Z335 79),(R Z4554 u38 38),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1395,(R Z5553 u38 38),Z1395,Z1395⟩,⟨Z2326,Z6839,Z2326,Z2326⟩,(R u63 Z3237 63)⟩,⟨⟨(R Z562 u76 76),(R Z4847 u124 124),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R Z1631 u24 24),(R (R Z5723 u38 38) u124 124),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2568 113),Z7159,(R u113 Z2568 113),(R u113 Z2568 113)⟩,Z3464⟩,⟨⟨(R (R u79 Z757 79) u111 111),(R (R Z5003 u38 38) u76 76),(R (R u79 Z757 79) u111 111),(R (R u79 Z757 79) u111 111)⟩,⟨(R u44 Z1838 44),(R Z5822 u106 106),(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R u86 Z2792 86),(R (R Z7282 u18 18) u82 82),(R u86 Z2792 86),(R u86 Z2792 86)⟩,Z3701⟩⟩,⟨⟨⟨Z180,(R (R Z4114 u76 76) u124 124),Z180,Z180⟩,⟨Z1264,(R (R Z5176 u106 106) u124 124),Z1264,Z1264⟩,⟨(R u44 Z2140 44),Z6703,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R u44 Z3074 44),(R Z7831 u104 104),(R u44 Z3074 44),(R u44 Z3074 44)⟩⟩,⟨⟨(R u88 Z391 88),(R Z4652 u106 106),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨(R u20 Z1412 20),Z5576,(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨(R (R Z2374 u38 38) u48 48),(R (R Z6901 u18 18) u82 82),(R (R Z2374 u38 38) u48 48),(R (R Z2374 u38 38) u48 48)⟩,Z3264⟩,⟨⟨(R u79 Z648 79),(R Z4876 u106 106),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1736,Z5751,Z1736,Z1736⟩,⟨(R u113 Z2635 113),(R (R Z7187 u18 18) u82 82),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3560⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R (R Z5022 u38 38) u76 76) u106 106),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1897,Z5854,Z1897,Z1897⟩,⟨(R u127 Z2841 127),Z7426,(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3842,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R u20 (R Z996 u18 18) 20) u24 24),(R Z5055 u76 76),(R (R u20 (R Z996 u18 18) 20) u24 24),(R (R u20 (R Z996 u18 18) 20) u24 24)⟩,⟨Z1968,Z6095,Z1968,Z1968⟩,⟨(R u88 Z2903 88),(R Z7645 u104 104),(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨Z244,Z4398,Z244,Z244⟩,⟨Z1307,(R Z5491 u106 106),Z1307,Z1307⟩,⟨Z2205,(R (R (R Z6753 u18 18) u82 82) u94 94),Z2205,Z2205⟩,Z3175⟩,⟨⟨Z470,(R (R Z4744 u76 76) u106 106),Z470,Z470⟩,⟨(R Z1496 u94 94),Z5655,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u49 Z2510 49),Z6997,(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3359⟩,⟨⟨Z704,(R Z4920 u76 76),Z704,Z704⟩,⟨Z1800,(R Z5781 u124 124),Z1800,Z1800⟩,⟨Z2700,(R (R Z7237 u18 18) u82 82),Z2700,Z2700⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3881,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1129,Z5135,Z1129,Z1129⟩,⟨(R (R Z2024 u104 104) u111 111),(R (R Z6223 u18 18) u82 82),(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,⟨Z2961,Z7683,Z2961,Z2961⟩⟩,⟨⟨Z288,Z4502,Z288,Z288⟩,⟨Z1371,Z5536,Z1371,Z1371⟩,⟨(R u44 Z2257 44),Z6817,(R u44 Z2257 44),(R u44 Z2257 44)⟩,Z3214⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R Z4811 u124 124),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5706,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2535 113),Z7112,(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3418⟩,⟨⟨(R u15 Z735 15),(R (R Z4977 u76 76) u124 124),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u44 Z1826 44),(R Z5804 u38 38),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨Z2755,(R (R (R Z7258 u18 18) u82 82) u104 104),Z2755,Z2755⟩,Z3668⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4050 u76 76),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u88 (R u86 Z1211 86) 88),(R Z5157 u38 38),(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨Z2108,Z6571,Z2108,Z2108⟩,⟨(R (R Z3014 u106 106) u124 124),(R Z7734 u104 104),(R (R Z3014 u106 106) u124 124),(R (R Z3014 u106 106) u124 124)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4590 u38 38),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1400,(R Z5559 u106 106),Z1400,Z1400⟩,⟨Z2339,Z6853,Z2339,Z2339⟩,(R u63 Z3247 63)⟩,⟨⟨(R u44 Z580 44),(R Z4857 u124 124),(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5727,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2573 113),Z7169,(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3517⟩,⟨⟨(R u15 Z761 15),(R Z5009 u76 76),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1860,(R Z5830 u124 124),Z1860,Z1860⟩,⟨Z2796,(R (R Z7291 u18 18) u82 82),Z2796,Z2796⟩,Z3725⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),Z4138,(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1280,Z5191,Z1280,Z1280⟩,⟨Z2144,Z6719,Z2144,Z2144⟩,(R u44 Z3091 44)⟩,⟨⟨Z406,(R (R Z4668 u106 106) u124 124),Z406,Z406⟩,⟨(R (R Z1442 u84 84) u124 124),Z5585,(R (R Z1442 u84 84) u124 124),(R (R Z1442 u84 84) u124 124)⟩,⟨Z2382,(R (R (R Z6906 u18 18) u82 82) u94 94),Z2382,Z2382⟩,(R u63 Z3269 63)⟩,⟨⟨(R u79 Z659 79),(R (R Z4887 u106 106) u124 124),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1754,(R Z5755 u38 38),Z1754,Z1754⟩,⟨(R u20 Z2654 20),(R (R (R Z7195 u18 18) u82 82) u104 104),(R u20 Z2654 20),(R u20 Z2654 20)⟩,Z3578⟩,⟨⟨Z917,(R (R (R Z5027 u38 38) u76 76) u124 124),Z917,Z917⟩,⟨Z1905,(R Z5866 u124 124),Z1905,Z1905⟩,⟨(R u127 Z2850 127),(R Z7567 u94 94),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3793⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3814,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z965 u84 84),(R (R Z5034 u76 76) u124 124),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z1918,Z5991,Z1918,Z1918⟩,⟨Z2871,(R Z7587 u94 94),Z2871,Z2871⟩⟩,⟨⟨(R u1 Z200 1),(R Z4162 u106 106),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1287,(R Z5447 u106 106),Z1287,Z1287⟩,⟨(R u44 Z2149 44),(R (R Z6731 u18 18) u82 82),(R u44 Z2149 44),(R u44 Z2149 44)⟩,(R u63 Z3128 63)⟩,⟨⟨(R u65 Z434 65),Z4706,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1447,(R Z5599 u38 38),Z1447,Z1447⟩,⟨(R u112 Z2390 112),(R (R Z6915 u18 18) u82 82),(R u112 Z2390 112),(R u112 Z2390 112)⟩,(R u127 Z3294 127)⟩,⟨⟨Z679,(R Z4901 u124 124),Z679,Z679⟩,⟨(R Z1762 u106 106),(R Z5761 u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u20 Z2666 20),(R (R Z7224 u18 18) u82 82),(R u20 Z2666 20),(R u20 Z2666 20)⟩,Z3596⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3854,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u86 Z1051 86),Z5105,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R Z1974 u104 104),Z6159,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u49 Z2930 49),Z7651,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),(R Z4434 u38 38),(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨(R (R Z1335 u82 82) u94 94),Z5510,(R (R Z1335 u82 82) u94 94),(R (R Z1335 u82 82) u94 94)⟩,⟨(R (R Z2237 u108 108) u111 111),(R (R Z6758 u18 18) u82 82),(R (R Z2237 u108 108) u111 111),(R (R Z2237 u108 108) u111 111)⟩,Z3195⟩,⟨⟨Z480,(R Z4750 u76 76),Z480,Z480⟩,⟨Z1504,(R Z5663 u38 38),Z1504,Z1504⟩,⟨(R u49 Z2524 49),(R (R Z7043 u18 18) u82 82),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3378⟩,⟨⟨Z715,(R (R Z4964 u76 76) u124 124),Z715,Z715⟩,⟨Z1814,(R Z5790 u38 38),Z1814,Z1814⟩,⟨(R u113 Z2727 113),(R (R (R Z7242 u18 18) u82 82) u94 94),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3639⟩⟩,⟨⟨⟨Z88,Z3978,Z88,Z88⟩,⟨(R Z1154 u24 24),Z5140,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2037,Z6343,Z2037,Z2037⟩,⟨Z2981,(R Z7693 u94 94),Z2981,Z2981⟩⟩,⟨⟨Z295,(R Z4526 u106 106),Z295,Z295⟩,⟨Z1382,Z5543,Z1382,Z1382⟩,⟨(R u44 Z2266 44),Z6826,(R u44 Z2266 44),(R u44 Z2266 44)⟩,(R Z3226 u94 94)⟩,⟨⟨(R u15 Z519 15),(R Z4819 u106 106),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5714,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2541,(R Z7118 u94 94),Z2541,Z2541⟩,Z3452⟩,⟨⟨(R u79 Z745 79),(R (R Z4989 u76 76) u124 124),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1831,(R (R Z5814 u38 38) u124 124),Z1831,Z1831⟩,⟨(R (R Z2778 u22 22) u38 38),(R (R (R Z7272 u18 18) u82 82) u104 104),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,Z3689⟩⟩,⟨⟨⟨(R u20 Z149 20),(R Z4078 u76 76),(R u20 Z149 20),(R u20 Z149 20)⟩,⟨(R u88 (R u86 Z1224 86) 88),(R Z5164 u38 38),(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨(R Z2131 u106 106),Z6615,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u63 Z3024 63),Z7755,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R Z374 u24 24),(R Z4610 u38 38),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨(R u20 Z1405 20),Z5565,(R u20 Z1405 20),(R u20 Z1405 20)⟩,⟨Z2354,(R Z6868 u104 104),Z2354,Z2354⟩,(R u127 Z3253 127)⟩,⟨⟨(R u15 Z619 15),(R Z4868 u38 38),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5736 u106 106) u124 124),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2621 113),(R (R (R Z7177 u18 18) u82 82) u94 94),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3539⟩,⟨⟨(R u79 Z787 79),(R (R Z5014 u76 76) u106 106),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R (R Z1869 u104 104) u108 108),(R (R Z5841 u106 106) u124 124),(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨Z2806,Z7333,Z2806,Z2806⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3826,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u20 Z978 20),(R (R (R Z5040 u76 76) u106 106) u124 124),(R u20 Z978 20),(R u20 Z978 20)⟩,⟨Z1923,Z6023,Z1923,Z1923⟩,⟨(R Z2884 u24 24),(R (R Z7636 u94 94) u104 104),(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨(R u65 Z221 65),Z4186,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1292,(R Z5462 u124 124),Z1292,Z1292⟩,⟨Z2153,Z6744,Z2153,Z2153⟩,(R u127 Z3153 127)⟩,⟨⟨(R u65 Z446 65),(R Z4736 u76 76),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1471,(R (R Z5618 u38 38) u106 106),Z1471,Z1471⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6971 u94 94),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3317⟩,⟨⟨Z691,(R Z4910 u76 76),Z691,Z691⟩,⟨Z1787,(R Z5768 u106 106),Z1787,Z1787⟩,⟨Z2685,(R (R Z7229 u18 18) u82 82),Z2685,Z2685⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3866,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u86 Z1058 86),Z5109,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2001,(R (R (R Z6191 u18 18) u82 82) u94 94),Z2001,Z2001⟩,⟨(R u113 Z2946 113),Z7665,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z277,(R Z4462 u124 124),Z277,Z277⟩,⟨(R (R Z1339 u82 82) u94 94),(R Z5523 u38 38),(R (R Z1339 u82 82) u94 94),(R (R Z1339 u82 82) u94 94)⟩,⟨(R u44 Z2244 44),(R (R Z6763 u18 18) u82 82),(R u44 Z2244 44),(R u44 Z2244 44)⟩,Z3200⟩,⟨⟨Z484,Z4758,Z484,Z484⟩,⟨Z1512,(R (R Z5678 u38 38) u124 124),Z1512,Z1512⟩,⟨(R u113 Z2528 113),(R (R Z7050 u18 18) u82 82),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3394⟩,⟨⟨(R Z722 u94 94),(R Z4969 u76 76),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨Z1819,(R Z5795 u38 38),Z1819,Z1819⟩,⟨(R u113 Z2738 113),(R (R (R Z7247 u18 18) u82 82) u94 94),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4006,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u88 Z1161 88),Z5147,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R (R Z2052 u38 38) u48 48),(R Z6523 u94 94),(R (R Z2052 u38 38) u48 48),(R (R Z2052 u38 38) u48 48)⟩,⟨Z2989,(R Z7708 u94 94),Z2989,Z2989⟩⟩,⟨⟨(R u15 Z320 15),(R Z4546 u124 124),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1392,Z5550,Z1392,Z1392⟩,⟨Z2317,(R (R Z6832 u94 94) u104 104),Z2317,Z2317⟩,(R u63 Z3232 63)⟩,⟨⟨(R u79 Z555 79),(R Z4836 u124 124),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R Z1628 u24 24),(R (R Z5718 u38 38) u106 106),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2546 49),Z7133,(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3460⟩,⟨⟨(R u79 Z751 79),(R (R Z5000 u76 76) u124 124),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u44 Z1835 44),(R Z5818 u106 106),(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨Z2787,(R (R (R Z7277 u18 18) u82 82) u104 104),Z2787,Z2787⟩,Z3694⟩⟩,⟨⟨⟨(R u20 Z161 20),(R Z4098 u76 76),(R u20 Z161 20),(R u20 Z161 20)⟩,⟨Z1259,(R Z5170 u124 124),Z1259,Z1259⟩,⟨(R u44 Z2137 44),Z6667,(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨(R u127 Z3061 127),(R Z7779 u104 104),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R Z379 u24 24),Z4638,(R Z379 u24 24),(R Z379 u24 24)⟩,⟨(R u20 Z1409 20),(R (R Z5570 u106 106) u124 124),(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨(R (R Z2369 u38 38) u48 48),Z6882,(R (R Z2369 u38 38) u48 48),(R (R Z2369 u38 38) u48 48)⟩,(R u127 Z3259 127)⟩,⟨⟨(R u79 Z645 79),(R Z4873 u38 38),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1733 u38 38),Z5742,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u113 Z2632 113),(R (R Z7184 u18 18) u82 82),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3553⟩,⟨⟨Z811,(R (R Z5019 u76 76) u124 124),Z811,Z811⟩,⟨(R Z1893 u38 38),(R (R Z5850 u106 106) u124 124),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u127 Z2834 127),Z7396,(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3745⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3830,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R u20 (R Z992 u18 18) 20) u24 24),(R Z5046 u76 76),(R (R u20 (R Z992 u18 18) 20) u24 24),(R (R u20 (R Z992 u18 18) 20) u24 24)⟩,⟨Z1958,Z6063,Z1958,Z1958⟩,⟨(R u88 Z2892 88),(R Z7641 u94 94),(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u65 Z237 65),Z4374,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1300,(R Z5481 u106 106),Z1300,Z1300⟩,⟨Z2189,(R (R Z6749 u18 18) u82 82),Z2189,Z2189⟩,(R u127 Z3164 127)⟩,⟨⟨(R u65 Z452 65),(R Z4740 u76 76),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1493,(R Z5650 u124 124),Z1493,Z1493⟩,⟨(R u112 (R (R (R Z2502 u104 104) u108 108) u111 111) 112),Z6979,(R u112 (R (R (R Z2502 u104 104) u108 108) u111 111) 112),(R u112 (R (R (R Z2502 u104 104) u108 108) u111 111) 112)⟩,Z3325⟩,⟨⟨Z696,(R (R Z4914 u76 76) u106 106),Z696,Z696⟩,⟨Z1797,(R Z5773 u106 106),Z1797,Z1797⟩,⟨(R (R Z2697 u84 84) u124 124),(R (R Z7234 u18 18) u82 82),(R (R Z2697 u84 84) u124 124),(R (R Z2697 u84 84) u124 124)⟩,Z3617⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3875,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u88 (R u86 Z1106 86) 88),Z5127,(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨Z2016,(R (R (R Z6207 u18 18) u82 82) u104 104),Z2016,Z2016⟩,⟨(R u113 Z2955 113),(R Z7672 u104 104),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u86 Z285 86),(R Z4486 u106 106),(R u86 Z285 86),(R u86 Z285 86)⟩,⟨Z1366,(R Z5533 u38 38),Z1366,Z1366⟩,⟨(R u44 Z2251 44),Z6790,(R u44 Z2251 44),(R u44 Z2251 44)⟩,Z3208⟩,⟨⟨(R Z506 u76 76),Z4767,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R Z1522 u22 22),(R Z5692 u106 106),(R Z1522 u22 22),(R Z1522 u22 22)⟩,⟨(R u113 Z2532 113),(R Z7107 u94 94),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3412⟩,⟨⟨(R u15 Z730 15),(R Z4973 u76 76),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u44 Z1823 44),(R (R (R Z5800 u38 38) u106 106) u124 124),(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u113 Z2745 113),(R (R Z7254 u18 18) u82 82),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3663⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4038,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1168,Z5154,Z1168,Z1168⟩,⟨Z2084,Z6555,Z2084,Z2084⟩,⟨Z3009,(R Z7722 u94 94),Z3009,Z3009⟩⟩,⟨⟨(R u79 Z340 79),Z4558,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1397,(R Z5556 u38 38),Z1397,Z1397⟩,⟨Z2327,(R Z6841 u104 104),Z2327,Z2327⟩,(R u63 Z3239 63)⟩,⟨⟨(R u44 Z569 44),Z4848,(R u44 Z569 44),(R u44 Z569 44)⟩,⟨(R u88 Z1649 88),(R Z5724 u38 38),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u113 Z2569 113),Z7160,(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3465⟩,⟨⟨Z758,(R Z5004 u76 76),Z758,Z758⟩,⟨Z1847,(R Z5826 u124 124),Z1847,Z1847⟩,⟨Z2793,(R (R Z7287 u18 18) u82 82),Z2793,Z2793⟩,Z3703⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z4116 u76 76) u124 124),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1265,(R Z5177 u106 106),Z1265,Z1265⟩,⟨Z2141,Z6713,Z2141,Z2141⟩,⟨(R u44 Z3085 44),(R Z7832 u104 104),(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨(R u88 Z393 88),(R Z4654 u106 106),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1413,Z5578,Z1413,Z1413⟩,⟨(R u112 Z2376 112),(R (R Z6902 u18 18) u82 82),(R u112 Z2376 112),(R u112 Z2376 112)⟩,(R u63 Z3265 63)⟩,⟨⟨(R u79 Z656 79),(R Z4883 u106 106),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1737 u38 38),(R Z5752 u124 124),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2636 113),(R (R Z7190 u18 18) u82 82),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3561⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z5023 u38 38) u76 76),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1899,(R Z5855 u124 124),Z1899,Z1899⟩,⟨(R u127 Z2846 127),(R Z7427 u104 104),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3765⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3843,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1023,(R (R Z5056 u76 76) u124 124),Z1023,Z1023⟩,⟨Z1969,(R (R Z6103 u18 18) u82 82),Z1969,Z1969⟩,⟨(R Z2906 u104 104),Z7646,(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨Z247,Z4410,Z247,Z247⟩,⟨Z1317,(R (R Z5492 u106 106) u124 124),Z1317,Z1317⟩,⟨Z2209,(R (R Z6754 u18 18) u82 82),Z2209,Z2209⟩,Z3177⟩,⟨⟨Z471,(R Z4745 u76 76),Z471,Z471⟩,⟨(R Z1497 u94 94),(R Z5656 u106 106),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u49 Z2511 49),(R (R Z7037 u18 18) u82 82),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3372⟩,⟨⟨Z706,(R Z4954 u76 76),Z706,Z706⟩,⟨Z1808,Z5782,Z1808,Z1808⟩,⟨(R u49 Z2701 49),(R (R (R Z7238 u18 18) u82 82) u94 94),(R u49 Z2701 49),(R u49 Z2701 49)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3884,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1141,(R Z5136 u124 124),Z1141,Z1141⟩,⟨(R (R Z2025 u104 104) u111 111),(R (R Z6227 u18 18) u82 82),(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,⟨Z2965,Z7684,Z2965,Z2965⟩⟩,⟨⟨(R u86 Z289 86),(R Z4506 u124 124),(R u86 Z289 86),(R u86 Z289 86)⟩,⟨Z1375,Z5539,Z1375,Z1375⟩,⟨(R u44 Z2258 44),(R Z6818 u94 94),(R u44 Z2258 44),(R u44 Z2258 44)⟩,Z3215⟩,⟨⟨(R Z510 u106 106),Z4815,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5707 u124 124),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2536 113),Z7114,(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3420⟩,⟨⟨(R u15 Z741 15),(R Z4978 u76 76),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u44 Z1827 44),(R (R Z5805 u38 38) u124 124),(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨Z2764,(R (R Z7262 u18 18) u82 82),Z2764,Z2764⟩,Z3680⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4062 u76 76),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u88 (R u86 Z1212 86) 88),(R (R Z5158 u38 38) u106 106),(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨Z2121,Z6579,Z2121,Z2121⟩,⟨(R (R Z3015 u106 106) u124 124),Z7738,(R (R Z3015 u106 106) u124 124),(R (R Z3015 u106 106) u124 124)⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z4594 u38 38) u106 106),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1401,Z5560,Z1401,Z1401⟩,⟨(R Z2344 u111 111),Z6855,(R Z2344 u111 111),(R Z2344 u111 111)⟩,(R u127 Z3248 127)⟩,⟨⟨(R u44 Z581 44),Z4858,(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5730 u124 124),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2575 113),Z7171,(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3521⟩,⟨⟨(R u15 Z763 15),(R (R Z5010 u76 76) u124 124),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R (R Z1865 u104 104) u108 108),Z5831,(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨(R u86 Z2797 86),(R (R Z7292 u18 18) u82 82),(R u86 Z2797 86),(R u86 Z2797 86)⟩,Z3726⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),Z4142,(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨Z1282,(R Z5192 u124 124),Z1282,Z1282⟩,⟨Z2145,(R Z6720 u94 94),Z2145,Z2145⟩,Z3093⟩,⟨⟨(R u1 Z408 1),(R Z4670 u106 106),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R (R Z1443 u76 76) u124 124),(R Z5586 u124 124),(R (R Z1443 u76 76) u124 124),(R (R Z1443 u76 76) u124 124)⟩,⟨Z2383,(R (R Z6907 u18 18) u82 82),Z2383,Z2383⟩,(R u63 Z3271 63)⟩,⟨⟨(R u79 Z660 79),(R Z4888 u106 106),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1757,(R Z5756 u38 38),Z1757,Z1757⟩,⟨(R u20 Z2656 20),(R (R Z7199 u18 18) u82 82),(R u20 Z2656 20),(R u20 Z2656 20)⟩,Z3579⟩,⟨⟨(R u20 Z922 20),(R (R Z5028 u38 38) u76 76),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1906,Z5867,Z1906,Z1906⟩,⟨(R u127 Z2852 127),Z7568,(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3816,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z966 u84 84),(R Z5035 u76 76),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1919,Z5999,Z1919,Z1919⟩,⟨(R Z2881 u24 24),(R Z7633 u94 94),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u1 Z201 1),Z4170,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1288,Z5451,Z1288,Z1288⟩,⟨(R u44 Z2150 44),(R Z6737 u94 94),(R u44 Z2150 44),(R u44 Z2150 44)⟩,(R u63 Z3140 63)⟩,⟨⟨(R u65 Z437 65),Z4726,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1452,(R Z5606 u124 124),Z1452,Z1452⟩,⟨Z2394,(R (R Z6916 u18 18) u82 82),Z2394,Z2394⟩,(R u127 (R u112 Z3298 112) 127)⟩,⟨⟨Z688,(R Z4903 u124 124),Z688,Z688⟩,⟨(R Z1763 u106 106),Z5765,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u20 Z2667 20),(R (R Z7226 u18 18) u82 82),(R u20 Z2667 20),(R u20 Z2667 20)⟩,Z3602⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3860,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u86 Z1052 86),(R Z5106 u38 38),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨(R Z1976 u104 104),Z6163,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u49 Z2932 49),(R Z7653 u104 104),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R Z4442 u106 106),(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨(R (R Z1336 u82 82) u94 94),(R Z5519 u124 124),(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,⟨(R (R Z2238 u108 108) u111 111),(R (R Z6760 u18 18) u82 82),(R (R Z2238 u108 108) u111 111),(R (R Z2238 u108 108) u111 111)⟩,Z3196⟩,⟨⟨Z481,Z4754,Z481,Z481⟩,⟨Z1506,Z5671,Z1506,Z1506⟩,⟨(R u113 Z2525 113),(R (R (R Z7046 u18 18) u82 82) u104 104),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3380⟩,⟨⟨(R Z718 u94 94),(R Z4965 u76 76),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨Z1815,(R Z5791 u38 38),Z1815,Z1815⟩,⟨(R u113 Z2731 113),(R (R (R Z7244 u18 18) u82 82) u94 94),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3641⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3994,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u88 Z1156 88),(R Z5141 u106 106),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2040,(R Z6423 u104 104),Z2040,Z2040⟩,⟨Z2984,(R Z7694 u94 94),Z2984,Z2984⟩⟩,⟨⟨Z300,Z4534,Z300,Z300⟩,⟨Z1388,(R Z5544 u106 106),Z1388,Z1388⟩,⟨(R (R u44 Z2267 44) u48 48),(R Z6829 u94 94),(R (R u44 Z2267 44) u48 48),(R (R u44 Z2267 44) u48 48)⟩,(R Z3227 u94 94)⟩,⟨⟨(R u15 Z530 15),Z4823,(R u15 Z530 15),(R u15 Z530 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5715 u124 124),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2542 49),(R Z7127 u94 94),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3455⟩,⟨⟨(R u79 Z747 79),(R Z4991 u76 76),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u44 Z1832 44),(R Z5815 u38 38),(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R (R Z2779 u22 22) u38 38),(R (R (R Z7274 u18 18) u82 82) u104 104),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,Z3690⟩⟩,⟨⟨⟨(R u20 Z155 20),(R (R Z4086 u38 38) u76 76),(R u20 Z155 20),(R u20 Z155 20)⟩,⟨(R u88 (R Z1233 u84 84) 88),(R Z5165 u106 106),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨(R Z2133 u106 106),Z6619,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u63 Z3025 63),Z7757,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R Z376 u24 24),(R (R Z4614 u38 38) u124 124),(R Z376 u24 24),(R Z376 u24 24)⟩,⟨Z1406,(R Z5566 u106 106),Z1406,Z1406⟩,⟨Z2355,Z6873,Z2355,Z2355⟩,(R u127 Z3254 127)⟩,⟨⟨(R u15 Z621 15),(R (R Z4869 u38 38) u106 106),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5737 u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2622 113),(R (R Z7178 u18 18) u82 82),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3540⟩,⟨⟨(R u112 (R u79 Z788 79) 112),(R Z5015 u76 76),(R u112 (R u79 Z788 79) 112),(R u112 (R u79 Z788 79) 112)⟩,⟨(R (R Z1870 u104 104) u108 108),(R Z5842 u106 106),(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨(R u63 Z2814 63),Z7340,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3737⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3827,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u20 Z979 20),(R (R Z5041 u76 76) u106 106),(R u20 Z979 20),(R u20 Z979 20)⟩,⟨Z1955,(R (R Z6035 u18 18) u82 82),Z1955,Z1955⟩,⟨(R Z2885 u24 24),(R Z7637 u94 94),(R Z2885 u24 24),(R Z2885 u24 24)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4341 u106 106),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1294,(R Z5464 u38 38),Z1294,Z1294⟩,⟨Z2154,Z6745,Z2154,Z2154⟩,(R u127 Z3154 127)⟩,⟨⟨(R u65 Z447 65),(R Z4737 u76 76),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1490,(R (R Z5623 u38 38) u124 124),Z1490,Z1490⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6973,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3318⟩,⟨⟨Z692,(R Z4911 u76 76),Z692,Z692⟩,⟨Z1788,(R Z5769 u106 106),Z1788,Z1788⟩,⟨(R Z2694 u124 124),(R (R Z7230 u18 18) u82 82),(R Z2694 u124 124),(R Z2694 u124 124)⟩,Z3614⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3868,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u86 Z1059 86),Z5112,(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z2002,(R (R Z6195 u18 18) u82 82),Z2002,Z2002⟩,⟨(R u113 Z2947 113),(R Z7667 u104 104),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u86 Z281 86),Z4466,(R u86 Z281 86),(R u86 Z281 86)⟩,⟨(R (R Z1340 u82 82) u94 94),(R Z5530 u124 124),(R (R Z1340 u82 82) u94 94),(R (R Z1340 u82 82) u94 94)⟩,⟨(R u44 Z2245 44),Z6764,(R u44 Z2245 44),(R u44 Z2245 44)⟩,Z3201⟩,⟨⟨Z485,(R Z4761 u106 106),Z485,Z485⟩,⟨Z1513,(R Z5685 u124 124),Z1513,Z1513⟩,⟨(R u113 Z2529 113),(R (R Z7052 u18 18) u82 82),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3395⟩,⟨⟨(R Z723 u94 94),(R (R Z4970 u38 38) u76 76),(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R u44 Z1820 44),(R (R Z5796 u38 38) u106 106),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u113 Z2739 113),(R (R Z7248 u18 18) u82 82),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4010,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u88 Z1162 88),(R Z5148 u38 38),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R Z2053 u38 38),Z6535,(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨Z2990,(R (R Z7714 u94 94) u104 104),Z2990,Z2990⟩⟩,⟨⟨(R u79 Z328 79),(R Z4547 u124 124),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1393,(R Z5551 u38 38),Z1393,Z1393⟩,⟨Z2318,(R Z6835 u94 94),Z2318,Z2318⟩,(R u63 Z3234 63)⟩,⟨⟨(R u79 Z556 79),Z4838,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1629,(R Z5719 u38 38),Z1629,Z1629⟩,⟨(R u49 Z2547 49),Z7135,(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3462⟩,⟨⟨(R u79 Z752 79),(R Z5001 u76 76),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u44 Z1836 44),(R Z5820 u106 106),(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R u86 Z2788 86),(R (R Z7279 u18 18) u82 82),(R u86 Z2788 86),(R u86 Z2788 86)⟩,Z3696⟩⟩,⟨⟨⟨Z163,(R Z4100 u76 76),Z163,Z163⟩,⟨Z1260,(R Z5172 u106 106),Z1260,Z1260⟩,⟨(R u44 Z2138 44),Z6691,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R u127 Z3062 127),(R Z7828 u104 104),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u88 Z382 88),(R Z4642 u124 124),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1410,(R Z5571 u106 106),Z1410,Z1410⟩,⟨(R (R Z2370 u38 38) u48 48),(R (R Z6884 u18 18) u82 82),(R (R Z2370 u38 38) u48 48),(R (R Z2370 u38 38) u48 48)⟩,(R u127 Z3261 127)⟩,⟨⟨(R u79 Z646 79),(R (R Z4874 u38 38) u124 124),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1734 u38 38),(R Z5745 u124 124),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u113 Z2633 113),(R (R Z7185 u18 18) u82 82),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3557⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5020 u76 76),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1894 u38 38),(R Z5851 u106 106),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u127 Z2837 127),(R Z7423 u94 94),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3746⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3831,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R u20 (R Z993 u18 18) 20) u24 24),(R (R Z5049 u76 76) u124 124),(R (R u20 (R Z993 u18 18) 20) u24 24),(R (R u20 (R Z993 u18 18) 20) u24 24)⟩,⟨Z1959,Z6071,Z1959,Z1959⟩,⟨(R u88 Z2898 88),(R Z7642 u94 94),(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨(R u65 Z238 65),Z4378,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1301,(R Z5488 u106 106),Z1301,Z1301⟩,⟨(R u44 Z2191 44),(R (R Z6751 u18 18) u82 82),(R u44 Z2191 44),(R u44 Z2191 44)⟩,(R u127 Z3165 127)⟩,⟨⟨Z455,(R Z4741 u76 76),Z455,Z455⟩,⟨(R Z1494 u94 94),(R Z5652 u124 124),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u112 (R (R Z2504 u104 104) u111 111) 112),Z6981,(R u112 (R (R Z2504 u104 104) u111 111) 112),(R u112 (R (R Z2504 u104 104) u111 111) 112)⟩,Z3326⟩,⟨⟨Z697,(R Z4918 u76 76),Z697,Z697⟩,⟨Z1798,(R Z5777 u124 124),Z1798,Z1798⟩,⟨(R (R Z2698 u84 84) u124 124),(R (R Z7235 u18 18) u82 82),(R (R Z2698 u84 84) u124 124),(R (R Z2698 u84 84) u124 124)⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3879,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u88 (R u86 Z1118 86) 88),Z5128,(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨Z2019,(R (R Z6211 u18 18) u82 82),Z2019,Z2019⟩,⟨(R u113 Z2956 113),Z7674,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z286,Z4490,Z286,Z286⟩,⟨Z1369,Z5534,Z1369,Z1369⟩,⟨(R u44 Z2252 44),Z6812,(R u44 Z2252 44),(R u44 Z2252 44)⟩,Z3209⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z4799,(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨(R Z1525 u22 22),(R Z5700 u124 124),(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R u113 Z2533 113),Z7108,(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3415⟩,⟨⟨(R u15 Z732 15),(R Z4974 u76 76),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1824,(R (R Z5801 u38 38) u106 106),Z1824,Z1824⟩,⟨Z2750,(R (R Z7255 u18 18) u82 82),Z2750,Z2750⟩,Z3665⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4042 u124 124),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1181,(R Z5155 u124 124),Z1181,Z1181⟩,⟨Z2104,Z6559,Z2104,Z2104⟩,⟨(R (R Z3012 u106 106) u124 124),(R Z7729 u94 94),(R (R Z3012 u106 106) u124 124),(R (R Z3012 u106 106) u124 124)⟩⟩,⟨⟨(R u79 Z341 79),Z4570,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1398,(R (R Z5557 u38 38) u124 124),Z1398,Z1398⟩,⟨Z2328,Z6845,Z2328,Z2328⟩,(R u63 Z3241 63)⟩,⟨⟨(R u44 Z574 44),Z4849,(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R u88 Z1650 88),(R Z5725 u106 106),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u113 Z2570 113),Z7161,(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3467⟩,⟨⟨(R u15 Z759 15),(R (R Z5005 u76 76) u106 106),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1848,Z5827,Z1848,Z1848⟩,⟨(R u86 Z2794 86),(R (R Z7289 u18 18) u82 82),(R u86 Z2794 86),(R u86 Z2794 86)⟩,Z3704⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z4118 u76 76),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1268,Z5182,Z1268,Z1268⟩,⟨Z2142,(R (R Z6714 u18 18) u82 82),Z2142,Z2142⟩,⟨Z3086,Z7839,Z3086,Z3086⟩⟩,⟨⟨(R u88 Z396 88),(R Z4662 u106 106),(R u88 Z396 88),(R u88 Z396 88)⟩,⟨(R u20 Z1414 20),(R Z5579 u124 124),(R u20 Z1414 20),(R u20 Z1414 20)⟩,⟨(R u112 Z2377 112),(R (R Z6904 u18 18) u82 82),(R u112 Z2377 112),(R u112 Z2377 112)⟩,(R u63 Z3266 63)⟩,⟨⟨(R u79 Z657 79),(R Z4884 u106 106),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1750,(R Z5753 u38 38),Z1750,Z1750⟩,⟨Z2645,(R (R (R Z7191 u18 18) u82 82) u94 94),Z2645,Z2645⟩,Z3572⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z5024 u38 38) u76 76),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1900,Z5856,Z1900,Z1900⟩,⟨(R u127 Z2847 127),Z7431,(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3773⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3847,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1045 u22 22),(R Z5095 u106 106),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨(R Z1971 u104 104),Z6131,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2912,Z7648,Z2912,Z2912⟩⟩,⟨⟨Z249,Z4418,Z249,Z249⟩,⟨Z1318,(R Z5493 u106 106),Z1318,Z1318⟩,⟨Z2229,(R (R Z6755 u18 18) u82 82),Z2229,Z2229⟩,Z3182⟩,⟨⟨Z472,(R Z4746 u76 76),Z472,Z472⟩,⟨Z1499,Z5660,Z1499,Z1499⟩,⟨(R u49 Z2514 49),(R (R Z7040 u18 18) u82 82),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3373⟩,⟨⟨Z708,(R Z4955 u76 76),Z708,Z708⟩,⟨Z1809,(R Z5786 u124 124),Z1809,Z1809⟩,⟨(R u49 Z2706 49),(R (R (R Z7239 u18 18) u82 82) u94 94),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3885,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1142,Z5137,Z1142,Z1142⟩,⟨(R (R Z2027 u104 104) u111 111),(R (R Z6231 u18 18) u82 82),(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,⟨Z2971,Z7685,Z2971,Z2971⟩⟩,⟨⟨(R u86 Z290 86),Z4510,(R u86 Z290 86),(R u86 Z290 86)⟩,⟨Z1376,(R Z5540 u124 124),Z1376,Z1376⟩,⟨(R u44 Z2262 44),Z6819,(R u44 Z2262 44),(R u44 Z2262 44)⟩,Z3217⟩,⟨⟨(R (R Z511 u76 76) u106 106),Z4816,(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5708 u38 38),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2537 113),Z7115,(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3434⟩,⟨⟨(R u79 Z742 79),(R Z4979 u76 76),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1828,(R Z5806 u38 38),Z1828,Z1828⟩,⟨(R Z2775 u22 22),(R (R Z7264 u18 18) u82 82),(R Z2775 u22 22),(R Z2775 u22 22)⟩,Z3682⟩⟩,⟨⟨⟨Z139,(R Z4066 u76 76),Z139,Z139⟩,⟨(R u88 Z1217 88),(R Z5159 u38 38),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨Z2122,Z6587,Z2122,Z2122⟩,⟨(R Z3016 u106 106),(R Z7751 u104 104),(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨Z353,(R (R Z4596 u38 38) u106 106),Z353,Z353⟩,⟨(R u20 Z1402 20),Z5561,(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨(R Z2345 u111 111),(R Z6863 u104 104),(R Z2345 u111 111),(R Z2345 u111 111)⟩,(R u127 Z3249 127)⟩,⟨⟨(R u44 Z585 44),(R Z4859 u38 38),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5731,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2593 u82 82),(R (R Z7173 u18 18) u82 82),(R Z2593 u82 82),(R Z2593 u82 82)⟩,Z3522⟩,⟨⟨(R u15 Z764 15),(R Z5011 u76 76),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R (R Z1866 u104 104) u108 108),(R Z5837 u124 124),(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨(R u86 Z2798 86),Z7299,(R u86 Z2798 86),(R u86 Z2798 86)⟩,Z3727⟩⟩,⟨⟨⟨Z194,Z4146,Z194,Z194⟩,⟨Z1283,(R Z5429 u124 124),Z1283,Z1283⟩,⟨Z2146,(R Z6724 u104 104),Z2146,Z2146⟩,Z3124⟩,⟨⟨(R u1 Z414 1),Z4682,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u124 124),Z5587,(R (R (R Z1444 u76 76) u84 84) u124 124),(R (R (R Z1444 u76 76) u84 84) u124 124)⟩,⟨Z2384,(R (R (R Z6910 u18 18) u82 82) u104 104),Z2384,Z2384⟩,(R u63 Z3273 63)⟩,⟨⟨Z669,(R Z4892 u124 124),Z669,Z669⟩,⟨(R Z1759 u106 106),(R Z5758 u38 38),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u20 Z2660 20),(R (R Z7215 u18 18) u82 82),(R u20 Z2660 20),(R u20 Z2660 20)⟩,Z3589⟩,⟨⟨Z960,(R (R Z5029 u76 76) u106 106),Z960,Z960⟩,⟨Z1911,(R Z5872 u124 124),Z1911,Z1911⟩,⟨Z2855,Z7577,Z2855,Z2855⟩,Z3810⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27673 ok27673)
